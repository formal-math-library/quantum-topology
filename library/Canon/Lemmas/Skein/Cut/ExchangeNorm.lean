/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Analysis.MonotoneInterpolation
import Canon.Lemmas.Skein.Cut.StrandShear
import Canon.Lemmas.Skein.Cut.WallChartShear
import Canon.Lemmas.Skein.Wall.CupBox
import Canon.Lemmas.Skein.Wall.HeightIsotopic

/-!
# The normal form of a height exchange on a wall

The two members `T`, `T'` of a height exchange on a wall
(`Skein.StatedTangle.IsWallHeightExchange`) are, in the box of a wall chart `ψ × f`, two straight
strands over the lines `x₁ = ± 1` at the heights `± 1/2`, respectively the same strands with
their heights exchanged on the wall.  Each of them is wall isotopic, by a change of the heights
of the two strands which does not move the heights over the wall, to a stated tangle which in a
smaller box, that of the chart `(x₀, x₁, h) ↦ (ψ (x₀ / 3, x₁), f (g h))` with `g h = h - 1/2`
near the strands, is the normal form `Skein.wallEndStrands` of the exchange, whose halves on the
two sides of the wall are the standard pictures of strands ending on the boundary; outside the
smaller box the two new tangles agree.

## Main statement

* `Skein.StatedTangle.IsWallHeightExchange.exists_isWallEndExchange`: the two members of a
  height exchange on the wall are wall isotopic to the two members of a height exchange in
  normal form (`Skein.StatedTangle.IsWallEndExchange`).
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S]

namespace ExchangeNorm

/-! ### Cut-off functions -/

/-- The cut-off across the strands: `1` on `[1/2, 3/2]` and `0` outside `(0, 2)`. -/
def lineBump : ContDiffBump (1 : ℝ) :=
  ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The cut-off along the strands: `1` on `[-1, 1]` and `0` outside `(-2, 2)`. -/
def alongBump : ContDiffBump (0 : ℝ) :=
  ⟨1, 2, by norm_num, by norm_num⟩

/-- The cut-off across the strands is `1` at `1`. -/
theorem lineBump_one : lineBump 1 = 1 :=
  lineBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, dist_self]; exact le_of_lt lineBump.rIn_pos)

/-- The cut-off across the strands vanishes at distance at least `1` from `1`. -/
theorem lineBump_eq_zero {t : ℝ} (ht : 1 ≤ |t - 1|) : lineBump t = 0 :=
  lineBump.zero_of_le_dist (by rw [Real.dist_eq]; exact ht)

/-- The cut-off along the strands is `1` on `[-1, 1]`. -/
theorem alongBump_eq_one {t : ℝ} (ht : |t| ≤ 1) : alongBump t = 1 :=
  alongBump.one_of_mem_closedBall (by
    rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]; exact ht)

/-- The cut-off along the strands vanishes where `2 ≤ |t|`. -/
theorem alongBump_eq_zero {t : ℝ} (ht : 2 ≤ |t|) : alongBump t = 0 :=
  alongBump.zero_of_le_dist (by rw [Real.dist_eq, sub_zero]; exact ht)

/-- The hump `smoothTransition (1 + t) * smoothTransition (1 - t)`: `1` at `0`, `0` where
`1 ≤ |t|`, with values in `[0, 1]`. -/
def hump (t : ℝ) : ℝ :=
  Real.smoothTransition (1 + t) * Real.smoothTransition (1 - t)

/-- The hump is smooth. -/
theorem contDiff_hump : ContDiff ℝ ∞ hump :=
  (Real.smoothTransition.contDiff.comp (contDiff_const.add contDiff_id)).mul
    (Real.smoothTransition.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The hump is `1` at `0`. -/
theorem hump_zero : hump 0 = 1 := by
  simp [hump, Real.smoothTransition.one]

/-- The hump is nonnegative. -/
theorem hump_nonneg (t : ℝ) : 0 ≤ hump t :=
  mul_nonneg (Real.smoothTransition.nonneg _) (Real.smoothTransition.nonneg _)

/-- The hump is at most `1`. -/
theorem hump_le_one (t : ℝ) : hump t ≤ 1 :=
  mul_le_one₀ (Real.smoothTransition.le_one _) (Real.smoothTransition.nonneg _)
    (Real.smoothTransition.le_one _)

/-- The hump vanishes where `1 ≤ |t|`. -/
theorem hump_eq_zero {t : ℝ} (ht : 1 ≤ |t|) : hump t = 0 := by
  rcases le_abs.1 ht with h | h
  · rw [hump, Real.smoothTransition.zero_of_nonpos (by linarith : 1 - t ≤ 0), mul_zero]
  · rw [hump, Real.smoothTransition.zero_of_nonpos (by linarith : 1 + t ≤ 0), zero_mul]

/-! ### The shift of the heights in the plane of the chart -/

/-- The shift of the heights over the plane of the chart: `p x₀` near the line `x₁ = 1` and
`q x₀` near the line `x₁ = -1`, cut off across the lines. -/
def shiftField (p q : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  lineBump (x 1) * p (x 0) + lineBump (-x 1) * q (x 0)

/-- The shift of the heights is smooth. -/
theorem contDiff_shiftField {p q : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) :
    ContDiff ℝ ∞ (shiftField p q) := by
  have h0 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 0 :=
    contDiff_euclidean.1 contDiff_id 0
  have h1 : ContDiff ℝ ∞ fun x : EuclideanSpace ℝ (Fin 2) => x 1 :=
    contDiff_euclidean.1 contDiff_id 1
  exact ((lineBump.contDiff.comp h1).mul (hp.comp h0)).add
    ((lineBump.contDiff.comp h1.neg).mul (hq.comp h0))

/-- On the line `x₁ = 1` the shift of the heights is `p x₀`. -/
theorem shiftField_of_one {p q : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = 1) :
    shiftField p q x = p (x 0) := by
  rw [shiftField, hx, lineBump_one, lineBump_eq_zero (by norm_num), one_mul, zero_mul, add_zero]

/-- On the line `x₁ = -1` the shift of the heights is `q x₀`. -/
theorem shiftField_of_neg_one {p q : ℝ → ℝ} {x : EuclideanSpace ℝ (Fin 2)} (hx : x 1 = -1) :
    shiftField p q x = q (x 0) := by
  rw [shiftField, hx, neg_neg, lineBump_one, lineBump_eq_zero (by norm_num), one_mul, zero_mul,
    zero_add]

/-- The shift of the heights vanishes on the wall `x₀ = 0` when `p` and `q` vanish at `0`. -/
theorem shiftField_of_wall {p q : ℝ → ℝ} (hp : p 0 = 0) (hq : q 0 = 0)
    {x : EuclideanSpace ℝ (Fin 2)} (hx : x 0 = 0) : shiftField p q x = 0 := by
  rw [shiftField, hx, hp, hq, mul_zero, mul_zero, add_zero]

/-- The shift of the heights vanishes outside the open square of half-side `2` when `p` and `q`
vanish where `2 ≤ |t|`. -/
theorem shiftField_of_le_abs {p q : ℝ → ℝ} (hp : ∀ t, 2 ≤ |t| → p t = 0)
    (hq : ∀ t, 2 ≤ |t| → q t = 0) {x : EuclideanSpace ℝ (Fin 2)} (hx : ∃ k, 2 ≤ |x k|) :
    shiftField p q x = 0 := by
  obtain ⟨k, hk⟩ := hx
  fin_cases k
  · have hk' : 2 ≤ |x 0| := hk
    rw [shiftField, hp _ hk', hq _ hk', mul_zero, mul_zero, add_zero]
  · have hk' : 2 ≤ |x 1| := hk
    have h1 : 1 ≤ |x 1 - 1| := by
      rcases le_abs.1 hk' with h | h
      · exact le_abs.2 (Or.inl (by linarith))
      · exact le_abs.2 (Or.inr (by linarith))
    have h2 : 1 ≤ |-x 1 - 1| := by
      rcases le_abs.1 hk' with h | h
      · exact le_abs.2 (Or.inr (by linarith))
      · exact le_abs.2 (Or.inl (by linarith))
    rw [shiftField, lineBump_eq_zero h1, lineBump_eq_zero h2, zero_mul, zero_mul, add_zero]

/-- The shift of the heights is bounded by `1` when `p` and `q` are. -/
theorem abs_shiftField_le {p q : ℝ → ℝ} (hp : ∀ t, |p t| ≤ 1) (hq : ∀ t, |q t| ≤ 1)
    (x : EuclideanSpace ℝ (Fin 2)) : |shiftField p q x| ≤ 1 := by
  rcases le_total (x 1) 0 with h | h
  · rw [shiftField, lineBump_eq_zero (le_abs.2 (Or.inr (by linarith))), zero_mul, zero_add,
      abs_mul, abs_of_nonneg lineBump.nonneg]
    exact mul_le_one₀ lineBump.le_one (abs_nonneg _) (hq _)
  · rw [shiftField, lineBump_eq_zero (t := -x 1) (le_abs.2 (Or.inr (by linarith))), zero_mul,
      add_zero, abs_mul, abs_of_nonneg lineBump.nonneg]
    exact mul_le_one₀ lineBump.le_one (abs_nonneg _) (hp _)

/-- **Changing the heights of two strands through the wall.**  Let the stated tangle `T`,
transverse to the wall, be in the box of a wall chart the two strands over the lines `x₁ = ± 1`
at the heights `a`, `b`.  For shifts `p`, `q` of the heights which vanish on the wall `x₀ = 0`
and where `2 ≤ |x₀|`, the tangle is wall isotopic to a stated tangle which is in the box the two
strands at the heights `a + p`, `b + q`, and is `T` outside the box, with the same states. -/
theorem exists_isWallIsotopic_wallStrandsAt [T2Space S] {o : Manifold.Orientation I S}
    {c : Set S} {ψ : EuclideanSpace ℝ (Fin 2) → S} {f : ℝ → ℝ} (hψ : IsOrientedWallDisc o c ψ)
    (hf : IsHeightChange f) {T : StatedSurfaceTangle I S} (hT : T.IsWallTransverse c)
    {p q a b : ℝ → ℝ} (hp : ContDiff ℝ ∞ p) (hq : ContDiff ℝ ∞ q) (hp1 : ∀ t, |p t| ≤ 1)
    (hq1 : ∀ t, |q t| ≤ 1) (hp0 : p 0 = 0) (hq0 : q 0 = 0) (hp2 : ∀ t, 2 ≤ |t| → p t = 0)
    (hq2 : ∀ t, 2 ≤ |t| → q t = 0) (ha : ∀ t, |a t| ≤ 1 / 2) (hb : ∀ t, |b t| ≤ 1 / 2)
    (hap : ∀ t, |a t + p t| ≤ 1 / 2) (hbq : ∀ t, |b t + q t| ≤ 1 / 2)
    (hpic : T.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f '' (wallStrandsAt a b ∩ wallBall)) :
    ∃ T₁ : StatedSurfaceTangle I S, StatedTangle.IsWallIsotopic c T T₁ ∧
      T₁.1.1 ∩ Prod.map ψ f '' wallBall = Prod.map ψ f ''
        (wallStrandsAt (fun t => a t + p t) (fun t => b t + q t) ∩ wallBall) ∧
      T₁.1.1 \ Prod.map ψ f '' wallBall = T.1.1 \ Prod.map ψ f '' wallBall ∧
      T₁.1.2 = T.1.2 := by
  obtain ⟨Φ, hΦ, hshift, hzero, hoff, hfar⟩ := hψ.exists_isFibreHeightChange_shift hf
    (contDiff_shiftField hp hq)
    (fun x hx k => by
      by_contra hk
      exact hx (shiftField_of_le_abs hp2 hq2 ⟨k, by linarith⟩))
    (abs_shiftField_le hp1 hq1)
  have hbox : ∀ y z, (y, z) ∉ Prod.map ψ f '' wallBall → Φ y z = z := by
    intro y z hyz
    by_cases hy : y ∈ ψ '' wallDisc
    · obtain ⟨x, hx, rfl⟩ := hy
      refine hfar _ z ?_
      rintro ⟨h, hh, rfl⟩
      exact hyz ⟨(x, h), ⟨hx, ⟨by linarith [hh.1], by linarith [hh.2]⟩⟩, rfl⟩
    · exact hoff y hy z
  have hc : ∀ y ∈ c, ∀ z, Φ y z = z := by
    intro y hy z
    by_cases hy' : y ∈ ψ '' wallDisc
    · obtain ⟨x, hx, rfl⟩ := hy'
      exact hzero x hx (shiftField_of_wall hp0 hq0 ((hψ.2.2.2 x).1 hy)) z
    · exact hoff y hy' z
  obtain ⟨T₁, hiso, hT₁, hT₁s⟩ := hT.exists_isWallIsotopic_heightMap hΦ hc
  have hpics := image_heightMap_wallStrandsAt hshift hbox (fun t _ => ha t) (fun t _ => hb t)
    (fun t _ => hap t) (fun t _ => hbq t)
    (fun x _ h1 => by rw [shiftField_of_one h1]; ring)
    (fun x _ h1 => by rw [shiftField_of_neg_one h1]; ring) hpic
  exact ⟨T₁, hiso, hT₁ ▸ hpics.1, hT₁ ▸ hpics.2, hT₁s⟩

/-! ### The smaller box -/

/-- The picture in a smaller box `P ∘ K` of a set whose picture in the box `P` is known. -/
theorem inter_image_comp {α β : Type*} {P P₁ : α → β} {K : α → α} {B : Set α} {A : Set β}
    {Y W : Set α} (hP₁ : ∀ z, P₁ z = P (K z)) (hK : ∀ z ∈ B, K z ∈ B) (hinj : InjOn P B)
    (hA : A ∩ P '' B = P '' (Y ∩ B)) (hYW : ∀ z ∈ B, (K z ∈ Y ↔ z ∈ W)) :
    A ∩ P₁ '' B = P₁ '' (W ∩ B) := by
  ext y
  constructor
  · rintro ⟨hy, z, hz, rfl⟩
    rw [hP₁ z] at hy
    have h1 : P (K z) ∈ P '' (Y ∩ B) := hA ▸ ⟨hy, mem_image_of_mem P (hK z hz)⟩
    obtain ⟨z', hz', he⟩ := h1
    have h2 : z' = K z := hinj hz'.2 (hK z hz) he
    exact mem_image_of_mem _ ⟨(hYW z hz).1 (h2 ▸ hz'.1), hz⟩
  · rintro ⟨z, hz, rfl⟩
    have h1 : P (K z) ∈ A ∩ P '' B :=
      hA.symm ▸ mem_image_of_mem P ⟨(hYW z hz.2).2 hz.1, hK z hz.2⟩
    exact ⟨hP₁ z ▸ h1.1, mem_image_of_mem _ hz.2⟩

/-- Two sets which agree outside the box `P`, and whose pictures in the box agree outside the
smaller box `P ∘ K`, agree outside the smaller box. -/
theorem diff_image_comp_subset {α β : Type*} {P P₁ : α → β} {K : α → α} {B : Set α}
    {A A' : Set β} {Y Y' : Set α} (hP₁ : ∀ z, P₁ z = P (K z))
    (hA : A ∩ P '' B = P '' (Y ∩ B)) (hA' : A' ∩ P '' B = P '' (Y' ∩ B))
    (hout : A \ P '' B = A' \ P '' B) (hYY : ∀ z ∈ B, z ∉ K '' B → z ∈ Y → z ∈ Y') :
    A \ P₁ '' B ⊆ A' \ P₁ '' B := by
  rintro y ⟨hy, hy₁⟩
  refine ⟨?_, hy₁⟩
  by_cases hyB : y ∈ P '' B
  · have h1 : y ∈ P '' (Y ∩ B) := hA ▸ ⟨hy, hyB⟩
    obtain ⟨z, hz, rfl⟩ := h1
    have h2 : z ∉ K '' B := by
      rintro ⟨z', hz', rfl⟩
      exact hy₁ ⟨z', hz', hP₁ z'⟩
    exact (hA'.symm ▸ mem_image_of_mem P ⟨hYY z hz.2 h2 hz.1, hz.2⟩ : P z ∈ A' ∩ P '' B).1
  · exact (hout ▸ (⟨hy, hyB⟩ : y ∈ A \ P '' B) : y ∈ A' \ P '' B).1

/-- The change of the plane of the chart: `(x₀, x₁) ↦ (x₀ / 3, x₁)`. -/
def squeeze (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[x 0 / 3, x 1]

/-- The first coordinate of the image of a point under the change of the plane. -/
theorem squeeze_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : squeeze x 0 = x 0 / 3 :=
  rfl

/-- The change of the plane as a change of coordinates of the box of a cup move. -/
theorem squeeze_eq : squeeze = fun x : EuclideanSpace ℝ (Fin 2) =>
    (!₂[-(-(1 / 3)) * x 0, (fun t : ℝ => t) (x 1)] : EuclideanSpace ℝ (Fin 2)) := by
  funext x
  ext k
  fin_cases k
  · show x 0 / 3 = -(-(1 / 3)) * x 0
    ring
  · rfl

/-- The change of the plane maps the standard square into itself. -/
theorem squeeze_mem_wallDisc {x : EuclideanSpace ℝ (Fin 2)} (hx : x ∈ wallDisc) :
    squeeze x ∈ wallDisc := by
  intro k
  fin_cases k
  · show |x 0 / 3| ≤ 3
    have := abs_le.1 (hx 0)
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · exact hx 1

omit [FiniteDimensional ℝ E] in
/-- A wall chart composed with the change of the plane is a wall chart. -/
theorem isOrientedWallDisc_comp_squeeze {o : Manifold.Orientation I S} {c : Set S}
    {ψ : EuclideanSpace ℝ (Fin 2) → S} (hψ : IsOrientedWallDisc o c ψ) :
    IsOrientedWallDisc o c fun x => ψ (squeeze x) := by
  have hG : ContDiff ℝ ∞ fun t : ℝ => t := contDiff_id
  have hG' : ∀ x : ℝ, 0 < -(-(1 / 3 : ℝ)) * deriv (fun t : ℝ => t) x := fun x => by
    rw [show (fun t : ℝ => t) = id from rfl, deriv_id]
    norm_num
  have hs : ContDiff ℝ ∞ squeeze := by
    rw [squeeze_eq]
    exact KRel.contDiff_boxChange _ hG
  have hso : (Manifold.Orientation.euclidean 2).Preserves (Manifold.Orientation.euclidean 2)
      squeeze := by
    rw [squeeze_eq]
    exact KRel.preserves_boxChange hG hG'
  have hsi : Function.Injective squeeze := by
    rw [squeeze_eq]
    exact KRel.injective_boxChange hG hG'
  obtain ⟨hψs, hψo, hψi, hψw⟩ := hψ
  have hss : ContMDiff (𝓡 2) (𝓡 2) ∞ squeeze := hs.contMDiff
  refine ⟨hψs.comp hss, fun x => ?_, fun x hx y hy hxy => ?_, fun x => ?_⟩
  · exact Manifold.Orientation.PreservesAt.comp (hψo (squeeze x)) (hso x)
      (hψs.mdifferentiable (by simp) _) (hss.mdifferentiable (by simp) _)
  · exact hsi (hψi (squeeze_mem_wallDisc hx) (squeeze_mem_wallDisc hy) hxy)
  · rw [hψw, squeeze_apply_zero]
    constructor
    · intro h
      linarith
    · intro h
      rw [h, zero_div]

/-- The change of the heights of the chart: the shift by `-1/2` on `[-1/4, 5/4]`, which maps
`[-3, 3]` into itself. -/
theorem exists_heightShift : ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ (∀ h, 0 < deriv g h) ∧
    (∀ h ∈ Icc (-1 / 4 : ℝ) (5 / 4), g h = h - 1 / 2) ∧ g (-3) = -3 ∧ g 3 = 5 / 2 := by
  have hd₀ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x / 4 - 9 / 4) (1 / 4) t := fun t => by
    simpa using ((hasDerivAt_id t).div_const 4).sub_const (9 / 4)
  have hd₁ : ∀ t : ℝ, HasDerivAt (fun x : ℝ => x - 1 / 2) 1 t := fun t => by
    simpa using (hasDerivAt_id t).sub_const (1 / 2)
  obtain ⟨g, hg, hg', hl, hr⟩ := MonotoneInterpolation.exists_contDiff_deriv_pos_of_le
    (a := -1) (b := -1 / 4) (by norm_num) (f₀ := fun x => x / 4 - 9 / 4)
    (f₁ := fun x => x - 1 / 2) isOpen_univ isOpen_univ (subset_univ _) (subset_univ _)
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x / 4 - 9 / 4).contDiffOn
    (by fun_prop : ContDiff ℝ ∞ fun x : ℝ => x - 1 / 2).contDiffOn
    (fun t _ => by rw [(hd₀ t).deriv]; norm_num) (fun t _ => by rw [(hd₁ t).deriv]; norm_num)
    (fun t ht => by
      have := ht.1
      show t / 4 - 9 / 4 ≤ t - 1 / 2
      linarith)
  refine ⟨g, hg, hg', fun h hh => hr h hh.1, ?_, ?_⟩
  · rw [hl (-3) (by norm_num)]
    norm_num
  · rw [hr 3 (by norm_num)]
    norm_num

/-- The heights of the chart after the change: for `0 ≤ m ≤ 1` the height `g h` is within
`1/4` of `m - 1/2` exactly when `h` is within `1/4` of `m`. -/
theorem abs_heightShift_sub_le_iff {g : ℝ → ℝ} (hg : StrictMono g)
    (hg1 : ∀ h ∈ Icc (-1 / 4 : ℝ) (5 / 4), g h = h - 1 / 2) {m : ℝ} (hm0 : 0 ≤ m)
    (hm1 : m ≤ 1) (h : ℝ) : |g h - (m - 1 / 2)| ≤ 1 / 4 ↔ |h - m| ≤ 1 / 4 := by
  have key : h ∈ Icc (-1 / 4 : ℝ) (5 / 4) → (|g h - (m - 1 / 2)| ≤ 1 / 4 ↔ |h - m| ≤ 1 / 4) := by
    intro hh
    rw [hg1 h hh, show h - 1 / 2 - (m - 1 / 2) = h - m by ring]
  constructor
  · intro h1
    have h2 := abs_le.1 h1
    have hlo : g (-1 / 4) = -3 / 4 := by
      rw [hg1 _ ⟨le_rfl, by norm_num⟩]
      norm_num
    have hhi : g (5 / 4) = 3 / 4 := by
      rw [hg1 _ ⟨by norm_num, le_rfl⟩]
      norm_num
    have hh : h ∈ Icc (-1 / 4 : ℝ) (5 / 4) := by
      constructor
      · by_contra hlt
        have := hg (not_le.1 hlt)
        linarith
      · by_contra hlt
        have := hg (not_le.1 hlt)
        linarith
    exact (key hh).1 h1
  · intro h1
    have h2 := abs_le.1 h1
    exact (key ⟨by linarith, by linarith⟩).2 h1

/-- A point of the standard box over `|x₀| ≤ 1` whose height is a new height is a point of the
smaller box. -/
theorem mem_image_map_squeeze {g : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2) × ℝ}
    (hz : z ∈ wallBall) (h0 : |z.1 0| ≤ 1) {h' : ℝ} (hh' : h' ∈ Icc (-3 : ℝ) 3)
    (he : g h' = z.2) : z ∈ Prod.map squeeze g '' wallBall := by
  refine ⟨((!₂[3 * z.1 0, z.1 1] : EuclideanSpace ℝ (Fin 2)), h'), ⟨fun k => ?_, hh'⟩,
    Prod.ext ?_ he⟩
  · fin_cases k
    · show |3 * z.1 0| ≤ 3
      have := abs_le.1 h0
      exact abs_le.2 ⟨by linarith, by linarith⟩
    · exact hz.1 1
  · ext k
    fin_cases k
    · show 3 * z.1 0 / 3 = z.1 0
      ring
    · rfl

/-- The heights of the points of two strands whose middle lines are within `1/2` of `0`. -/
theorem abs_snd_le_of_mem_wallStrandsAt {a b : ℝ → ℝ} (ha : ∀ t, |a t| ≤ 1 / 2)
    (hb : ∀ t, |b t| ≤ 1 / 2) {z : EuclideanSpace ℝ (Fin 2) × ℝ} (hz : z ∈ wallStrandsAt a b) :
    |z.2| ≤ 3 / 4 := by
  rcases hz with ⟨-, h⟩ | ⟨-, h⟩
  · have h1 := abs_le.1 h
    have h2 := abs_le.1 (ha (z.1 0))
    exact abs_le.2 ⟨by linarith, by linarith⟩
  · have h1 := abs_le.1 h
    have h2 := abs_le.1 (hb (z.1 0))
    exact abs_le.2 ⟨by linarith, by linarith⟩

/-- Pairs of strands whose middle lines agree over a point have the same points over it. -/
theorem mem_wallStrandsAt_congr {a b a' b' : ℝ → ℝ} {z : EuclideanSpace ℝ (Fin 2) × ℝ}
    (ha : a (z.1 0) = a' (z.1 0)) (hb : b (z.1 0) = b' (z.1 0)) :
    z ∈ wallStrandsAt a b ↔ z ∈ wallStrandsAt a' b' := by
  simp only [mem_union, mem_ofPred_eq, ha, hb]

end ExchangeNorm

open ExchangeNorm StatedTangle in
/-- The two members of a height exchange on the wall are wall isotopic to the
two members of a height exchange in normal form: only the heights of the two straight strands
change, and not on the wall. -/
theorem StatedTangle.IsWallHeightExchange.exists_isWallEndExchange [T2Space S]
    {o : Manifold.Orientation I S} {c : Set S} {T T' : StatedSurfaceTangle I S}
    (hT : T.IsWallTransverse c) (hT' : T'.IsWallTransverse c)
    (h : IsWallHeightExchange o c T T') :
    ∃ T₁ T₁' : StatedSurfaceTangle I S,
      IsWallIsotopic c T T₁ ∧ IsWallIsotopic c T' T₁' ∧ IsWallEndExchange o c T₁ T₁' := by
  obtain ⟨ψ, f, hψ, hf, hpic, hpic', hout, hst, hwin⟩ := h
  obtain ⟨g, hg, hg', hg1, hg3, hg3'⟩ := exists_heightShift
  have hgm : StrictMono g := strictMono_of_deriv_pos hg'
  have hfm : StrictMono f := strictMono_of_deriv_pos hf.2
  rw [wallStrands_eq_wallStrandsAt] at hpic
  rw [wallStrandsExchanged_eq_wallStrandsAt] at hpic'
  -- the functions
  have hS : ContDiff ℝ ∞ fun t : ℝ => Real.smoothTransition (1 - t * t) :=
    Real.smoothTransition.contDiff.comp (contDiff_const.sub (contDiff_id.mul contDiff_id))
  have hH : ContDiff ℝ ∞ fun t : ℝ => hump (3 * t) :=
    contDiff_hump.comp (contDiff_const.mul contDiff_id)
  have hS0 : ∀ t : ℝ, 0 ≤ Real.smoothTransition (1 - t * t) := fun t =>
    Real.smoothTransition.nonneg _
  have hS1 : ∀ t : ℝ, Real.smoothTransition (1 - t * t) ≤ 1 := fun t =>
    Real.smoothTransition.le_one _
  have hβ0 : ∀ t : ℝ, 0 ≤ alongBump t := fun t => alongBump.nonneg
  have hβ1 : ∀ t : ℝ, alongBump t ≤ 1 := fun t => alongBump.le_one
  have hHβ : ∀ t : ℝ, hump (3 * t) ≤ alongBump t := by
    intro t
    rcases le_or_gt |t| 1 with ht | ht
    · rw [alongBump_eq_one ht]
      exact hump_le_one _
    · rw [hump_eq_zero (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)]
      exact hβ0 t
  have hH2 : ∀ t : ℝ, 1 < |t| → hump (3 * t) = 0 := fun t ht =>
    hump_eq_zero (by rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 3)]; linarith)
  have hS2 : ∀ t : ℝ, 2 ≤ |t| → Real.smoothTransition (1 - t * t) = 0 := fun t ht =>
    Real.smoothTransition.zero_of_nonpos (by nlinarith [abs_mul_abs_self t, abs_nonneg t])
  have hH0 : hump (3 * 0) = 1 := by rw [mul_zero, hump_zero]
  have hβz : alongBump (0 : ℝ) = 1 := alongBump_eq_one (by norm_num)
  have hSz : Real.smoothTransition (1 - (0 : ℝ) * 0) = 1 := by
    rw [mul_zero, sub_zero, Real.smoothTransition.one]
  -- the first tangle
  obtain ⟨T₁, hiso, hin, hT₁out, hT₁s⟩ := exists_isWallIsotopic_wallStrandsAt hψ hf hT
    (p := fun t => hump (3 * t) - alongBump t) (q := fun _ => 0) (a := fun _ => 1 / 2)
    (b := fun _ => -(1 / 2)) (hH.sub alongBump.contDiff) contDiff_const
    (fun t => abs_le.2 ⟨by linarith [hump_nonneg (3 * t), hβ1 t], by linarith [hHβ t]⟩)
    (fun _ => by norm_num) (by rw [hH0, hβz, sub_self]) rfl
    (fun t ht => by rw [hH2 t (by linarith), alongBump_eq_zero ht, sub_self]) (fun _ _ => rfl)
    (fun _ => by norm_num) (fun _ => by norm_num)
    (fun t => abs_le.2 ⟨by linarith [hump_nonneg (3 * t), hβ1 t], by linarith [hHβ t]⟩)
    (fun _ => by norm_num) hpic
  -- the second tangle
  obtain ⟨T₁', hiso', hin', hT₁'out, hT₁'s⟩ := exists_isWallIsotopic_wallStrandsAt hψ hf hT'
    (p := fun t => Real.smoothTransition (1 - t * t) - alongBump t)
    (q := fun t => hump (3 * t) - Real.smoothTransition (1 - t * t))
    (a := fun t => 1 / 2 - Real.smoothTransition (1 - t * t))
    (b := fun t => -(1 / 2 - Real.smoothTransition (1 - t * t)))
    (hS.sub alongBump.contDiff) (hH.sub hS)
    (fun t => abs_le.2 ⟨by linarith [hS0 t, hβ1 t], by linarith [hS1 t, hβ0 t]⟩)
    (fun t => abs_le.2 ⟨by linarith [hump_nonneg (3 * t), hS1 t],
      by linarith [hump_le_one (3 * t), hS0 t]⟩)
    (by rw [hSz, hβz, sub_self]) (by rw [hH0, hSz, sub_self])
    (fun t ht => by rw [hS2 t ht, alongBump_eq_zero ht, sub_self])
    (fun t ht => by rw [hH2 t (by linarith), hS2 t ht, sub_self])
    (fun t => abs_le.2 ⟨by linarith [hS1 t], by linarith [hS0 t]⟩)
    (fun t => abs_le.2 ⟨by linarith [hS0 t], by linarith [hS1 t]⟩)
    (fun t => abs_le.2 ⟨by linarith [hβ1 t], by linarith [hβ0 t]⟩)
    (fun t => abs_le.2 ⟨by linarith [hump_nonneg (3 * t)], by linarith [hump_le_one (3 * t)]⟩)
    hpic'
  -- the new chart
  have hP₁ : ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ,
      Prod.map (fun x => ψ (squeeze x)) (fun h => f (g h)) z =
        Prod.map ψ f (Prod.map squeeze g z) := fun _ => rfl
  have hK : ∀ z ∈ wallBall, Prod.map squeeze g z ∈ wallBall := fun z hz =>
    ⟨squeeze_mem_wallDisc hz.1, by
      have h1 := hgm.monotone hz.2.1
      have h2 := hgm.monotone hz.2.2
      rw [hg3] at h1
      rw [hg3'] at h2
      show g z.2 ∈ Icc (-3 : ℝ) 3
      exact ⟨h1, by linarith⟩⟩
  have hinj : InjOn (Prod.map ψ f) wallBall := fun z hz z' hz' he =>
    Prod.ext (hψ.2.2.1 hz.1 hz'.1 (congrArg Prod.fst he)) (hfm.injective (congrArg Prod.snd he))
  have hβs : ∀ z ∈ wallBall, alongBump (z.1 0 / 3) = 1 := fun z hz =>
    alongBump_eq_one (by
      have := abs_le.1 (hz.1 0)
      exact abs_le.2 ⟨by linarith, by linarith⟩)
  have h3 : ∀ t : ℝ, 3 * (t / 3) = t := fun t => by ring
  have hg0 : ∀ h : ℝ, |g h - (0 - 1 / 2)| ≤ 1 / 4 ↔ |h| ≤ 1 / 4 := fun h => by
    rw [abs_heightShift_sub_le_iff hgm hg1 le_rfl zero_le_one h, sub_zero]
  have hgH : ∀ t h : ℝ, |g h - (hump t - 1 / 2)| ≤ 1 / 4 ↔ |h - hump t| ≤ 1 / 4 := fun t h =>
    abs_heightShift_sub_le_iff hgm hg1 (hump_nonneg t) (hump_le_one t) h
  have hout₁ : T₁.1.1 \ Prod.map ψ f '' wallBall = T₁'.1.1 \ Prod.map ψ f '' wallBall :=
    hT₁out.trans (hout.trans hT₁'out.symm)
  refine ⟨T₁, T₁', hiso, hiso', fun x => ψ (squeeze x), fun h => f (g h),
    isOrientedWallDisc_comp_squeeze hψ, ⟨hf.1.comp hg, fun h => ?_⟩, ?_, ?_, ?_,
    hT₁s.trans (hst.trans hT₁'s.symm), ?_⟩
  · have hd : deriv (fun h => f (g h)) h = deriv f (g h) * deriv g h :=
      deriv_comp h (differentiableAt_of_deriv_ne_zero (hf.2 _).ne')
        (differentiableAt_of_deriv_ne_zero (hg' h).ne')
    rw [hd]
    exact mul_pos (hf.2 _) (hg' h)
  · refine inter_image_comp hP₁ hK hinj hin fun z hz => ?_
    show (z.1 1 = 1 ∧ |g z.2 - (1 / 2 + (hump (3 * (z.1 0 / 3)) - alongBump (z.1 0 / 3)))| ≤
        1 / 4) ∨ (z.1 1 = -1 ∧ |g z.2 - (-(1 / 2) + 0)| ≤ 1 / 4) ↔
      (z.1 1 = 1 ∧ |z.2 - hump (z.1 0)| ≤ 1 / 4) ∨ (z.1 1 = -1 ∧ |z.2| ≤ 1 / 4)
    rw [hβs z hz, h3, show (1 / 2 + (hump (z.1 0) - 1) : ℝ) = hump (z.1 0) - 1 / 2 by ring,
      show (-(1 / 2) + 0 : ℝ) = 0 - 1 / 2 by ring, hgH, hg0]
  · refine inter_image_comp hP₁ hK hinj hin' fun z hz => ?_
    show (z.1 1 = 1 ∧ |g z.2 - (1 / 2 - Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3)) +
          (Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3)) - alongBump (z.1 0 / 3)))| ≤
        1 / 4) ∨ (z.1 1 = -1 ∧
        |g z.2 - (-(1 / 2 - Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3))) +
          (hump (3 * (z.1 0 / 3)) - Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3))))| ≤
        1 / 4) ↔
      (z.1 1 = -1 ∧ |z.2 - hump (z.1 0)| ≤ 1 / 4) ∨ (z.1 1 = - -1 ∧ |z.2| ≤ 1 / 4)
    rw [hβs z hz, h3, neg_neg,
      show (1 / 2 - Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3)) +
        (Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3)) - 1) : ℝ) = 0 - 1 / 2 by ring,
      show (-(1 / 2 - Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3))) +
        (hump (z.1 0) - Real.smoothTransition (1 - z.1 0 / 3 * (z.1 0 / 3))) : ℝ) =
          hump (z.1 0) - 1 / 2 by ring, hgH, hg0]
    exact Or.comm
  · -- outside the smaller box
    have hsmall : ∀ {a b : ℝ → ℝ}, (∀ t, |a t| ≤ 1 / 2) → (∀ t, |b t| ≤ 1 / 2) →
        ∀ z ∈ wallBall, z ∉ Prod.map squeeze g '' wallBall → z ∈ wallStrandsAt a b →
          1 < |z.1 0| := by
      intro a b ha hb z hz hzK hzY
      by_contra hle
      have h2 := abs_le.1 (abs_snd_le_of_mem_wallStrandsAt ha hb hzY)
      exact hzK (mem_image_map_squeeze hz (not_lt.1 hle) (h' := z.2 + 1 / 2)
        ⟨by linarith, by linarith⟩ (by rw [hg1 _ ⟨by linarith, by linarith⟩]; ring))
    have hY : ∀ t, |(1 / 2 : ℝ) + (hump (3 * t) - alongBump t)| ≤ 1 / 2 := fun t =>
      abs_le.2 ⟨by linarith [hump_nonneg (3 * t), hβ1 t], by linarith [hHβ t]⟩
    have hY' : ∀ t, |(1 / 2 : ℝ) - Real.smoothTransition (1 - t * t) +
        (Real.smoothTransition (1 - t * t) - alongBump t)| ≤ 1 / 2 := fun t =>
      abs_le.2 ⟨by linarith [hβ1 t], by linarith [hβ0 t]⟩
    have hZ' : ∀ t, |-((1 / 2 : ℝ) - Real.smoothTransition (1 - t * t)) +
        (hump (3 * t) - Real.smoothTransition (1 - t * t))| ≤ 1 / 2 := fun t =>
      abs_le.2 ⟨by linarith [hump_nonneg (3 * t)], by linarith [hump_le_one (3 * t)]⟩
    have hcongr : ∀ z : EuclideanSpace ℝ (Fin 2) × ℝ, 1 < |z.1 0| →
        (z ∈ wallStrandsAt (fun t => 1 / 2 + (hump (3 * t) - alongBump t))
            (fun _ => -(1 / 2) + 0) ↔
          z ∈ wallStrandsAt (fun t => 1 / 2 - Real.smoothTransition (1 - t * t) +
              (Real.smoothTransition (1 - t * t) - alongBump t))
            (fun t => -(1 / 2 - Real.smoothTransition (1 - t * t)) +
              (hump (3 * t) - Real.smoothTransition (1 - t * t)))) := fun z hz =>
      mem_wallStrandsAt_congr (by simp only [hH2 _ hz]; ring) (by simp only [hH2 _ hz]; ring)
    refine Subset.antisymm
      (diff_image_comp_subset hP₁ hin hin' hout₁ fun z hz hzK hzY => ?_)
      (diff_image_comp_subset hP₁ hin' hin hout₁.symm fun z hz hzK hzY => ?_)
    · exact (hcongr z (hsmall hY (fun _ => by norm_num) z hz hzK hzY)).1 hzY
    · exact (hcongr z (hsmall hY' hZ' z hz hzK hzY)).2 hzY
  · -- the window of the heights
    rintro y ⟨hy, hy₁⟩ hyc ⟨h', hh', he⟩
    have hs0 : squeeze 0 = 0 := by
      ext k
      fin_cases k
      · show (0 : ℝ) / 3 = 0
        norm_num
      · rfl
    have hyc' : y.1 ∈ connectedComponentIn c (ψ 0) := by
      have : ψ (squeeze 0) = ψ 0 := by rw [hs0]
      rw [← this]
      exact hyc
    have he' : f (g h') = y.2 := he
    by_cases hyB : y ∈ Prod.map ψ f '' wallBall
    · obtain ⟨z, hz, rfl⟩ := hyB
      have hx0 : z.1 0 = 0 := (hψ.2.2.2 z.1).1 (connectedComponentIn_subset _ _ hyc')
      have hz2 : g h' = z.2 := hfm.injective he'
      obtain ⟨z', hz', hzz'⟩ := mem_image_map_squeeze hz (by rw [hx0]; norm_num)
        (h' := h') ⟨by linarith [hh'.1], by linarith [hh'.2]⟩ hz2
      exact hy₁ ⟨z', hz', by rw [hP₁, hzz']⟩
    · have h1 : y ∈ T.1.1 \ Prod.map ψ f '' wallBall := hT₁out ▸ ⟨hy, hyB⟩
      refine hwin y h1 hyc' ⟨g h', ?_, he'⟩
      rw [hg1 h' hh']
      exact ⟨by linarith [hh'.1], by linarith [hh'.2]⟩

end Skein
