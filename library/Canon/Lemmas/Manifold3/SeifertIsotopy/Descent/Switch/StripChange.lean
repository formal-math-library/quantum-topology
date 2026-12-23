/-
The middle level of turned blocks, read on the strips of the given blocks.
-/
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.StripWord
import Canon.Lemmas.Manifold3.SeifertIsotopy.Descent.Switch.TurnLift

/-!
# Strips of turned blocks

Blocks turned by `m` have the same middle level, and over a strip a point of the level lies over
`(x, ψ - T)` in them, with `T` the lifted turn. So a closed curve of the chart of the given blocks
has in the turned blocks the word with the heights lowered by the rise at each side. If the two
turns cancel, the identity of the level carries the coefficients of the quarters by explicit
substitutions.

## Main definitions

* `Manifold3.SeifertIsotopy.BandCoord.turnRise`: the rise of a turn at a side.

## Main results

* `Manifold3.SeifertBlocks.representsLoop_levelChart_resected`
* `Manifold3.SeifertBlocks.mapHom_resected_one`, `mapHom_resected_two`, `mapHom_resected_four`

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology
open scoped Manifold ContDiff Real

noncomputable section

namespace Manifold3.SeifertIsotopy

/-- The image of a segment path is one. -/
theorem segPath_map {E X Y : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [TopologicalSpace X] [TopologicalSpace Y]
    (g : C(E, X)) (f : C(X, Y)) {a b : E} {x y : X} (ha : g a = x) (hb : g b = y) :
    (segPath g a b ha hb).map f.continuous =
      segPath (f.comp g) a b (congrArg f ha) (congrArg f hb) := by
  subst ha hb
  rfl

namespace BandCoord

theorem parity_one : parity 1 = 0 :=
  rfl

theorem parity_two : parity 2 = 1 :=
  rfl

/-- The rise of the turn `m` at the side `j`. -/
def turnRise (m : Fin 3 → ℤ) (j : ℤ) : ℤ :=
  m 1 * ((j + 1) / 2) + m 2 * (j / 2)

/-- On a side the sum of the rises is the whole number `turnRise`. -/
theorem rise_add_rise_side (m : Fin 3 → ℤ) (j : ℤ) :
    rise 1 (m 1) ((j : ℝ) / 2) + rise 2 (m 2) ((j : ℝ) / 2) = turnRise m j := by
  obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' j
  · rw [rise_of_mem 1 (m 1) (m := l) (x := ((2 * l : ℤ) : ℝ) / 2)
      (by constructor <;> norm_num [parity_one, parity_two]),
      rise_of_mem_level 2 (m 2) (m := l - 1) (x := ((2 * l : ℤ) : ℝ) / 2)
      (by constructor <;> norm_num [parity_one, parity_two])]
    rw [turnRise, show (2 * l + 1) / 2 = l by omega, show 2 * l / 2 = l by omega]
    simp only [parity_one]
    push_cast
    ring
  · rw [rise_of_mem_level 1 (m 1) (m := l) (x := ((2 * l + 1 : ℤ) : ℝ) / 2)
      (by constructor <;> norm_num [parity_one, parity_two] <;> linarith),
      rise_of_mem 2 (m 2) (m := l) (x := ((2 * l + 1 : ℤ) : ℝ) / 2)
      (by constructor <;> norm_num [parity_one, parity_two] <;> linarith)]
    rw [turnRise, show (2 * l + 1 + 1) / 2 = l + 1 by omega, show (2 * l + 1) / 2 = l by omega]
    simp only [parity_two]
    push_cast
    ring

/-- Over the middle of a strip a cancelling pair of turns has risen by half of the first. -/
theorem rise_add_rise_middle {m : Fin 3 → ℤ} (hm : m 1 + m 2 = 0) (k : ℤ) :
    rise 1 (m 1) ((k : ℝ) / 2 + 1 / 4) + rise 2 (m 2) ((k : ℝ) / 2 + 1 / 4) = (m 1 : ℝ) / 2 := by
  have hm' : (m 2 : ℝ) = -m 1 := by
    rw [show m 2 = -m 1 by omega]
    push_cast
    rfl
  obtain ⟨l, rfl | rfl⟩ := Int.even_or_odd' k
  · rw [rise_of_mem 1 (m 1) (m := l)
        (by constructor <;> norm_num [parity_one, parity_two]),
      rise_of_mem_level 2 (m 2) (m := l - 1)
        (by constructor <;> norm_num [parity_one, parity_two] <;> linarith)]
    simp only [parity_one, hm']
    push_cast
    ring
  · rw [rise_of_mem_level 1 (m 1) (m := l)
        (by constructor <;> norm_num [parity_one, parity_two] <;> linarith),
      rise_of_mem 2 (m 2) (m := l)
        (by constructor <;> norm_num [parity_one, parity_two] <;> linarith)]
    simp only [parity_two, hm']
    push_cast
    ring

end BandCoord

end Manifold3.SeifertIsotopy

namespace Manifold3.SeifertBlocks

open SeifertIsotopy SeifertIsotopy.Blowup

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {α β a b α' a' : Fin 3 → ℤ}
  (B : SeifertBlocks o α β a b) (B' : SeifertBlocks o α' β a' b) {ε : ℝ} (hε : 0 < ε)
  (hε' : ε ≤ 1 / 8) (hg : IsSaddleProfile (Sweep.profile ε)) {m : Fin 3 → ℤ}
  (hB' : ∀ φ, ∀ z ∈ domain, B'.pants (φ, z) = B.pants (φ + Complex.arg (turnMap m z), z))

include hε hε' hB' in
/-- A sheet of the given blocks over a sheet of the turned ones. -/
theorem exists_sheetPoint_resected {σ : ℝ} (hσ : σ = 1 ∨ σ = -1) :
    ∃ T : ℝ × ℝ → ℝ, ContinuousOn T {q | 0 ≤ σ * Real.sin (2 * π * q.1)} ∧
      (∀ q : ℝ × ℝ, 0 ≤ σ * Real.sin (2 * π * q.1) →
        Real.sin (2 * π * q.1) * Real.cos (2 * π * q.1) = 0 →
        T q = BandCoord.rise 1 (m 1) q.1 + BandCoord.rise 2 (m 2) q.1) ∧
      ∀ q : ℝ × ℝ, 0 ≤ σ * Real.sin (2 * π * q.1) →
        B.sheetPoint hg σ q = B'.sheetPoint hg σ (q.1, q.2 - T q) := by
  obtain ⟨T, hc, hT, hl, -⟩ := exists_sheet_turn hε hε' hg m hσ
  refine ⟨T, hc, hl, fun q hq => ?_⟩
  obtain ⟨j, hj⟩ := hT q hq
  have hd : Sweep.saddlePoint (hg.sheet σ q) ∈ domain :=
    (saddlePoint_sheet_spec hε hε' hg hσ hq).1.1
  have hsheet : hg.sheet σ (q.1, q.2 + -T q) = hg.sheet σ q := by
    refine sheet_add_of_turn hg hσ hq fun h => ?_
    obtain ⟨i, hi⟩ := exists_int_of_turn h ⟨j, hj⟩
    exact ⟨-i, by push_cast; rw [hi]⟩
  rw [← sub_eq_add_neg] at hsheet
  simp only [sheetPoint, middlePoint, hsheet]
  rw [hB' _ _ hd, hj,
    show 2 * π * (q.2 - T q) + (2 * π * T q + j * (2 * π)) = 2 * π * q.2 + j * (2 * π) by ring,
    B.pants_add_two_pi hd]

include hε hε' hB' in
/-- A strip of the given blocks over a strip of the turned ones. -/
theorem exists_stripMap_resected
    (f : C(↥(B.height ε ⁻¹' {midValue}), ↥(B'.height ε ⁻¹' {midValue})))
    (hf : ∀ x, (f x : M) = x) (k : ℤ) :
    ∃ G : C(ℝ × ℝ, ℝ × ℝ), f.comp (B.stripMap hε hε' hg k) = (B'.stripMap hε hε' hg k).comp G ∧
      ∀ q : ℝ × ℝ, q.1 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2) →
        Real.sin (2 * π * q.1) * Real.cos (2 * π * q.1) = 0 →
        G q = (q.1, q.2 - (BandCoord.rise 1 (m 1) q.1 + BandCoord.rise 2 (m 2) q.1)) := by
  obtain ⟨T, hTc, hTl, hT⟩ :=
    B.exists_sheetPoint_resected B' hε hε' hg hB' (stripSheet_spec k)
  have hmem := fun q : ℝ × ℝ => stripSheet_mul_sin (stripClamp_mem k q.1)
  let G : C(ℝ × ℝ, ℝ × ℝ) := ⟨fun q => (stripClamp k q.1, q.2 - T (stripClamp k q.1, q.2)),
    (by unfold stripClamp; fun_prop : Continuous fun q : ℝ × ℝ => stripClamp k q.1).prodMk
      (continuous_snd.sub (hTc.comp_continuous (by unfold stripClamp; fun_prop) hmem))⟩
  refine ⟨G, ContinuousMap.ext fun q => Subtype.ext ?_, fun q hq h0 => ?_⟩
  · show (f (B.stripMap hε hε' hg k q) : M) = B'.stripMap hε hε' hg k (G q)
    rw [hf, B'.stripMap_of_mem hε hε' hg (q := G q) (stripClamp_mem k q.1)]
    show B.sheetPoint hg _ (stripClamp k q.1, q.2) = _
    exact hT (stripClamp k q.1, q.2) (hmem q)
  · show (stripClamp k q.1, q.2 - T (stripClamp k q.1, q.2)) = _
    rw [stripClamp_of_mem hq, Prod.mk.eta, hTl q (stripSheet_mul_sin hq) h0]

variable {Q' : Quarters ↥(B'.height ε ⁻¹' {midValue})} (hQ' : B'.IsLevelQuarters hg Q')

include hε hε' hB' hQ' in
/-- **The word of a chart curve in turned blocks** has its heights lowered by the rise. -/
theorem representsLoop_levelChart_resected
    (f : C(↥(B.height ε ⁻¹' {midValue}), ↥(B'.height ε ⁻¹' {midValue})))
    (hf : ∀ x, (f x : M) = x)
    {c : C(Circle, ↥(B'.height ε ⁻¹' {midValue}))} {γ : ℝ → ℂ} (hγ : Continuous γ)
    (hoff : ∀ t, γ t ∉ spots)
    (hc : ∀ t : unitInterval, (c (Circle.exp (2 * π * t)) : M) = B.levelChart hg (γ t)) {N : ℕ}
    {τ : ℕ → ℝ} (h0 : τ 0 = 0) (hN : τ N = 1) {k s a : ℕ → ℤ}
    (hre : ∀ j ≤ N, (γ (τ j)).re = s j / 2) (ha : ∀ j ≤ N, a j = ⌊(γ (τ j)).im⌋ + 1)
    (hs : ∀ j < N, (s j = k j ∨ s j = k j + 1) ∧ (s (j + 1) = k j ∨ s (j + 1) = k j + 1))
    (hk : ∀ j < N, ∀ t ∈ uIcc (τ j) (τ (j + 1)),
      (γ t).re ∈ Icc ((k j : ℝ) / 2) ((k j + 1) / 2)) :
    FundamentalGroup.RepresentsLoop ((List.range N).map fun j =>
      Q'.pieceWord (k j) (s j) (s (j + 1)) (a (j + 1) - BandCoord.turnRise m (s (j + 1)) -
        (a j - BandCoord.turnRise m (s j)))).prod⁻¹ c := by
  choose G hG hGside using B.exists_stripMap_resected B' hε hε' hg hB' f hf
  let γL : C(ℝ, ↥(B.height ε ⁻¹' {midValue})) :=
    ⟨fun t => ⟨B.levelChart hg (γ t), (B.levelChart_mem hε hε' hg (hoff t)).1⟩,
      (continuous_iff_continuousAt.2 fun t =>
        (B.continuousAt_levelChart hε hε' hg (hoff t)).comp hγ.continuousAt).subtype_mk _⟩
  have hc' : ∀ t : unitInterval, c (Circle.exp (2 * π * t)) = f.comp γL t := fun t =>
    Subtype.ext (by rw [hc t]; exact (hf (γL t)).symm)
  have hclose : B.levelChart hg (γ (τ 0)) = B.levelChart hg (γ (τ N)) := by
    have e0 := hc 0
    have e1 := hc 1
    rw [h0, hN]
    simp only [Icc.coe_zero, mul_zero, Circle.exp_zero, Icc.coe_one, mul_one,
      Circle.exp_two_pi] at e0 e1
    rw [← e0, ← e1]
  obtain ⟨hsN, hyN⟩ :=
    B.side_eq_of_levelChart_eq hε hε' hg (hoff _) (hoff _) hclose (hre 0 N.zero_le) (hre N le_rfl)
  have hside : ∀ (j : ℤ) (z : ℂ), z.re = (j : ℝ) / 2 → ∀ k, (j = k ∨ j = k + 1) →
      G k (liftPoint z) = ((j : ℝ) / 2, (liftPoint z).2 - BandCoord.turnRise m j) := by
    intro j z hz k hjk
    have h1 : (liftPoint z).1 = (j : ℝ) / 2 := hz
    rw [hGside k (liftPoint z) ?_ ?_, h1, BandCoord.rise_add_rise_side]
    · rw [h1]
      rcases hjk with rfl | rfl <;> push_cast <;> constructor <;> linarith
    · rw [h1, show 2 * π * ((j : ℝ) / 2) = j * π by ring, Real.sin_int_mul_pi, zero_mul]
  set a₁ : ℕ → ℤ := fun j => a j - BandCoord.turnRise m (s j) with ha₁
  set y : ℕ → ℝ := fun j => (liftPoint (γ (τ j))).2 - a j with hy
  set H : ℕ → ℝ → ℝ × ℝ := fun j t => G (k j) (liftPoint (γ t)) with hH
  have hy' : ∀ j ≤ N, |y j| < 1 / 4 := fun j hj => by
    simp only [hy, ha j hj]
    exact Blowup.abs_liftPoint_sub_lt (hoff _) (hre j hj)
  have hyN' : y N = y 0 := by
    simp only [hy]
    rw [ha N le_rfl, ha 0 N.zero_le, hyN]
  have hHc : ∀ j < N, ContinuousOn (H j) (uIcc (τ j) (τ (j + 1))) := fun j _ =>
    ((G (k j)).continuous.comp (continuous_iff_continuousAt.2 fun t =>
      (continuousAt_liftPoint (hoff t)).comp hγ.continuousAt)).continuousOn
  have hHγ : ∀ j < N, ∀ t ∈ uIcc (τ j) (τ (j + 1)),
      f.comp γL t = B'.stripMap hε hε' hg (k j) (H j t) := fun j hj t ht => by
    have e : γL t = B.stripMap hε hε' hg (k j) (liftPoint (γ t)) :=
      Subtype.ext (B.stripMap_liftPoint hε hε' hg (hoff t) (hk j hj t ht)).symm
    rw [ContinuousMap.comp_apply, e]
    exact DFunLike.congr_fun (hG (k j)) _
  have hH0 : ∀ j < N, H j (τ j) = ((s j : ℝ) / 2, a₁ j + y j) := fun j hj => by
    simp only [hH, ha₁, hy]
    rw [hside (s j) _ (hre j hj.le) _ (hs j hj).1]
    exact Prod.ext rfl (by push_cast; ring)
  have hH1 : ∀ j < N, H j (τ (j + 1)) = ((s (j + 1) : ℝ) / 2, a₁ (j + 1) + y (j + 1)) :=
    fun j hj => by
    simp only [hH, ha₁, hy]
    rw [hside (s (j + 1)) _ (hre (j + 1) hj) _ (hs j hj).2]
    exact Prod.ext rfl (by push_cast; ring)
  have h := B'.representsLoop_strips hε hε' hg hQ' (f.comp γL) hc' h0 hN hy' hs hsN hyN' hHc hHγ
    hH0 hH1
  exact h

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem stripCorner_neg_one : Quarters.stripCorner (-1) = 1 ∧ Quarters.stripTop (-1) = 2 ∧
    Quarters.stripCorner 0 = 0 ∧ Quarters.stripTop 0 = 5 := by
  simp [Quarters.stripCorner, Quarters.stripTop]

variable {Q : Quarters ↥(B.height ε ⁻¹' {midValue})} (hQ : B.IsLevelQuarters hg Q)
  (f : C(↥(B.height ε ⁻¹' {midValue}), ↥(B'.height ε ⁻¹' {midValue}))) (hf : ∀ x, (f x : M) = x)

include hQ in
/-- A segment of a strip lies in the quarters of the signs along it. -/
theorem segPath_mem_quarter {k : ℤ} {P P' : ℝ × ℝ} {x y : ↥(B.height ε ⁻¹' {midValue})}
    (hP : P.1 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2)) (hP' : P'.1 ∈ Icc ((k : ℝ) / 2) ((k + 1) / 2))
    (hx : B.stripMap hε hε' hg k P = x) (hy : B.stripMap hε hε' hg k P' = y) {s t : Bool}
    (hs : ∀ w ∈ uIcc P.2 P'.2, 0 ≤ boolSign s * Real.sin (2 * π * w))
    (ht : ∀ w ∈ uIcc P.1 P'.1, 0 ≤ boolSign t * Real.cos (2 * π * w)) (r : unitInterval) :
    segPath (B.stripMap hε hε' hg k) P P' hx hy r ∈ Q.quarter s t := by
  have hseg : ∀ u v : ℝ, AffineMap.lineMap u v (r : ℝ) ∈ uIcc u v := fun u v =>
    segment_eq_uIcc u v ▸ segment_eq_image_lineMap ℝ u v ▸ ⟨r, r.2, rfl⟩
  rw [segPath_apply]
  have e : AffineMap.lineMap P P' (r : ℝ) =
      (AffineMap.lineMap P.1 P'.1 (r : ℝ), AffineMap.lineMap P.2 P'.2 (r : ℝ)) := by
    simp [AffineMap.lineMap_apply_module]
    rfl
  rw [e]
  exact B.stripMap_mem_quarter hε hε' hg hQ (uIcc_subset_Icc hP hP' (hseg _ _)) (hs _ (hseg _ _))
    (ht _ (hseg _ _))

include hQ in
/-- The middles of the slit on the two sides of the strip `0` lie over the fifth corner. -/
theorem stripMap_slot {j : ℤ} (hj : j = 0 ∨ j = 1) (b : ℤ) :
    B.stripMap hε hε' hg 0 ((j : ℝ) / 2, (b : ℝ) + 1 / 2) = Q.corner 4 := by
  obtain ⟨hσ, hpl⟩ := cornerSheet_spec 4
  have him : (hg.sheet (cornerSheet 4) (cornerPlace 4)).im = 0 :=
    (saddlePoint_cornerPlace hg 4).1
  refine Subtype.ext ?_
  rw [B.stripMap_of_mem hε hε' hg (by rcases hj with rfl | rfl <;> norm_num),
    hQ.corner_eq, show stripSheet 0 = 1 from zpow_zero _]
  have hpl' : cornerPlace 4 = (0, 1 / 2) := rfl
  have hsh : cornerSheet 4 = 1 := rfl
  rw [hpl', hsh] at him hpl
  rw [hpl', hsh]
  rcases hj with rfl | rfl
  · rw [show (((0 : ℤ) : ℝ) / 2, (b : ℝ) + 1 / 2) = ((0 : ℝ) + ((0 : ℤ) : ℝ), 1 / 2 + (b : ℝ)) by
      norm_num [add_comm]]
    exact B.sheetPoint_add_int hε hε' hg (Or.inl rfl) hpl 0 b
  · have hhalf : hg.sheet 1 ((1 : ℝ) / 2, 1 / 2) = hg.sheet 1 (0, 1 / 2) := by
      have h := hg.sheet_add_half 1 (0, 1 / 2) 1 0
      simp only [zpow_one, mul_one, Int.cast_one, Int.cast_zero, zero_add, add_zero] at h
      rw [h]
      apply Complex.ext <;> simp [IsSaddleProfile.sheet] at him ⊢
      simp [him]
    have hpos : 0 ≤ (1 : ℝ) * Real.sin (2 * π * (1 / 2)) := by
      rw [show 2 * π * (1 / 2) = π by ring, Real.sin_pi, mul_zero]
    rw [show (((1 : ℤ) : ℝ) / 2, (b : ℝ) + 1 / 2) = ((1 : ℝ) / 2 + ((0 : ℤ) : ℝ), 1 / 2 + (b : ℝ))
        by norm_num [add_comm],
      B.sheetPoint_add_int hε hε' hg (Or.inl rfl) hpos 0 b]
    exact congrArg (B.middlePoint (1 / 2)) hhalf

include hQ in
/-- From the middle of the strip `0` at a half height to a slit: one coefficient. -/
theorem classOf_slot {j : ℤ} (hj : j = 0 ∨ j = 1) (b : ℤ) {x y : ↥(B.height ε ⁻¹' {midValue})}
    (hx : B.stripMap hε hε' hg 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (b : ℝ) + 1 / 2) = x)
    (hy : B.stripMap hε hε' hg 0 ((j : ℝ) / 2, (b : ℝ) + 1 / 2) = y)
    (hxb : x ∈ Q.base) (hyb : y ∈ Q.base) :
    Q.classOf hxb hyb (segPath (B.stripMap hε hε' hg 0) _ _ hx hy) =
      Q.coef true (decide (j = 0)) 4 := by
  obtain rfl : x = Q.corner 5 := hx.symm.trans
    ((B.stripMap_middle hε hε' hg hQ 0 b).2.trans (by rw [stripCorner_neg_one.2.2.2]))
  obtain rfl : y = Q.corner 4 := hy.symm.trans (B.stripMap_slot hε hε' hg hQ hj b)
  rw [Q.classOf_eq_coef (s := true) (t := decide (j = 0))
    (B.segPath_mem_quarter hε hε' hg hQ (by norm_num)
      (by rcases hj with rfl | rfl <;> norm_num) _ _ (fun w hw => ?_) fun w hw => ?_)]
  · have h5 : ∀ t, Q.coef true t 5 = 1 := fun t => by
      cases t
      · have h := Q.coef_seam true 2
        rw [show seamStart 2 = 5 from rfl, show seamEnd 2 = 0 from rfl, Q.coef_corner_zero,
          Q.coef_corner_zero, Q.coef_base, mul_one, inv_one, mul_one] at h
        exact inv_eq_one.1 h.symm
      · exact Q.coef_base 5
    rw [h5, inv_one, one_mul]
  · rw [uIcc_self, mem_singleton_iff] at hw
    rw [hw, show 2 * π * ((b : ℝ) + 1 / 2) = π + b * (2 * π) by ring, Real.sin_add_int_mul_two_pi,
      Real.sin_pi, mul_zero]
  · rcases hj with rfl | rfl
    · rw [uIcc_of_ge (by norm_num)] at hw
      norm_num at hw
      simpa [boolSign] using Real.cos_nonneg_of_mem_Icc
        (show 2 * π * w ∈ Icc (-(π / 2)) (π / 2) from
          ⟨by nlinarith [Real.pi_pos, hw.1], by nlinarith [Real.pi_pos, hw.2]⟩)
    · rw [uIcc_of_le (by norm_num)] at hw
      norm_num at hw
      simpa [boolSign] using Real.cos_nonpos_of_pi_div_two_le_of_le
        (show π / 2 ≤ 2 * π * w by nlinarith [Real.pi_pos, hw.1])
        (show 2 * π * w ≤ π + π / 2 by nlinarith [Real.pi_pos, hw.2])

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) ∞ M] in
theorem turnRise_side :
    BandCoord.turnRise m 0 = 0 ∧ BandCoord.turnRise m 1 = m 1 := by
  simp [BandCoord.turnRise]

include hε hε' hB' hf in
/-- The strips with their values over the middles and on the sides, for cancelling turns. -/
theorem exists_stripMap_cancel (hm : m 1 + m 2 = 0) (k : ℤ) :
    ∃ G : C(ℝ × ℝ, ℝ × ℝ), f.comp (B.stripMap hε hε' hg k) = (B'.stripMap hε hε' hg k).comp G ∧
      (∀ n : ℤ, G ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) =
        ((k : ℝ) / 2 + 1 / 4, ((n - m 1 : ℤ) : ℝ) / 2)) ∧
      ∀ (j : ℤ) (y : ℝ), (j = k ∨ j = k + 1) →
        G ((j : ℝ) / 2, y) = ((j : ℝ) / 2, y - BandCoord.turnRise m j) := by
  obtain ⟨G, hG, hval⟩ := B.exists_stripMap_resected B' hε hε' hg hB' f hf k
  refine ⟨G, hG, fun n => ?_, fun j y hj => ?_⟩
  · rw [hval _ ⟨by linarith, by linarith⟩ ?_]
    · refine Prod.ext rfl ?_
      show (n : ℝ) / 2 - (BandCoord.rise 1 (m 1) ((k : ℝ) / 2 + 1 / 4) +
        BandCoord.rise 2 (m 2) ((k : ℝ) / 2 + 1 / 4)) = _
      rw [BandCoord.rise_add_rise_middle hm]
      push_cast
      ring
    · show Real.sin (2 * π * ((k : ℝ) / 2 + 1 / 4)) * Real.cos (2 * π * ((k : ℝ) / 2 + 1 / 4)) = 0
      rw [show 2 * π * ((k : ℝ) / 2 + 1 / 4) = π / 2 + k * π by ring, Real.cos_add_int_mul_pi,
        Real.cos_pi_div_two, mul_zero, mul_zero]
  · rw [hval _ ?_ ?_]
    · refine Prod.ext rfl ?_
      show y - _ = _
      rw [BandCoord.rise_add_rise_side]
    · rcases hj with rfl | rfl <;> push_cast <;> constructor <;> linarith
    · show Real.sin (2 * π * ((j : ℝ) / 2)) * _ = 0
      rw [show 2 * π * ((j : ℝ) / 2) = j * π by ring, Real.sin_int_mul_pi, zero_mul]

omit [IsManifold (𝓡 3) ∞ M] in
/-- The image of a segment of a strip is homotopic to the segment of the images of its ends. -/
theorem mk_map_segPath {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {g : C(ℝ × ℝ, X)}
    {g' : C(ℝ × ℝ, Y)} {φ : C(X, Y)} {G : C(ℝ × ℝ, ℝ × ℝ)} (hG : φ.comp g = g'.comp G)
    {P P' R R' : ℝ × ℝ} {x y : X} (hx : g P = x) (hy : g P' = y) (hR : G P = R) (hR' : G P' = R')
    (hx' : g' R = φ x) (hy' : g' R' = φ y) :
    Path.Homotopic.Quotient.mk ((segPath g P P' hx hy).map φ.continuous) =
      Path.Homotopic.Quotient.mk (segPath g' R R' hx' hy') := by
  subst hR hR'
  rw [segPath_map, ← segPath_comp g' G hx' hy']
  exact congrArg _ (segPath_congr fun t _ => DFunLike.congr_fun hG _)

omit [IsManifold (𝓡 3) ∞ M] in
theorem uIcc_quarter_subset {j : ℤ} {x : ℝ} (hx : |x - (j : ℝ) / 2| ≤ 1 / 4) {w : ℝ}
    (hw : w ∈ uIcc x ((j : ℝ) / 2)) : |w - (j : ℝ) / 2| ≤ 1 / 4 := by
  rw [abs_sub_comm] at hx ⊢
  exact (abs_sub_right_of_mem_uIcc hw).trans hx

include hQ in
/-- The middles of a strip over whole and half heights, as corners. -/
theorem stripMap_middle_corner (k n : ℤ) :
    B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) =
      Q.corner (if Even n then Quarters.stripCorner k else Quarters.stripTop k) := by
  obtain ⟨b, rfl | rfl⟩ := Int.even_or_odd' n
  · rw [if_pos (even_two_mul b), show ((2 * b : ℤ) : ℝ) / 2 = b by push_cast; ring]
    exact (B.stripMap_middle hε hε' hg hQ k b).1
  · rw [if_neg (by simp [parity_simps]), show ((2 * b + 1 : ℤ) : ℝ) / 2 = b + 1 / 2 by
      push_cast; ring]
    exact (B.stripMap_middle hε hε' hg hQ k b).2

include hε hε' hB' hQ' hf in
/-- The corners over the middles go to corners of the first quarter. -/
theorem mem_base_middle (hm : m 1 + m 2 = 0) {k n : ℤ} {c : Fin 6}
    (hc : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = Q.corner c) :
    f (Q.corner c) ∈ Q'.base := by
  obtain ⟨G, hG, hmid, -⟩ := B.exists_stripMap_cancel B' hε hε' hg hB' f hf hm k
  rw [← hc, ← ContinuousMap.comp_apply, hG, ContinuousMap.comp_apply, hmid]
  exact B'.stripMap_middle_mem_base hε hε' hg hQ' _ _

include hε hε' hB' hQ hQ' hf in
/-- **Cancelling turns on a coefficient over the middle of the strip `0`.** -/
theorem mapHom_resected_five (hm : m 1 + m 2 = 0) (h0 : f (Q.corner 0) ∈ Q'.base) :
    Q.mapHom Q' f h0 (Q.coef false true 5) = Q'.coef false true 5 := by
  obtain ⟨G, hG, hmid, -⟩ := B.exists_stripMap_cancel B' hε hε' hg hB' f hf hm 0
  obtain ⟨-, -, e0, e5⟩ := stripCorner_neg_one
  have hc : ∀ (n : ℤ) (c : Fin 6), (if Even n then (0 : Fin 6) else 5) = c →
      B.stripMap hε hε' hg 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = Q.corner c := by
    intro n c h
    rw [B.stripMap_middle_corner hε hε' hg hQ, e0, e5, h]
  have h5 : f (Q.corner 5) ∈ Q'.base :=
    B.mem_base_middle B' hε hε' hg hB' hQ' f hf hm (hc 1 5 (if_neg (by decide)))
  have hc0 := hc 0 0 (if_pos Even.zero)
  have key : ∀ (n : ℤ) (hn : n = 1 ∨ n = -1), ∃ p : Path (Q.corner 0) (Q.corner 5),
      (∀ r, p r ∈ Q.quarter (decide (n = 1)) true) ∧
      Q'.classOf h0 h5 (p.map f.continuous) =
        Q'.turnClass 0 ^ ((n - m 1) / 2 - (-m 1) / 2) := by
    intro n hn
    have hcn := hc n 5 (by rcases hn with rfl | rfl <;> decide)
    refine ⟨segPath _ _ _ hc0 hcn, B.segPath_mem_quarter hε hε' hg hQ (by norm_num) (by norm_num)
      hc0 hcn (fun w hw => ?_) (fun w hw => ?_), ?_⟩
    · refine sin_sign_of_mem_uIcc _ ?_
      rcases hn with rfl | rfl <;> simpa [boolSign] using hw
    · rw [uIcc_self, mem_singleton_iff] at hw
      rw [hw, show 2 * π * (((0 : ℤ) : ℝ) / 2 + 1 / 4) = π / 2 by push_cast; ring,
        Real.cos_pi_div_two, mul_zero]
    have hx' := (DFunLike.congr_fun hG _).symm.trans (congrArg f hc0)
    have hy' := (DFunLike.congr_fun hG _).symm.trans (congrArg f hcn)
    rw [ContinuousMap.comp_apply, hmid] at hx' hy'
    rw [Q'.classOf_congr (mk_map_segPath hG hc0 hcn (hmid 0) (hmid n) hx' hy'),
      B'.classOf_middle hε hε' hg hQ' 0 (0 - m 1) (n - m 1) hx' hy' h0 h5, zero_sub]
  obtain ⟨p, hp, hpv⟩ := key (-1) (Or.inr rfl)
  obtain ⟨p₀, hp₀, hp₀v⟩ := key 1 (Or.inl rfl)
  rw [Q.mapHom_coef Q' f h0 h5 (s := false) (t := true) hp hp₀, hpv, hp₀v, ← zpow_neg, ← zpow_add,
    Quarters.turnClass, e5, show (-1 - m 1) / 2 - -m 1 / 2 + -((1 - m 1) / 2 - -m 1 / 2) = -1 by
      omega, zpow_neg_one, inv_inv]

include hε hε' hB' hQ hQ' hf in
/-- A crossing of the side `j` from the middle of the strip `0`, carried to the turned blocks. -/
theorem exists_cross_resected (hm : m 1 + m 2 = 0) (h0 : f (Q.corner 0) ∈ Q'.base) {k j n : ℤ}
    (hj : j = 0 ∨ j = 1) (hk : j = k ∨ j = k + 1) {c : Fin 6}
    (hc : B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = Q.corner c)
    (hcb : f (Q.corner c) ∈ Q'.base) {s : Bool}
    (hs : ∀ w ∈ uIcc (0 : ℝ) ((n : ℝ) / 2), 0 ≤ boolSign s * Real.sin (2 * π * w)) :
    ∃ p : Path (Q.corner 0) (Q.corner c), (∀ r, p r ∈ Q.quarter s (decide (Even j))) ∧
      Q'.classOf h0 hcb (p.map f.continuous) =
        Q'.turnClass 0 ^ (-BandCoord.turnRise m j - (-m 1) / 2) * (Q'.sideClass 0 j)⁻¹ *
          Q'.sideClass k j * Q'.turnClass k ^ ((n - m 1) / 2 + BandCoord.turnRise m j) := by
  obtain ⟨G, hG, hmid, hside⟩ := B.exists_stripMap_cancel B' hε hε' hg hB' f hf hm 0
  obtain ⟨Gk, hGk, hmidk, hsidek⟩ := B.exists_stripMap_cancel B' hε hε' hg hB' f hf hm k
  have h00 : j = (0 : ℤ) ∨ j = 0 + 1 := by simpa using hj
  have hy0 : |(0 : ℝ)| < 1 / 4 := by norm_num
  have hc0 : B.stripMap hε hε' hg 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, ((0 : ℤ) : ℝ) / 2) =
      Q.corner 0 := by
    rw [B.stripMap_middle_corner hε hε' hg hQ, if_pos Even.zero, stripCorner_neg_one.2.2.1]
  have hz : ∀ k', (j = k' ∨ j = k' + 1) → B.stripMap hε hε' hg k' ((j : ℝ) / 2, 0) =
      B.stripMap hε hε' hg 0 (((j % 2 : ℤ) : ℝ) / 2, 0) := fun k' hk' => by
    have h : B.stripMap hε hε' hg k' ((j : ℝ) / 2, ((0 : ℤ) : ℝ) + 0) =
        B.stripMap hε hε' hg 0 (((j % 2 : ℤ) : ℝ) / 2, 0) := B.stripMap_side hε hε' hg hk' hy0
    simpa using h
  set p₁ := segPath (B.stripMap hε hε' hg 0) _ _ hc0 (hz 0 h00)
  set p₂ := segPath (B.stripMap hε hε' hg k) _ _ (hz k hk) hc
  have hcast : ∀ w, w ∈ uIcc (((0 : ℤ) : ℝ) / 2) 0 → w = 0 := fun w hw => by simpa using hw
  refine ⟨p₁.trans p₂, forall_mem_range.1 ?_, ?_⟩
  · rw [Path.trans_range]
    rintro v (h | h) <;> obtain ⟨r, rfl⟩ := h
    · refine B.segPath_mem_quarter hε hε' hg hQ (by norm_num)
        (by rcases hj with rfl | rfl <;> norm_num) hc0 (hz 0 h00) (fun w hw => ?_)
        (fun w hw => cos_sign_of_abs_le (uIcc_quarter_subset ?_ hw)) r
      · rw [hcast w hw, mul_zero, Real.sin_zero, mul_zero]
      · rcases hj with rfl | rfl <;> norm_num [abs_le]
    · refine B.segPath_mem_quarter hε hε' hg hQ
        (by rcases hk with rfl | rfl <;> push_cast <;> constructor <;> linarith)
        ⟨by linarith, by linarith⟩ (hz k hk) hc hs
        (fun w hw => cos_sign_of_abs_le (uIcc_quarter_subset ?_ (by rwa [uIcc_comm] at hw))) r
      rcases hk with rfl | rfl <;> push_cast <;> rw [abs_le] <;> constructor <;> linarith
  have hx' := (DFunLike.congr_fun hG _).symm.trans (congrArg f hc0)
  have hz' := (DFunLike.congr_fun hG _).symm.trans (congrArg f (hz 0 h00))
  have hz'' := (DFunLike.congr_fun hGk _).symm.trans (congrArg f (hz k hk))
  have hy' := (DFunLike.congr_fun hGk _).symm.trans (congrArg f hc)
  have e : ((0 : ℝ) - (BandCoord.turnRise m j : ℝ)) = ((-BandCoord.turnRise m j : ℤ) : ℝ) := by
    push_cast
    ring
  rw [ContinuousMap.comp_apply, hmid] at hx'
  rw [ContinuousMap.comp_apply, hside j 0 h00, e] at hz'
  rw [ContinuousMap.comp_apply, hsidek j 0 hk, e] at hz''
  rw [ContinuousMap.comp_apply, hmidk] at hy'
  have hmk : Path.Homotopic.Quotient.mk ((p₁.trans p₂).map f.continuous) =
      Path.Homotopic.Quotient.mk ((segPath (B'.stripMap hε hε' hg 0) _ _ hx' hz').trans
        (segPath (B'.stripMap hε hε' hg k) _ _ hz'' hy')) := by
    rw [Path.map_trans, Path.Homotopic.Quotient.mk_trans, Path.Homotopic.Quotient.mk_trans,
      mk_map_segPath hG hc0 (hz 0 h00) (hmid 0) (by rw [hside j 0 h00, e]) hx' hz',
      mk_map_segPath hGk (hz k hk) hc (by rw [hsidek j 0 hk, e]) (hmidk n) hz'' hy']
  rw [Q'.classOf_congr hmk,
    B'.classOf_cross hε hε' hg hQ' h00 hk (-BandCoord.turnRise m j) (0 - m 1) (n - m 1) hx' hz'
      hz'' hy' h0 hcb, zero_sub, sub_neg_eq_add]

include hε hε' hB' hQ hQ' hf in
/-- **Cancelling turns on a coefficient over the middle of an odd strip.** -/
theorem mapHom_resected_two (hm : m 1 + m 2 = 0) (hm1 : m 1 = 1 ∨ m 1 = -1)
    (h0 : f (Q.corner 0) ∈ Q'.base) :
    Q.mapHom Q' f h0 (Q.coef false true 2) = Q'.coef false true 5 ^ ((-m 1) / 2) *
      Q'.coef false true 2 * (Q'.coef false true 5 ^ ((-m 1) / 2))⁻¹ := by
  obtain ⟨e1, e2, -, e5⟩ := stripCorner_neg_one
  have hc : ∀ n : ℤ, n = 1 ∨ n = -1 →
      B.stripMap hε hε' hg (-1) (((-1 : ℤ) : ℝ) / 2 + 1 / 4, (n : ℝ) / 2) = Q.corner 2 := by
    intro n hn
    rw [B.stripMap_middle_corner hε hε' hg hQ, if_neg (by rcases hn with rfl | rfl <;> decide), e2]
  have h2 : f (Q.corner 2) ∈ Q'.base :=
    B.mem_base_middle B' hε hε' hg hB' hQ' f hf hm (hc 1 (Or.inl rfl))
  have key := fun (n : ℤ) (hn : n = 1 ∨ n = -1) =>
    B.exists_cross_resected B' hε hε' hg hB' hQ' hQ f hf hm h0 (j := 0) (Or.inl rfl)
      (Or.inr (by norm_num)) (hc n hn) h2 (s := decide (n = 1)) fun w hw => by
        refine sin_sign_of_mem_uIcc _ ?_
        rcases hn with rfl | rfl <;> simpa [boolSign] using hw
  obtain ⟨p, hp, hpv⟩ := key (-1) (Or.inr rfl)
  obtain ⟨p₀, hp₀, hp₀v⟩ := key 1 (Or.inl rfl)
  rw [Q.mapHom_coef Q' f h0 h2 (s := false) (t := true) hp hp₀, hpv, hp₀v]
  simp only [Quarters.sideClass, show decide (Even (0 : ℤ)) = true from rfl, Quarters.coef_base,
    inv_one, mul_one, Quarters.turnClass, e2, e5, show BandCoord.turnRise m 0 = 0 from
      (turnRise_side (m := m)).1, neg_zero, add_zero, zero_sub]
  rcases hm1 with h | h <;> norm_num [h, mul_assoc]

include hε hε' hB' hQ hQ' hf in
/-- **Cancelling turns on a crossing coefficient.** -/
theorem mapHom_resected_one (hm : m 1 + m 2 = 0) (h0 : f (Q.corner 0) ∈ Q'.base) :
    Q.mapHom Q' f h0 (Q.coef true false 1) = Q'.coef false true 5 ^ (m 1 + (-m 1) / 2) *
      Q'.coef true false 1 * Q'.coef false true 2 ^ (-m 1) *
        (Q'.coef false true 5 ^ ((-m 1) / 2))⁻¹ := by
  obtain ⟨e1, e2, e0, e5⟩ := stripCorner_neg_one
  have e1' : Quarters.stripCorner 1 = 1 ∧ Quarters.stripTop 1 = 2 := by
    simp [Quarters.stripCorner, Quarters.stripTop]
  have hc : ∀ k : ℤ, k = 1 ∨ k = -1 →
      B.stripMap hε hε' hg k ((k : ℝ) / 2 + 1 / 4, ((0 : ℤ) : ℝ) / 2) = Q.corner 1 := by
    intro k hk
    rw [B.stripMap_middle_corner hε hε' hg hQ, if_pos Even.zero]
    rcases hk with rfl | rfl
    exacts [congrArg _ e1'.1, congrArg _ e1]
  have h1 : f (Q.corner 1) ∈ Q'.base :=
    B.mem_base_middle B' hε hε' hg hB' hQ' f hf hm (hc 1 (Or.inl rfl))
  have hs : ∀ w ∈ uIcc (0 : ℝ) (((0 : ℤ) : ℝ) / 2), 0 ≤ boolSign true * Real.sin (2 * π * w) :=
    fun w hw => by simp [show w = 0 by simpa using hw]
  obtain ⟨p, hp, hpv⟩ := B.exists_cross_resected B' hε hε' hg hB' hQ' hQ f hf hm h0 (k := 1)
    (j := 1) (Or.inr rfl) (Or.inl rfl) (hc 1 (Or.inl rfl)) h1 hs
  obtain ⟨p₀, hp₀, hp₀v⟩ := B.exists_cross_resected B' hε hε' hg hB' hQ' hQ f hf hm h0 (k := -1)
    (j := 0) (Or.inl rfl) (Or.inr (by norm_num)) (hc (-1) (Or.inr rfl)) h1 hs
  rw [Q.mapHom_coef Q' f h0 h1 (s := true) (t := false) hp hp₀, hpv, hp₀v]
  simp only [Quarters.sideClass, show decide (Even (0 : ℤ)) = true from rfl,
    show decide (Even (1 : ℤ)) = false from rfl, Quarters.coef_base, Quarters.coef_corner_zero,
    e0, e1'.1, e1'.2, e2, e5, inv_one, mul_one, Quarters.turnClass, (turnRise_side (m := m)).1,
    (turnRise_side (m := m)).2, neg_zero, add_zero, zero_sub]
  simp only [inv_zpow', mul_inv_rev, ← zpow_neg, ← mul_assoc]
  rw [show -(-m 1 - -m 1 / 2) = m 1 + -m 1 / 2 by ring, show - - - ((-m 1) / 2) = -((-m 1) / 2)
    by ring]
  simp only [mul_assoc, ← zpow_add]
  rw [show -(-m 1 / 2 + m 1) + - -(-m 1 / 2) = -m 1 by omega]

include hε hε' hB' hQ hQ' hf in
/-- **Cancelling turns on a slit coefficient.** -/
theorem mapHom_resected_four (hm : m 1 + m 2 = 0) (h0 : f (Q.corner 0) ∈ Q'.base) :
    Q.mapHom Q' f h0 (Q.coef true false 4) = Q'.coef false true 5 ^ (m 1 + (-m 1) / 2) *
      Q'.coef true false 4 * (Q'.coef false true 5 ^ ((-m 1) / 2))⁻¹ := by
  obtain ⟨G, hG, hmid, hside⟩ := B.exists_stripMap_cancel B' hε hε' hg hB' f hf hm 0
  obtain ⟨-, -, e0, e5⟩ := stripCorner_neg_one
  have hc0 : B.stripMap hε hε' hg 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, ((0 : ℤ) : ℝ) / 2) =
      Q.corner 0 := by
    rw [B.stripMap_middle_corner hε hε' hg hQ, if_pos Even.zero, e0]
  have hc4 : ∀ j : ℤ, j = 0 ∨ j = 1 →
      B.stripMap hε hε' hg 0 ((j : ℝ) / 2, ((0 : ℤ) : ℝ) + 1 / 2) = Q.corner 4 :=
    fun j hj => B.stripMap_slot hε hε' hg hQ hj 0
  have himg : ∀ j : ℤ, j = 0 ∨ j = 1 → B'.stripMap hε hε' hg 0 ((j : ℝ) / 2,
      ((-BandCoord.turnRise m j : ℤ) : ℝ) + 1 / 2) = f (Q.corner 4) := fun j hj => by
    rw [← hc4 j hj, ← ContinuousMap.comp_apply, hG, ContinuousMap.comp_apply,
      hside j _ (by simpa using hj)]
    congr 2
    push_cast
    ring
  have h4 : f (Q.corner 4) ∈ Q'.base := by
    rw [← himg 0 (Or.inl rfl), B'.stripMap_slot hε hε' hg hQ' (Or.inl rfl)]
    exact Q'.corner_mem _ _ _
  have key : ∀ j : ℤ, j = 0 ∨ j = 1 → ∃ p : Path (Q.corner 0) (Q.corner 4),
      (∀ r, p r ∈ Q.quarter true (decide (j = 0))) ∧ Q'.classOf h0 h4 (p.map f.continuous) =
        Q'.turnClass 0 ^ (-BandCoord.turnRise m j - (-m 1) / 2) *
          Q'.coef true (decide (j = 0)) 4 := by
    intro j hj
    refine ⟨segPath _ _ _ hc0 (hc4 j hj), B.segPath_mem_quarter hε hε' hg hQ (by norm_num)
      (by rcases hj with rfl | rfl <;> norm_num) hc0 (hc4 j hj) (fun w hw => ?_) (fun w hw => ?_),
      ?_⟩
    · refine sin_sign_of_mem_uIcc true ?_
      norm_num [boolSign] at hw ⊢
      exact hw
    · rw [show decide (j = 0) = decide (Even j) by rcases hj with rfl | rfl <;> rfl]
      exact cos_sign_of_abs_le (uIcc_quarter_subset
        (by rcases hj with rfl | rfl <;> norm_num [abs_le]) hw)
    have hx' := (DFunLike.congr_fun hG _).symm.trans (congrArg f hc0)
    rw [ContinuousMap.comp_apply, hmid] at hx'
    set b : ℤ := -BandCoord.turnRise m j
    have htop : B'.stripMap hε hε' hg 0 (((0 : ℤ) : ℝ) / 2 + 1 / 4, (b : ℝ) + 1 / 2) ∈ Q'.base := by
      rw [(B'.stripMap_middle hε hε' hg hQ' 0 b).2]
      exact Q'.corner_mem _ _ _
    have eb : ((2 * b + 1 : ℤ) : ℝ) / 2 = (b : ℝ) + 1 / 2 := by push_cast; ring
    rw [Q'.classOf_congr ((mk_map_segPath hG hc0 (hc4 j hj) (hmid 0)
        (by rw [hside j _ (by simpa using hj)]; simp; ring) hx' (himg j hj)).trans
        (segPath_trans _ hx' rfl (himg j hj)).symm |>.trans
          (Path.Homotopic.Quotient.mk_trans _ _).symm), Q'.classOf_trans _ htop,
      B'.classOf_slot hε hε' hg hQ' hj b rfl (himg j hj) htop h4]
    have hmiddle := B'.classOf_middle hε hε' hg hQ' 0 (0 - m 1) (2 * b + 1) hx' (by rw [eb]) h0 htop
    simp only [eb] at hmiddle
    rw [hmiddle, show (2 * b + 1) / 2 - (0 - m 1) / 2 = b - -m 1 / 2 by omega]
  obtain ⟨p, hp, hpv⟩ := key 1 (Or.inr rfl)
  obtain ⟨p₀, hp₀, hp₀v⟩ := key 0 (Or.inl rfl)
  rw [Q.mapHom_coef Q' f h0 h4 (s := true) (t := false) hp hp₀, hpv, hp₀v]
  simp only [decide_true, show decide ((1 : ℤ) = 0) = false from rfl, Quarters.coef_base, mul_one,
    Quarters.turnClass, e5, (turnRise_side (m := m)).1, (turnRise_side (m := m)).2, neg_zero,
    zero_sub, inv_zpow', neg_sub, neg_neg]
  rw [show -m 1 / 2 - -m 1 = m 1 + -m 1 / 2 by ring]

end Manifold3.SeifertBlocks

end
