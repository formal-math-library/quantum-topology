/-
Deformations of the sphere that push the points along parallel lines.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Affine
import Mathlib.Topology.Compactification.OnePoint.Basic

/-!
# Pushes along parallel lines

The plane with one more point is the sphere.  A map of the plane that moves every point along a
fixed direction, and keeps the order on each line in this direction, is a stage of a deformation of
the sphere when it moves the points by a bounded amount.

## Main results

* `Homeomorph.IsotopicB.refl_conj`: a deformation in other coordinates.
* `Homeomorph.exists_isotopicB_of_bounded`: a deformation of the plane with bounded displacement is
  a deformation of the sphere.
* `Homeomorph.exists_push`: pushes along parallel lines.
* `Homeomorph.exists_slide`: a horizontal push of a strip between two fixed parts.
* `Homeomorph.exists_vertexMove`: a vertex moves in a convex polygon, with its straight strands.
-/

open Filter Set Topology
open scoped unitInterval

namespace Homeomorph

/-- The inverse of a homeomorphism isotopic to the identity is isotopic to the identity. -/
theorem IsotopicB.refl_symm {X : Type*} [TopologicalSpace X] {φ : X ≃ₜ X}
    (h : (Homeomorph.refl X).IsotopicB φ) : (Homeomorph.refl X).IsotopicB φ.symm := by
  have h' := (h.trans_homeomorph (IsotopicB.refl φ.symm)).symm
  rwa [Homeomorph.self_trans_symm] at h'

/-- A homeomorphism isotopic to the identity is so in other coordinates. -/
theorem IsotopicB.refl_conj {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {φ : X ≃ₜ X}
    (h : (Homeomorph.refl X).IsotopicB φ) (e : X ≃ₜ Y) :
    (Homeomorph.refl Y).IsotopicB (e.symm.trans (φ.trans e)) := by
  have h' := (IsotopicB.refl e.symm).trans_homeomorph (h.trans_homeomorph (IsotopicB.refl e))
  rwa [show e.symm.trans ((Homeomorph.refl X).trans e) = Homeomorph.refl Y by ext x; simp] at h'

/-- A deformation of the plane with bounded displacement is a deformation of the sphere. -/
theorem exists_isotopicB_of_bounded {F : I × ℂ → ℂ} (hF : Continuous F) (h₀ : ∀ z, F (0, z) = z)
    (hb : ∀ t, Function.Bijective fun z => F (t, z)) {C : ℝ} (hC : ∀ p, ‖F p - p.2‖ ≤ C) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧ ∀ z : ℂ, φ z = F (1, z) := by
  let G : I × OnePoint ℂ → OnePoint ℂ := fun p => OnePoint.map (fun z => F (p.1, z)) p.2
  have hG : Continuous G := by
    refine continuous_iff_continuousAt.2 ?_
    rintro ⟨t, x⟩
    induction x using OnePoint.rec with
    | infty =>
      have h : Tendsto F (𝓝 t ×ˢ cocompact ℂ) (cocompact ℂ) := by
        rw [← Metric.cobounded_eq_cocompact, ← tendsto_norm_atTop_iff_cobounded]
        refine tendsto_atTop_mono (fun p : I × ℂ => ?_) (tendsto_atTop_add_const_right _ (-C)
          (tendsto_norm_cobounded_atTop.comp tendsto_snd))
        have h₁ := norm_sub_norm_le p.2 (F p)
        have h₂ := hC p
        rw [norm_sub_rev] at h₂
        simp only [Function.comp_apply]
        linarith
      rw [ContinuousAt, nhds_prod_eq, OnePoint.nhds_infty_eq, prod_sup, tendsto_sup]
      constructor
      · rw [← map_id (f := 𝓝 t), prod_map_map_eq, tendsto_map'_iff, coclosedCompact_eq_cocompact]
        exact OnePoint.tendsto_coe_infty.comp (by rwa [coclosedCompact_eq_cocompact])
      · refine (tendsto_const_nhds (x := (OnePoint.infty : OnePoint ℂ))).congr' ?_
        filter_upwards [prod_mem_prod univ_mem (mem_pure.2 rfl : {OnePoint.infty} ∈ _)]
        rintro ⟨s, y⟩ ⟨-, rfl⟩
        rfl
    | coe z =>
      have h : IsOpenEmbedding (Prod.map id (↑) : I × ℂ → I × OnePoint ℂ) :=
        IsOpenEmbedding.id.prodMap OnePoint.isOpenEmbedding_coe
      exact (h.continuousAt_iff (x := (t, z))).1 (OnePoint.continuous_coe.comp hF).continuousAt
  have hG' : ∀ t, IsHomeomorph fun x => G (t, x) := fun t => by
    refine isHomeomorph_iff_continuous_bijective.2 ⟨hG.comp (by fun_prop), ?_⟩
    exact (Equiv.optionCongr (Equiv.ofBijective _ (hb t))).bijective
  refine ⟨(hG' 1).homeomorph _, isotopic_iff.2 ⟨⟨G, hG⟩, fun x => ?_, fun x => rfl, hG'⟩,
    fun z => rfl⟩
  induction x using OnePoint.rec with
  | infty => rfl
  | coe z => exact congrArg _ (h₀ z)

/-- A map that moves the points along parallel lines by a bounded amount, and keeps the order on
each of these lines, is bijective. -/
theorem bijective_push (v : ℂ) {h : ℂ → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ z, |h z| ≤ C)
    (hm : ∀ z, StrictMono fun s : ℝ => s + h (z + s • v)) :
    Function.Bijective fun z => z + h z • v := by
  constructor
  · intro z w e
    have e' : w = z + (h z - h w) • v := by
      have : z + h z • v = w + h w • v := e
      rw [sub_smul, ← add_sub_assoc, this, add_sub_cancel_right]
    have : h z - h w = 0 := (hm z).injective (by
      rw [← e', zero_smul, add_zero]
      ring)
    rw [e', this, zero_smul, add_zero]
  · intro w
    have hg : Continuous fun s : ℝ => s + h (w + s • v) := by fun_prop
    obtain ⟨s, -, hs⟩ : (0 : ℝ) ∈ (fun s : ℝ => s + h (w + s • v)) '' Icc (-C) C := by
      refine intermediate_value_Icc (neg_le_self ((abs_nonneg _).trans (hC 0))) hg.continuousOn
        ⟨?_, ?_⟩
      · linarith [(abs_le.1 (hC (w + (-C) • v))).2]
      · linarith [(abs_le.1 (hC (w + C • v))).1]
    refine ⟨w + s • v, ?_⟩
    simp only at hs ⊢
    rw [add_assoc, ← add_smul, hs, zero_smul, add_zero]

/-- **Pushes along parallel lines** are stages of deformations of the sphere. -/
theorem exists_push (v : ℂ) {h : ℂ → ℝ} (hc : Continuous h) {C : ℝ} (hC : ∀ z, |h z| ≤ C)
    (hm : ∀ z, StrictMono fun s : ℝ => s + h (z + s • v)) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      ∀ z : ℂ, φ z = (z + h z • v : ℂ) := by
  have h₁ : ∀ (t : I) (z : ℂ), |(t : ℝ) * h z| ≤ C := fun t z => by
    rw [abs_mul, abs_of_nonneg t.2.1]
    exact (mul_le_of_le_one_left (abs_nonneg _) t.2.2).trans (hC z)
  refine (exists_isotopicB_of_bounded (F := fun p => p.2 + ((p.1 : ℝ) * h p.2) • v)
    (by fun_prop) (by simp) (fun t => ?_) (C := C * ‖v‖) fun p => ?_).imp fun φ hφ => ⟨hφ.1, ?_⟩
  · refine bijective_push v (h := fun z => t * h z) (by fun_prop) (h₁ t) fun z => ?_
    have e : (fun s : ℝ => s + t * h (z + s • v)) =
        fun s : ℝ => (1 - t : ℝ) * s + t * (s + h (z + s • v)) := by
      ext s
      ring
    rw [e]
    rcases t.2.1.eq_or_lt with ht | ht
    · simp only [← ht, sub_zero, one_mul, zero_mul, add_zero]
      exact strictMono_id
    · exact (monotone_id.const_mul (by linarith [t.2.2])).add_strictMono ((hm z).const_mul ht)
  · rw [add_sub_cancel_left, norm_smul]
    exact mul_le_mul_of_nonneg_right (h₁ _ _) (norm_nonneg v)
  · simpa using hφ.2

/-- **Horizontal pushes**: the points at the height `y` are moved by the increasing map `f y`. -/
theorem exists_horizontal {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hm : ∀ y, StrictMono (f y)) {C : ℝ} (hC : ∀ y x, |f y x - x| ≤ C) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      ∀ x y : ℝ, φ (⟨x, y⟩ : ℂ) = (⟨f y x, y⟩ : ℂ) := by
  obtain ⟨φ, hφ, h⟩ := exists_push 1 (h := fun z => f z.im z.re - z.re)
    ((hf.comp (by fun_prop : Continuous fun z : ℂ => (z.im, z.re))).sub Complex.continuous_re)
    (fun z => hC _ _) fun z => by
      have e : (fun s : ℝ => s + (f (z + s • 1).im (z + s • 1).re - (z + s • 1).re)) =
          fun s : ℝ => f z.im (z.re + s) - z.re := by
        ext s
        simp
        ring
      rw [e]
      exact fun s t hst => sub_lt_sub_right (hm _ (add_lt_add_right hst _)) _
  refine ⟨φ, hφ, fun x y => (h _).trans (congrArg _ (Complex.ext ?_ ?_))⟩ <;> simp

/-- **Vertical pushes**: the points over `x` are moved by the increasing map `f x`. -/
theorem exists_vertical {f : ℝ → ℝ → ℝ} (hf : Continuous fun p : ℝ × ℝ => f p.1 p.2)
    (hm : ∀ x, StrictMono (f x)) {C : ℝ} (hC : ∀ x y, |f x y - y| ≤ C) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      ∀ x y : ℝ, φ (⟨x, y⟩ : ℂ) = (⟨x, f x y⟩ : ℂ) := by
  obtain ⟨φ, hφ, h⟩ := exists_push Complex.I (h := fun z => f z.re z.im - z.im)
    ((hf.comp (by fun_prop : Continuous fun z : ℂ => (z.re, z.im))).sub Complex.continuous_im)
    (fun z => hC _ _) fun z => by
      have e : (fun s : ℝ => s + (f (z + s • Complex.I).re (z + s • Complex.I).im -
          (z + s • Complex.I).im)) = fun s : ℝ => f z.re (z.im + s) - z.im := by
        ext s
        simp
        ring
      rw [e]
      exact fun s t hst => sub_lt_sub_right (hm _ (add_lt_add_right hst _)) _
  refine ⟨φ, hφ, fun x y => (h _).trans (congrArg _ (Complex.ext ?_ ?_))⟩ <;> simp

/-- **Slides**: at the height `y` the points between `a y` and `b y` are moved by `δ y`, and those
outside the interval from `l y` to `r y` are fixed. -/
theorem exists_slide {l a b r δ : ℝ → ℝ} (hl : Continuous l) (ha : Continuous a) (hb : Continuous b)
    (hr : Continuous r) (hδ : Continuous δ) (hla : ∀ y, l y < a y) (hbr : ∀ y, b y < r y)
    (hla' : ∀ y, l y < a y + δ y) (hbr' : ∀ y, b y + δ y < r y) {C : ℝ} (hC : ∀ y, |δ y| ≤ C) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ x y : ℝ, x ≤ l y ∨ r y ≤ x ∨ δ y = 0 → φ (⟨x, y⟩ : ℂ) = (⟨x, y⟩ : ℂ)) ∧
      ∀ x y : ℝ, a y ≤ x → x ≤ b y → φ (⟨x, y⟩ : ℂ) = (⟨x + δ y, y⟩ : ℂ) := by
  have hla₁ : ∀ y, 0 < a y - l y := fun y => sub_pos.2 (hla y)
  have hbr₁ : ∀ y, 0 < r y - b y := fun y => sub_pos.2 (hbr y)
  have hm : ∀ y, StrictMono fun x => x + δ y *
      max 0 (min 1 (min ((x - l y) / (a y - l y)) ((r y - x) / (r y - b y)))) := fun y => by
    have hA : StrictMono fun x => x + δ y * ((x - l y) / (a y - l y)) := by
      have e : (fun x => x + δ y * ((x - l y) / (a y - l y))) =
          fun x => (a y + δ y - l y) / (a y - l y) * (x - l y) + l y := by
        ext x
        field_simp [(hla₁ y).ne']
        ring
      rw [e]
      have : 0 < (a y + δ y - l y) / (a y - l y) := div_pos (by linarith [hla' y]) (hla₁ y)
      exact fun s t hst => by dsimp only; gcongr
    have hB : StrictMono fun x => x + δ y * ((r y - x) / (r y - b y)) := by
      have e : (fun x => x + δ y * ((r y - x) / (r y - b y))) =
          fun x => (r y - b y - δ y) / (r y - b y) * (x - r y) + r y := by
        ext x
        field_simp [(hbr₁ y).ne']
        ring
      rw [e]
      have : 0 < (r y - b y - δ y) / (r y - b y) := div_pos (by linarith [hbr' y]) (hbr₁ y)
      exact fun s t hst => by dsimp only; gcongr
    intro s t hst
    rcases le_total 0 (δ y) with h | h
    · simp only [mul_max_of_nonneg _ _ h, mul_min_of_nonneg _ _ h, ← max_add_add_left,
        ← min_add_add_left, mul_zero, mul_one, add_zero]
      exact max_lt_max hst (min_lt_min (by linarith) (min_lt_min (hA hst) (hB hst)))
    · have h₁ : ∀ u v, δ y * max u v = min (δ y * u) (δ y * v) := fun u v =>
        (antitone_mul_left h).map_max
      have h₂ : ∀ u v, δ y * min u v = max (δ y * u) (δ y * v) := fun u v =>
        (antitone_mul_left h).map_min
      simp only [h₁, h₂, ← max_add_add_left, ← min_add_add_left, mul_zero, mul_one, add_zero]
      exact min_lt_min hst (max_lt_max (by linarith) (max_lt_max (hA hst) (hB hst)))
  have hC' : ∀ y x, |x + δ y * max 0 (min 1 (min ((x - l y) / (a y - l y))
      ((r y - x) / (r y - b y)))) - x| ≤ C := fun y x => by
    rw [add_sub_cancel_left, abs_mul]
    refine (mul_le_of_le_one_right (abs_nonneg _) ?_).trans (hC y)
    rw [abs_of_nonneg (le_max_left _ _)]
    exact max_le zero_le_one (min_le_left _ _)
  obtain ⟨φ, hφ, h⟩ := exists_horizontal (by
    have h₁ : ∀ p : ℝ × ℝ, a p.1 - l p.1 ≠ 0 := fun p => (hla₁ _).ne'
    have h₂ : ∀ p : ℝ × ℝ, r p.1 - b p.1 ≠ 0 := fun p => (hbr₁ _).ne'
    fun_prop (disch := assumption)) hm hC'
  refine ⟨φ, hφ, fun x y hx => (h x y).trans ?_, fun x y hx hx' => (h x y).trans ?_⟩
  · have : δ y * max 0 (min 1 (min ((x - l y) / (a y - l y)) ((r y - x) / (r y - b y)))) = 0 := by
      rcases hx with hx | hx | hx
      · rw [max_eq_left ((min_le_right _ _).trans ((min_le_left _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (hla₁ y).le))), mul_zero]
      · rw [max_eq_left ((min_le_right _ _).trans ((min_le_right _ _).trans
          (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) (hbr₁ y).le))), mul_zero]
      · rw [hx, zero_mul]
    simp only [this, add_zero]
  · rw [min_eq_left (le_min ((one_le_div (hla₁ y)).2 (by linarith))
      ((one_le_div (hbr₁ y)).2 (by linarith))), max_eq_right zero_le_one, mul_one]

/-- The affine function with the gradient `p` and the value one at `c`. -/
def side (c : ℂ) (p : ℝ × ℝ) (z : ℂ) : ℝ :=
  1 + p.1 * (z.re - c.re) + p.2 * (z.im - c.im)

theorem side_lineMap (c A B : ℂ) (p : ℝ × ℝ) (s : ℝ) :
    side c p (AffineMap.lineMap A B s) = (1 - s) * side c p A + s * side c p B := by
  simp [side, AffineMap.lineMap_apply]
  ring

/-- The least value of affine functions, not above one. -/
def least (c : ℂ) (P : List (ℝ × ℝ)) (z : ℂ) : ℝ :=
  P.foldr (fun p r => min (side c p z) r) 1

theorem least_le {c : ℂ} {z : ℂ} : ∀ {P : List (ℝ × ℝ)} {p : ℝ × ℝ}, p ∈ P →
    least c P z ≤ side c p z
  | _ :: _, _, .head _ => min_le_left _ _
  | _ :: _, _, .tail _ h => (min_le_right _ _).trans (least_le h)

theorem least_le_one {c : ℂ} {z : ℂ} : ∀ P : List (ℝ × ℝ), least c P z ≤ 1
  | [] => le_rfl
  | _ :: P => (min_le_right _ _).trans (least_le_one P)

theorem least_eq (c z : ℂ) : ∀ P : List (ℝ × ℝ),
    least c P z = 1 ∨ ∃ p ∈ P, least c P z = side c p z
  | [] => .inl rfl
  | p :: P => by
    rcases min_choice (side c p z) (least c P z) with h | h
    · exact .inr ⟨p, by simp, h⟩
    · exact (least_eq c z P).imp h.trans fun ⟨q, hq, h'⟩ => ⟨q, by simp [hq], h.trans h'⟩

theorem continuous_least (c : ℂ) : ∀ P : List (ℝ × ℝ), Continuous (least c P)
  | [] => continuous_const
  | p :: P => (by unfold side; fun_prop : Continuous (side c p)).min (continuous_least c P)

/-- **Moves of a vertex** from `c` to `m` in a convex polygon: straight strands from the vertex to
the boundary stay straight. -/
theorem exists_vertexMove (c m : ℂ) (P : List (ℝ × ℝ)) (hm : ∀ p ∈ P, 0 < side c p m) :
    ∃ φ : OnePoint ℂ ≃ₜ OnePoint ℂ, (Homeomorph.refl _).IsotopicB φ ∧
      (∀ b : ℂ, (∀ p ∈ P, 0 ≤ side c p b) → (∃ p ∈ P, side c p b = 0) → ∀ s ∈ Icc (0 : ℝ) 1,
        φ (AffineMap.lineMap c b s : ℂ) = (AffineMap.lineMap m b s : ℂ)) ∧
      ∀ z : ℂ, (∃ p ∈ P, side c p z ≤ 0) → φ z = z := by
  have hs : ∀ p z v (s : ℝ), side c p (z + s • v) = side c p z + s * (side c p (c + v) - 1) :=
    fun p z v s => by
      simp [side]
      ring
  obtain ⟨φ, hφ, h⟩ := exists_push (m - c) (h := fun z => max 0 (least c P z)) (C := 1)
    (continuous_const.max (continuous_least c P))
    (fun z => by
      rw [abs_of_nonneg (le_max_left _ _)]
      exact max_le zero_le_one (least_le_one P)) fun z s t hst => by
    simp only [← max_add_add_left, add_zero]
    refine max_lt_max hst ?_
    rcases least_eq c (z + t • (m - c)) P with h | ⟨p, hp, h⟩
    · linarith [least_le_one (c := c) (z := z + s • (m - c)) P]
    · have h₂ := least_le (c := c) (z := z + s • (m - c)) hp
      have h₃ := mul_pos (sub_pos.2 hst) (hm p hp)
      rw [h, hs, add_sub_cancel]
      rw [hs, add_sub_cancel] at h₂
      linarith
  refine ⟨φ, hφ, fun b hb ⟨p, hp, hb'⟩ s hs' => ?_, fun z ⟨p, hp, hz⟩ => ?_⟩
  · have e : ∀ c : ℂ, (AffineMap.lineMap c b s : ℂ) = c + s • (b - c) := fun c => by
      simp [AffineMap.lineMap_apply, add_comm]
    have h₁ : ∀ p, side c p (c + s • (b - c)) = 1 + s * (side c p b - 1) := fun p => by
      rw [hs, add_sub_cancel]
      simp [side]
    have h₂ : least c P (c + s • (b - c)) = 1 - s := by
      refine le_antisymm ((least_le hp).trans (by rw [h₁, hb']; linarith)) ?_
      rcases least_eq c (c + s • (b - c)) P with h | ⟨q, hq, h⟩
      · linarith [hs'.1]
      · rw [h, h₁]
        linarith [mul_nonneg hs'.1 (hb q hq)]
    rw [e, e, h, h₂, max_eq_right (sub_nonneg.2 hs'.2)]
    congr 1
    module
  · rw [h, max_eq_left ((least_le hp).trans hz), zero_smul, add_zero]

end Homeomorph
