/-
Convex bumps on convex bodies can be pushed in.
-/
import Canon.Lemmas.BarNatan.SupportedHomeo
import Mathlib.Analysis.Convex.Gauge

/-!
# Pushing in a convex bump

Let `A` and `P` be convex bodies with a common inner point.  Then there is a homeomorphism that
carries the union of `A` and `P` to `A`, and it can be chosen to move only points near `P`.

## Main results

* `exists_homeomorph_image_union_eq`
-/

open Set Metric Topology

/-- The rays from the origin are stretched by a positive factor, and each ray is mapped onto
itself. -/
private theorem bijective_smul {E : Type*} [AddCommGroup E] [Module ℝ E] {f : E → ℝ}
    (hf : ∀ x, x ≠ 0 → 0 < f x) {G : E → ℝ} (hG : ∀ y, y ≠ 0 → 0 < G y)
    (h : ∀ y, y ≠ 0 → ∀ r, 0 < r → (r * f (r • y) = 1 ↔ r = G y)) :
    Function.Bijective fun x => f x • x := by
  have hne : ∀ x, x ≠ 0 → f x • x ≠ 0 := fun x hx => smul_ne_zero (hf x hx).ne' hx
  have hx : ∀ x, x ≠ 0 → G (f x • x) • f x • x = x := fun x hx => by
    have h1 := (h (f x • x) (hne x hx) (f x)⁻¹ (inv_pos.2 (hf x hx))).1 (by
      rw [inv_smul_smul₀ (hf x hx).ne', inv_mul_cancel₀ (hf x hx).ne'])
    rw [← h1, inv_smul_smul₀ (hf x hx).ne']
  constructor
  · intro x y hxy
    dsimp only at hxy
    rcases eq_or_ne x 0 with rfl | hx0
    · rcases eq_or_ne y 0 with rfl | hy0
      · rfl
      · exact absurd (hxy.symm.trans (smul_zero _)) (hne y hy0)
    · rcases eq_or_ne y 0 with rfl | hy0
      · exact absurd (hxy.trans (smul_zero _)) (hne x hx0)
      · rw [← hx x hx0, hxy, hx y hy0]
  · intro y
    rcases eq_or_ne y 0 with rfl | hy0
    · exact ⟨0, smul_zero _⟩
    · refine ⟨G y • y, ?_⟩
      dsimp only
      rw [smul_smul, mul_comm, (h y hy0 (G y) (hG y hy0)).2 rfl, one_smul]

/-- A convex body `P` is pushed into a convex body `A` by a homeomorphism that moves only points of
a larger body `N`, if the origin lies inside `A` and `P`. -/
private theorem exists_homeomorph_of_zero_mem {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A P N : Set E} (hA : Convex ℝ A) (hP : Convex ℝ P) (hN : Convex ℝ N) (hAc : IsClosed A)
    (hPc : IsCompact P) (hNc : IsCompact N) (hAN : A ⊆ N) (hPN : P ⊆ interior N)
    (hA0 : A ∈ 𝓝 0) (hP0 : P ∈ 𝓝 0) :
    ∃ h : E ≃ₜ E, (∀ x, ∃ r : ℝ, 0 < r ∧ h x = r • x) ∧ (∀ x ∉ N, h x = x) ∧
      h '' (A ∪ P) = A := by
  have hN0 : N ∈ 𝓝 0 := Filter.mem_of_superset hA0 hAN
  have hpos : ∀ {s : Set E}, s ∈ 𝓝 0 → s ⊆ N → ∀ x, x ≠ 0 → 0 < gauge s x := fun hs hsN x hx =>
    (gauge_pos (absorbent_nhds_zero hs) ((NormedSpace.isVonNBounded_iff ℝ).2
      (hNc.isBounded.subset hsN))).2 hx
  have ha := hpos hA0 hAN
  have hp := hpos hP0 (hPN.trans interior_subset)
  have hn := hpos hN0 le_rfl
  have hac := continuous_gauge hA hA0
  have hpc := continuous_gauge hP hP0
  have hnc := continuous_gauge hN hN0
  -- the body `P` lies well inside `N`
  obtain ⟨c, hc0, hc1, hc⟩ : ∃ c > 0, c < 1 ∧ ∀ x ∈ P, gauge N x ≤ c := by
    obtain ⟨x₀, hx₀, h⟩ := hPc.exists_isMaxOn ⟨0, mem_of_mem_nhds hP0⟩ hnc.continuousOn
    refine ⟨max (gauge N x₀) (1 / 2), lt_max_of_lt_right (by norm_num), max_lt
      ((gauge_lt_one_iff_mem_interior hN hN0).2 (hPN hx₀)) (by norm_num), fun x hx =>
        le_max_of_le_left (h hx)⟩
  set a := gauge A
  set p := gauge P
  set n := gauge N
  set f : E → ℝ := fun x => max (min 1 (p x / a x)) (min 1 ((n x - c) / ((1 - c) * n x))) with hf
  have hf0 : ∀ x, x ≠ 0 → 0 < f x := fun x hx =>
    lt_max_of_lt_left (lt_min one_pos (div_pos (hp x hx) (ha x hx)))
  have hf1 : ∀ x, f x ≤ 1 := fun x => max_le (min_le_left _ _) (min_le_left _ _)
  have hc' : 0 < 1 - c := sub_pos.2 hc1
  have hbij : Function.Bijective fun x => f x • x := by
    refine bijective_smul hf0 (G := fun y => min (max 1 (a y / p y))
      (max 1 ((c + (1 - c) * n y) / n y))) (fun y _ => lt_min (lt_max_of_lt_left one_pos)
        (lt_max_of_lt_left one_pos)) fun y hy r hr => ?_
    have hny := hn y hy
    have e0 : r * ((r * n y - c) / ((1 - c) * (r * n y))) = (r * n y - c) / ((1 - c) * n y) := by
      field_simp
    have e1 : r * f (r • y) = max (min r (r * p y / a y))
        (min r ((r * n y - c) / ((1 - c) * n y))) := by
      simp only [hf, a, p, n, gauge_smul_of_nonneg hr.le, smul_eq_mul]
      rw [mul_max_of_nonneg _ _ hr.le, mul_min_of_nonneg _ _ hr.le, mul_min_of_nonneg _ _ hr.le,
        mul_one, mul_div_mul_left _ _ hr.ne', e0, mul_div_assoc]
    have e2 : r * n y - c ≤ (1 - c) * n y ↔ r * n y ≤ c + (1 - c) * n y := by
      constructor <;> intro h <;> linarith
    have e3 : (1 - c) * n y ≤ r * n y - c ↔ c + (1 - c) * n y ≤ r * n y := by
      constructor <;> intro h <;> linarith
    rw [e1, le_antisymm_iff, le_antisymm_iff (a := r), max_le_iff, min_le_iff, min_le_iff,
      le_max_iff, le_min_iff, le_min_iff, le_min_iff, le_max_iff, le_max_iff, min_le_iff,
      max_le_iff, max_le_iff, div_le_one (ha y hy), one_le_div (ha y hy),
      div_le_one (mul_pos hc' hny), one_le_div (mul_pos hc' hny), le_div_iff₀ (hp y hy),
      div_le_iff₀ (hp y hy), le_div_iff₀ hny, div_le_iff₀ hny, e2, e3]
  have hcont : Continuous fun x => f x • x := by
    refine continuous_iff_continuousAt.2 fun x => ?_
    rcases eq_or_ne x 0 with rfl | hx
    · refine (continuousAt_of_tendsto_nhds (y := 0) (squeeze_zero_norm (a := fun x => ‖x‖)
        (fun x => ?_) (continuous_norm.tendsto' 0 0 norm_zero)))
      rcases eq_or_ne x 0 with rfl | hx
      · rw [smul_zero]
      · rw [norm_smul, Real.norm_of_nonneg (hf0 x hx).le]
        exact mul_le_of_le_one_left (norm_nonneg x) (hf1 x)
    · have h1 := (ha x hx).ne'
      have h2 : (1 - c) * n x ≠ 0 := (mul_pos hc' (hn x hx)).ne'
      have h3 : ContinuousAt (fun x => p x / a x) x := hpc.continuousAt.div hac.continuousAt h1
      have h4 : ContinuousAt (fun x => (n x - c) / ((1 - c) * n x)) x :=
        (hnc.sub continuous_const).continuousAt.div (continuous_const.mul hnc).continuousAt h2
      have h5 : ContinuousAt f x := (tendsto_const_nhds.min h3).max (tendsto_const_nhds.min h4)
      exact h5.smul continuousAt_id
  have hoff : ∀ x ∉ N, f x • x = x := fun x hx => by
    have h1 : 1 < n x := by
      rw [← not_le, gauge_le_one_iff_mem_closure hN hN0, hNc.isClosed.closure_eq]
      exact hx
    have h2 : 1 ≤ (n x - c) / ((1 - c) * n x) :=
      (one_le_div (mul_pos hc' (one_pos.trans h1))).2 (by nlinarith)
    rw [hf]
    dsimp only
    rw [min_eq_left h2, max_eq_right (min_le_left _ _), one_smul]
  have hmem : ∀ x, f x • x ∈ A ↔ x ∈ A ∪ P := fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · rw [smul_zero]
      exact iff_of_true (mem_of_mem_nhds hA0) (Or.inl (mem_of_mem_nhds hA0))
    have h1 : ∀ y, y ∈ A ↔ a y ≤ 1 := fun y => by
      rw [gauge_le_one_iff_mem_closure hA hA0, hAc.closure_eq]
    have h2 : x ∈ P ↔ p x ≤ 1 := by
      rw [gauge_le_one_iff_mem_closure hP hP0, hPc.isClosed.closure_eq]
    have h3 : a (f x • x) = max (min (a x) (p x))
        (min (a x) ((n x - c) / ((1 - c) * n x) * a x)) := by
      refine (gauge_smul_of_nonneg (hf0 x hx).le x).trans ?_
      change max _ _ * a x = _
      rw [max_mul_of_nonneg _ _ (ha x hx).le, min_mul_of_nonneg _ _ (ha x hx).le,
        min_mul_of_nonneg _ _ (ha x hx).le, one_mul, div_mul_cancel₀ _ (ha x hx).ne']
    rw [h1, h3, max_le_iff, min_le_iff, min_le_iff, mem_union, h1, h2]
    refine and_iff_left_of_imp (Or.imp_right fun h4 => ?_)
    refine (mul_nonpos_of_nonpos_of_nonneg (div_nonpos_of_nonpos_of_nonneg ?_ ?_)
      (ha x hx).le).trans zero_le_one
    · exact sub_nonpos.2 (hc x (h2.2 h4))
    · exact (mul_pos hc' (hn x hx)).le
  have hh := IsHomeomorph.of_eq_off_isCompact hcont hbij hNc hoff
  refine ⟨hh.homeomorph, fun x => ?_, hoff, ?_⟩
  · rcases eq_or_ne x 0 with rfl | hx
    · exact ⟨1, one_pos, (smul_zero _).trans (smul_zero _).symm⟩
    · exact ⟨f x, hf0 x hx, rfl⟩
  ext y
  obtain ⟨x, rfl⟩ := hbij.surjective y
  rw [hmem]
  exact hbij.injective.mem_set_image

/-- **A convex bump can be pushed in**: if two convex bodies `A` and `P` have a common inner point,
then a homeomorphism carries their union to `A`.  It moves only points of a given larger body `N`,
and each point moves on a ray from the common point. -/
theorem exists_homeomorph_image_union_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {A P N : Set E} (hA : Convex ℝ A) (hP : Convex ℝ P) (hN : Convex ℝ N) (hAc : IsClosed A)
    (hPc : IsCompact P) (hNc : IsCompact N) (hAN : A ⊆ N) (hPN : P ⊆ interior N) {o : E}
    (hoA : A ∈ 𝓝 o) (hoP : P ∈ 𝓝 o) : ∃ h : E ≃ₜ E,
      (∀ x, ∃ r : ℝ, 0 < r ∧ h x - o = r • (x - o)) ∧ (∀ x ∉ N, h x = x) ∧ h '' (A ∪ P) = A := by
  let t : E ≃ₜ E := Homeomorph.addRight o
  have ht : ∀ {s : Set E}, s ∈ 𝓝 o → t ⁻¹' s ∈ 𝓝 0 := fun hs =>
    t.continuous.continuousAt.preimage_mem_nhds (by rwa [show t 0 = o from zero_add o])
  obtain ⟨h, hr, hoff, hh⟩ : ∃ h : E ≃ₜ E, (∀ x, ∃ r : ℝ, 0 < r ∧ h x = r • x) ∧
      (∀ x ∉ t ⁻¹' N, h x = x) ∧ h '' (t ⁻¹' A ∪ t ⁻¹' P) = t ⁻¹' A :=
    exists_homeomorph_of_zero_mem (hA.translate_preimage_left o) (hP.translate_preimage_left o)
      (hN.translate_preimage_left o) (hAc.preimage t.continuous) (t.isCompact_preimage.2 hPc)
      (t.isCompact_preimage.2 hNc) (preimage_mono hAN)
      ((preimage_mono hPN).trans_eq (t.preimage_interior N)) (ht hoA) (ht hoP)
  refine ⟨t.symm.trans (h.trans t), fun x => ?_, fun x hx => ?_, ?_⟩
  · obtain ⟨r, hr0, hr⟩ := hr (t.symm x)
    refine ⟨r, hr0, ?_⟩
    rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hr]
    exact (add_sub_cancel_right _ o).trans (congrArg (r • ·) (sub_eq_add_neg x o).symm)
  · rw [Homeomorph.trans_apply, Homeomorph.trans_apply, hoff, t.apply_symm_apply]
    rwa [mem_preimage, t.apply_symm_apply]
  · change (t ∘ h ∘ t.symm) '' _ = _
    rw [image_comp, image_comp, t.image_symm, preimage_union, hh, t.image_preimage]
