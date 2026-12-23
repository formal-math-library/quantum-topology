/-
A height function of an embedded surface with boundary.
-/
import Canon.Lemmas.StableMappingClass.Gluing.Bicollar
import Mathlib.Geometry.Manifold.PartitionOfUnity

/-!
# Height functions of embedded surfaces

Let `e : S → X` be an orientation-preserving closed embedding of compact surfaces whose image
misses the boundary of `X`.  A defining function of the image, corrected by a bump supported on
the interior of the image, is a smooth function on `X` which is regular on its zero level, the
image of the boundary, and whose two sides are the image and the closure of its complement.

## Main results

* `StableMappingClass.closure_compl_range_eq_union`: the closure of the complement is the
  complement with the image of the boundary.
* `StableMappingClass.exists_heightFunction`: the function.
-/

open Set Function Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace StableMappingClass

variable {S : Type*} [TopologicalSpace S] [CompactSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S]
  {o : Manifold.Orientation (𝓡∂ 2) S}
  {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 2)) H'}
  {X : Type*} [TopologicalSpace X] [T2Space X] [CompactSpace X] [ChartedSpace H' X]
  [IsManifold I' ∞ X] {o' : Manifold.Orientation I' X} {e : S → X}

/-- The closure of the complement of an embedded surface is the complement with the image of the
boundary. -/
theorem closure_compl_range_eq_union (hcl : IsClosedEmbedding e)
    (hes : ContMDiff (𝓡∂ 2) I' ∞ e) (heo : o.Preserves o' e)
    (hd : Disjoint (range e) (I'.boundary X)) :
    closure (range e)ᶜ = (range e)ᶜ ∪ e '' (𝓡∂ 2).boundary S := by
  rw [← range_inter_closure_compl hcl hes heo hd]
  ext y
  exact ⟨fun hy => (em (y ∈ range e)).elim (fun h => Or.inr ⟨h, hy⟩) Or.inl,
    fun hy => hy.elim (fun h => subset_closure h) And.right⟩

/-- **The height function.**  It is nonnegative exactly on the image, nonpositive exactly on the
closure of the complement, and regular on the zero level, the image of the boundary. -/
theorem exists_heightFunction (hcl : IsClosedEmbedding e) (hes : ContMDiff (𝓡∂ 2) I' ∞ e)
    (heo : o.Preserves o' e) (hd : Disjoint (range e) (I'.boundary X)) :
    ∃ f : X → ℝ, ContMDiff I' 𝓘(ℝ) ∞ f ∧ {y | f y = 0} = e '' (𝓡∂ 2).boundary S ∧
      {y | 0 ≤ f y} = range e ∧ {y | f y ≤ 0} = closure (range e)ᶜ ∧
      ∀ y, f y = 0 → mfderiv I' 𝓘(ℝ) f y ≠ 0 := by
  have hed := bijective_mfderiv_of_preserves heo
  have hint : ∀ x : S, I'.IsInteriorPoint (e x) := fun x => by
    rw [I'.isInteriorPoint_iff_not_isBoundaryPoint]
    exact disjoint_left.1 hd ⟨x, rfl⟩
  obtain ⟨η, W, hη, hW, hKW, hWr, hK0⟩ :=
    exists_definingFunction hes hcl.injective hed fun b _ => hint b
  set A := range e with hA
  set K := e '' (𝓡∂ 2).boundary S with hKdef
  have hKc : IsClosed K := (((𝓡∂ 2).isClosed_boundary (n := ∞) (by simp)).isCompact.image
    hes.continuous).isClosed
  obtain ⟨χ, hχ0, hχ1, hχI⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed I'
    (n := (⊤ : ℕ∞)) hW.isClosed_compl hKc (disjoint_left.2 fun y hy hyK => hy (hKW hyK))
  obtain ⟨ρ, hρ, -, hρsupp, -⟩ := exists_contMDiff_support_eq_eq_one_iff (n := ⊤) I'
    (isOpen_interior (s := A)) (isClosed_empty (X := X)) (empty_subset _)
  classical
  set σ : X → ℝ := fun y => if y ∈ A then 1 else -1 with hσ
  set f : X → ℝ := fun y => χ y * η y + (1 - χ y) * σ y + ρ y * ρ y with hf
  have hfr := frontier_range_subset hcl hes heo
  have hsub : A ⊆ interior A ∪ K := fun y hy => by
    by_cases h : y ∈ interior A
    · exact Or.inl h
    · exact Or.inr (hfr ⟨subset_closure hy, h⟩)
  have hone : ∀ y ∈ K, χ =ᶠ[𝓝 y] fun _ => (1 : ℝ) := fun y hy =>
    hχ1.filter_mono (nhds_le_nhdsSet hy)
  have hρK : ∀ y ∈ K, ρ y = 0 := by
    intro y hy
    by_contra h
    have h' : y ∈ support ρ := h
    rw [hρsupp] at h'
    have h1 := (range_inter_closure_compl hcl hes heo hd).ge hy
    rw [closure_compl] at h1
    exact h1.2 h'
  -- smoothness
  have hs1 : ContMDiff I' 𝓘(ℝ) ∞ fun y => (1 - χ y) * σ y := by
    intro y
    by_cases hyK : y ∈ K
    · refine (contMDiffAt_const (c := (0 : ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [hone y hyK] with z hz
      simp [hz]
    · obtain ⟨v, hv⟩ : ∃ v : ℝ, σ =ᶠ[𝓝 y] fun _ => v := by
        by_cases hyA : y ∈ A
        · refine ⟨1, ?_⟩
          filter_upwards [isOpen_interior.mem_nhds ((hsub hyA).resolve_right hyK)] with z hz
          exact if_pos (interior_subset hz)
        · refine ⟨-1, ?_⟩
          filter_upwards [hcl.isClosed_range.isOpen_compl.mem_nhds hyA] with z hz
          exact if_neg hz
      refine (((contMDiffAt_const (c := (1 : ℝ))).sub (χ.contMDiff y)).mul
        (contMDiffAt_const (c := v))).congr_of_eventuallyEq ?_
      filter_upwards [hv] with z hz
      simp [hz]
  have hρs : ContMDiff I' 𝓘(ℝ) ∞ ρ := hρ
  have hfs : ContMDiff I' 𝓘(ℝ) ∞ f := ((χ.contMDiff.mul hη).add hs1).add (hρs.mul hρs)
  -- signs
  have hout : ∀ y ∉ A, f y < 0 := fun y hy => by
    have h0 : ρ y = 0 := by
      by_contra h
      have h' : y ∈ support ρ := h
      rw [hρsupp] at h'
      exact hy (interior_subset h')
    have hχy := hχI y
    simp only [f, hσ, if_neg hy, h0]
    rcases hχy.1.eq_or_lt with h | h
    · rw [← h]; norm_num
    · have hyW : y ∈ W := by
        by_contra hyW
        exact h.ne' (hχ0.self_of_nhdsSet y hyW)
      have : η y < 0 := lt_of_not_ge fun h' => hy ((hWr y hyW).2 h')
      nlinarith [hχy.2, mul_neg_of_pos_of_neg h this]
  have hin : ∀ y ∈ A, y ∉ K → 0 < f y := fun y hy hyK => by
    have hρy : ρ y ≠ 0 := by
      have h : y ∈ support ρ := hρsupp ▸ (hsub hy).resolve_right hyK
      exact h
    have h1 : 0 ≤ χ y * η y := by
      rcases (hχI y).1.eq_or_lt with h | h
      · rw [← h, zero_mul]
      · refine mul_nonneg h.le ((hWr y ?_).1 hy)
        by_contra hyW
        exact h.ne' (hχ0.self_of_nhdsSet y hyW)
    simp only [f, hσ, if_pos hy]
    nlinarith [(hχI y).2, mul_self_pos.2 hρy]
  have hon : ∀ y ∈ K, f y = 0 := by
    rintro y hy
    obtain ⟨b, hb, rfl⟩ := id hy
    simp [f, (hone _ hy).self_of_nhds, hρK _ hy, (hK0 b hb).1]
  have hKA : K ⊆ A := image_subset_range _ _
  have hzero : {y | f y = 0} = K := by
    refine Subset.antisymm (fun y hy => ?_) hon
    by_contra hyK
    by_cases hyA : y ∈ A
    · exact (hin y hyA hyK).ne' hy
    · exact (hout y hyA).ne hy
  have hge : {y | 0 ≤ f y} = A := by
    refine Subset.antisymm (fun y hy => by_contra fun h => (hout y h).not_ge hy) fun y hy => ?_
    by_cases hyK : y ∈ K
    · exact (hon y hyK).ge
    · exact (hin y hy hyK).le
  have hle : {y | f y ≤ 0} = closure Aᶜ := by
    rw [closure_compl_range_eq_union hcl hes heo hd]
    ext y
    refine ⟨fun hy => ?_, fun hy => hy.elim (fun h => (hout y h).le) fun h => (hon y h).le⟩
    by_contra h
    rw [mem_union, not_or] at h
    exact (hin y (not_notMem.1 h.1) h.2).not_ge hy
  refine ⟨f, hfs, hzero, hge, hle, fun y hy => ?_⟩
  obtain ⟨b, hb, rfl⟩ : y ∈ K := hzero ▸ hy
  have hK : e b ∈ K := mem_image_of_mem e hb
  have he : f =ᶠ[𝓝 (e b)] η + ρ * ρ := by
    filter_upwards [hone _ hK] with z hz
    simp [f, hz]
  have hsq : HasMFDerivAt I' 𝓘(ℝ) (ρ * ρ) (e b) 0 := by
    have hdp : HasFDerivAt (fun x : ℝ => x * x) (0 : ℝ →L[ℝ] ℝ) (ρ (e b)) := by
      rw [hρK _ hK]
      exact ((hasFDerivAt_id (0 : ℝ)).mul (hasFDerivAt_id 0)).congr_fderiv (by ext; simp)
    exact (hdp.hasMFDerivAt.comp (e b) ((hρs (e b)).mdifferentiableAt (by simp)).hasMFDerivAt
      ).congr_mfderiv (ContinuousLinearMap.zero_comp _)
  have hsum : HasMFDerivAt I' 𝓘(ℝ) (η + ρ * ρ) (e b) _ :=
    ((hη (e b)).mdifferentiableAt (by simp)).hasMFDerivAt.add hsq
  rw [he.mfderiv_eq, hsum.mfderiv]
  intro h
  exact (hK0 b hb).2 ((add_zero _).symm.trans h)

end StableMappingClass
