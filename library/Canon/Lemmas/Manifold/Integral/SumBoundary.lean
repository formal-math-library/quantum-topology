/-
The integral over a disjoint union of manifolds with boundary.
-/
import Canon.Lemmas.Manifold.Integral.Basic
import Canon.Lemmas.Manifold.Orientation.Sum
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Manifold.Integral

/-!
# The integral over a disjoint union

The integral of a form over a disjoint union of two compact manifolds, with boundary allowed, is
the sum of the integrals of its restrictions.  The partitions of unity of the summands give one of
the union.

## Main results

* `Manifold.integral_sum_pullback`
-/

open scoped Manifold ContDiff Topology
open Module Set Function MeasureTheory

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [T2Space M]
  [CompactSpace M]
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H M'] [IsManifold I ∞ M'] [T2Space M']
  [CompactSpace M']

/-- A sum of integrals over the indices of a disjoint union splits. -/
theorem finsum_sum_type {α β A : Type*} [AddCommMonoid A] (f : α ⊕ β → A)
    (hf : (support f).Finite) :
    ∑ᶠ i, f i = (∑ᶠ a, f (Sum.inl a)) + ∑ᶠ b, f (Sum.inr b) := by
  classical
  have h1 : (support fun a => f (Sum.inl a)).Finite :=
    hf.preimage Sum.inl_injective.injOn
  have h2 : (support fun b => f (Sum.inr b)).Finite :=
    hf.preimage Sum.inr_injective.injOn
  rw [finsum_eq_sum_of_support_subset f (s := h1.toFinset.disjSum h2.toFinset) ?_,
    finsum_eq_sum _ h1, finsum_eq_sum _ h2, Finset.sum_disjSum]
  rintro (a | b) h <;> simpa using h

omit [T2Space M] in
/-- A locally finite family keeps finitely many non-empty supports on a compact space. -/
theorem finite_support_chartSum (o : Orientation I M) {k : ℕ}
    (α : (x : M) → TangentSpace I x [⋀^Fin k]→L[ℝ] ℝ) (h : k = finrank ℝ E)
    {ι : Type*} (ρ : PartitionOfUnity ι M) (c : ι → M) :
    (support fun i => ∫ y in (extChartAt I (c i)).target,
      (ρ i ((extChartAt I (c i)).symm y) *
        frameSign (o.toFun ((extChartAt I (c i)).symm y)) (fun j =>
          tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
            ((extChartAt I (c i)).symm y) (finBasis ℝ E j))) •
        α ((extChartAt I (c i)).symm y) (fun j =>
          tangentCoordChange I (c i) ((extChartAt I (c i)).symm y)
            ((extChartAt I (c i)).symm y) (finBasis ℝ E (Fin.cast h j)))
        ∂(finBasis ℝ E).addHaar).Finite := by
  refine ρ.locallyFinite.finite_nonempty_of_compact.subset fun i hi => ?_
  by_contra hne
  rw [Set.mem_ofPred_eq, not_nonempty_iff_eq_empty, support_eq_empty_iff] at hne
  refine hi (integral_eq_zero_of_ae (Filter.Eventually.of_forall fun y => ?_))
  simp only [show ρ i ((extChartAt I (c i)).symm y) = 0 from congrFun hne _, zero_mul, zero_smul,
    Pi.zero_apply]

/-- **The integral over a disjoint union** is the sum of the integrals over the summands. -/
theorem integral_sum_pullback (o : Orientation I M) (o' : Orientation I M') {k : ℕ}
    {α : (p : M ⊕ M') → TangentSpace I p [⋀^Fin k]→L[ℝ] ℝ} (hα : ContinuousInCharts I α) :
    Manifold.integral I (o.sum o') α =
      Manifold.integral I o (pullback I I Sum.inl α) + Manifold.integral I o' (pullback I I Sum.inr α) := by
  classical
  by_cases h : k = finrank ℝ E
  swap
  · simp [Manifold.integral, dif_neg h]
  set ρ₁ := (chartPartition I M).1.toPartitionOfUnity
  set ρ₂ := (chartPartition I M').1.toPartitionOfUnity
  let R : M ⊕ M' → C(M ⊕ M', ℝ) := Sum.elim
    (fun c => ⟨Sum.elim (ρ₁ c) 0, (ρ₁ c).continuous.sumElim continuous_zero⟩)
    (fun c => ⟨Sum.elim 0 (ρ₂ c), continuous_zero.sumElim (ρ₂ c).continuous⟩)
  have hsum : ∀ x : M ⊕ M', (support fun i => R i x).Finite ∧ ∑ᶠ i, R i x = 1 := by
    intro x
    have hfin : (support fun i => R i x).Finite := by
      rcases x with x | x
      · refine ((ρ₁.locallyFinite.point_finite x).image Sum.inl).subset ?_
        rintro (c | c) hc
        · exact mem_image_of_mem _ hc
        · exact absurd rfl hc
      · refine ((ρ₂.locallyFinite.point_finite x).image Sum.inr).subset ?_
        rintro (c | c) hc
        · exact absurd rfl hc
        · exact mem_image_of_mem _ hc
    refine ⟨hfin, ?_⟩
    rw [finsum_sum_type _ hfin]
    rcases x with x | x
    · simpa [R] using ρ₁.sum_eq_one (mem_univ x)
    · simpa [R] using ρ₂.sum_eq_one (mem_univ x)
  let ρ : PartitionOfUnity (M ⊕ M') (M ⊕ M') :=
    { toFun := R
      locallyFinite' := by
        rintro (x | x)
        · obtain ⟨t, ht, hfin⟩ := ρ₁.locallyFinite x
          refine ⟨Sum.inl '' t, by rw [nhds_inl]; exact Filter.image_mem_map ht,
            (hfin.image Sum.inl).subset ?_⟩
          rintro (c | c) ⟨_, hy, y, hyt, rfl⟩
          · exact mem_image_of_mem _ ⟨y, hy, hyt⟩
          · exact absurd rfl hy
        · obtain ⟨t, ht, hfin⟩ := ρ₂.locallyFinite x
          refine ⟨Sum.inr '' t, by rw [nhds_inr]; exact Filter.image_mem_map ht,
            (hfin.image Sum.inr).subset ?_⟩
          rintro (c | c) ⟨_, hy, y, hyt, rfl⟩
          · exact absurd rfl hy
          · exact mem_image_of_mem _ ⟨y, hy, hyt⟩
      nonneg' := by
        rintro (c | c) (x | x)
        exacts [ρ₁.nonneg c x, le_rfl, le_rfl, ρ₂.nonneg c x]
      sum_eq_one' := fun x _ => (hsum x).2
      sum_le_one' := fun x => (hsum x).2.le }
  have hρ : ρ.IsSubordinate fun i => (extChartAt I i).source := by
    have hsrc₁ : ∀ (c x : M), x ∈ (extChartAt I c).source →
        (Sum.inl x : M ⊕ M') ∈ (extChartAt I (Sum.inl c : M ⊕ M')).source := fun c x hx => by
      simp only [extChartAt_source, ChartedSpace.sum_chartAt_inl] at hx ⊢
      exact mem_image_of_mem _ hx
    have hsrc₂ : ∀ (c x : M'), x ∈ (extChartAt I c).source →
        (Sum.inr x : M ⊕ M') ∈ (extChartAt I (Sum.inr c : M ⊕ M')).source := fun c x hx => by
      simp only [extChartAt_source, ChartedSpace.sum_chartAt_inr] at hx ⊢
      exact mem_image_of_mem _ hx
    rintro (c | c) p hp
    · have hsub : support (ρ (Sum.inl c)) ⊆ Sum.inl '' support (ρ₁ c) := by
        rintro (y | y) hy
        exacts [mem_image_of_mem _ hy, absurd rfl hy]
      obtain ⟨x, hx, rfl⟩ : p ∈ Sum.inl '' tsupport (ρ₁ c) :=
        closure_minimal (hsub.trans (image_mono subset_closure))
          (Topology.IsClosedEmbedding.inl.isClosedMap _ isClosed_closure) hp
      exact hsrc₁ c x (chartPartition_isSubordinate I c hx)
    · have hsub : support (ρ (Sum.inr c)) ⊆ Sum.inr '' support (ρ₂ c) := by
        rintro (y | y) hy
        exacts [absurd rfl hy, mem_image_of_mem _ hy]
      obtain ⟨x, hx, rfl⟩ : p ∈ Sum.inr '' tsupport (ρ₂ c) :=
        closure_minimal (hsub.trans (image_mono subset_closure))
          (Topology.IsClosedEmbedding.inr.isClosedMap _ isClosed_closure) hp
      exact hsrc₂ c x (chartPartition_isSubordinate I c hx)
  have h0 : Manifold.integral I (o.sum o') α = chartSum I (o.sum o') α h (finBasis ℝ E)
      (finBasis ℝ E).addHaar (fun i => ⇑(ρ i)) id := by
    refine Eq.trans ?_ (chartSum_eq_of_partition I (o.sum o') hα isClosed_closure.isCompact h
      (finBasis ℝ E) (chartPartition I (M ⊕ M')).1.toPartitionOfUnity id
      (chartPartition_isSubordinate I) ρ id hρ)
    rw [Manifold.integral, dif_pos h]
    rfl
  rw [h0, chartSum]
  rw [finsum_sum_type _ (finite_support_chartSum (o.sum o') α h ρ id), Manifold.integral, dif_pos h,
    Manifold.integral, dif_pos h]
  have hL : ∀ (x : M) (v : E), mfderiv I I (Sum.inl : M → M ⊕ M') x v = v := fun x v => by
    have h := mfderiv_inl_comp (I := I) (I₂ := I) (M' := M') (id : M → M) x
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  have hR : ∀ (x : M') (v : E), mfderiv I I (Sum.inr : M' → M ⊕ M') x v = v := fun x v => by
    have h := mfderiv_inr_comp (I := I) (I₂ := I) (M := M) (id : M' → M') x
    rw [mfderiv_id] at h
    exact DFunLike.congr_fun h v
  congr 1 <;> refine finsum_congr fun c => ?_
  · rw [show (extChartAt I (id (Sum.inl c) : M ⊕ M')).target = (extChartAt I c).target by
      ext y; simp [extChartAt, ChartedSpace.sum_chartAt_inl]]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [id_eq, extChartAt_inl_symm, Function.comp_apply, tangentCoordChange_inl,
      pullback_apply]
    have key : ∀ p (x : M), p = (Sum.inl x : M ⊕ M') →
        ∀ v : Fin (finrank ℝ E) → E, frameSign ((o.sum o').toFun p) v = frameSign (o.toFun x) v := by
      rintro _ x rfl v
      rfl
    refine congrArg₂ (· • ·) (congrArg₂ (· * ·) rfl ?_) ?_
    · exact key _ _ (congrFun (extChartAt_inl_symm c) y) _
    have key' : ∀ p (x : M), p = (Sum.inl x : M ⊕ M') →
        ∀ v : Fin k → E, α p v =
          α (Sum.inl x) (fun i => mfderiv I I (Sum.inl : M → M ⊕ M') x (v i)) := by
      rintro _ x rfl v
      exact congrArg (α (Sum.inl x)) (funext fun j => (hL x (v j)).symm)
    exact key' _ _ (congrFun (extChartAt_inl_symm c) y) _
  · rw [show (extChartAt I (id (Sum.inr c) : M ⊕ M')).target = (extChartAt I c).target by
      ext y; simp [extChartAt, ChartedSpace.sum_chartAt_inr]]
    refine integral_congr_ae (Filter.Eventually.of_forall fun y => ?_)
    simp only [id_eq, extChartAt_inr_symm, Function.comp_apply, tangentCoordChange_inr,
      pullback_apply]
    have key : ∀ p (x : M'), p = (Sum.inr x : M ⊕ M') →
        ∀ v : Fin (finrank ℝ E) → E, frameSign ((o.sum o').toFun p) v = frameSign (o'.toFun x) v := by
      rintro _ x rfl v
      rfl
    refine congrArg₂ (· • ·) (congrArg₂ (· * ·) rfl ?_) ?_
    · exact key _ _ (congrFun (extChartAt_inr_symm c) y) _
    have key' : ∀ p (x : M'), p = (Sum.inr x : M ⊕ M') →
        ∀ v : Fin k → E, α p v =
          α (Sum.inr x) (fun i => mfderiv I I (Sum.inr : M' → M ⊕ M') x (v i)) := by
      rintro _ x rfl v
      exact congrArg (α (Sum.inr x)) (funext fun j => (hR x (v j)).symm)
    exact key' _ _ (congrFun (extChartAt_inr_symm c) y) _

end Manifold
