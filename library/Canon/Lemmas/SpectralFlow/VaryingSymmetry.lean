/-
Parity of spectral flows of families which are complex linear for varying complex structures.
-/
import Canon.Lemmas.SpectralFlow.Parity
import Canon.Lemmas.SpectralFlow.SpectralGap.PathFlow

/-!
# Complex linearity for varying structures

A flow is counted by dimensions of spectral subspaces at finitely many times.  So it is even as
soon as at each time there is some complex structure which keeps the eigenspaces: the structures
of different times need not be related.

## Main results

* `SpectralFlow.IsSpectralFlow.even_of_forall_exists`: the flow is even.
* `SpectralFlow.GapResolvent.even_segmentFlow_of_forall_exists`: for operators with a gap.
-/

open Module Set AffineMap

noncomputable section

namespace SpectralFlow

variable {V : Type*} [AddCommGroup V] [Module ℝ V]

/-- A finite-dimensional spectral subspace with a complex structure has even dimension. -/
theorem even_eigenCount_of_exists {T : V →ₗ.[ℝ] V} {s : Set ℝ}
    (hfin : FiniteDimensional ℝ (spectralSubspace T s))
    (hJ : ∃ J : V →ₗ[ℝ] V, (∀ v, J (J v) = -v) ∧
      ∀ μ, (eigenspace T μ).map J ≤ eigenspace T μ) : Even (eigenCount T s) := by
  obtain ⟨J, hJ2, hJ⟩ := hJ
  have hmap : (spectralSubspace T s).map J ≤ spectralSubspace T s := by
    unfold spectralSubspace
    simp only [Submodule.map_iSup]
    exact iSup₂_mono fun μ _ => hJ μ
  refine even_finrank_of_apply_apply_eq_neg (J.restrict fun v hv => hmap ⟨v, hv, rfl⟩)
    fun v => Subtype.ext ?_
  simp [hJ2]

/-- **Even flow**: at each time some complex structure keeps the eigenspaces. -/
theorem IsSpectralFlow.even_of_forall_exists {D : ℝ → (V →ₗ.[ℝ] V)} {α β : ℝ} {n : ℤ}
    (h : IsSpectralFlow D α β n)
    (hJ : ∀ t, ∃ J : V →ₗ[ℝ] V, (∀ v, J (J v) = -v) ∧
      ∀ μ, (eigenspace (D t) μ).map J ≤ eigenspace (D t) μ) : Even n := by
  obtain ⟨k, t, a, -, -, hstep, rfl⟩ := h.isPartitionCount
  refine Finset.even_sum _ fun i hi => ?_
  obtain ⟨hle, hgap⟩ := hstep i (Finset.mem_range.mp hi)
  have key : ∀ τ ∈ Icc (t i) (t (i + 1)), Even (eigenCount (D τ) (Icc 0 (a i)) : ℤ) := by
    intro τ hτ
    have := (hgap.2 τ hτ).2.2.1
    exact (Int.even_coe_nat _).2 (even_eigenCount_of_exists (Submodule.finiteDimensional_of_le
      (spectralSubspace_mono (D τ) (Icc_subset_Icc (neg_nonpos.mpr hgap.1.le) le_rfl))) (hJ τ))
  exact (key _ (right_mem_Icc.2 hle)).sub (key _ (left_mem_Icc.2 hle))

variable {X 𝓗 Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup 𝓗] [InnerProductSpace ℝ 𝓗] {j T : X →L[ℝ] 𝓗}

/-- A complex structure which commutes with the operator keeps the eigenspaces. -/
theorem map_eigenspace_le_of_commute (hj : Function.Injective j) {J : 𝓗 →ₗ[ℝ] 𝓗} (JX : X → X)
    (hjJ : ∀ a, j (JX a) = J (j a)) (hTJ : ∀ a, T (JX a) = J (T a)) (μ : ℝ) :
    (eigenspace (CompactResolvent.toPMap j T) μ).map J ≤
      eigenspace (CompactResolvent.toPMap j T) μ := by
  rw [CompactResolvent.eigenspace_toPMap hj]
  rintro _ ⟨_, ⟨a, ha, rfl⟩, rfl⟩
  refine ⟨JX a, ?_, hjJ a⟩
  simp only [SetLike.mem_coe, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe] at ha ⊢
  rw [hTJ, hjJ, ← map_smul, ← map_sub, ha, map_zero]

variable [NormedAddCommGroup Y] [NormedSpace ℝ Y] [CompleteSpace X] [CompleteSpace 𝓗]
  {S : Y → X →L[ℝ] 𝓗} {C : Set Y} {g : ℝ}

/-- **A family in a gap which is complex linear at each time** has even flow. -/
theorem GapResolvent.even_segmentFlow_of_forall_exists (hC : Convex ℝ C) (hS : ContinuousOn S C)
    (hg : 0 < g) (hgr : ∀ p ∈ C, GapResolvent j (S p) g) {x y : Y} (hx : x ∈ C) (hy : y ∈ C)
    (hJ : ∀ t ∈ Icc (0 : ℝ) 1, ∃ (J : 𝓗 →ₗ[ℝ] 𝓗) (JX : X → X), (∀ v, J (J v) = -v) ∧
      (∀ a, j (JX a) = J (j a)) ∧
      ∀ a, S (lineMap x y t) (JX a) = J (S (lineMap x y t) a)) :
    Even (segmentFlow j S x y) := by
  set c : ℝ → ℝ := fun t => projIcc 0 1 zero_le_one t
  refine IsSpectralFlow.even_of_forall_exists
    (D := fun t => CompactResolvent.toPMap j (S (lineMap x y (c t))))
    ((isSpectralFlow_segmentFlow hC hS hg hgr hx hy).congr_family fun t ht => by
      simp [c, projIcc_of_mem _ ht]) fun t => ?_
  obtain ⟨J, JX, h2, hj, hc⟩ := hJ (c t) (projIcc 0 1 _ t).2
  exact ⟨J, h2, map_eigenspace_le_of_commute (hgr x hx).injective JX hj hc⟩

end SpectralFlow

end
