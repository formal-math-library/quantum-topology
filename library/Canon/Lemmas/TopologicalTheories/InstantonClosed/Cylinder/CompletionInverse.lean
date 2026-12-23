/-
The inverse of an injective solvable operator on the completion.
-/
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.EigenBasis
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Cylinder.IndexFlow
import Mathlib.Analysis.InnerProductSpace.Completion
import Mathlib.Topology.Algebra.LinearMapCompletion

/-!
# Inverses on the completion

An injective solvable operator has a compact symmetric injective inverse on the completion, and a
symmetric perturbation of order zero has there the eigenvectors it has on the space itself, as
these are regular.

## Main results

* `FarTopology.InstantonClosed.Cylinder.exists_completion_inverse`: the inverse.
* `FarTopology.InstantonClosed.Cylinder.eigenspace_toPMap_completion`: the eigenspaces.
-/

open Module Set Filter Topology UniformSpace
open SpectralFlow (RegularOperator SolvableOperator)
open scoped RealInnerProductSpace

noncomputable section

namespace FarTopology.InstantonClosed.Cylinder

variable {S : Type*} [NormedAddCommGroup S] [InnerProductSpace ℝ S] {T : End ℝ S}

/-- **The inverse on the completion** of an injective solvable operator. -/
theorem exists_completion_inverse (hT : SolvableOperator T) (hinj : Function.Injective T) :
    ∃ D : Completion S →L[ℝ] Completion S, IsCompactOperator D ∧
      (D : End ℝ (Completion S)).IsSymmetric ∧ Function.Injective D ∧
      ∀ u, D (T u : Completion S) = (u : Completion S) := by
  obtain ⟨m, hm, hlow⟩ := hT.toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
  have hker : LinearMap.ker (T - (0 : ℝ) • LinearMap.id) = ⊥ := by
    rw [zero_smul, sub_zero]
    exact LinearMap.ker_eq_bot.2 hinj
  have hsurj : Function.Surjective T := fun f => by
    obtain ⟨u, hu, -⟩ := hT.exists_apply_sub_eq 0 (f := f) fun z hz => by
      rw [hinj (hz.trans (by rw [zero_smul, map_zero]) : T z = T 0), inner_zero_right]
    exact ⟨u, by rwa [zero_smul, sub_zero] at hu⟩
  set R := (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).symm
  have hTR : ∀ u, T (R u) = u := (LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).apply_symm_apply
  have hR : ∃ C : ℝ, ∀ u, ‖R.toLinearMap u‖ ≤ C * ‖u‖ := ⟨m⁻¹, fun u => by
    have h := hlow (R u) (by rw [hker, Submodule.bot_orthogonal_eq_top]; trivial)
    rw [zero_smul, sub_zero, hTR] at h
    rw [inv_mul_eq_div, le_div_iff₀' hm]
    exact h⟩
  set D := (R.toLinearMap.mkContinuousOfExistsBound hR).completion
  have hcoe : ∀ u : S, D (u : Completion S) = (R u : Completion S) := fun u => by simp [D]
  have hDT : ∀ u, D (T u : Completion S) = (u : Completion S) := fun u => by
    rw [hcoe]
    exact congrArg _ ((LinearEquiv.ofBijective T ⟨hinj, hsurj⟩).symm_apply_apply u)
  have hs : (D : End ℝ (Completion S)).IsSymmetric := fun x y => by
    induction x, y using Completion.induction_on₂ with
    | hp => exact isClosed_eq (by fun_prop) (by fun_prop)
    | ih u v =>
      simp only [ContinuousLinearMap.coe_coe, hcoe, Completion.inner_coe]
      conv_lhs => rw [← hTR v]
      conv_rhs => rw [← hTR u]
      exact (hT.isSymmetric (R u) (R v)).symm
  have hDinj : Function.Injective D := (injective_iff_map_eq_zero _).2 fun x hx =>
    Completion.denseRange_coe.eq_zero_of_inner_left ℝ fun v => by
      rw [← hDT v]
      exact (hs x _).symm.trans (by simp [hx])
  obtain ⟨ι, b, ev, lam, hev, heig, hfin⟩ := exists_eigenBasis hT.toRegularOperator
  have hne : ∀ k, lam k ≠ 0 := fun k h => b.orthonormal.ne_zero k (by
    rw [← hev, hinj ((heig k).trans (by rw [h, zero_smul, map_zero]) : T (ev k) = T 0),
      Completion.coe_zero])
  have hDb : ∀ k, D (b k) = (lam k)⁻¹ • b k := fun k => by
    have h := hDT (ev k)
    rw [heig, Completion.coe_smul, hev, map_smul] at h
    rw [eq_inv_smul_iff₀ (hne k)]
    exact h
  refine ⟨D, isCompactOperator_of_tendsto (l := atTop)
    (F := fun G : Finset ι => cut b G ∘L cut b G ∘L D) ?_ (Eventually.of_forall fun G => ?_),
    hs, hDinj, hDT⟩
  · rw [tendsto_iff_norm_sub_tendsto_zero]
    refine (tendsto_norm_sub_compress_comp hs hDb hfin
      (ContinuousLinearMap.id ℝ (Completion S))).congr fun G => ?_
    congr 1
  · have : FiniteDimensional ℝ (Submodule.span ℝ (b '' (G : Set ι))) :=
      FiniteDimensional.span_of_finite ℝ (G.finite_toSet.image _)
    set f : Completion S →L[ℝ] Submodule.span ℝ (b '' (G : Set ι)) :=
      (cut b G ∘L cut b G ∘L D).codRestrict _ fun x => by
        rw [ContinuousLinearMap.comp_apply, cut_apply]
        exact Submodule.sum_mem _ fun k hk => Submodule.smul_mem _ _
          (Submodule.subset_span ⟨k, hk, rfl⟩)
    have hf : IsCompactOperator f := isCompactOperator_of_locallyCompactSpace_dom f
    exact hf.clm_comp (Submodule.span ℝ (b '' (G : Set ι))).subtypeL

/-- **Eigenvectors are regular.**  If `D` inverts `T` on the completion, a term `K` of order zero
with `T + K` regular adds to it the eigenspaces of `T + K`. -/
theorem eigenspace_toPMap_completion {D K : Completion S →L[ℝ] Completion S}
    (hs : (D : End ℝ (Completion S)).IsSymmetric) (hinj : Function.Injective D)
    (hDT : ∀ u, D (T u : Completion S) = (u : Completion S))
    (hKs : ∀ x y, ⟪K x, y⟫ = ⟪x, K y⟫) {T' : End ℝ S} (hT' : RegularOperator T')
    (hK : ∀ u : S, K (u : Completion S) = (T' u : Completion S) - (T u : Completion S)) (μ : ℝ) :
    SpectralFlow.eigenspace (SpectralFlow.CompactResolvent.toPMap D
        (ContinuousLinearMap.id ℝ (Completion S) + K ∘L D)) μ =
      (SpectralFlow.eigenspace (T'.toPMap ⊤) μ).map
        (Completion.toComplₗᵢ (𝕜 := ℝ) (E := S)).toLinearMap := by
  rw [SpectralFlow.CompactResolvent.eigenspace_toPMap hinj]
  ext y
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    ContinuousLinearMap.coe_coe, add_apply, ContinuousLinearMap.id_apply,
    ContinuousLinearMap.comp_apply, sub_eq_zero, SpectralFlow.mem_eigenspace_toPMap_iff]
  constructor
  · rintro ⟨x, hx, rfl⟩
    have hw : ∀ v : S, ⟪D x, (T' v : Completion S) - μ • (v : Completion S)⟫ = 0 := fun v => by
      rw [show (T' v : Completion S) = (T v : Completion S) + K v by rw [hK]; abel,
        inner_sub_right, inner_add_right, real_inner_smul_right, ← hKs,
        show ⟪D x, (T v : Completion S)⟫ = ⟪x, D (T v : Completion S)⟫ from hs x _, hDT,
        ← inner_add_left, hx, real_inner_smul_left, sub_self]
    obtain ⟨z, hz, hzx⟩ := mem_closure_iff_seq_limit.mp (Completion.denseRange_coe (α := S) (D x))
    choose u hu using hz
    have hux : Tendsto (fun n => (u n : Completion S)) atTop (𝓝 (D x)) := by simpa only [hu]
    have hCau : CauchySeq u := by
      rw [Metric.cauchySeq_iff]
      intro ε hε
      obtain ⟨N, hN⟩ := Metric.cauchySeq_iff.mp hux.cauchySeq ε hε
      exact ⟨N, fun i hi j hj => by simpa only [Completion.dist_eq] using hN i hi j hj⟩
    obtain ⟨a, ha⟩ := hT'.exists_tendsto μ u hCau fun v => by
      have h := hux.inner (𝕜 := ℝ)
        (tendsto_const_nhds (x := (T' v : Completion S) - μ • (v : Completion S)))
      rw [hw v] at h
      refine h.congr fun n => ?_
      rw [← Completion.coe_smul, ← Completion.coe_sub, Completion.inner_coe]
    have hax : (a : Completion S) = D x :=
      tendsto_nhds_unique (((Completion.continuous_coe S).tendsto a).comp ha) hux
    refine ⟨a, ext_inner_right ℝ fun v => ?_, hax⟩
    have h := hw v
    rw [← hax, ← Completion.coe_smul, ← Completion.coe_sub, Completion.inner_coe, inner_sub_right,
      ← hT'.isSymmetric, real_inner_smul_right, sub_eq_zero] at h
    rw [real_inner_smul_left]
    exact h
  · rintro ⟨a, ha, rfl⟩
    refine ⟨(T a : Completion S), ?_, hDT a⟩
    rw [hDT, hK, add_sub_cancel, ha, Completion.coe_smul]

end FarTopology.InstantonClosed.Cylinder
