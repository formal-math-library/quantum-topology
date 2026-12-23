/-
Submersive level sets are orientable.
-/
import Canon.Lemmas.Manifold.SubmersiveLevelSet
import Canon.Lemmas.Manifold.Orientation.OfForm
import Canon.Manifold.Orientation

/-!
# Orientations of submersive level sets

At a zero `q` of a submersion `G : E → F` take, in a basis `b` of `E`, the vectors whose
coordinates are the coordinates of `dG_q`.  They span a complement of the kernel, so completing
tangent vectors of the zero set by them and taking the determinant gives a continuous form of top
degree without zeros.

* `Manifold.IsSubmersiveLevelSet.nonempty_orientation`: submersive level sets are orientable.
-/

open Module
open scoped Manifold ContDiff Topology

noncomputable section

namespace Manifold

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {S : Set E} {G : E → F} {n : ℕ}

namespace IsSubmersiveLevelSet

/-- The rows of a linear map in the bases `b` and `c`, read as vectors by the basis `b`. -/
def rowVectors {κ ι : Type*} [Fintype κ] (b : Basis κ ℝ E) (c : Basis ι ℝ F) (T : E →L[ℝ] F)
    (r : ι) : E :=
  ∑ k, c.repr (T (b k)) r • b k

omit [FiniteDimensional ℝ E] in
/-- The rows of a linear map depend continuously on the map. -/
theorem continuous_rowVectors {κ ι : Type*} [Fintype κ] (b : Basis κ ℝ E) (c : Basis ι ℝ F)
    (r : ι) : Continuous fun T : E →L[ℝ] F => rowVectors b c T r :=
  continuous_finsetSum _ fun k _ => ((c.coord r).continuous_of_finiteDimensional.comp
    (ContinuousLinearMap.apply ℝ F (b k)).continuous).smul continuous_const

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ F] in
/-- A combination of the rows of a surjective map in its kernel has vanishing coefficients. -/
theorem eq_zero_of_map_rowVectors {κ ι : Type*} [Fintype κ] [Fintype ι] [DecidableEq ι]
    (b : Basis κ ℝ E) (c : Basis ι ℝ F) {T : E →L[ℝ] F} (hT : Function.Surjective T) {a : ι → ℝ}
    (h : T (∑ r, a r • rowVectors b c T r) = 0) : a = 0 := by
  have hrepr : ∀ k, b.repr (∑ r, a r • rowVectors b c T r) k =
      ∑ r, a r * c.repr (T (b k)) r := fun k => by
    classical
    simp [rowVectors, Finsupp.single_apply]
  -- the functional with coefficients `a`
  set S : κ → ℝ := fun k => ∑ r, a r * c.repr (T (b k)) r
  have hlin : ∀ v, ∑ r, a r * c.repr (T v) r = ∑ k, b.repr v k * S k := fun v => by
    have hφ := (((Fintype.linearCombination ℝ a).comp
      (c.equivFun : F →ₗ[ℝ] ι → ℝ)).comp (T : E →ₗ[ℝ] F)).congr_arg (b.sum_repr v).symm
    simp only [map_sum, map_smul, LinearMap.comp_apply, LinearEquiv.coe_coe,
      ContinuousLinearMap.coe_coe, Basis.equivFun_apply, Fintype.linearCombination_apply,
      smul_eq_mul] at hφ
    simpa [S, mul_comm] using hφ
  have h1 : ∑ k, S k * S k = 0 := by
    have := hlin (∑ r, a r • rowVectors b c T r)
    simp only [h, map_zero, Finsupp.coe_zero, Pi.zero_apply, mul_zero, Finset.sum_const_zero,
      hrepr] at this
    exact this.symm
  have h2 := (Finset.sum_eq_zero_iff_of_nonneg fun k _ => mul_self_nonneg (S k)).1 h1
  funext r
  obtain ⟨v, hv⟩ := hT (c r)
  have h4 := hlin v
  rw [hv, Basis.repr_self, Finset.sum_eq_zero (f := fun k => b.repr v k * S k) fun k hk => by
    rw [mul_self_eq_zero.1 (h2 k hk), mul_zero]] at h4
  simpa [Finsupp.single_apply] using h4

/-- A form with the first block of vectors fixed, as an alternating form in the second. -/
def completionForm {ι κ : Type*} (f : E [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) (N : ι → E) :
    E [⋀^κ]→ₗ[ℝ] ℝ :=
  { MultilinearMap.currySum f.toMultilinearMap N with
    map_eq_zero_of_eq' := fun _ _ _ h hne =>
      f.map_eq_zero_of_eq _ (i := Sum.inr _) (j := Sum.inr _) h fun e =>
        hne (Sum.inr_injective e) }

omit [FiniteDimensional ℝ E] in
/-- The value of a completed form. -/
theorem completionForm_apply {ι κ : Type*} (f : E [⋀^(ι ⊕ κ)]→ₗ[ℝ] ℝ) (N : ι → E) (v : κ → E) :
    completionForm f N v = f (Sum.elim N v) :=
  rfl

/-- **A submersive level set is orientable**: it has an orientation for the charts of its slice
atlas. -/
theorem nonempty_orientation (h : IsSubmersiveLevelSet S G)
    (hE : finrank ℝ E = n + finrank ℝ F) :
    letI := h.chartedSpace hE
    ∀ [IsManifold (𝓡 n) 1 S], Nonempty (Orientation (𝓡 n) S) := by
  classical
  let _ := h.chartedSpace hE
  intro _
  set ι : S → E := Subtype.val with hι
  have hsm : ContMDiff (𝓡 n) 𝓘(ℝ, E) ∞ ι := h.contMDiff_val hE
  have hinj : ∀ x, Function.Injective (mfderiv (𝓡 n) 𝓘(ℝ, E) ι x) := h.injective_mfderiv_val hE
  let L : ∀ x : S, EuclideanSpace ℝ (Fin n) →L[ℝ] E := fun x => mvfderiv (𝓡 n) ι x
  let c : Basis (Fin (finrank ℝ F)) ℝ F := finBasis ℝ F
  let e : Fin (finrank ℝ E) ≃ Fin (finrank ℝ F) ⊕ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) :=
    (finCongr (by rw [hE, finrank_euclideanSpace_fin, add_comm])).trans finSumFinEquiv.symm
  let b : Basis (Fin (finrank ℝ F) ⊕ Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ E :=
    (finBasis ℝ E).reindex e
  let N : S → Fin (finrank ℝ F) → E := fun x => rowVectors b c (fderiv ℝ G x)
  let Ω : ∀ x : S, TangentSpace (𝓡 n) x
      [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ := fun x =>
    (completionForm b.det (N x)).compLinearMap (L x).toLinearMap
  have hker : ∀ (x : S) v, fderiv ℝ G x (L x v) = 0 := fun x v => by
    have hconst : G ∘ ι = fun _ => (0 : F) := funext fun y => (h.mem_iff _).1 y.2
    have hG : MDifferentiableAt 𝓘(ℝ, E) 𝓘(ℝ, F) G (ι x) :=
      ((h.contDiff.differentiable (by simp)) _).mdifferentiableAt
    have h1 := mfderiv_comp x hG ((hsm x).mdifferentiableAt (by simp))
    rw [hconst, mfderiv_const, mfderiv_eq_fderiv] at h1
    exact (congrArg (fun T : TangentSpace (𝓡 n) x →L[ℝ] F => T v) h1).symm
  have hΩ : ∀ x, Ω x ≠ 0 := by
    intro x h0
    let bT : Basis (Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))) ℝ (EuclideanSpace ℝ (Fin n)) :=
      finBasis ℝ _
    have h1 : b.det (Sum.elim (N x) fun i => L x (bT i)) = 0 := by
      have := congrArg (fun f : TangentSpace (𝓡 n) x
        [⋀^Fin (finrank ℝ (EuclideanSpace ℝ (Fin n)))]→ₗ[ℝ] ℝ => f bT) h0
      exact ((completionForm_apply b.det (N x) fun i => L x (bT i)).symm.trans this :)
    have hli : LinearIndependent ℝ (Sum.elim (N x) fun i => L x (bT i)) := by
      refine Fintype.linearIndependent_iff.2 fun a ha => ?_
      rw [Fintype.sum_sum_type] at ha
      simp only [Sum.elim_inl, Sum.elim_inr] at ha
      have h2 : fderiv ℝ G x (∑ i, a (Sum.inr i) • L x (bT i)) = 0 := by
        simp [map_sum, hker x]
      have h3 : fderiv ℝ G x (∑ r, a (Sum.inl r) • N x r) = 0 := by
        have := congrArg (fderiv ℝ G x) ha
        rwa [map_add, h2, add_zero, map_zero] at this
      have h4 := eq_zero_of_map_rowVectors b c (h.surjective_fderiv x x.2) h3
      have h4' : ∀ r, a (Sum.inl r) = 0 := congrFun h4
      have h5 : L x (∑ i, a (Sum.inr i) • bT i) = L x 0 := by
        simpa [h4', map_sum] using ha
      have h6 := Fintype.linearIndependent_iff.1 bT.linearIndependent
        (fun i => a (Sum.inr i)) (hinj x h5)
      rintro (r | i)
      exacts [h4' r, h6 i]
    have hspan : Submodule.span ℝ (Set.range (Sum.elim (N x) fun i => L x (bT i))) = ⊤ :=
      hli.span_eq_top_of_card_eq_finrank' (by rw [finrank_eq_card_basis b])
    exact (b.is_basis_iff_det.1 ⟨hli, hspan⟩).ne_zero h1
  have hcont : ∀ (x₀ : S) (v : Fin (finrank ℝ (EuclideanSpace ℝ (Fin n))) →
      EuclideanSpace ℝ (Fin n)),
      ContinuousAt (fun x => Ω x fun i => tangentCoordChange (𝓡 n) x₀ x x (v i)) x₀ := by
    intro x₀ v
    have hL := continuousAt_mvfderiv_comp_tangentCoordChange ((hsm x₀).of_le (m := 1) (by simp))
    have hfam : ContinuousAt (fun x : S => (Sum.elim (N x) fun i =>
        L x (tangentCoordChange (𝓡 n) x₀ x x (v i)))) x₀ := by
      rw [continuousAt_pi]
      rintro (r | i)
      · exact ((continuous_rowVectors b c r).comp
          ((h.contDiff.continuous_fderiv (by simp)).comp continuous_subtype_val)).continuousAt
      · exact hL.clm_apply continuousAt_const
    exact (b.continuous_det.continuousAt.comp hfam).congr
      (Filter.Eventually.of_forall fun x => (completionForm_apply b.det (N x) _).symm)
  exact ⟨{ toFun := fun x => rayOfNeZero ℝ (Ω x) (hΩ x)
           locally_const := eventually_map_tangentCoordChange_rayOfNeZero Ω hΩ hcont }⟩

end IsSubmersiveLevelSet

end Manifold
