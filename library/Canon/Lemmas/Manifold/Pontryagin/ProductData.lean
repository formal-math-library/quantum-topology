/-
Tangent data that do not change along one direction have Pontryagin form zero.
-/
import Canon.Lemmas.Manifold.Pontryagin.BundleData

/-!
# Tangent data constant in one direction

The Pontryagin form of tangent data is pulled back by the family of projections.  On a manifold of
dimension four it vanishes where the derivative of this family has a kernel, so on a product where
the data do not depend on the first factor.

## Main results

* `Manifold.TangentData.form_eq_zero_of_mfderiv_apply_eq_zero`: the derivative has a kernel.
* `Manifold.TangentData.form_eq_zero_of_prod`: products.
-/

open scoped Manifold ContDiff Topology
open Filter Module

namespace Manifold.TangentData

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]

/-- The form vanishes where the derivative of the projections has a kernel. -/
theorem form_eq_zero_of_mfderiv_apply_eq_zero (D : TangentData I M F) (hE : finrank ℝ E = 4) {x : M}
    {u : TangentSpace I x} (hu : u ≠ 0)
    (h : mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x u = 0) : D.form x = 0 := by
  let L : E →ₗ[ℝ] F →L[ℝ] F := (mfderiv I 𝓘(ℝ, F →L[ℝ] F) D.projector x).toLinearMap
  ext v
  show -(1 / (8 * Real.pi ^ 2)) * idemForm (clmTrace F) (D.projector x) (fun i => L (v i)) = 0
  have hv : ¬ LinearIndependent ℝ fun i => L (v i) := fun hv => by
    have h1 : LinearIndependent ℝ fun i => L.rangeRestrict (v i) :=
      LinearIndependent.of_comp (LinearMap.range L).subtype hv
    have h2 := h1.fintype_card_le_finrank
    have h3 := L.finrank_range_add_finrank_ker
    have h4 : LinearMap.ker L ≠ ⊥ := (Submodule.ne_bot_iff _).2 ⟨u, h, hu⟩
    have h5 := Submodule.finrank_eq_zero.not.2 h4
    rw [Fintype.card_fin] at h2
    omega
  rw [show idemForm (clmTrace F) (D.projector x) (fun i => L (v i)) = 0 from
    (idemForm (clmTrace F) (D.projector x)).toAlternatingMap.map_linearDependent _ hv, mul_zero]

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]

/-- **On a product** the form vanishes where the data do not depend on the first factor. -/
theorem form_eq_zero_of_prod [Nontrivial E] (D : TangentData (I.prod J) (M × N) F)
    (hE : finrank ℝ (E × E') = 4) {q : M × N}
    (h : ∀ᶠ r in 𝓝 q, D.projector r = D.projector (q.1, r.2)) : D.form q = 0 := by
  obtain ⟨e, he⟩ := exists_ne (0 : E)
  refine D.form_eq_zero_of_mfderiv_apply_eq_zero hE (u := ((e, 0) : E × E'))
    (fun h0 => he (congrArg Prod.fst h0)) ?_
  have h1 : D.projector =ᶠ[𝓝 q] D.projector ∘ fun r => (q.1, r.2) := h
  have hs : MDifferentiableAt (I.prod J) (I.prod J) (fun r : M × N => (q.1, r.2)) q :=
    mdifferentiableAt_const.prodMk mdifferentiableAt_snd
  rw [h1.mfderiv_eq, mfderiv_comp q ((D.contMDiff_projector _).mdifferentiableAt (by simp)) hs]
  have h2 : mfderiv (I.prod J) (I.prod J) (fun r : M × N => (q.1, r.2)) q
      ((e, 0) : E × E') = 0 := by
    rw [mfderiv_prodMk mdifferentiableAt_const mdifferentiableAt_snd]
    refine Prod.ext ?_ ?_
    · show mfderiv (I.prod J) I (fun _ : M × N => q.1) q ((e, 0) : E × E') = 0
      rw [mfderiv_const]
      rfl
    · show mfderiv (I.prod J) J (fun r : M × N => r.2) q ((e, 0) : E × E') = 0
      rw [mfderiv_snd]
      rfl
  exact (congrArg (mfderiv (I.prod J) 𝓘(ℝ, F →L[ℝ] F) D.projector (q.1, q.2)) h2).trans (map_zero _)

end Manifold.TangentData
