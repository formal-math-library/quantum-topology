/-
The dictionary between a compact Lie group and its image under a faithful representation.
-/
import Canon.Lemmas.Goldman.LieGroup.Velocity
import Canon.Lemmas.Lie.FaithfulRepresentation
import Canon.Lemmas.Lie.RepresentationDifferential
import Canon.Lemmas.WittenVolume.Relator
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# Compact Lie groups as groups of matrices

A faithful representation `φ` of a compact Lie group carries the Lie algebra onto that of the
image by `LieGroup.repDeriv φ`.  Right logarithmic derivatives and velocities become right
derivatives of matrices, the adjoint action becomes conjugation, and a map into the group is
smooth as soon as it is smooth read in matrices.

## Main results

* `WittenVolume.hasFDerivAt_repComp`: derivatives.
* `WittenVolume.contMDiffAt_of_contDiffAt_repComp`: smoothness is detected in the matrices.
* `WittenVolume.exists_basis_repDeriv`, `WittenVolume.adMatrix_eq_toMatrix`: coordinates.
* `WittenVolume.exists_unitary_dictionary`: orthonormal coordinates for an invariant inner
  product, in which the adjoint matrices are orthogonal.
-/

open Filter Function Matrix LieGroup LieGroup.ChartCalculus
open scoped Manifold ContDiff Topology

noncomputable section

namespace WittenVolume

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {G : Type*} [TopologicalSpace G] [CompactSpace G] [T2Space G] [ChartedSpace E G] [Group G]
  [LieGroup 𝓘(ℝ, E) ∞ G]
  {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
  {φ : G →* A} (hφ : Continuous φ)

include hφ in
/-- The derivative of a map read in the algebra is the right logarithmic derivative. -/
theorem hasFDerivAt_repComp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] {y : P → G}
    {q : P} (hy : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y q) :
    HasFDerivAt (fun r => φ (y r))
      ((ContinuousLinearMap.mul ℝ A).flip (φ (y q)) ∘L repDeriv φ ∘L
        rightLogDeriv 𝓘(ℝ, E) y q) q :=
  hasFDerivAt_rep_comp_right hφ hy

include hφ in
/-- The differential intertwines the adjoint representation with conjugation. -/
theorem repDeriv_adRepresentation (p : G) (v : E) :
    repDeriv φ (@id E (adRepresentation 𝓘(ℝ, E) G p v)) = φ p * repDeriv φ v * φ p⁻¹ := by
  exact (congrArg (fun w : E => repDeriv φ w) (Goldman.adRepresentation_apply (E := E) p v)).trans
    (repDeriv_chartAd hφ p v)

variable (hinj : Injective φ)

include hφ hinj in
/-- A map into the group is smooth at a point as soon as it is smooth read in the algebra. -/
theorem contMDiffAt_of_contDiffAt_repComp {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    {y : P → G} {q : P} (hy : ContDiffAt ℝ ∞ (fun r => φ (y r)) q) :
    ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞ y q := by
  have : IsTopologicalGroup G := topologicalGroup_of_lieGroup 𝓘(ℝ, E) ∞
  have : CompleteSpace A := FiniteDimensional.complete ℝ A
  obtain ⟨L, hL⟩ := (repDeriv (E := E) φ).toLinearMap.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.2 (repDeriv_injective hφ hinj))
  let Lc : A →L[ℝ] E := LinearMap.toContinuousLinearMap L
  let F : E → E := fun a => Lc (φ (param 𝓘(ℝ, E) G a))
  have hF : ContDiffAt ℝ ∞ F (origin 𝓘(ℝ, E) G) :=
    Lc.contDiff.contDiffAt.comp _ ((contDiffOn_rep_param (E := E) hφ).contDiffAt
      ((isOpen_extChartAt_target 1).mem_nhds (mem_extChartAt_target 1)))
  have hFd : HasFDerivAt F ((ContinuousLinearEquiv.refl ℝ E : E ≃L[ℝ] E) : E →L[ℝ] E)
      (origin 𝓘(ℝ, E) G) := by
    refine (Lc.hasFDerivAt.comp _ (hasFDerivAt_rep_param hφ)).congr_fderiv
      (ContinuousLinearMap.ext fun v => ?_)
    exact LinearMap.congr_fun hL v
  have hyc : ContinuousAt y q :=
    (hφ.isClosedEmbedding hinj).isEmbedding.isInducing.continuousAt_iff.2 hy.continuousAt
  set z : P → G := fun r => (y q)⁻¹ * y r
  have hzc : Tendsto z (𝓝 q) (𝓝 1) := by
    simpa [z, ContinuousAt, Function.comp_def] using
      (continuous_const_mul (y q)⁻¹).continuousAt.comp hyc
  have hz : ContDiffAt ℝ ∞ (fun r => Lc (φ (z r))) q := by
    refine (Lc.contDiff.contDiffAt.comp q
      ((contDiffAt_const (c := φ (y q)⁻¹)).mul hy)).congr_of_eventuallyEq
        (Eventually.of_forall fun r => ?_)
    simp [z]
  let hloc := hF.hasStrictFDerivAt' hFd (by simp)
  have hev : (fun r => chart 𝓘(ℝ, E) G (z r)) =ᶠ[𝓝 q] fun r =>
      hF.localInverse hFd (by simp) (Lc (φ (z r))) := by
    have h1 := hzc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))
    have h2 := ((continuousAt_extChartAt (I := 𝓘(ℝ, E)) (1 : G)).tendsto.comp hzc).eventually
      hloc.eventually_left_inverse
    filter_upwards [h1, h2] with r hr hr'
    refine hr'.symm.trans ?_
    simp only [F, Function.comp_apply]
    rw [show param 𝓘(ℝ, E) G (extChartAt 𝓘(ℝ, E) (1 : G) (z r)) = z r from
      (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hr]
    rfl
  have hc : ContDiffAt ℝ ∞ (fun r => chart 𝓘(ℝ, E) G (z r)) q := by
    refine (ContDiffAt.comp q ?_ hz).congr_of_eventuallyEq hev
    convert hF.to_localInverse hFd (by simp) using 1
    all_goals first
      | rfl
      | (simp only [F, z, inv_mul_cancel, param_origin])
  have hpar : ContMDiffAt 𝓘(ℝ, P) 𝓘(ℝ, E) ∞
      (fun r => y q * param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (z r))) q := by
    refine contMDiffAt_const.mul (ContMDiffAt.comp q ?_ hc.contMDiffAt)
    refine contMDiffAt_param 𝓘(ℝ, E) ?_
    simp only [z, inv_mul_cancel]
    exact mem_extChartAt_target 1
  refine hpar.congr_of_eventuallyEq ?_
  filter_upwards [hzc.eventually (extChartAt_source_mem_nhds (I := 𝓘(ℝ, E)) (1 : G))] with r hr
  rw [show param 𝓘(ℝ, E) G (chart 𝓘(ℝ, E) G (z r)) = z r from
    (extChartAt 𝓘(ℝ, E) (1 : G)).left_inv hr, mul_inv_cancel_left]

variable {𝔤 : Submodule ℝ A} (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange φ))
  {ν : Type*} [Fintype ν]

include hφ hinj h𝔤 in
/-- A basis of the Lie algebra of the group gives one of the Lie algebra of the image. -/
theorem exists_basis_repDeriv (b : Module.Basis ν ℝ E) :
    ∃ bs : Module.Basis ν ℝ 𝔤,
      ∀ w, ofCoordCLM bs w = repDeriv φ (b.equivFun.symm w) := by
  have hr := range_repDeriv (E := E) hφ hinj
  have hmem : ∀ v : E, (repDeriv φ).toLinearMap v ∈ 𝔤 := fun v =>
    (h𝔤 _).2 (hr ▸ Set.mem_range_self v)
  let Φ : E ≃ₗ[ℝ] 𝔤 := LinearEquiv.ofBijective ((repDeriv φ).toLinearMap.codRestrict 𝔤 hmem)
    ⟨fun v v' h => repDeriv_injective hφ hinj (congrArg Subtype.val h), fun X => by
      obtain ⟨v, hv⟩ := hr.ge ((h𝔤 _).1 X.2)
      exact ⟨v, Subtype.ext hv⟩⟩
  refine ⟨b.map Φ, fun w => ?_⟩
  show (((b.map Φ).equivFun.symm w : 𝔤) : A) = _
  rw [Module.Basis.equivFun_symm_apply, Module.Basis.equivFun_symm_apply]
  simp [Φ, map_sum]
  rfl

variable [DecidableEq ν] [CompleteSpace A] {b : Module.Basis ν ℝ E} {bs : Module.Basis ν ℝ 𝔤}

include hφ hinj in
/-- In such coordinates the adjoint matrix of the image is that of the adjoint representation. -/
theorem adMatrix_eq_toMatrix (hbs : ∀ w, ofCoordCLM bs w = repDeriv φ (b.equivFun.symm w))
    (p : G) :
    adMatrix h𝔤 bs p = LinearMap.toMatrix b b (adRepresentation 𝓘(ℝ, E) G p : E →ₗ[ℝ] E) := by
  refine Matrix.ext_iff_mulVec.2 fun w => b.equivFun.symm.injective (repDeriv_injective hφ hinj ?_)
  rw [← hbs, ← conjCLM_ofCoord, conjCLM_apply, hbs, ← repDeriv_adRepresentation hφ]
  congr 1
  refine (b.equivFun.symm_apply_eq.2 ?_).symm
  conv_lhs => rw [← b.equivFun.apply_symm_apply w]
  exact LinearMap.toMatrix_mulVec_repr b b _ _

variable {G₁ : Type*} [TopologicalSpace G₁] [CompactSpace G₁] [T2Space G₁] [ChartedSpace E G₁]
  [Group G₁] [LieGroup 𝓘(ℝ, E) ∞ G₁]

open scoped Matrix.Norms.L2Operator in
/-- **The dictionary.**  A compact Lie group with an invariant inner product on its Lie algebra and
an orthonormal family of full size is a group of unitary matrices, with a basis of the Lie algebra
of that group which corresponds to the family; in it the adjoint matrices are orthogonal. -/
theorem exists_unitary_dictionary (B : LinearMap.BilinForm ℝ (GroupLieAlgebra 𝓘(ℝ, E) G₁))
    (hinv : ∀ (h : G₁) X Y, B (adRepresentation 𝓘(ℝ, E) G₁ h X)
      (adRepresentation 𝓘(ℝ, E) G₁ h Y) = B X Y)
    (e : Fin (Module.finrank ℝ E) → GroupLieAlgebra 𝓘(ℝ, E) G₁)
    (he : ∀ i j, B (e i) (e j) = if i = j then 1 else 0) :
    ∃ (n : ℕ) (ι : G₁ →* Matrix (Fin n) (Fin n) ℂ), Continuous ι ∧ Injective ι ∧
      (∀ p, ι p ∈ unitaryGroup (Fin n) ℂ) ∧
      ∃ (𝔤 : Submodule ℝ (Matrix (Fin n) (Fin n) ℂ))
        (h𝔤 : ∀ X, X ∈ 𝔤 ↔ X ∈ Gauge.lieAlgebra (MonoidHom.mrange ι))
        (b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E)
        (bs : Module.Basis (Fin (Module.finrank ℝ E)) ℝ 𝔤),
        (∀ i, b i = @id E (e i)) ∧
        (∀ w, ofCoordCLM bs w = repDeriv ι (b.equivFun.symm w)) ∧
        (∀ v v' : E, B v v' = ∑ i, b.repr v i * b.repr v' i) ∧
        ∀ p, adMatrix h𝔤 bs p * (adMatrix h𝔤 bs p)ᵀ = 1 := by
  obtain ⟨n, ι, hι, hinj, hu⟩ := exists_injective_unitary_representation E G₁
  obtain ⟨𝔤, h𝔤⟩ := Gauge.exists_submodule_lieAlgebra (G := MonoidHom.mrange ι)
    (isCompact_range hι).isClosed
  let B' : LinearMap.BilinForm ℝ E := B
  let e' : Fin (Module.finrank ℝ E) → E := e
  have he' : ∀ i j, B' (e' i) (e' j) = if i = j then 1 else 0 := he
  have hli : LinearIndependent ℝ e' := by
    rw [Fintype.linearIndependent_iff]
    intro c hc i
    simpa [he', map_sum] using congrArg (fun v => B' v (e' i)) hc
  have hspan : ⊤ ≤ Submodule.span ℝ (Set.range e') :=
    (hli.span_eq_top_of_card_eq_finrank' (Fintype.card_fin _)).ge
  obtain ⟨b, hb⟩ : ∃ b : Module.Basis (Fin (Module.finrank ℝ E)) ℝ E, ⇑b = e' :=
    ⟨Module.Basis.mk hli hspan, Module.Basis.coe_mk hli hspan⟩
  obtain ⟨bs, hbs⟩ := exists_basis_repDeriv hι hinj h𝔤 b
  have hB : ∀ v v' : E, B' v v' = ∑ i, b.repr v i * b.repr v' i := fun v v' => by
    conv_lhs => rw [← b.sum_repr v, ← b.sum_repr v']
    simp [hb, he', map_sum, mul_comm]
  refine ⟨n, ι, hι, hinj, hu, 𝔤, h𝔤, b, bs, fun i => congrFun hb i, hbs, hB, fun p => ?_⟩
  refine mul_eq_one_comm.1 (Matrix.ext fun i j => ?_)
  let a : E →ₗ[ℝ] E := adRepresentation 𝓘(ℝ, E) G₁ p
  have ha : ∀ v v', B' (a v) (a v') = B' v v' := hinv p
  have h1 := ha (b i) (b j)
  rw [hB, hB] at h1
  simp only [Module.Basis.repr_self, Finsupp.single_apply] at h1
  have hent : ∀ k l, adMatrix h𝔤 bs p k l = b.repr (a (b l)) k := fun k l => by
    rw [adMatrix_eq_toMatrix hι hinj h𝔤 hbs p]
    exact LinearMap.toMatrix_apply b b a k l
  simp only [Matrix.mul_apply, Matrix.transpose_apply, hent, Matrix.one_apply]
  simpa using h1

end WittenVolume
