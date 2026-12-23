/-
Associated bundles on a divisor are vector bundles over the parameters.
-/
import Canon.Lemmas.ClassicalLanglands.BunG.Frames.RowsBaseChange
import Canon.Lemmas.ClassicalLanglands.Picard.TwoChart.Bundle
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Atiyah.Evaluation

/-!
# Associated bundles on a divisor and change of parameters

The sections of an associated bundle over a constant finite closed subscheme of a chart are finite
projective over the parameters and commute with change of the parameters.

* `SatakeTheory.CoarseFunctor.EvalModule.finite_projective`: they are a vector bundle.
* `SatakeTheory.CoarseFunctor.EvalModule.exists_baseChangeEquiv`: change of parameters.
-/

noncomputable section

open TensorProduct
open HopfAlgebra (AffineTorsor)

universe u

namespace SatakeTheory.CoarseFunctor

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H] {n : ℕ} {R R' A : Type u}
  [CommRing R] [Algebra k R] [CommRing R'] [Algebra k R'] [CommRing A] [Algebra k A]

/-- The functions on a constant finite closed subscheme of a chart are finite free over the
parameters. -/
theorem finite_free_quotient_constIdeal (I : Ideal A) [Module.Finite k (A ⧸ I)] :
    Module.Finite R ((R ⊗[k] A) ⧸ constIdeal k R I) ∧
      Module.Free R ((R ⊗[k] A) ⧸ constIdeal k R I) := by
  let φ : R ⊗[k] A →ₐ[R] R ⊗[k] (A ⧸ I) :=
    Algebra.TensorProduct.map (AlgHom.id R R) (Ideal.Quotient.mkₐ k I)
  have hφ : Function.Surjective φ :=
    LinearMap.lTensor_surjective R (Ideal.Quotient.mkₐ_surjective k I)
  have hker : RingHom.ker φ = constIdeal k R I :=
    (Algebra.TensorProduct.lTensor_ker (A := R) (Ideal.Quotient.mkₐ k I)
      (Ideal.Quotient.mkₐ_surjective k I)).trans (congrArg _ (Ideal.Quotient.mkₐ_ker k I))
  let e : ((R ⊗[k] A) ⧸ constIdeal k R I) ≃ₐ[R] R ⊗[k] (A ⧸ I) :=
    (Ideal.quotientEquivAlgOfEq R hker.symm).trans (Ideal.quotientKerAlgEquivOfSurjective hφ)
  exact ⟨Module.Finite.equiv e.symm.toLinearEquiv, Module.Free.of_equiv e.symm.toLinearEquiv⟩

namespace EvalModule

/-- The sections over a constant finite closed subscheme are finite projective over the
parameters. -/
theorem finite_projective (P : AffineTorsor k H (R ⊗[k] A)) {c : Fin n → Fin n → H}
    (hc : FDComod.IsComatrix (k := k) c) (I : Ideal A) [Module.Finite k (A ⧸ I)] :
    Module.Finite R (EvalModule P c I) ∧ Module.Projective R (EvalModule P c I) := by
  have : Module.Finite (R ⊗[k] A) (P.rows c) := P.isTorsor.finite_equivariantRows hc
  have : Module.Projective (R ⊗[k] A) (P.rows c) := P.isTorsor.projective_equivariantRows hc
  let B := (R ⊗[k] A) ⧸ constIdeal k R I
  obtain ⟨_, _⟩ := finite_free_quotient_constIdeal (k := k) (R := R) I
  let e : B ⊗[R ⊗[k] A] P.rows c ≃ₗ[R ⊗[k] A] EvalModule P c I :=
    quotTensorEquivQuotSMul (P.rows c) (constIdeal k R I)
  have : Module.Finite R (B ⊗[R ⊗[k] A] P.rows c) := Module.Finite.trans B _
  have : Module.Projective R (B ⊗[R ⊗[k] A] P.rows c) :=
    ClassicalLanglands.Picard.projective_trans (B := B)
  exact ⟨Module.Finite.equiv (e.restrictScalars R),
    Module.Projective.of_equiv (e.restrictScalars R)⟩

attribute [local instance] AffineTorsor.rowsModule

/-- The sections over a constant closed subscheme commute with change of parameters. -/
theorem exists_baseChangeEquiv [Algebra R R'] [IsScalarTower k R R']
    {P : AffineTorsor k H (R ⊗[k] A)} {P' : AffineTorsor k H (R' ⊗[k] A)}
    (g : AffineTorsor.Hom
      (Algebra.TensorProduct.map (IsScalarTower.toAlgHom k R R') (AlgHom.id k A)) P P')
    {c : Fin n → Fin n → H} (hc : FDComod.IsComatrix (k := k) c) (I : Ideal A) :
    ∃ e : R' ⊗[R] EvalModule P c I ≃ₗ[R'] EvalModule P' c I,
      ∀ s x, e (s ⊗ₜ x) = s • map g x := by
  obtain ⟨e, he⟩ := g.exists_rowsEquiv hc
  have := P.isScalarTower_rows (c := c)
  have := P'.isScalarTower_rows (c := c)
  let m : P.rows c →ₗ[R] EvalModule P c I := (mk P c I).restrictScalars R
  let m' : P'.rows c →ₗ[R'] EvalModule P' c I := (mk P' c I).restrictScalars R'
  let μ : EvalModule P c I →ₗ[R] EvalModule P' c I :=
    { toFun := map g
      map_add' := map_add _
      map_smul' := fun r x ↦ (map g).map_smulₛₗ r x }
  let φ : R' ⊗[R] EvalModule P c I →ₗ[R'] EvalModule P' c I := μ.liftBaseChange R'
  have hφ : ∀ w, φ (m.baseChange R' w) = m' (e w) := fun w ↦ by
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul s v =>
      rw [he]
      exact ((mk P' c I).map_smul (s ⊗ₜ 1) (g.mapRows v)).symm
  have key : ∀ a ∈ I, ∀ y, m.baseChange R' (e.symm (((1 : R') ⊗ₜ[k] a) • y)) = 0 := fun a ha y ↦ by
    obtain ⟨w, rfl⟩ := e.surjective y
    induction w using TensorProduct.induction_on with
    | zero => simp
    | add x y hx hy => simp only [map_add, smul_add, hx, hy, add_zero]
    | tmul s v =>
      have h₁ : ((1 : R') ⊗ₜ[k] a) • e (s ⊗ₜ v) = e (s ⊗ₜ (((1 : R) ⊗ₜ[k] a) • v)) := by
        rw [he, he, g.mapRows_smul, smul_comm]
        simp
      have h₂ : m (((1 : R) ⊗ₜ[k] a) • v) = 0 := (mk_eq_zero P c I).2
        (Submodule.smul_mem_smul (Ideal.mem_map_of_mem _ ha) trivial)
      rw [h₁, e.symm_apply_apply, LinearMap.baseChange_tmul, h₂, tmul_zero]
  have hI : ∀ y ∈ constIdeal k R' I • (⊤ : Submodule (R' ⊗[k] A) (P'.rows c)),
      m.baseChange R' (e.symm y) = 0 := fun y hy ↦ by
    induction hy using Submodule.smul_induction_on' with
    | add x _ y _ hx hy => rw [map_add, map_add, hx, hy, add_zero]
    | smul b hb v _ =>
      revert v
      induction hb using Submodule.span_induction with
      | mem x hx =>
        obtain ⟨a, ha, rfl⟩ := hx
        exact fun v _ ↦ key a ha v
      | zero => simp
      | add x y _ _ hx hy =>
        exact fun v hv ↦ by rw [add_smul, map_add, map_add, hx v hv, hy v hv, add_zero]
      | smul b x _ hx => exact fun v _ ↦ by rw [smul_assoc, smul_comm]; exact hx _ trivial
  refine ⟨LinearEquiv.ofBijective φ ⟨(injective_iff_map_eq_zero φ).2 fun z hz ↦ ?_, fun y ↦ ?_⟩,
    fun s x ↦ rfl⟩
  · obtain ⟨w, rfl⟩ := LinearMap.lTensor_surjective R'
      (show Function.Surjective m from mk_surjective P c I) z
    have h := hI (e w) ((mk_eq_zero P' c I).1 ((hφ w).symm.trans hz))
    rwa [e.symm_apply_apply] at h
  · obtain ⟨v, rfl⟩ := mk_surjective P' c I y
    exact ⟨m.baseChange R' (e.symm v), (hφ _).trans (congrArg m' (e.apply_symm_apply v))⟩

end EvalModule

end SatakeTheory.CoarseFunctor
