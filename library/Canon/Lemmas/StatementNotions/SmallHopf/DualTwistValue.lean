/-
The dual of the twist of the R-matrix on highest weight vectors.
-/
import Canon.Lemmas.Checks.ChainFactorization.TwistValue
import Canon.Lemmas.FurtherNotions.ModuliAlgebra.DualTwist

/-!
# The dual of the twist on highest weight vectors

The transposes of the twist `θ` of the R-matrix are the components of an automorphism of the
identity functor of `Rep_q(G)` at the dual objects.  On highest weight vectors of degree `λ` it is
`q^(-B (λ, λ + 2ρ))`, for every `q`.

* `StatementNotions.SmallHopf.dualTwist_apply`
-/

open CategoryTheory MonoidalCategory TensorProduct TensorCat QuantumGroup ChainFactorization
open FurtherTheory.CharacterVariety Checks.TwistValue

noncomputable section

namespace StatementNotions.SmallHopf

variable {I : Type} [Fintype I] {Λ : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} (D : RibbonDatum G ℂ q)

/-- The R-matrix on a homogeneous vector and a highest weight vector. -/
theorem rMatrix_tmul_of_forall_E_eq_zero (V W : FreeLusztigRep G ℂ q) {x y : Λ} {v : V.obj.V}
    {w : W.obj.V} (hv : v ∈ V.obj.weight x) (hw : w ∈ W.obj.weight y)
    (hE : ∀ i n, n ≠ 0 → W.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) w = 0) :
    rMatrix D V W (v ⊗ₜ[ℂ] w) = (((D.bicharacter x y)⁻¹ : ℂˣ) : ℂ) • (v ⊗ₜ[ℂ] w) := by
  classical
  rw [rMatrix, Module.End.mul_apply, diagonalOperator_tmul _ V W hv hw, map_smul,
    quasiOperator_eq_conj, LinearEquiv.conjAlgEquiv_apply_apply, TensorProduct.comm_symm,
    TensorProduct.comm_tmul, FreeLusztigRep.finsum_flipAction_apply W V isQuasiRMatrix_quasiFamily,
    LusztigRep.finsum_flipAction_tmul_of_forall_E_eq_zero W.obj V.obj isQuasiRMatrix_quasiFamily
      hw hv hE, TensorProduct.comm_tmul]

/-- The twist before a linear form of degree `x` that is killed by the raising operators. -/
theorem apply_braidTwist_of_forall_E_eq_zero (X : FreeLusztigRep G ℂ q) {x : Λ}
    {f : Module.Dual ℂ X.obj.V} (hf : f ∈ X.obj.dualWeight x)
    (hE : ∀ i n, n ≠ 0 → X.obj.dual.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) f = 0)
    (u : X.obj.V) : f (((braidTwist D).hom.app X).hom.1 u) =
      (((D.bicharacter x (x + G.twoRho))⁻¹ : ℂˣ) : ℂ) * f u := by
  have : Module.Finite ℂ X.obj.V := X.property.1
  have : Module.Free ℂ X.obj.V := X.property.2
  obtain ⟨t, ht⟩ : ∃ t : X.obj ⟶ X.obj, t = ((braidTwist D).hom.app X).hom := ⟨_, rfl⟩
  suffices h : f ∘ₗ t.1 = (((D.bicharacter x (x + G.twoRho))⁻¹ : ℂˣ) : ℂ) • f from
    ht ▸ LinearMap.congr_fun h u
  refine X.obj.linearMap_ext fun y w hw => ?_
  have hw' : t.1 w ∈ X.obj.weight y := t.2.2 y w hw
  rw [LinearMap.comp_apply, LinearMap.smul_apply, smul_eq_mul]
  by_cases hy : y = -x
  · subst hy
    have h1 : f (drinfeldOperator D X (t.1 w)) = ((D.bicharacter x x : ℂˣ) : ℂ) * f (t.1 w) := by
      refine (Module.apply_evalEquiv_symm_apply ℂ X.obj.V f _).trans ?_
      have h := rMatrix_tmul_of_forall_E_eq_zero D X
        ⟨X.obj.dual, Module.dual_finite, Module.dual_free⟩ hw' hf hE
      refine (congrArg (contractLeft ℂ X.obj.V ∘ₗ
        (TensorProduct.comm ℂ X.obj.V _).toLinearMap) h).trans ((map_smul _ _ _).trans ?_)
      rw [(isBraidingForm_bicharacter D).neg_left, inv_inv]
      rfl
    have h2 := drinfeldOperator_braidTwist D X hw
    rw [← ht] at h2
    rw [h2, map_smul, smul_eq_mul, (isBraidingForm_bicharacter D).neg_left] at h1
    rw [(isBraidingForm_bicharacter D).add_right, mul_inv, Units.val_mul, mul_assoc, h1,
      ← mul_assoc, Units.inv_mul, one_mul]
  · rw [hf y hy _ hw', hf y hy _ hw, mul_zero]

/-- **The dual of the twist on highest weight vectors.** -/
theorem dualTwist_apply {t : 𝟭 (FreeLusztigRep G ℂ q) ≅ 𝟭 (FreeLusztigRep G ℂ q)}
    (ht : ∀ X : FreeLusztigRep G ℂ q,
      t.hom.app (Xᘁ) = rightAdjointMate (show X ⟶ X from (braidTwist D).hom.app X))
    (V : FreeLusztigRep G ℂ q) {x : Λ} {v : V.obj.V} (hv : v ∈ V.obj.weight x)
    (hE : ∀ i n, n ≠ 0 → V.obj.ρ (RestrictedUq.E G.latticeDatum ℂ q i n) v = 0) :
    (t.hom.app V).hom.1 v = (((D.bicharacter x (x + G.twoRho))⁻¹ : ℂˣ) : ℂ) • v := by
  let _ := braided (isRMatrixFamily_rFamily D)
  obtain ⟨X, ⟨i⟩⟩ : ∃ X : FreeLusztigRep G ℂ q, Nonempty ((Xᘁ : FreeLusztigRep G ℂ q) ≅ V) :=
    ⟨((rightDualOpFunctor _ ⋙ unmopFunctor _).objPreimage V).unop,
      ⟨(rightDualOpFunctor _ ⋙ unmopFunctor _).objObjPreimageIso V⟩⟩
  have hi : i.hom.hom.1 (i.inv.hom.1 v) = v :=
    congrArg (fun f : V ⟶ V => f.hom.1 v) i.inv_hom_id
  have hn : (t.hom.app V).hom.1 (i.hom.hom.1 (i.inv.hom.1 v)) =
      i.hom.hom.1 ((t.hom.app (Xᘁ)).hom.1 (i.inv.hom.1 v)) :=
    congrArg (fun f : (Xᘁ : FreeLusztigRep G ℂ q) ⟶ V => f.hom.1 (i.inv.hom.1 v))
      (t.hom.naturality i.hom)
  have h : (t.hom.app (Xᘁ)).hom.1 (i.inv.hom.1 v) =
      (((D.bicharacter x (x + G.twoRho))⁻¹ : ℂˣ) : ℂ) • i.inv.hom.1 v := by
    rw [ht]
    refine LinearMap.ext fun u => (FreeLusztigRep.rightAdjointMate_apply _ _ u).trans ?_
    refine apply_braidTwist_of_forall_E_eq_zero D X (i.inv.hom.2.2 x v hv) (fun j n hn => ?_) u
    exact (LinearMap.congr_fun (i.inv.hom.2.1 (RestrictedUq.E G.latticeDatum ℂ q j n))
      v).symm.trans ((congrArg i.inv.hom.1 (hE j n hn)).trans (map_zero _))
  rw [← hi, hn, h, map_smul]

end StatementNotions.SmallHopf
