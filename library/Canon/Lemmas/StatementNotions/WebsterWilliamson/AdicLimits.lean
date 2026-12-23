import Canon.StatementNotions.WebsterWilliamson.Coefficients
import Canon.StatementNotions.WebsterWilliamson.StrataSystem
import Mathlib.LinearAlgebra.TensorProduct.Quotient
import Mathlib.RingTheory.AdicCompletion.AsTensorProduct

/-!
# The limits of adic systems

The limit of the quotients of a module by the powers of `ℓ` is the module, if it is complete.
-/

open CategoryTheory Limits TensorProduct

noncomputable section

namespace WebsterWilliamson

open AdicCompletion in
/-- A finite module over a complete Noetherian ring is complete. -/
theorem isAdicComplete_of_finite {R M : Type} [CommRing R] [IsNoetherianRing R] (I : Ideal R)
    [IsAdicComplete I R] [AddCommGroup M] [Module R M] [Module.Finite R M] :
    IsAdicComplete I M := by
  let e : M ≃ₗ[R] AdicCompletion I R ⊗[R] M :=
    (TensorProduct.lid R M).symm ≪≫ₗ (AdicCompletion.ofLinearEquiv I R).rTensor M
  have h (x : M) : ofTensorProduct I M (e x) = of I M x := one_smul (AdicCompletion I R) _
  exact of_bijective_iff.1 ((funext h : ofTensorProduct I M ∘ e = of I M) ▸
    (ofTensorProduct_bijective_of_finite_of_isNoetherian I M).comp e.bijective)

/-- The finite modules over the ring of integers of a finite extension of the `ℓ`-adic numbers are
complete. -/
theorem isAdicComplete_integerRing {ℓ : ℕ} [Fact ℓ.Prime]
    (E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])) [FiniteDimensional ℚ_[ℓ] E] (V : Type)
    [AddCommGroup V] [Module (IntegerRing E) V] [Module.Finite (IntegerRing E) V] :
    IsAdicComplete (Ideal.span {(ℓ : IntegerRing E)}) V := by
  let : Module ℤ_[ℓ] V := .compHom V (algebraMap ℤ_[ℓ] (IntegerRing E))
  have : IsScalarTower ℤ_[ℓ] (IntegerRing E) V := .of_algebraMap_smul fun _ _ ↦ rfl
  have : Module.Finite ℤ_[ℓ] V := .trans (IntegerRing E) V
  have h := isAdicComplete_of_finite (IsLocalRing.maximalIdeal ℤ_[ℓ]) (M := V)
  rw [PadicInt.maximalIdeal_eq_span_p, ← IsAdicComplete.map_algebraMap_iff (S := IntegerRing E),
    Ideal.map_span, Set.image_singleton, map_natCast] at h
  exact h

variable {O : Type} [CommRing O] {ℓ : ℕ}

/-- The maps from a module to its quotients by the powers of `ℓ`. -/
def adicCone (V : ModuleCat.{0} O) : Cone ((Weil.adicSystem ℓ).obj V) where
  pt := V
  π := { app m := ModuleCat.ofHom (TensorProduct.mk O (O ⧸ Ideal.span {(ℓ : O)} ^ m.unop) V 1) }

theorem quotTensorEquivQuotSMul_adicSystem_map (V : ModuleCat.{0} O) {m m' : ℕ} (h : m ≤ m')
    (x : ((Weil.adicSystem ℓ).obj V).obj (.op m')) :
    quotTensorEquivQuotSMul V (Ideal.span {(ℓ : O)} ^ m)
      (((Weil.adicSystem ℓ).obj V).map (homOfLE h).op x) =
        Submodule.factorPow (Ideal.span {(ℓ : O)}) V h
          (quotTensorEquivQuotSMul V (Ideal.span {(ℓ : O)} ^ m') x) := by
  obtain ⟨v, rfl⟩ := ((quotTensorEquivQuotSMul V _).symm.surjective.comp
    (Submodule.mkQ_surjective (Ideal.span {(ℓ : O)} ^ m' • (⊤ : Submodule O V)))) x
  rfl

theorem factorPow_comp_adicSystem {V : ModuleCat.{0} O} (s : Cone ((Weil.adicSystem ℓ).obj V))
    {m m' : ℕ} (h : m ≤ m') : Submodule.factorPow (Ideal.span {(ℓ : O)}) V h ∘ₗ
      (quotTensorEquivQuotSMul V (Ideal.span {(ℓ : O)} ^ m')).toLinearMap ∘ₗ
        (s.π.app (.op m')).hom =
      (quotTensorEquivQuotSMul V (Ideal.span {(ℓ : O)} ^ m)).toLinearMap ∘ₗ
        (s.π.app (.op m)).hom :=
  LinearMap.ext fun x ↦ (quotTensorEquivQuotSMul_adicSystem_map V h (s.π.app (.op m') x)).symm.trans
    (congrArg _ (congr($(s.w (homOfLE h).op) x)))

/-- A complete module is the limit of its quotients by the powers of `ℓ`. -/
def isLimitAdicCone (V : ModuleCat.{0} O) [hV : IsAdicComplete (Ideal.span {(ℓ : O)}) V] :
    IsLimit (adicCone (ℓ := ℓ) V) where
  lift s := ModuleCat.ofHom (IsAdicComplete.lift (Ideal.span {(ℓ : O)}) _
    (factorPow_comp_adicSystem s))
  fac s m := by
    ext x
    refine (quotTensorEquivQuotSMul V _).injective ?_
    exact (quotTensorEquivQuotSMul_mk_one_tmul ..).trans
      (IsAdicComplete.mk_lift _ (factorPow_comp_adicSystem s) _ x)
  uniq s f hf := by
    let g : s.pt →ₗ[O] V := f.hom
    have hg : g = IsAdicComplete.lift _ _ (factorPow_comp_adicSystem s) :=
      IsAdicComplete.eq_lift _ _ fun m ↦ LinearMap.ext fun x ↦
        (quotTensorEquivQuotSMul_mk_one_tmul ..).symm.trans (congrArg _ congr($(hf (.op m)) x))
    exact ModuleCat.hom_ext hg

/-- A complete module is the limit of its quotients by the powers of `ℓ`. -/
def adicLimit (ℓ : ℕ) (V : ModuleCat.{0} O) [IsAdicComplete (Ideal.span {(ℓ : O)}) V] :
    V ≅ limit ((Weil.adicSystem ℓ).obj V) :=
  (isLimitAdicCone V).conePointUniqueUpToIso (limit.isLimit _)

theorem adicLimit_hom_comp_π (V : ModuleCat.{0} O) [IsAdicComplete (Ideal.span {(ℓ : O)}) V]
    (m : ℕᵒᵖ) : (adicLimit ℓ V).hom ≫ limit.π _ m = (adicCone V).π.app m :=
  (isLimitAdicCone V).conePointUniqueUpToIso_hom_comp (limit.isLimit _) m

theorem adicLimit_hom_comp_limMap {V W : ModuleCat.{0} O} [IsAdicComplete (Ideal.span {(ℓ : O)}) V]
    [IsAdicComplete (Ideal.span {(ℓ : O)}) W] (f : V ⟶ W) :
    (adicLimit ℓ V).hom ≫ limMap ((Weil.adicSystem ℓ).map f) = f ≫ (adicLimit ℓ W).hom := by
  refine limit.hom_ext fun m ↦ ?_
  rw [Category.assoc, Category.assoc, limMap_π, reassoc_of% adicLimit_hom_comp_π V m,
    adicLimit_hom_comp_π W m]
  rfl

end WebsterWilliamson
