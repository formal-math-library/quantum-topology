/-
The Δ-separable symmetric Frobenius algebras of the category of vector spaces.
-/
import Canon.DefectTQFT.AlgebraBicategory
import Canon.DefectTQFT.TrivialRT.Labels
import Canon.Lemmas.SharedLemmasB.FrobeniusCoalgebras
import Canon.Lemmas.TensorCat.SymmetricFrobeniusModels
import Mathlib.Algebra.Ring.Ext

/-!
# Δ-separable symmetric Frobenius algebras of vector spaces

For the trivial twist on the finite-dimensional vector spaces over a field, the Δ-separable
symmetric Frobenius algebras of this category are the finite-dimensional algebras with a symmetric
Frobenius structure whose copairing `∑ xᵢ ⊗ yᵢ` satisfies `∑ xᵢ yᵢ = 1`.

## Main results

* `toCategory`: such an algebra as an algebra of the category.
* `bijective_toCategory`: every algebra of the category arises exactly once.
-/

noncomputable section

namespace SharedLemmasB.SurfaceAlgebras

open CategoryTheory MonoidalCategory MonObj ComonObj TensorCat DefectTQFT
open FrobeniusCoalgebras SymmetricFrobeniusModels
open scoped TensorProduct

universe u

variable (K : Type u) [Field K]

/-- The pivotal structure of the trivial twist on finite-dimensional vector spaces. -/
@[instance_reducible]
def pivotal : PivotalCategoryB (FGModuleCat.{u} K) :=
  twistPivotal (Iso.refl _) isTwist_refl_of_symmetric

attribute [local instance] pivotal

variable {K}

section

variable (A : Type u) [Ring A] [Algebra K A] [Module.Finite K A] [Coalgebra K A]
  [FrobeniusAlgebra K A]

/-- A Frobenius algebra of vector spaces is Δ-separable and symmetric in the category exactly when
`μ (Δ 1) = 1` and `ε (a b) = ε (b a)`. -/
theorem isDeltaSeparableSymmetric_iff :
    letI := FGModuleCat.frobeniusObj K A
    IsDeltaSeparableSymmetric (FGModuleCat.of K A) ↔
      LinearMap.mul' K A (CoalgebraStruct.comul (1 : A)) = 1 ∧
        ∀ a b : A, (CoalgebraStruct.counit (a * b) : K) = CoalgebraStruct.counit (b * a) := by
  let _ := FGModuleCat.frobeniusObj K A
  have hs : Δ[FGModuleCat.of K A] ≫ μ[FGModuleCat.of K A] = 𝟙 _ ↔
      LinearMap.mul' K A (CoalgebraStruct.comul (1 : A)) = 1 := by
    refine ⟨fun h => congrArg (fun f => f.hom.hom (1 : A)) h, fun h => ?_⟩
    refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    change LinearMap.mul' K A (CoalgebraStruct.comul a) = a
    rw [FrobeniusAlgebra.mul'_comul_eq_mul_left, h, _root_.mul_one]
  have hp : pairingMapPivotal (FGModuleCat.of K A) ε[FGModuleCat.of K A] =
      pairingMapLeft (FGModuleCat.of K A) (Iso.refl _) ε[FGModuleCat.of K A] := by
    simp only [pairingMapPivotal, pairingMapLeft, coevaluationPivotal]
    rw [← coevaluation_twistPivotal isRibbon_refl_of_symmetric]
  have ht := isSymmetricAlgebra_iff_pairing (Iso.refl _) (FGModuleCat.of K A)
    ε[FGModuleCat.of K A]
  simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight] at ht
  refine ⟨fun h => ⟨hs.1 h.1, fun a b => ?_⟩, fun h => ⟨hs.2 h.1, ?_⟩⟩
  · exact congrArg (fun f => f.hom.hom (b ⊗ₜ[K] a)) (ht.1 (h.2.trans hp))
  · exact (ht.2 (ObjectProperty.hom_ext _ (ModuleCat.hom_ext
      (TensorProduct.ext' fun a b => h.2 b a)))).trans hp.symm

end

/-- A Δ-separable symmetric Frobenius algebra over `K` as an algebra of the category of
finite-dimensional vector spaces. -/
def toCategory (A : SurfaceAlgebra K) : SymmetricFrobeniusAlgebra (FGModuleCat.{u} K) :=
  let _ := toCoalgebra A.frobenius.toFrobeniusStructure
  have := frobeniusAlgebra_toCoalgebra A.frobenius.toFrobeniusStructure
  { obj := FGModuleCat.of K A.carrier
    frobenius := FGModuleCat.frobeniusObj K A.carrier
    isDeltaSeparableSymmetric := (isDeltaSeparableSymmetric_iff A.carrier).2
      ⟨(congrArg (LinearMap.mul' K A.carrier) (_root_.mul_one A.frobenius.copairing)).trans
        A.mul_copairing, A.frobenius.counit_mul_comm⟩ }

/-- The underlying set, sum, product, scalar multiplication and counit of an algebra of the category
of finite-dimensional vector spaces. -/
def data (F : SymmetricFrobeniusAlgebra (FGModuleCat.{u} K)) :
    Σ X : Type u, (X → X → X) × (X → X → X) × (K → X → X) × (X → K) :=
  ⟨F.obj, (· + ·), fun a b => μ[F.obj].hom.hom (a ⊗ₜ[K] b), (· • ·), ε[F.obj].hom.hom⟩

/-- The data of an algebra over `K`. -/
theorem data_toCategory (A : SurfaceAlgebra K) : data (toCategory A) =
    ⟨A.carrier, (· + ·), (· * ·), (· • ·), A.frobenius.counit⟩ :=
  rfl

/-- Different algebras over `K` give different algebras of the category. -/
theorem injective_toCategory :
    Function.Injective (toCategory : SurfaceAlgebra K → SymmetricFrobeniusAlgebra _) := by
  intro A B h
  have h := congrArg data h
  rw [data_toCategory, data_toCategory] at h
  obtain @⟨X, r, a, f, S, hS⟩ := A
  obtain @⟨Y, r', a', f', S', hS'⟩ := B
  obtain ⟨rfl, h⟩ := Sigma.mk.inj_iff.1 h
  simp only [heq_eq_eq, Prod.mk.injEq] at h
  obtain ⟨hadd, hmul, hsmul, hcounit⟩ := h
  obtain rfl : r = r' := Ring.ext hadd hmul
  obtain rfl : a = a' := Algebra.algebra_ext _ _ fun c => by
    rw [@Algebra.algebraMap_eq_smul_one K X _ _ a, @Algebra.algebraMap_eq_smul_one K X _ _ a']
    exact congrFun (congrFun hsmul c) 1
  obtain ⟨S, hc⟩ := S
  obtain ⟨S', hc'⟩ := S'
  obtain rfl : S = S' := equivCoalgebra.injective <| Subtype.ext <|
    FrobeniusAlgebra.coalgebra_eq_of_counit_eq _ _ (frobeniusAlgebra_toCoalgebra S)
      (frobeniusAlgebra_toCoalgebra S') (LinearMap.ext (congrFun hcounit))
  rfl

/-- A Frobenius algebra of a monoidal category is determined by its morphisms. -/
theorem frobeniusObj_ext {C : Type*} [Category* C] [MonoidalCategory C] {X : C}
    {f g : FrobeniusObj X} (h₁ : f.one = g.one) (h₂ : f.mul = g.mul) (h₃ : f.counit = g.counit)
    (h₄ : f.comul = g.comul) : f = g := by
  obtain @⟨⟨⟩, ⟨⟩⟩ := f
  obtain @⟨⟨⟩, ⟨⟩⟩ := g
  obtain rfl := h₁
  obtain rfl := h₂
  obtain rfl := h₃
  obtain rfl := h₄
  rfl

/-- Every algebra of the category comes from an algebra over `K`. -/
theorem surjective_toCategory :
    Function.Surjective (toCategory : SurfaceAlgebra K → SymmetricFrobeniusAlgebra _) := by
  intro F
  obtain @⟨X, f, hF⟩ := F
  let _ : MonObj X.obj :=
    { one := f.one.hom
      mul := f.mul.hom
      one_mul := congrArg (·.hom) f.one_mul
      mul_one := congrArg (·.hom) f.mul_one
      mul_assoc := congrArg (·.hom) f.mul_assoc }
  let _ : Ring X := ModuleCat.MonModuleEquivalenceAlgebra.MonObj.toRing X.obj
  let _ : Algebra K X := ModuleCat.MonModuleEquivalenceAlgebra.Algebra_of_Mon_ X.obj
  let _ : Coalgebra K X :=
    { comul := f.comul.hom.hom
      counit := f.counit.hom.hom
      coassoc := congrArg (·.hom.hom) f.comul_assoc.symm
      rTensor_counit_comp_comul := congrArg (·.hom.hom) f.counit_comul
      lTensor_counit_comp_comul := congrArg (·.hom.hom) f.comul_counit }
  have hm : LinearMap.mul' K X = f.mul.hom.hom := TensorProduct.ext' fun _ _ => rfl
  have h : FrobeniusAlgebra K X :=
    ⟨by rw [hm]; exact congrArg (·.hom.hom) f.mul_comul',
      by rw [hm]; exact congrArg (·.hom.hom) f.mul_comul⟩
  have hf : f = FGModuleCat.frobeniusObj K X := frobeniusObj_ext rfl
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext hm.symm)) rfl rfl
  have hs := (isDeltaSeparableSymmetric_iff X).1 (hf ▸ hF)
  let A : SurfaceAlgebra K :=
    { carrier := X
      frobenius := { ofCoalgebra _ h with counit_mul_comm := hs.2 }
      mul_copairing := hs.1 }
  have hA : (toCategory A).frobenius = f := frobeniusObj_ext rfl
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext hm)) rfl
    (ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a : X =>
      (FrobeniusAlgebra.comul_mul_eq_mul_one_tmul 1 a).symm.trans
        (congrArg (Coalgebra.comul (R := K)) (_root_.one_mul a)))))
  have key : ∀ (g : FrobeniusObj X) (hg : IsDeltaSeparableSymmetric X), g = f →
      @SymmetricFrobeniusAlgebra.mk _ _ _ _ _ X g hg =
        @SymmetricFrobeniusAlgebra.mk _ _ _ _ _ X f hF := by
    rintro g hg rfl
    rfl
  exact ⟨A, key _ _ hA⟩

/-- The Δ-separable symmetric Frobenius algebras of the category of finite-dimensional vector
spaces are those over `K`, each once. -/
theorem bijective_toCategory :
    Function.Bijective
      (toCategory : SurfaceAlgebra K → SymmetricFrobeniusAlgebra (FGModuleCat.{u} K)) :=
  ⟨injective_toCategory, surjective_toCategory⟩

end SharedLemmasB.SurfaceAlgebras
