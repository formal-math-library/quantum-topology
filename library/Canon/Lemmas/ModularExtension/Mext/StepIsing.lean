import Canon.Lemmas.ModularExtension.Mext.BosonDecomposition
import Canon.Lemmas.ModularExtension.Mext.IsingMinimal
import Canon.Lemmas.ModularExtension.Mext.IsingModel
import Canon.Lemmas.ModularExtension.Mext.IsingProduct
import Canon.Lemmas.ModularExtension.Mext.ProductSide
import Canon.Lemmas.ModularExtension.Mext.Step
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.SlightlyDegenerateModels
import Canon.Lemmas.TensorCat.BosonTwist
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.FreeMod.CentralCharge
import Canon.Lemmas.TensorCat.ProdBraidedUnit

/-!
# Multiplying the charge of a modular extension by a primitive sixteenth root of unity

Let `B` be a super-modular category with transparent fermion `ψ`, `E` a modular extension of
`B` with carrier `N`, and `I` a minimal extension of super vector spaces with fermion `ψ'` whose
central charge is a primitive sixteenth root of unity `ζ`.  In the Deligne product `N ⊠ I` the
object `b = ψ ⊠ ψ'` is a boson and `A = 𝟙 ⊕ b` a commutative condensable algebra.  The
centralizer of the image of `N ⊠ I` in the Drinfeld centre of the category of `A`-modules, with
the reverse braiding, is a modular extension of `B` through `c ↦ (c ⊠ 𝟙) ⊗ A`, and its charge
is `ζ` times the charge of `E`.

## Main results

* `TensorCat.ModularExtension.exists_charge_eq_mul_of_isInvariant`: the statement for a modular
  extension and a given minimal extension of super vector spaces with braiding invariant `ζ`.
* `TensorCat.ModularExtension.exists_charge_eq_mul`: a super-modular category has a primitive
  sixteenth root of unity `ζ` such that every modular extension `E` has a modular extension
  `E'` with `E'.charge = ζ * E.charge`.
-/

open CategoryTheory MonoidalCategory MonObj

universe v u

namespace TensorCat

namespace ModularExtension

attribute [local instance] matCompletionLinear Mat_.daggerCategory

open ProjMod DeligneProduct DaggerCategory

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B]

/-- **The charge of a modular extension times the invariant of a minimal extension of super
vector spaces.**  Let `E` be a modular extension of a super-modular category `B` and
`ι' : sVec ⥤ I` a minimal extension of super vector spaces, by a unitary modular category, with
braiding invariant `ζ`.  Then `B` has a modular extension of charge `ζ * E.charge`: the reverse of
the centralizer of `E.carrier ⊠ I` in the Drinfeld centre of the modules over the algebra
`𝟙 ⊕ (ψ ⊠ ψ')` of the diagonal boson. -/
theorem exists_charge_eq_mul_of_isInvariant {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ)
    (E : ModularExtension B)
    {I : Type u} [Category.{v} I] [Preadditive I] [Linear ℂ I] [MonoidalCategory I]
    [BraidedCategory I] [IsFusion ℂ I] [DaggerCategory I] [IsUnitaryModular I]
    (ι' : SVec.1 ⥤ I) [ι'.Braided] (hι' : IsMinimalExtension ι')
    {ζ : ℂ} (hζ : Sixteen.IsInvariant ι' ζ) :
    ∃ E' : ModularExtension B, E'.charge = ζ * E.charge := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := I)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := I)
  have := hι'.additive
  obtain ⟨ψ, hψt, hψβ, ⟨eψ⟩, hψs⟩ := hB.exists_simple_fermion
  let ef : E.ι.obj ψ ⊗ E.ι.obj ψ ≅ 𝟙_ E.carrier :=
    Functor.Monoidal.μIso E.ι ψ ψ ≪≫ E.ι.mapIso eψ ≪≫ (Functor.Monoidal.εIso E.ι).symm
  have hf := braiding_self_eq_neg_id_of_braided E.ι ψ hψβ
  -- the product `P = E.carrier ⊠ I`, the algebra of its diagonal boson
  let _ := DeligneProduct.isFusion E.carrier I
  have := DeligneProduct.isUnitaryModular (K := E.carrier) (L := I)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DeligneProduct ℂ E.carrier I)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ E.carrier I)
  obtain ⟨φ, A, _, _, r, hφ, hcond, hbos⟩ :=
    DeligneProduct.exists_isCondensable_isBosonSum_box_fermion ef hf hι'
  have := hbos.isDaggerFrobenius hφ
  -- the functor `c ↦ E.ι c ⊠ 𝟙`
  let G : B ⥤ DeligneProduct ℂ E.carrier I :=
    Functor.prod' E.ι ((Functor.const B).obj (𝟙_ I)) ⋙ box ℂ E.carrier I
  let _ := Functor.constUnitMonoidalB B (D := I)
  let _ : G.Braided :=
    prodConstCompBraided E.ι (box ℂ E.carrier I) (isProdBraided_box ℂ E.carrier I)
  have hGa : G.Additive :=
    (isDeligneProduct_box ℂ E.carrier I).additive_prod'_const_comp E.ι (𝟙_ I)
  have hGl : G.Linear ℂ := (isDeligneProduct_box ℂ E.carrier I).linear_prod'_const_comp E.ι (𝟙_ I)
  have h : ∀ c, Centralize (G.obj c) A := fun c =>
    centralize_box_unit_of_isBosonSum hbos
      (Centralize.map E.ι (((mugerCenter_iff B).1 hψt c).symm))
  have := full_prod'_const_comp_box_comp_free E.ι hbos hι'.hom_unit_fermion_eq_zero
  have := faithful_prod'_const_comp_box_comp_free E.ι hbos
  -- the positive ribbon structures and their central charges
  let _ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  let _ : RightRigidCategory I := (IsMultitensor.rigidCategory ℂ I).toRightRigidCategory
  let _ : RightRigidCategory (DeligneProduct ℂ E.carrier I) :=
    (IsMultitensor.rigidCategory ℂ (DeligneProduct ℂ E.carrier I)).toRightRigidCategory
  obtain ⟨θN, hθN⟩ := exists_isPositiveTwist_of_isUnitaryFusion E.carrier
  obtain ⟨θI, hθI⟩ := exists_isPositiveTwist_of_isUnitaryFusion I
  obtain ⟨θP, hθP⟩ := exists_isPositiveTwist_of_isUnitaryFusion (DeligneProduct ℂ E.carrier I)
  have hc := DeligneProduct.centralCharge_eq_mul hθN hθI hθP
  have hcI : centralCharge (RingHom.id ℂ) θI = ζ :=
    hι'.centralCharge_eq_of_isPositiveTwist hθI hζ
  have hcN : E.charge = centralCharge (RingHom.id ℂ) θN := E.charge_eq hθN
  have hA1 : θP.hom.app A = 𝟙 A :=
    hbos.twist_app_eq_id hθP (braiding_box_self_of_neg hf (braiding_map_fermion ι'))
  -- the centralizer of the image of `P` in the centre of the modules over `A`
  obtain ⟨hKf, hK, hξ⟩ := exists_isPositiveTwist_centralizer_central hθP
    IsUnitaryModular.hasTrivialMugerCenter hcond hA1
  -- minimality: the simple objects of `P` centralizing `ψ ⊠ 𝟙` and the boson
  have hdec : ∀ S : DeligneProduct ℂ E.carrier I, Simple S → Centralize (G.obj ψ) S →
      Centralize ((box ℂ E.carrier I).obj (E.ι.obj ψ, ι'.obj SVec.fermion)) S →
        ∃ c : B, Nonempty ((ProjMod.free A).obj S ≅ (ProjMod.free A).obj (G.obj c)) :=
    fun S hS h1 h2 => hbos.exists_free_iso_of_simple_of_centralize
      (isProdBraided_box ℂ E.carrier I) (isDeligneProduct_box ℂ E.carrier I)
      E.isMinimalExtension hψs eψ hι' hS h1 h2
  obtain ⟨E', hE'⟩ := exists_charge_eq_of_centralRev G h hK
    (fun Z hZ hZt => hbos.exists_iso_centralRev_of_centralize G h eψ hdec hZ (hZt ψ hψt)) hξ
  exact ⟨E', by rw [hE', hc, hcI, hcN, mul_comm]⟩

/-- **A modular extension with the charge multiplied by a primitive sixteenth root of unity.**
A super-modular category `B` has a primitive sixteenth root of unity `ζ` such that for every
modular extension `E` of `B` there is a modular extension of `B` of charge `ζ * E.charge`. -/
theorem exists_charge_eq_mul (θ : 𝟭 B ≅ 𝟭 B) (hB : IsSuperModular B θ) :
    ∃ ζ : ℂ, IsPrimitiveRoot ζ 16 ∧
      ∀ E : ModularExtension B, ∃ E' : ModularExtension B, E'.charge = ζ * E.charge := by
  obtain ⟨ζ, hζ, I, _, _, _, _, _, _, _, _, ι', _, hι', hinv, -⟩ := Mext.exists_isingModel.{v, u}
  exact ⟨ζ, hζ, fun E => exists_charge_eq_mul_of_isInvariant hB E ι' hι' hinv⟩

end ModularExtension

end TensorCat
