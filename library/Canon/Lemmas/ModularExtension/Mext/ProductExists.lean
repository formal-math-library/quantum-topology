/-
A modular extension of a super-modular category and a modular extension of super vector spaces
have a product over super vector spaces.
-/
import Canon.Lemmas.Bimod.Ambient
import Canon.Lemmas.ModularExtension.Mext.CentralizerModel
import Canon.Lemmas.ModularExtension.Mext.SVecEmbedding
import Canon.Lemmas.ModularExtension.Mext.StepIsing
import Canon.Lemmas.ModularExtension.Sixteen.ProductTransport
import Canon.Lemmas.TensorCat.LocalBridge.Equivalence

/-!
# A modular extension and a modular extension of super vector spaces have a product

Let `B` be a super-modular category, `E₁` a modular extension of `B` and `E₂` a modular
extension of the category `sVec` of super vector spaces.  The Deligne product `P = E₁ ⊠ E₂` of the
carriers is a unitary modular category.  For the transparent fermion `ψ` of `B` and the fermion
`f` of `sVec` the diagonal object `ι₁ ψ ⊠ ι₂ f` is a boson, and `A = 𝟙 ⊕ (ι₁ ψ ⊠ ι₂ f)` is a
condensable algebra of `P`.

The category of local `A`-modules, with the free module functor `c ↦ (ι₁ c ⊠ 𝟙) ⊗ A`, is a
diagonal condensation of `E₁` and `E₂` (`TensorCat.IsDiagonalCondensation.of_localMod`).  It is
equivalent, as an extension of `B`, to the centralizer of the image of `P` in the Drinfeld centre
of the category of retracts of free `A`-modules, taken with the reverse braiding
(`TensorCat.LocalMod.isEquivalentExtension_freeFunctor_centralRevCentralizer`), and that
centralizer has a unitary model which is a minimal extension of `B` by a unitary modular
category (`TensorCat.ProjMod.isMinimalExtension_centralRevLift`).  So some modular extension of
`B` is a product of `E₁` and `E₂` over `sVec`.

## Main results

* `TensorCat.ModularExtension.exists_isDiagonalCondensation`: the diagonal condensation, for a
  modular extension of `B`, a minimal extension of `sVec` and a transparent fermion of `B`.
* `TensorCat.ModularExtension.exists_isProductOverSVec`: a modular extension of a super-modular
  category and a modular extension of `sVec` have a product over `sVec`.
-/

open CategoryTheory MonoidalCategory MonObj Limits

universe u

namespace TensorCat

namespace ModularExtension

attribute [local instance] matCompletionLinear Mat_.daggerCategory

open ProjMod DeligneProduct DaggerCategory

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [IsFusion ℂ B]

/-- **The diagonal condensation of a modular extension and a minimal extension of super vector
spaces.**  Let `E` be a modular extension of a braided fusion category `B`, `ι' : sVec ⥤ I` a
minimal extension of super vector spaces by a unitary modular category, and `ψ` a transparent
object of `B` with `ψ ⊗ ψ ≅ 𝟙` and braiding `-𝟙` with itself such that every transparent simple
object of `B` is isomorphic to the unit object or to `ψ`.  Then some modular extension of `B` is
the diagonal condensation of `E` and `(I, ι')` along `ψ`: it is equivalent, as an extension of
`B`, to the local modules over the algebra `𝟙 ⊕ (ι ψ ⊠ ι' f)` of the Deligne product
`E.carrier ⊠ I`. -/
theorem exists_isDiagonalCondensation (E : ModularExtension B)
    {I : Type 1} [Category.{0} I] [Preadditive I] [Linear ℂ I] [MonoidalCategory I]
    [BraidedCategory I] [IsFusion ℂ I] [DaggerCategory I] [IsUnitaryModular I]
    (ι' : SVec.1 ⥤ I) [ι'.Braided] (hι' : IsMinimalExtension ι')
    {ψ : B} (hψt : mugerCenter B ψ) (hψβ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ)) (eψ : ψ ⊗ ψ ≅ 𝟙_ B)
    (hψs : ∀ c : B, Simple c → mugerCenter B c → Nonempty (c ≅ 𝟙_ B) ∨ Nonempty (c ≅ ψ)) :
    ∃ E' : ModularExtension B, IsDiagonalCondensation E.ι ι' E'.ι ψ := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := I)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := I)
  have := hι'.additive
  let ef : E.ι.obj ψ ⊗ E.ι.obj ψ ≅ 𝟙_ E.carrier :=
    Functor.Monoidal.μIso E.ι ψ ψ ≪≫ E.ι.mapIso eψ ≪≫ (Functor.Monoidal.εIso E.ι).symm
  have hf := braiding_self_eq_neg_id_of_braided E.ι ψ hψβ
  -- the product `P = E.carrier ⊠ I`, the algebra of its diagonal boson
  let _ := DeligneProduct.isFusion E.carrier I
  have := DeligneProduct.isUnitaryModular (K := E.carrier) (L := I)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DeligneProduct ℂ E.carrier I)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ E.carrier I)
  have := IsMultitensor.hasCoequalizers ℂ (DeligneProduct ℂ E.carrier I)
  have := IsMultitensor.preservesColimits_tensorLeft ℂ (C := DeligneProduct ℂ E.carrier I)
  have := IsMultitensor.preservesColimits_tensorRight ℂ (C := DeligneProduct ℂ E.carrier I)
  let _ := IsLocallyFinite.toAbelian ℂ (DeligneProduct ℂ E.carrier I)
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
  -- the positive ribbon structure of the product, trivial on the algebra
  let _ : RightRigidCategory (DeligneProduct ℂ E.carrier I) :=
    (IsMultitensor.rigidCategory ℂ (DeligneProduct ℂ E.carrier I)).toRightRigidCategory
  obtain ⟨θP, hθP⟩ := exists_isPositiveTwist_of_isUnitaryFusion (DeligneProduct ℂ E.carrier I)
  have hA1 : θP.hom.app A = 𝟙 A :=
    hbos.twist_app_eq_id hθP (braiding_box_self_of_neg hf (braiding_map_fermion ι'))
  -- the centralizer of the image of `P` in the centre of the modules over `A`
  obtain ⟨hKf, hK, -⟩ := exists_isPositiveTwist_centralizer_central hθP
    IsUnitaryModular.hasTrivialMugerCenter hcond hA1
  -- minimality: the simple objects of `P` centralizing `ψ ⊠ 𝟙` and the boson
  have hdec : ∀ S : DeligneProduct ℂ E.carrier I, Simple S → Centralize (G.obj ψ) S →
      Centralize ((box ℂ E.carrier I).obj (E.ι.obj ψ, ι'.obj SVec.fermion)) S →
        ∃ c : B, Nonempty ((ProjMod.free A).obj S ≅ (ProjMod.free A).obj (G.obj c)) :=
    fun S hS h1 h2 => hbos.exists_free_iso_of_simple_of_centralize
      (isProdBraided_box ℂ E.carrier I) (isDeligneProduct_box ℂ E.carrier I)
      E.isMinimalExtension hψs eψ hι' hS h1 h2
  have : IsFusion ℂ (unitaryCentralizer A).FullSubcategory := isFusion_unitaryCentralizer
  have : IsUnitaryModular (unitaryCentralizer A).FullSubcategory :=
    isUnitaryModular_unitaryCentralizer hK
  have hι := isMinimalExtension_centralRevLift G h hK
    (fun Z hZ hZt => hbos.exists_iso_centralRev_of_centralize G h eψ hdec hZ (hZt ψ hψt))
  obtain ⟨E', hE'⟩ := ModularExtension.exists_of_isMinimalExtension (centralRevLift G h) hι
  -- the local modules over `A`, a diagonal condensation equivalent to that centralizer
  have hbr : IsEquivalentExtension (LocalMod.freeFunctor G h) (centralRevLift G h) :=
    (LocalMod.isEquivalentExtension_freeFunctor_centralRevCentralizer G h hcond.2.1).trans
      (isEquivalentExtension_centralRevLift_centralRevCentralizer G h).symm
  let b : BinaryBicone (𝟙_ (DeligneProduct ℂ E.carrier I))
      ((box ℂ E.carrier I).obj (E.ι.obj ψ, ι'.obj SVec.fermion)) :=
    { pt := A
      fst := dagger η[A]
      snd := dagger r
      inl := η[A]
      inr := r
      inl_fst := hbos.one_comp_p
      inl_snd := hbos.one_comp_q
      inr_fst := hbos.r_comp_p
      inr_snd := hbos.r_comp_q }
  have hd := IsDiagonalCondensation.of_localMod ι' (box ℂ E.carrier I)
    (isDeligneProduct_box ℂ E.carrier I) (isProdBraided_box ℂ E.carrier I) A hcond b
    (isBinaryBilimitOfTotal b hbos.total) (Iso.refl A) φ h
  exact ⟨E', hd.of_isEquivalentExtension (hE'.trans hbr.symm)⟩

variable [RightRigidCategory B] [DaggerCategory B] [IsUnitaryBraidedFusion B]

/-- **A modular extension of a super-modular category and a modular extension of super vector
spaces have a product over `sVec`.**  For a super-modular category `B`, a modular extension
`E₁` of `B` and a modular extension `E₂` of `sVec`, some modular extension of `B` is a product
of `E₁` and `E₂` over `sVec`. -/
theorem exists_isProductOverSVec {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ)
    (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1) :
    ∃ E₃ : ModularExtension B, IsProductOverSVec E₁ E₂ E₃ := by
  obtain ⟨S, _, hSa, hSl, hSf, hSff, hS⟩ := hB.exists_embedding_sVec
  obtain ⟨hψt, hψβ, ⟨eψ⟩, hψs⟩ := SVec.fermion_of_embedding S hS
  obtain ⟨E₃, h₃⟩ :=
    exists_isDiagonalCondensation E₁ E₂.ι E₂.isMinimalExtension hψt hψβ eψ hψs
  exact ⟨E₃, S, inferInstance, hSa, hSl, hSf, hSff, hS, h₃⟩

end ModularExtension

end TensorCat
