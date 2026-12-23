import Canon.Lemmas.DeligneProduct.LinearLift
import Canon.Lemmas.ModularExtension.Mext.CentralizerModel
import Canon.Lemmas.ModularExtension.Mext.StepIsing
import Canon.Lemmas.ModularExtension.Mext.Torsor
import Canon.Lemmas.TensorCat.FreeMod.WittCentralizer

/-!
# A product of modular extensions of `sVec` is Witt equivalent to their Deligne product

Let `E₁` and `E₂` be modular extensions of the category `sVec` of super vector spaces and `E₃`
a product of them over `sVec`: the local modules of the algebra `A = 𝟙 ⊕ (ψ₁ ⊠ ψ₂)` of the
diagonal fermion in a Deligne product of `E₁` and `E₂`.  Then `E₃` is Witt equivalent to every
Deligne product `P` of `E₁` and `E₂`.

The proof works in the constructed Deligne product `E₁ ⊠ E₂`.  The centralizer `K'` of the image of
`E₁ ⊠ E₂` in the Drinfeld centre of the category of `A`-modules, with the reverse braiding, carries
a modular extension of `sVec` whose invariant is the product of the invariants of `E₁` and `E₂`;
this is the invariant of `E₃`, and the invariant classifies the modular extensions of `sVec`, so
`E₃` is braided equivalent to the reverse of `K'`.  The centre of the `A`-modules is a Deligne
product of `E₁ ⊠ E₂` and `K'`, and the centre of `K'` is a Deligne product of `K'` and its reverse,
so the Deligne products of `E₃` with the first centre and of `P` with the second are braided
equivalent (`TensorCat.ProjMod.isWittEquivalent_of_isBraidedEquivalent_revCentralizer`).

## Main results

* `TensorCat.Sixteen.isWittEquivalent_of_invariant_eq_mul`: for modular extensions `E₁`, `E₂`
  of `sVec`, a modular extension of `sVec` whose invariant is the product of the invariants of
  `E₁` and `E₂` is Witt equivalent to every Deligne product of `E₁` and `E₂`.
* `TensorCat.Sixteen.isWittEquivalent_of_isProductOverSVec`: a product over `sVec` of two
  modular extensions of `sVec` is Witt equivalent to every Deligne product of the two.
-/

open CategoryTheory MonoidalCategory MonObj

universe u₁

namespace TensorCat

namespace Sixteen

attribute [local instance] matCompletionLinear Mat_.daggerCategory

open ProjMod DeligneProduct DaggerCategory

/-- **A modular extension of `sVec` with the invariant of a product is Witt equivalent to the
Deligne product.**  Let `E₁` and `E₂` be modular extensions of `sVec` and `E₃` a modular extension
of `sVec` whose braiding invariant is the product of those of `E₁` and `E₂`.  Then `E₃` is Witt
equivalent to every Deligne product `P` of `E₁` and `E₂` whose product functor is braided for the
product braiding: `E₃` is braided equivalent to the reverse of the centralizer `K'` of the image of
`E₁ ⊠ E₂` in the Drinfeld centre of the modules over the algebra of the diagonal boson, and that
centre and the centre of `K'` give the two Deligne products of the Witt equivalence. -/
theorem isWittEquivalent_of_invariant_eq_mul (E₁ E₂ E₃ : ModularExtension SVec.1)
    (hinv : invariant E₃ = invariant E₁ * invariant E₂)
    {P : Type u₁} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [MonoidalPreadditive P] [BraidedCategory P]
    (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) : IsWittEquivalent ℂ E₃.carrier P := by
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E₁.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E₁.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E₂.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E₂.carrier)
  have hι' := E₂.isMinimalExtension
  have := hι'.additive
  -- the fermion of `sVec`
  have hψt : mugerCenter SVec.1 SVec.fermion := by rw [SVec.mugerCenter_eq_top]; trivial
  obtain ⟨eψ⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  have hψs : ∀ c : SVec.1, Simple c → mugerCenter SVec.1 c →
      Nonempty (c ≅ 𝟙_ SVec.1) ∨ Nonempty (c ≅ SVec.fermion) := fun c hc _ =>
    SVec.nonempty_iso_unit_or_fermion_of_simple c
  let ef : E₁.ι.obj SVec.fermion ⊗ E₁.ι.obj SVec.fermion ≅ 𝟙_ E₁.carrier :=
    Functor.Monoidal.μIso E₁.ι SVec.fermion SVec.fermion ≪≫ E₁.ι.mapIso eψ ≪≫
      (Functor.Monoidal.εIso E₁.ι).symm
  have hf := braiding_self_eq_neg_id_of_braided E₁.ι SVec.fermion SVec.braiding_fermion_fermion
  -- the product `P = E₁ ⊠ E₂`, the algebra of its diagonal boson
  let _ := DeligneProduct.isFusion E₁.carrier E₂.carrier
  have := DeligneProduct.isUnitaryModular (K := E₁.carrier) (L := E₂.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := DeligneProduct ℂ E₁.carrier E₂.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := DeligneProduct ℂ E₁.carrier E₂.carrier)
  obtain ⟨φ, A, _, _, r, hφ, hcond, hbos⟩ :=
    DeligneProduct.exists_isCondensable_isBosonSum_box_fermion ef hf hι'
  have := hbos.isDaggerFrobenius hφ
  -- the functor `c ↦ E₁.ι c ⊠ 𝟙`
  let G : SVec.1 ⥤ DeligneProduct ℂ E₁.carrier E₂.carrier :=
    Functor.prod' E₁.ι ((Functor.const SVec.1).obj (𝟙_ E₂.carrier)) ⋙ box ℂ E₁.carrier E₂.carrier
  let _ := Functor.constUnitMonoidalB SVec.1 (D := E₂.carrier)
  let _ : G.Braided :=
    prodConstCompBraided E₁.ι (box ℂ E₁.carrier E₂.carrier)
      (isProdBraided_box ℂ E₁.carrier E₂.carrier)
  have hGa : G.Additive :=
    (isDeligneProduct_box ℂ E₁.carrier E₂.carrier).additive_prod'_const_comp E₁.ι (𝟙_ E₂.carrier)
  have hGl : G.Linear ℂ :=
    (isDeligneProduct_box ℂ E₁.carrier E₂.carrier).linear_prod'_const_comp E₁.ι (𝟙_ E₂.carrier)
  have h : ∀ c, Centralize (G.obj c) A := fun c =>
    centralize_box_unit_of_isBosonSum hbos
      (Centralize.map E₁.ι (((mugerCenter_iff SVec.1).1 hψt c).symm))
  have := full_prod'_const_comp_box_comp_free E₁.ι hbos hι'.hom_unit_fermion_eq_zero
  have := faithful_prod'_const_comp_box_comp_free E₁.ι hbos
  -- the positive ribbon structures and their central charges
  let _ : RightRigidCategory E₁.carrier :=
    (IsMultitensor.rigidCategory ℂ E₁.carrier).toRightRigidCategory
  let _ : RightRigidCategory E₂.carrier :=
    (IsMultitensor.rigidCategory ℂ E₂.carrier).toRightRigidCategory
  let _ : RightRigidCategory (DeligneProduct ℂ E₁.carrier E₂.carrier) :=
    (IsMultitensor.rigidCategory ℂ (DeligneProduct ℂ E₁.carrier E₂.carrier)).toRightRigidCategory
  obtain ⟨θN, hθN⟩ := exists_isPositiveTwist_of_isUnitaryFusion E₁.carrier
  obtain ⟨θI, hθI⟩ := exists_isPositiveTwist_of_isUnitaryFusion E₂.carrier
  obtain ⟨θP, hθP⟩ :=
    exists_isPositiveTwist_of_isUnitaryFusion (DeligneProduct ℂ E₁.carrier E₂.carrier)
  have hc := DeligneProduct.centralCharge_eq_mul hθN hθI hθP
  have hcI : centralCharge (RingHom.id ℂ) θI = invariant E₂ :=
    hι'.centralCharge_eq_of_isPositiveTwist hθI (isInvariant_invariant E₂)
  have hcN : E₁.charge = centralCharge (RingHom.id ℂ) θN := E₁.charge_eq hθN
  have hA1 : θP.hom.app A = 𝟙 A :=
    hbos.twist_app_eq_id hθP (braiding_box_self_of_neg hf (braiding_map_fermion E₂.ι))
  -- the centralizer of the image of `P` in the centre of the modules over `A`
  obtain ⟨hKf, hK, hξ⟩ := exists_isPositiveTwist_centralizer_central hθP
    IsUnitaryModular.hasTrivialMugerCenter hcond hA1
  -- minimality: the simple objects of `P` centralizing `ψ ⊠ 𝟙` and the boson
  have hdec : ∀ S : DeligneProduct ℂ E₁.carrier E₂.carrier, Simple S →
      Centralize (G.obj SVec.fermion) S →
      Centralize ((box ℂ E₁.carrier E₂.carrier).obj
        (E₁.ι.obj SVec.fermion, E₂.ι.obj SVec.fermion)) S →
        ∃ c : SVec.1, Nonempty ((ProjMod.free A).obj S ≅ (ProjMod.free A).obj (G.obj c)) :=
    fun S hS h1 h2 => hbos.exists_free_iso_of_simple_of_centralize
      (isProdBraided_box ℂ E₁.carrier E₂.carrier) (isDeligneProduct_box ℂ E₁.carrier E₂.carrier)
      E₁.isMinimalExtension hψs eψ hι' hS h1 h2
  obtain ⟨E', hE', hch⟩ := ModularExtension.exists_isEquivalentExtension_centralRevLift G h hK
    (fun Z hZ hZt => hbos.exists_iso_centralRev_of_centralize G h eψ hdec hZ
      (hZt SVec.fermion hψt)) hξ
  -- the extension `E'` has the invariant of `E₃`
  have hinv' : invariant E' = invariant E₃ := by
    rw [hinv, ← ModularExtension.charge_eq_invariant E', hch, hc, hcI, ← hcN,
      ModularExtension.charge_eq_invariant E₁]
  have h3 : IsEquivalentExtension E₃.ι (centralRevCentralizer G h) :=
    (((mk_eq_mk_iff_isEquivalentExtension E₃ E').1
      ((mk_eq_mk_iff_invariant_eq E₃ E').2 hinv'.symm)).trans hE').trans
        (isEquivalentExtension_centralRevLift_centralRevCentralizer G h)
  obtain ⟨F, hFb, hFe, hFa, hFl, -⟩ := h3
  exact ProjMod.isWittEquivalent_of_isBraidedEquivalent_revCentralizer hθP
    IsUnitaryModular.hasTrivialMugerCenter hcond hA1
    ⟨F, hFb, IsTensorFunctor.of_isEquivalence F, hFe⟩
    ((isDeligneProduct_box ℂ E₁.carrier E₂.carrier).isBraidedEquivalent
      (isProdBraided_box ℂ E₁.carrier E₂.carrier) hT hb)

/-- **A product of modular extensions of `sVec` is Witt equivalent to their Deligne product.**
If `E₃` is a product over `sVec` of the modular extensions `E₁` and `E₂` of `sVec`, then `E₃`
is Witt equivalent to every Deligne product `P` of `E₁` and `E₂` whose product functor is
braided for the product braiding. -/
theorem isWittEquivalent_of_isProductOverSVec {E₁ E₂ E₃ : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) {P : Type u₁} [Category.{0} P] [Preadditive P]
    [Linear ℂ P] [MonoidalCategory P] [MonoidalPreadditive P] [BraidedCategory P]
    (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) : IsWittEquivalent ℂ E₃.carrier P :=
  isWittEquivalent_of_invariant_eq_mul E₁ E₂ E₃
    (invariant_eq_mul_of_isProductOverSVec h) T hT hb

end Sixteen

end TensorCat
