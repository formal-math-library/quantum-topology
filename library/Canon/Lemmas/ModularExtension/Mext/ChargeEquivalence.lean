/-
Two modular extensions of a super-modular category with the same charge are equivalent.
-/
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraMonoidal
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraTwist
import Canon.Lemmas.ModularExtension.Mext.CanonicalFermion
import Canon.Lemmas.ModularExtension.Mext.Charge
import Canon.Lemmas.ModularExtension.Mext.Equivalence
import Canon.Lemmas.ModularExtension.Unitarise
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.DeligneProductDagger

/-!
# Modular extensions of a super-modular category with the same charge

Let `B` be a super-modular category with transparent fermion `ψ`, and let `E` and `E'` be
modular extensions of `B` with carriers `N` and `N'` and the same charge.  In the Deligne
product `P` of `N` with the reverse braiding and `N'`, the canonical algebra
`L = ⨁ₓ ι x* ⊠ ι' x` of `B` is condensable with trivial twist, and the central charge of `P` is
the quotient of the charges, so it is `1`.  The centralizer of the image of `P` in the Drinfeld
centre of the category of `L`-modules is then a minimal extension of super vector spaces of
central charge `1`: it has a boson whose double braiding with the image of `ψ` is `-𝟙`.  The
two copies of `N` and `N'` in the category of `L`-modules, which agree on `B`, are exchanged
by the tensor product with the boson, and this gives a braided equivalence between `N` and
`N'` under `B`.

## Main results

* `TensorCat.ModularExtension.isEquivalentExtension_of_charge_eq`: two modular extensions of
  a super-modular category with the same charge are equivalent extensions.
* `TensorCat.ModularExtension.mk_eq_mk_of_charge_eq`: they have the same class in `Mext`.
-/

open CategoryTheory MonoidalCategory

universe v u

namespace TensorCat

namespace ModularExtension

attribute [local instance] matCompletionLinear

open DeligneProduct

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B]

/-- **Modular extensions with the same charge are equivalent extensions.**  Let `E` and `E'` be
modular extensions of a super-modular category `B` with the same charge.  Then there is a
`ℂ`-linear braided equivalence between their carriers whose composite with the embedding of
`E` is isomorphic, by a monoidal isomorphism, to the embedding of `E'`. -/
theorem isEquivalentExtension_of_charge_eq {θ : 𝟭 B ≅ 𝟭 B} (hB : IsSuperModular B θ)
    (E E' : ModularExtension B) (h : E.charge = E'.charge) :
    IsEquivalentExtension E.ι E'.ι := by
  obtain ⟨ψ, hψm, hβψ, ⟨eψ⟩, hψ⟩ := hB.exists_simple_fermion
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := B)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := B)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E.carrier)
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ) (C := E'.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ) (C := E'.carrier)
  let _ : RightRigidCategory E.carrier :=
    (IsMultitensor.rigidCategory ℂ E.carrier).toRightRigidCategory
  let _ : RightRigidCategory E'.carrier :=
    (IsMultitensor.rigidCategory ℂ E'.carrier).toRightRigidCategory
  obtain ⟨θN, hθN⟩ := E.exists_isPositiveTwist
  obtain ⟨θN', hθN'⟩ := E'.exists_isPositiveTwist
  -- the product `P` of the carrier of `E` with the reverse braiding and the carrier of `E'`
  let _ := DeligneProduct.isFusion (RevBraided E.carrier) E'.carrier
  have := IsMultitensor.monoidalPreadditiveB (k := ℂ)
    (C := DeligneProduct ℂ (RevBraided E.carrier) E'.carrier)
  have := IsMultitensor.monoidalLinear (k := ℂ)
    (C := DeligneProduct ℂ (RevBraided E.carrier) E'.carrier)
  let _ : RigidCategory (DeligneProduct ℂ (RevBraided E.carrier) E'.carrier) :=
    IsMultitensor.rigidCategory ℂ (DeligneProduct ℂ (RevBraided E.carrier) E'.carrier)
  have hT := isDeligneProduct_box ℂ (RevBraided E.carrier) E'.carrier
  have hb := isProdBraided_box ℂ (RevBraided E.carrier) E'.carrier
  have : Fact (IsDeligneProduct ℂ (box ℂ (RevBraided E.carrier) E'.carrier)) := ⟨hT⟩
  have : Fact (IsProdBraided (box ℂ (RevBraided E.carrier) E'.carrier)) := ⟨hb⟩
  have hM : HasTrivialMugerCenter (DeligneProduct ℂ (RevBraided E.carrier) E'.carrier) :=
    DeligneProduct.hasTrivialMugerCenter
      (RevBraided.hasTrivialMugerCenter_iff.2 E.isMinimalExtension.hasTrivialMugerCenter)
      E'.isMinimalExtension.hasTrivialMugerCenter
  -- its positive ribbon structure, of central charge `1`
  obtain ⟨θP, hθP'⟩ := hT.exists_isProdTwist (RevBraided.twist θN) θN'
  have hθP : IsPositiveTwist (RingHom.id ℂ) θP :=
    hθP'.isPositiveTwist hT hb ((RevBraided.isPositiveTwist_twist_iff (RingHom.id ℂ)).2 hθN)
      hθN'
  have h1 : centralCharge (RingHom.id ℂ) θP = 1 := by
    rw [DeligneProduct.centralCharge_eq_inv_mul E.isMinimalExtension.hasTrivialMugerCenter hθN
      hθN' hθP, ← E.charge_eq hθN, ← E'.charge_eq hθN', h]
    exact inv_mul_cancel₀ E'.charge_ne_zero
  -- the canonical algebra of `B` in `P`
  have hL := canonicalAlgebra.isCondensable E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier)
  have hθL := canonicalAlgebra.twist_app_eq_id E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier) hT hb hθN hθN' hθP
  have := canonicalAlgebra.full_fstFunctor_comp_free E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier)
  have := canonicalAlgebra.faithful_fstFunctor_comp_free E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier)
  have := canonicalAlgebra.full_sndFunctor_comp_free E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier)
  have := canonicalAlgebra.faithful_sndFunctor_comp_free E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier)
  have hfull : (RevBraided.toRev E.ι ⋙ fstFunctor (box ℂ (RevBraided E.carrier) E'.carrier) ⋙
      ProjMod.free (canonicalAlgebra E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier))).Full :=
    inferInstance
  have hκ : NatTrans.IsMonoidal (canonicalAlgebra.freeIso E.ι E'.ι
      (box ℂ (RevBraided E.carrier) E'.carrier)).hom := inferInstance
  -- the fermion and the boson of the centralizer of the image of `P`
  obtain ⟨G, e, hG, ⟨u⟩, he, ⟨εe⟩, hβ, hGe⟩ :=
    canonicalAlgebra.exists_fermion_boson_of_centralCharge_eq_one E.ι E'.ι
      (box ℂ (RevBraided E.carrier) E'.carrier) hθP hM E.isMinimalExtension
      E'.isMinimalExtension hL hθL hfull
      (fun b => (canonicalAlgebra.freeIso E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier)).app b)
      hψm eψ hβψ hψ h1
  exact isEquivalentExtension_of_boson_centralizer_central E.ι E'.ι E.isMinimalExtension
    E'.isMinimalExtension (box ℂ (RevBraided E.carrier) E'.carrier) hT hb
    (canonicalAlgebra.freeIso E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier)) hκ eψ hψ G u hG
    e he εe hβ hGe

/-- **Modular extensions with the same charge have the same class.**  Two modular extensions
of a super-modular category `B` with the same charge have the same class in the set `Mext B`
of the modular extensions of `B` up to equivalence. -/
theorem mk_eq_mk_of_charge_eq (θ : 𝟭 B ≅ 𝟭 B) (hB : IsSuperModular B θ)
    (E E' : ModularExtension B) (h : E.charge = E'.charge) : Mext.mk E = Mext.mk E' :=
  mk_eq_mk_of_isEquivalentExtension E E' (isEquivalentExtension_of_charge_eq hB E E' h)

end ModularExtension

end TensorCat
