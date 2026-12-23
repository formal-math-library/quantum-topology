/-
The ratio of the charges of two modular extensions of a super-modular category is a sixteenth
root of unity.
-/
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraHom
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraIso
import Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebraTwist
import Canon.Lemmas.ModularExtension.Mext.CanonicalFermion
import Canon.Lemmas.ModularExtension.Mext.Charge
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.DeligneProductDagger

/-!
# The ratio of the charges of two modular extensions

Let `B` be a super-modular category and `E`, `E'` two modular extensions of `B`, with carriers
`N` and `N'`.  The quotient of their multiplicative central charges is a sixteenth root of
unity.

The quotient is the central charge of the Deligne product `P` of `N` with the reverse braiding
and `N'`, for the ribbon structure that gives every simple object a positive dimension
(`TensorCat.DeligneProduct.centralCharge_eq_inv_mul`).  The canonical algebra `L` of `B` in `P`
(`Canon.Lemmas.ModularExtension.Mext.CanonicalAlgebra`) is condensable, the twist of `P` is
trivial on it, and over it the two copies of `B` in `P` become isomorphic; so the centralizer
of the image of `P` in the Drinfeld centre of the category of `L`-modules is a minimal
extension of super vector spaces, whose central charge is the inverse of that of `P` and is a
sixteenth root of unity (`TensorCat.canonicalAlgebra.centralCharge_pow_sixteen`).

* `TensorCat.ModularExtension.charge_div_charge_pow_sixteen`: the statement.
-/

universe v u

open CategoryTheory CategoryTheory.Limits MonoidalCategory

namespace TensorCat

namespace ModularExtension

attribute [local instance] matCompletionLinear

open DeligneProduct

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B] [RightRigidCategory B] [IsFusion ℂ B] [DaggerCategory B]
  [IsUnitaryBraidedFusion B]

/-- **The charges of two modular extensions differ by a sixteenth root of unity.**  For two
modular extensions `E` and `E'` of a super-modular category, the quotient of the
multiplicative central charges of `E'` and of `E` is a sixteenth root of unity. -/
theorem charge_div_charge_pow_sixteen (θ : 𝟭 B ≅ 𝟭 B) (hB : IsSuperModular B θ)
    (E E' : ModularExtension B) : (E'.charge / E.charge) ^ 16 = 1 := by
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
  -- the product `P = E.carrier^rev ⊠ E'.carrier`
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
  obtain ⟨θP, hθP'⟩ := hT.exists_isProdTwist (RevBraided.twist θN) θN'
  have hθP : IsPositiveTwist (RingHom.id ℂ) θP :=
    hθP'.isPositiveTwist hT hb ((RevBraided.isPositiveTwist_twist_iff (RingHom.id ℂ)).2 hθN) hθN'
  -- the canonical algebra of `B` in `P`
  have hL := canonicalAlgebra.isCondensable E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier)
  have hθL := canonicalAlgebra.twist_app_eq_id E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier) hT hb hθN hθN' hθP
  have := canonicalAlgebra.full_fstFunctor_comp_free E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier)
  have hfull : (RevBraided.toRev E.ι ⋙ fstFunctor (box ℂ (RevBraided E.carrier) E'.carrier) ⋙
      ProjMod.free (canonicalAlgebra E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier))).Full :=
    inferInstance
  have h16 := canonicalAlgebra.centralCharge_pow_sixteen E.ι E'.ι
    (box ℂ (RevBraided E.carrier) E'.carrier) hθP hM E.isMinimalExtension E'.isMinimalExtension
    hL hθL hfull
    (fun b => (canonicalAlgebra.freeIso E.ι E'.ι (box ℂ (RevBraided E.carrier) E'.carrier)).app b)
    hψm eψ hβψ hψ
  rw [DeligneProduct.centralCharge_eq_inv_mul E.isMinimalExtension.hasTrivialMugerCenter hθN
    hθN' hθP, ← E.charge_eq hθN, ← E'.charge_eq hθN'] at h16
  rwa [div_eq_inv_mul]

end ModularExtension

end TensorCat
