/-
The charge of a modular extension equivalent to the local modules over the algebra of a
diagonal boson.
-/
import Canon.Lemmas.DeligneProduct.Solvable.Fusion
import Canon.Lemmas.ModularExtension.Mext.Charge
import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.ModularExtension.SixteenFold
import Canon.Lemmas.ModularExtension.SlightlyDegenerateModels
import Canon.Lemmas.TensorCat.BosonTwist
import Canon.Lemmas.TensorCat.DeligneCharge
import Canon.Lemmas.TensorCat.FreeMod.CentralCharge
import Canon.Lemmas.TensorCat.LocalBridge.Equivalence
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.RevBraided
import Canon.ModularExtension.Product

/-!
# The charge of a product of modular extensions over super vector spaces

Let `C` be a braided fusion category over `ℂ` with trivial Müger centre and a ribbon structure
`θ` of positive dimensions, and `A` a condensable algebra of `C` with `θ_A = 𝟙`.  The
centralizer `K'` of the image of `C` in the Drinfeld centre of the category of `A`-modules has
a ribbon structure of positive dimensions whose central charge is the inverse of that of `C`
(`TensorCat.ProjMod.exists_isPositiveTwist_centralizer_central`), so the reverse of `K'` has
the central charge of `C`.  Hence a modular extension whose carrier is equivalent to the
category of local `A`-modules has the charge `ξ(C)` as soon as the local modules are
equivalent to the reverse of `K'`.

For a Deligne product `P` of the carriers of two modular extensions and the algebra
`A = 𝟙 ⊕ T (x, y)` of two objects that braid with themselves by `-1`, the diagonal object is
a boson, `θ_A = 𝟙` for the product of the two positive ribbon structures, and `ξ(P)` is the
product of the two charges.  The local modules are equivalent to the reverse of `K'` by
`TensorCat.LocalMod.toCentralizer`, so the charge of a product over super vector spaces of two
modular extensions is the product of their charges.

## Main results

* `TensorCat.IsBosonSum.of_binaryBicone`: an algebra on `𝟙 ⊕ X` with unit the inclusion and
  multiplication `X ⊗ X ≅ 𝟙` is a boson sum.
* `TensorCat.ModularExtension.charge_eq_centralCharge_of_localMod`: the charge of a modular
  extension equivalent to the local modules over a condensable algebra.
* `TensorCat.ModularExtension.charge_eq_mul_of_localMod_of_isBosonSum`: the charge of a modular
  extension equivalent to the local modules over the algebra of a diagonal boson in a Deligne
  product of two modular extensions is the product of their charges.
* `TensorCat.ModularExtension.charge_eq_mul_of_isProductOverSVec`: the charge of a product
  over super vector spaces is the product of the charges.
-/

open CategoryTheory MonoidalCategory Limits MonObj

universe v v₁ u u₁ u₂ u₃

namespace TensorCat

section BosonSum

variable {C : Type u} [Category.{v} C] [Preadditive C] [MonoidalCategory C]

/-- An algebra `A` on a direct sum of the unit object and an object `X`, whose unit is the
inclusion of the unit object and whose multiplication on `X ⊗ X` is an isomorphism
`φ : X ⊗ X ≅ 𝟙` followed by the unit, is the boson sum of `X` along `φ`, for the inclusion of
`X` and the two projections of the direct sum. -/
theorem IsBosonSum.of_binaryBicone {A : C} [MonObj A] {X : C} {b : BinaryBicone (𝟙_ C) X}
    (hb : b.IsBilimit) (e : A ≅ b.pt) (hη : η[A] ≫ e.hom = b.inl) (φ : X ⊗ X ≅ 𝟙_ C)
    (hμ : ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    IsBosonSum A (b.inr ≫ e.inv) (e.hom ≫ b.fst) (e.hom ≫ b.snd) φ where
  one_comp_p := by rw [reassoc_of% hη, b.inl_fst]
  r_comp_q := by simp
  one_comp_q := by rw [reassoc_of% hη, b.inl_snd]
  r_comp_p := by simp
  total := by
    have h1 : η[A] = b.inl ≫ e.inv := by
      rw [← hη, Category.assoc, e.hom_inv_id, Category.comp_id]
    rw [h1]
    calc (e.hom ≫ b.fst) ≫ b.inl ≫ e.inv + (e.hom ≫ b.snd) ≫ b.inr ≫ e.inv
        = e.hom ≫ (b.fst ≫ b.inl + b.snd ≫ b.inr) ≫ e.inv := by
          simp only [Preadditive.comp_add, Preadditive.add_comp, Category.assoc]
      _ = 𝟙 A := by rw [IsBilimit.binary_total hb, Category.id_comp, e.hom_inv_id]
  mul := hμ

end BosonSum

namespace ModularExtension

variable {B : Type u₁} [Category.{v₁} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

section LocalMod

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [MonoidalPreadditive C] [MonoidalLinear ℂ C] [RightRigidCategory C]
  [HasCoequalizers C] [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : C, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {A : C} [MonObj A] [IsCommMonObj A] {θ : 𝟭 C ≅ 𝟭 C}

/-- **The charge of a modular extension equivalent to a category of local modules.**  Let `θ`
be a ribbon structure of positive dimensions on a braided fusion category `C` over `ℂ` with
trivial Müger centre, and `A` a condensable algebra of `C` with `θ_A = 𝟙`.  Let `E` be a
modular extension whose carrier is equivalent, by a `ℂ`-linear braided equivalence, to the
category of local `A`-modules, and suppose that the local `A`-modules are equivalent, by a
`ℂ`-linear braided equivalence, to the reverse of the centralizer of the image of `C` in the
Drinfeld centre of the category of `A`-modules.  Then the charge of `E` is the central charge
of `C`: the centralizer has the inverse central charge, and its reverse the inverse of that. -/
theorem charge_eq_centralCharge_of_localMod (E : ModularExtension B)
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hM : HasTrivialMugerCenter C)
    (hA : IsCondensable ℂ A) (hA' : θ.hom.app A = 𝟙 A)
    (H : E.carrier ⥤ LocalMod A) [H.Braided] [H.IsEquivalence] [H.Additive] [H.Linear ℂ]
    (F : LocalMod A ⥤ RevBraided (centralizer (ProjMod.central A).essImage).FullSubcategory)
    [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    E.charge = centralCharge (RingHom.id ℂ) θ := by
  obtain ⟨-, hK, r, θ', hθ', hξ⟩ :=
    ProjMod.exists_isPositiveTwist_centralizer_central hθ hM hA hA'
  have hθR : IsPositiveTwist (RingHom.id ℂ) (RevBraided.twist θ') :=
    (RevBraided.isPositiveTwist_twist_iff _).2 hθ'
  rw [E.charge_eq_centralCharge_of_equivalence (H ⋙ F) hθR,
    RevBraided.centralCharge_twist (hθ'.isModular hK) hθ']
  exact (eq_inv_of_mul_eq_one_left hξ).symm

end LocalMod

section Product

variable {B₂ : Type u₂} [Category.{v₁} B₂] [Preadditive B₂] [Linear ℂ B₂] [MonoidalCategory B₂]
  [BraidedCategory B₂]
  {B₃ : Type u₃} [Category.{v₁} B₃] [Preadditive B₃] [Linear ℂ B₃] [MonoidalCategory B₃]
  [BraidedCategory B₃]
  {E₁ : ModularExtension B} {E₂ : ModularExtension B₂} {E₃ : ModularExtension B₃}
  {P : Type u} [Category.{v₁} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
  [HasCoequalizers P] [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
  [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
  {T : E₁.carrier × E₂.carrier ⥤ P} [T.Monoidal] {A : P} [MonObj A] [IsCommMonObj A]

/-- **The charge of the condensation of a diagonal boson.**  Let `T : M × K ⥤ P` exhibit `P` as
the Deligne product of the carriers of two modular extensions `E₁` and `E₂`, compatibly with
the braidings, let `x` and `y` be objects of `M` and `K` whose braidings with themselves are
`-1`, and let `A` be a condensable algebra of `P` that is the boson sum of `T (x, y)`.  Let
`E₃` be a modular extension whose carrier is equivalent, by a `ℂ`-linear braided equivalence,
to the category of local `A`-modules, and suppose that the local `A`-modules are equivalent,
by a `ℂ`-linear braided equivalence, to the reverse of the centralizer of the image of `P` in
the Drinfeld centre of the category of `A`-modules.  Then the charge of `E₃` is the product of
the charges of `E₁` and `E₂`. -/
theorem charge_eq_mul_of_localMod_of_isBosonSum (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) (hA : IsCondensable ℂ A) {x : E₁.carrier} {y : E₂.carrier}
    (hx : (β_ x x).hom = -𝟙 (x ⊗ x)) (hy : (β_ y y).hom = -𝟙 (y ⊗ y))
    {r : T.obj (x, y) ⟶ A} {p : A ⟶ 𝟙_ P} {q : A ⟶ T.obj (x, y)}
    {φ : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ P} (hbos : IsBosonSum A r p q φ)
    (H : E₃.carrier ⥤ LocalMod A) [H.Braided] [H.IsEquivalence] [H.Additive] [H.Linear ℂ]
    (F : LocalMod A ⥤ RevBraided (centralizer (ProjMod.central A).essImage).FullSubcategory)
    [F.Braided] [F.IsEquivalence] [F.Additive] [F.Linear ℂ] :
    E₃.charge = E₁.charge * E₂.charge := by
  let r₁ : RightRigidCategory E₁.carrier :=
    (IsMultitensor.rigidCategory ℂ E₁.carrier).toRightRigidCategory
  let r₂ : RightRigidCategory E₂.carrier :=
    (IsMultitensor.rigidCategory ℂ E₂.carrier).toRightRigidCategory
  have hP : IsFusion ℂ P := hT.isFusion
  let rP : RightRigidCategory P := (IsMultitensor.rigidCategory ℂ P).toRightRigidCategory
  obtain ⟨θ₁, hθ₁⟩ := E₁.exists_isPositiveTwist
  obtain ⟨θ₂, hθ₂⟩ := E₂.exists_isPositiveTwist
  obtain ⟨θP, hprod⟩ := hT.exists_isProdTwist θ₁ θ₂
  have hθP : IsPositiveTwist (RingHom.id ℂ) θP := hprod.isPositiveTwist hT hb hθ₁ hθ₂
  have hM : HasTrivialMugerCenter P :=
    hasTrivialMugerCenter_of_isDeligneProduct hT hb E₁.isMinimalExtension.hasTrivialMugerCenter
      E₂.isMinimalExtension.hasTrivialMugerCenter
  have hββ : (β_ (T.obj (x, y)) (T.obj (x, y))).hom = 𝟙 _ := by
    have hx' : (β_ x x).hom = (-1 : ℂ) • 𝟙 (x ⊗ x) := by rw [hx, neg_smul, one_smul]
    have hy' : (β_ y y).hom = (-1 : ℂ) • 𝟙 (y ⊗ y) := by rw [hy, neg_smul, one_smul]
    rw [hb.braiding_map_eq_smul hT hx' hy']
    norm_num
  have hA' : θP.hom.app A = 𝟙 A := hbos.twist_app_eq_id hθP hββ
  rw [E₃.charge_eq_centralCharge_of_localMod hθP hM hA hA' H F,
    centralCharge_eq_mul_of_isPositiveTwist hT hb hθ₁ hθ₂ hθP, E₁.charge_eq hθ₁,
    E₂.charge_eq hθ₂]

end Product

section SVec

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- **The charge of a product over super vector spaces is the product of the charges.**  If
the modular extension `E₃` of a braided category `B` is a product over `sVec` of the modular
extension `E₁` of `B` and the modular extension `E₂` of `sVec`, then the charge of `E₃` is the
product of the charges of `E₁` and `E₂`.  The carrier of `E₃` is equivalent to the local
modules over the algebra `𝟙 ⊕ T (ι ψ, ι' f)` of the diagonal fermion in a Deligne product of
the carriers of `E₁` and `E₂`; the two fermions braid with themselves by `-1`, and the local
modules are the reverse of the centralizer of the image of the Deligne product in the Drinfeld
centre of the modules. -/
theorem charge_eq_mul_of_isProductOverSVec (E₁ : ModularExtension B)
    (E₂ : ModularExtension SVec.1) (E₃ : ModularExtension B)
    (h : IsProductOverSVec E₁ E₂ E₃) : E₃.charge = E₁.charge * E₂.charge := by
  obtain ⟨j, _, hja, -, -, -, -, P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hb, A, _, _, hA,
    ⟨b, e, ⟨hbl⟩, hηe, φ, hμ⟩, H, _, hHe, hHa, hHl, -⟩ := h
  have hP : IsFusion ℂ P := hT.isFusion
  have : IsIdempotentComplete P := by
    let _ := IsLocallyFinite.toAbelian ℂ P
    infer_instance
  exact charge_eq_mul_of_localMod_of_isBosonSum hT hb hA
    (braiding_self_eq_neg_id_of_braided E₁.ι _ (braiding_map_fermion j))
    (braiding_map_fermion E₂.ι) (IsBosonSum.of_binaryBicone hbl e hηe φ hμ) H
    (LocalMod.toCentralizer hA.2.1)

end SVec

end ModularExtension

end TensorCat
