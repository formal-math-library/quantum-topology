/-
The diagonal boson of the Deligne product with a minimal extension of super vector spaces.
-/
import Canon.Lemmas.DeligneProduct.FirstVariable
import Canon.Lemmas.ModularExtension.Sixteen.DiagonalBoson
import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.TensorCat.DeligneProductDagger
import Canon.Lemmas.TensorCat.FreeMod.Boson
import Canon.Lemmas.TensorCat.UnitaryIso

/-!
# The diagonal boson of a Deligne product and its algebra

Let `N` and `I` be unitary braided fusion categories, `f` an object of `N` and `ψ` an object of
`I`, each with tensor square the unit object and braiding `-1` with itself.  In the Deligne product
`N ⊠ I` the object `b = f ⊠ ψ` has tensor square the unit object, by a unitary isomorphism, and
braids with itself trivially.  When `ψ` is not the unit object, the orthogonal sum `𝟙 ⊕ b` is a
commutative condensable algebra `A`, a special Frobenius algebra for the dagger of its
multiplication (`TensorCat.IsBosonSum`).

This is the algebra whose local modules give the product of a modular extension `N` of a
super-modular category with a minimal extension `I` of super vector spaces: `f` is the image
of the transparent fermion and `ψ` the image of the fermion of super vector spaces.

## Main definitions and results

* `TensorCat.DeligneProduct.boxSquareIso`, `TensorCat.DeligneProduct.dagger_boxSquareIso_hom`:
  the isomorphism `(x ⊠ y) ⊗ (x ⊠ y) ≅ 𝟙` from `x ⊗ x ≅ 𝟙` and `y ⊗ y ≅ 𝟙`, unitary when
  these are.
* `TensorCat.DeligneProduct.braiding_box_self_of_neg`: `f ⊠ ψ` braids with itself trivially.
* `TensorCat.DeligneProduct.hom_unit_box_eq_zero`,
  `TensorCat.DeligneProduct.hom_box_unit_tensor_box_eq_zero`: there is no non-zero morphism
  `𝟙 ⟶ x ⊠ ψ`, nor `x ⊠ 𝟙 ⟶ (x' ⊠ 𝟙) ⊗ (f ⊠ ψ)`, when there is none `𝟙 ⟶ ψ`.
* `TensorCat.DeligneProduct.exists_isCondensable_isBosonSum_box`: the algebra `𝟙 ⊕ (f ⊠ ψ)`;
  `TensorCat.DeligneProduct.exists_isCondensable_isBosonSum_box_fermion`: the same for `ψ` the
  image of the fermion in a minimal extension of super vector spaces.
* `TensorCat.DeligneProduct.centralize_box_unit_of_isBosonSum`: the objects `x ⊠ 𝟙` with `x`
  centralizing `f` centralize the algebra.
* `TensorCat.DeligneProduct.full_prod'_const_comp_box_comp_free`,
  `TensorCat.DeligneProduct.faithful_prod'_const_comp_box_comp_free`: the functor
  `c ↦ (ι c ⊠ 𝟙) ⊗ A` to the modules over the algebra is full and faithful when `ι` is.
-/

open CategoryTheory MonoidalCategory

universe v v₃ u₁ u₂ u₃

namespace TensorCat

namespace DeligneProduct

attribute [local instance] matCompletionLinear Mat_.daggerCategory

open DaggerCategory Functor.LaxMonoidal Functor.OplaxMonoidal

section Square

variable {N : Type u₁} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [MonoidalPreadditive N] [MonoidalLinear ℂ N]
  {I : Type u₂} [Category.{v} I] [Preadditive I] [Linear ℂ I] [MonoidalCategory I]
  [MonoidalPreadditive I] [MonoidalLinear ℂ I]

/-- The isomorphism from the tensor square of the image `x ⊠ y` of a pair of objects to the unit
object of the Deligne product, from isomorphisms `x ⊗ x ≅ 𝟙` and `y ⊗ y ≅ 𝟙`. -/
noncomputable def boxSquareIso {x : N} {y : I} (ex : x ⊗ x ≅ 𝟙_ N) (ey : y ⊗ y ≅ 𝟙_ I) :
    (box ℂ N I).obj (x, y) ⊗ (box ℂ N I).obj (x, y) ≅ 𝟙_ (DeligneProduct ℂ N I) :=
  Functor.Monoidal.μIso (box ℂ N I) (x, y) (x, y) ≪≫ (box ℂ N I).mapIso (Iso.prod ex ey) ≪≫
    (Functor.Monoidal.εIso (box ℂ N I)).symm

variable [DaggerCategory N] [DaggerCategory I]

/-- The isomorphism `(x ⊠ y) ⊗ (x ⊠ y) ≅ 𝟙` is unitary when the isomorphisms `x ⊗ x ≅ 𝟙` and
`y ⊗ y ≅ 𝟙` are. -/
theorem dagger_boxSquareIso_hom {x : N} {y : I} (ex : x ⊗ x ≅ 𝟙_ N) (ey : y ⊗ y ≅ 𝟙_ I)
    (hex : dagger ex.hom = ex.inv) (hey : dagger ey.hom = ey.inv) :
    dagger (boxSquareIso ex ey).hom = (boxSquareIso ex ey).inv := by
  have hη : dagger (η (box ℂ N I)) = ε (box ℂ N I) := by
    rw [← dagger_ε_box, dagger_dagger]
  change dagger (μ (box ℂ N I) (x, y) (x, y) ≫ (box ℂ N I).map (Prod.mkHom ex.hom ey.hom) ≫
    η (box ℂ N I)) = (ε (box ℂ N I) ≫ (box ℂ N I).map (Prod.mkHom ex.inv ey.inv)) ≫
      δ (box ℂ N I) (x, y) (x, y)
  rw [dagger_comp, dagger_comp, hη, dagger_box_map, dagger_μ_box, hex, hey]

end Square

section Boson

variable {N : Type u₁} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [MonoidalPreadditive N] [MonoidalLinear ℂ N] [BraidedCategory N] [IsFusion ℂ N]
  [DaggerCategory N] [IsUnitaryFusion N]
  {I : Type u₂} [Category.{v} I] [Preadditive I] [Linear ℂ I] [MonoidalCategory I]
  [MonoidalPreadditive I] [MonoidalLinear ℂ I] [BraidedCategory I] [IsFusion ℂ I]
  [DaggerCategory I] [IsUnitaryFusion I]

omit [IsFusion ℂ N] [DaggerCategory N] [IsUnitaryFusion N] [IsFusion ℂ I] [DaggerCategory I]
  [IsUnitaryFusion I] in
/-- The image `f ⊠ ψ` of two objects that braid with themselves by `-1` braids with itself
trivially. -/
theorem braiding_box_self_of_neg {f : N} {ψ : I} (hf : (β_ f f).hom = -𝟙 (f ⊗ f))
    (hψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ)) :
    (β_ ((box ℂ N I).obj (f, ψ)) ((box ℂ N I).obj (f, ψ))).hom = 𝟙 _ := by
  have hx : (β_ f f).hom = (-1 : ℂ) • 𝟙 (f ⊗ f) := by rw [hf, neg_smul, one_smul]
  have hy : (β_ ψ ψ).hom = (-1 : ℂ) • 𝟙 (ψ ⊗ ψ) := by rw [hψ, neg_smul, one_smul]
  rw [(isProdBraided_box ℂ N I).braiding_map_eq_smul (isDeligneProduct_box ℂ N I) hx hy]
  norm_num

omit [BraidedCategory N] [IsFusion ℂ N] [DaggerCategory N] [IsUnitaryFusion N]
  [BraidedCategory I] [IsFusion ℂ I] [DaggerCategory I] [IsUnitaryFusion I] in
/-- There is no non-zero morphism from the unit object to `x ⊠ ψ` when there is none from the
unit object to `ψ`. -/
theorem hom_unit_box_eq_zero (x : N) {ψ : I} (hψ0 : ∀ g : 𝟙_ I ⟶ ψ, g = 0)
    (g : 𝟙_ (DeligneProduct ℂ N I) ⟶ (box ℂ N I).obj (x, ψ)) : g = 0 := by
  have h2 : Functor.OplaxMonoidal.η (box ℂ N I) ≫ g = 0 :=
    (isDeligneProduct_box ℂ N I).eq_zero_of_right (X := 𝟙_ N) (Y := 𝟙_ I) hψ0 _
  rw [← Category.id_comp g, ← Functor.Monoidal.ε_η (box ℂ N I), Category.assoc, h2,
    Limits.comp_zero]

open MonObj in
/-- **The unitary condensable algebra of the diagonal boson of a Deligne product.**  Let `N` and
`I` be unitary braided fusion categories, `f : N` and `ψ : I` objects with tensor square the unit
object and braiding `-1` with themselves, and suppose that there is no non-zero morphism `𝟙 ⟶ ψ`.
Then there are a unitary isomorphism `φ : b ⊗ b ≅ 𝟙` for `b = f ⊠ ψ` and a commutative condensable
algebra `A` with an isometry `r : b ⟶ A` such that `A` is the orthogonal sum of `𝟙`, included by
the unit, and of `b`, included by `r`, and the square of `r` is the unit of `A` along `φ`. -/
theorem exists_isCondensable_isBosonSum_box {f : N} (ef : f ⊗ f ≅ 𝟙_ N)
    (hf : (β_ f f).hom = -𝟙 (f ⊗ f)) {ψ : I} (eψ : ψ ⊗ ψ ≅ 𝟙_ I) (hψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ))
    (hψ0 : ∀ g : 𝟙_ I ⟶ ψ, g = 0) :
    ∃ (φ : (box ℂ N I).obj (f, ψ) ⊗ (box ℂ N I).obj (f, ψ) ≅ 𝟙_ (DeligneProduct ℂ N I))
      (A : DeligneProduct ℂ N I) (_ : MonObj A) (_ : IsCommMonObj A)
      (r : (box ℂ N I).obj (f, ψ) ⟶ A),
      dagger φ.hom = φ.inv ∧ IsCondensable ℂ A ∧ IsBosonSum A r (dagger η[A]) (dagger r) φ := by
  obtain ⟨uf, huf⟩ := exists_unitary_iso_of_isCStarPositive IsCStarCat.cstarPositive ef
  obtain ⟨uψ, huψ⟩ := exists_unitary_iso_of_isCStarPositive IsCStarCat.cstarPositive eψ
  let _ := isFusion N I
  have := isUnitaryFusion (K := N) (L := I)
  have hφ := dagger_boxSquareIso_hom uf uψ huf huψ
  obtain ⟨A, i₁, i₂, r, hA, hsum⟩ :=
    exists_isCondensable_isBosonSum ((box ℂ N I).obj (f, ψ)) (boxSquareIso uf uψ) hφ
      (braiding_box_self_of_neg hf hψ) (hom_unit_box_eq_zero f hψ0)
  exact ⟨boxSquareIso uf uψ, A, i₁, i₂, r, hφ, hA, hsum⟩

open MonObj in
/-- The unitary condensable algebra `𝟙 ⊕ (f ⊠ ψ)` for `ψ` the image of the fermion in a minimal
extension `ι' : sVec ⥤ I` of super vector spaces. -/
theorem exists_isCondensable_isBosonSum_box_fermion {f : N} (ef : f ⊗ f ≅ 𝟙_ N)
    (hf : (β_ f f).hom = -𝟙 (f ⊗ f))
    {ι' : SVec.1 ⥤ I} [ι'.Braided] (hι' : IsMinimalExtension ι') :
    ∃ (φ : (box ℂ N I).obj (f, ι'.obj SVec.fermion) ⊗ (box ℂ N I).obj (f, ι'.obj SVec.fermion) ≅
        𝟙_ (DeligneProduct ℂ N I))
      (A : DeligneProduct ℂ N I) (_ : MonObj A) (_ : IsCommMonObj A)
      (r : (box ℂ N I).obj (f, ι'.obj SVec.fermion) ⟶ A),
      dagger φ.hom = φ.inv ∧ IsCondensable ℂ A ∧ IsBosonSum A r (dagger η[A]) (dagger r) φ := by
  have := hι'.additive
  obtain ⟨eψ⟩ := nonempty_map_fermion_tensor_iso_unit ι'
  exact exists_isCondensable_isBosonSum_box ef hf eψ (braiding_map_fermion ι')
    hι'.hom_unit_fermion_eq_zero

omit [IsFusion ℂ N] [DaggerCategory N] [IsUnitaryFusion N] [IsFusion ℂ I] [DaggerCategory I]
  [IsUnitaryFusion I] in
open MonObj in
/-- The objects `x ⊠ 𝟙`, for `x` centralizing `f`, centralize the algebra `𝟙 ⊕ (f ⊠ ψ)`. -/
theorem centralize_box_unit_of_isBosonSum {f : N} {ψ : I} {A : DeligneProduct ℂ N I} [MonObj A]
    {r : (box ℂ N I).obj (f, ψ) ⟶ A} {p : A ⟶ 𝟙_ (DeligneProduct ℂ N I)}
    {q : A ⟶ (box ℂ N I).obj (f, ψ)}
    {φ : (box ℂ N I).obj (f, ψ) ⊗ (box ℂ N I).obj (f, ψ) ≅ 𝟙_ (DeligneProduct ℂ N I)}
    (h : IsBosonSum A r p q φ) {x : N} (hx : Centralize x f) :
    Centralize ((box ℂ N I).obj (x, 𝟙_ I)) A :=
  (h.centralize ((isProdBraided_box ℂ N I).centralize_obj_obj hx.symm
    (centralize_unit_right ψ))).symm

omit [BraidedCategory N] [IsFusion ℂ N] [DaggerCategory N] [IsUnitaryFusion N]
  [BraidedCategory I] [IsFusion ℂ I] [DaggerCategory I] [IsUnitaryFusion I] in
/-- There is no non-zero morphism from `x ⊠ 𝟙` to `(x' ⊠ 𝟙) ⊗ (f ⊠ ψ)` when there is none from
the unit object to `ψ`. -/
theorem hom_box_unit_tensor_box_eq_zero (x x' f : N) {ψ : I} (hψ0 : ∀ g : 𝟙_ I ⟶ ψ, g = 0)
    (g : (box ℂ N I).obj (x, 𝟙_ I) ⟶ (box ℂ N I).obj (x', 𝟙_ I) ⊗ (box ℂ N I).obj (f, ψ)) :
    g = 0 := by
  have h0 : ∀ t : 𝟙_ I ⟶ 𝟙_ I ⊗ ψ, t = 0 := fun t => by
    rw [← cancel_mono (λ_ ψ).hom, hψ0 (t ≫ (λ_ ψ).hom), Limits.zero_comp]
  have h2 : g ≫ Functor.LaxMonoidal.μ (box ℂ N I) (x', 𝟙_ I) (f, ψ) = 0 :=
    (isDeligneProduct_box ℂ N I).eq_zero_of_right (X := x) (X' := x' ⊗ f) h0 _
  rw [← Category.comp_id g, ← Functor.Monoidal.μ_δ (box ℂ N I) (x', 𝟙_ I) (f, ψ),
    reassoc_of% h2, Limits.zero_comp]

end Boson

section Free

variable {N : Type u₁} [Category.{v} N] [Preadditive N] [Linear ℂ N] [MonoidalCategory N]
  [MonoidalPreadditive N] [MonoidalLinear ℂ N]
  {I : Type u₂} [Category.{v} I] [Preadditive I] [Linear ℂ I] [MonoidalCategory I]
  [MonoidalPreadditive I] [MonoidalLinear ℂ I] [IsFusion ℂ I]
  {B : Type u₃} [Category.{v₃} B] (ι : B ⥤ N)
  {f : N} {ψ : I} {A : DeligneProduct ℂ N I} [MonObj A]
  {r : (box ℂ N I).obj (f, ψ) ⟶ A} {p : A ⟶ 𝟙_ (DeligneProduct ℂ N I)}
  {q : A ⟶ (box ℂ N I).obj (f, ψ)}
  {φ : (box ℂ N I).obj (f, ψ) ⊗ (box ℂ N I).obj (f, ψ) ≅ 𝟙_ (DeligneProduct ℂ N I)}

/-- The functor `c ↦ (ι c ⊠ 𝟙) ⊗ A` to the modules over the algebra `A = 𝟙 ⊕ (f ⊠ ψ)` is full
when `ι` is full and there is no non-zero morphism `𝟙 ⟶ ψ`. -/
theorem full_prod'_const_comp_box_comp_free (h : IsBosonSum A r p q φ) [ι.Full]
    (hψ0 : ∀ g : 𝟙_ I ⟶ ψ, g = 0) :
    ((Functor.prod' ι ((Functor.const B).obj (𝟙_ I)) ⋙ box ℂ N I) ⋙ ProjMod.free A).Full := by
  have hs : Simple (𝟙_ I) := IsFusion.simple_unit ℂ I
  have := (isDeligneProduct_box ℂ N I).full_prod'_const_comp ι (𝟙_ I)
    (fun g => IsLocallyFinite.exists_eq_smul_id_of_simple ℂ _ hs g)
  exact h.full_comp_free _ (fun d d' g => hom_box_unit_tensor_box_eq_zero _ _ f hψ0 g)

/-- The functor `c ↦ (ι c ⊠ 𝟙) ⊗ A` to the modules over the algebra `A = 𝟙 ⊕ (f ⊠ ψ)` is
faithful when `ι` is. -/
theorem faithful_prod'_const_comp_box_comp_free (h : IsBosonSum A r p q φ) [ι.Faithful] :
    ((Functor.prod' ι ((Functor.const B).obj (𝟙_ I)) ⋙ box ℂ N I) ⋙ ProjMod.free A).Faithful := by
  have hs : Simple (𝟙_ I) := IsFusion.simple_unit ℂ I
  have := (isDeligneProduct_box ℂ N I).faithful_prod'_const_comp ι (𝟙_ I) (id_nonzero (𝟙_ I))
  exact h.faithful_comp_free _

end Free

end DeligneProduct

end TensorCat
