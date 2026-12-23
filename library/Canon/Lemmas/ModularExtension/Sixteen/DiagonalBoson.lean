import Canon.Lemmas.ModularExtension.Sixteen.Structure
import Canon.Lemmas.TensorCat.Centralizer
import Canon.Lemmas.TensorCat.CentralizerFunctor
import Canon.Lemmas.TensorCat.DeligneProductPremodular
import Canon.Lemmas.TensorCat.LocalModule.BosonAlgebra
import Canon.TensorCat.Condensable
import Canon.TensorCat.Deligne
import Canon.TensorCat.ProdBraided

/-!
# The diagonal boson of a Deligne product and its algebra

Let `T : M × K ⥤ P` exhibit a braided linear monoidal category `P` as the Deligne product of
`M` and `K`, braided for the product braiding.  If `x` and `y` are objects of `M` and `K` with
`x ⊗ x ≅ 𝟙` and `y ⊗ y ≅ 𝟙` whose braidings with themselves are scalars with product `1`
(two fermions, for example), the diagonal object `T (x, y)` is a boson of order two, and
`𝟙 ⊕ T (x, y)` carries a condensable algebra structure
(`TensorCat.exists_isCondensable_of_boson`).  For minimal extensions `ι : sVec ⥤ M` and
`ι' : sVec ⥤ K` of super vector spaces and the images of the fermion, this is the algebra that
the product of the two extensions condenses; the objects `T (ι c, 𝟙)` centralize it.

## Main results

* `TensorCat.IsProdBraided.centralize_obj_obj`: `T (x, y)` and `T (x', y')` centralize each other
  when `x`, `x'` and `y`, `y'` do.
* `TensorCat.IsProdBraided.braiding_map_eq_smul`: the braiding of `T (x, y)` with itself is the
  product of the scalars of `x` and `y`.
* `TensorCat.IsDeligneProduct.exists_isCondensable_map`: the condensable algebra on
  `𝟙 ⊕ T (x, y)`.
* `TensorCat.IsDeligneProduct.exists_isCondensable_map_fermion`: the algebra for a transparent
  fermion of a category embedded in `M` and a fermion of `K`.
* `TensorCat.Sixteen.exists_isCondensable_diagonal`: the algebra `𝟙 ⊕ T (ι f, ι' f)` for two
  minimal extensions of `sVec`, centralized by the objects `T (ι c, 𝟙)`.
-/

universe v v₄ u₁ u₂ u₃ u₄

namespace TensorCat

open CategoryTheory MonoidalCategory Limits Functor.LaxMonoidal Functor.OplaxMonoidal

section ProdBraided

variable {M : Type u₁} [Category.{v} M] [MonoidalCategory M] [BraidedCategory M]
  {K : Type u₂} [Category.{v} K] [MonoidalCategory K] [BraidedCategory K]
  {P : Type u₃} [Category.{v} P] [MonoidalCategory P] [BraidedCategory P]
  {T : M × K ⥤ P} [T.Monoidal]

/-- For a monoidal functor `T : M × K ⥤ P` that is braided for the product braiding, the
objects `T (x, y)` and `T (x', y')` centralize each other when `x` and `x'` do in `M` and `y`
and `y'` do in `K`. -/
theorem IsProdBraided.centralize_obj_obj (hT : IsProdBraided T) {x x' : M} {y y' : K}
    (hx : Centralize x x') (hy : Centralize y y') :
    Centralize (T.obj (x, y)) (T.obj (x', y')) := by
  have h1 := hT x x' y y'
  have h2 := hT x' x y' y
  have h3 : Prod.mkHom (β_ x x').hom (β_ y y').hom ≫ Prod.mkHom (β_ x' x).hom (β_ y' y).hom =
      𝟙 ((x, y) ⊗ (x', y') : M × K) := Prod.ext hx hy
  unfold Centralize
  rw [← cancel_mono (μ T (x, y) (x', y')), Category.assoc, ← h2, ← reassoc_of% h1, ← T.map_comp,
    h3, T.map_id, Category.comp_id, Category.id_comp]

end ProdBraided

section Deligne

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P]
  {T : M × K ⥤ P} [T.Monoidal]

/-- For a Deligne product `T : M × K ⥤ P` that is braided for the product braiding, if the
braidings of `x` and of `y` with themselves are the scalars `a` and `a'`, the braiding of
`T (x, y)` with itself is the scalar `a a'`. -/
theorem IsProdBraided.braiding_map_eq_smul (hT' : IsProdBraided T) (hT : IsDeligneProduct ℂ T)
    {x : M} {y : K} {a a' : ℂ} (hx : (β_ x x).hom = a • 𝟙 (x ⊗ x))
    (hy : (β_ y y).hom = a' • 𝟙 (y ⊗ y)) :
    (β_ (T.obj (x, y)) (T.obj (x, y))).hom = (a * a') • 𝟙 (T.obj (x, y) ⊗ T.obj (x, y)) := by
  have h1 := hT' x x y y
  rw [hx, hy, hT.map_smul_id_smul_id a a' (x ⊗ x) (y ⊗ y), Linear.comp_smul] at h1
  rw [← cancel_mono (μ T (x, y) (x, y)), ← h1, Linear.smul_comp, Category.id_comp]
  exact congrArg _ (Category.comp_id _)

open MonObj in
/-- **The condensable algebra on `𝟙 ⊕ T (x, y)`.**  Let `T : M × K ⥤ P` be a Deligne product
that is braided for the product braiding, where the unit objects of `M` and `K` have only
scalar endomorphisms.  Let `x` and `y` be objects of `M` and `K` with `x ⊗ x ≅ 𝟙` and
`y ⊗ y ≅ 𝟙` whose braidings with themselves are scalars `a` and `a'` with `a a' = 1`, and
suppose that there is no non-zero morphism from the unit object of `M` to `x`.  Then there is
a condensable algebra `A` in `P` whose underlying object is a direct sum of the unit object
and `T (x, y)`, whose unit is the inclusion of the unit object and whose multiplication on
`T (x, y) ⊗ T (x, y)` is an isomorphism onto the unit object followed by the unit. -/
theorem IsDeligneProduct.exists_isCondensable_map [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (hM : Function.Bijective (algebraMap ℂ (End (𝟙_ M))))
    (hK : Function.Bijective (algebraMap ℂ (End (𝟙_ K)))) {x : M} {y : K}
    (ex : x ⊗ x ≅ 𝟙_ M) (ey : y ⊗ y ≅ 𝟙_ K) {a a' : ℂ} (hx : (β_ x x).hom = a • 𝟙 (x ⊗ x))
    (hy : (β_ y y).hom = a' • 𝟙 (y ⊗ y)) (haa' : a * a' = 1) (h0 : ∀ f : 𝟙_ M ⟶ x, f = 0) :
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable ℂ A ∧
      ∃ (b : BinaryBicone (𝟙_ P) (T.obj (x, y))) (e : A ≅ b.pt), Nonempty b.IsBilimit ∧
        η[A] ≫ e.hom = b.inl ∧
          ∃ φ : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ P,
            ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A] := by
  have := hT.hasFiniteBiproducts
  have hP := hT.bijective_algebraMap_end_unit hM hK
  have hU : ∀ f : 𝟙_ P ⟶ 𝟙_ P, ∃ c : ℂ, f = c • 𝟙 (𝟙_ P) := fun f => by
    obtain ⟨c, hc⟩ := hP.2 f
    exact ⟨c, by rw [← hc, Algebra.algebraMap_eq_smul_one]; rfl⟩
  have h1 : 𝟙 (𝟙_ P) ≠ 0 := id_ne_zero_of_bijective_algebraMap hP
  have hX : ∀ f : 𝟙_ P ⟶ T.obj (x, y), f = 0 := fun f => by
    have h2 : Functor.OplaxMonoidal.η T ≫ f = 0 :=
      hT.eq_zero_of_left (X := 𝟙_ M) (Y := 𝟙_ K) h0 (Functor.OplaxMonoidal.η T ≫ f)
    rw [← Category.id_comp f, ← Functor.Monoidal.ε_η T, Category.assoc, h2, comp_zero]
  have hβ : (β_ (T.obj (x, y)) (T.obj (x, y))).hom = 𝟙 _ := by
    rw [hT'.braiding_map_eq_smul hT hx hy, haa', one_smul]
  let ε₀ : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ P :=
    Functor.Monoidal.μIso T (x, y) (x, y) ≪≫ T.mapIso (Iso.prod ex ey) ≪≫
      (Functor.Monoidal.εIso T).symm
  obtain ⟨A, i₁, i₂, hA, b, e, hb, hη, hμ⟩ :=
    exists_isCondensable_of_boson ℂ two_ne_zero (T.obj (x, y)) ε₀ hβ hU h1 hX
  exact ⟨A, i₁, i₂, hA, b, e, hb, hη, ε₀, hμ⟩

open MonObj in
/-- **The algebra of the sum of the unit object and a diagonal fermion.**  Let `T : M × K ⥤ P`
be a Deligne product that is braided for the product braiding, `ι : B ⥤ M` a braided functor,
`ψ` a transparent object of `B` and `y` one of `K`, both of order two with braiding `-1` with
themselves, and suppose that no non-zero morphism goes from the unit object to `ι ψ`.  Then
`𝟙 ⊕ T (ι ψ, y)` carries a condensable algebra as in
`TensorCat.IsDeligneProduct.exists_isCondensable_map`, centralized by every `T (ι c, 𝟙)`. -/
theorem IsDeligneProduct.exists_isCondensable_map_fermion [MonoidalPreadditive P]
    [MonoidalLinear ℂ P] (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (hM : Function.Bijective (algebraMap ℂ (End (𝟙_ M))))
    (hK : Function.Bijective (algebraMap ℂ (End (𝟙_ K)))) {B : Type u₄} [Category.{v₄} B]
    [Preadditive B] [MonoidalCategory B] [BraidedCategory B] (ι : B ⥤ M) [ι.Braided]
    [ι.Additive] {ψ : B} (hψ : mugerCenter B ψ) (hβψ : (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ))
    (eψ : ψ ⊗ ψ ≅ 𝟙_ B) (h0 : ∀ f : 𝟙_ M ⟶ ι.obj ψ, f = 0) {y : K} (ey : y ⊗ y ≅ 𝟙_ K)
    (hy : (β_ y y).hom = -𝟙 (y ⊗ y)) :
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable ℂ A ∧
      (∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, y))) (e : A ≅ b.pt), Nonempty b.IsBilimit ∧
        η[A] ≫ e.hom = b.inl ∧
          ∃ φ : T.obj (ι.obj ψ, y) ⊗ T.obj (ι.obj ψ, y) ≅ 𝟙_ P,
            ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) ∧
      ∀ c : B, Centralize (T.obj (ι.obj c, 𝟙_ K)) A := by
  have hx : (β_ (ι.obj ψ) (ι.obj ψ)).hom = (-1 : ℂ) • 𝟙 (ι.obj ψ ⊗ ι.obj ψ) := by
    have h1 := Functor.LaxBraided.braided (F := ι) ψ ψ
    rw [hβψ, Functor.map_neg, ι.map_id, Preadditive.comp_neg, Category.comp_id] at h1
    rw [neg_smul, one_smul, ← cancel_mono (Functor.LaxMonoidal.μ ι ψ ψ), ← h1, Preadditive.neg_comp, Category.id_comp]
  obtain ⟨A, i₁, i₂, hA, b, e, ⟨hb⟩, hη, φ, hφ⟩ :=
    hT.exists_isCondensable_map hT' hM hK (Functor.Monoidal.μIso ι ψ ψ ≪≫ ι.mapIso eψ ≪≫
      (Functor.Monoidal.εIso ι).symm) ey hx (a' := -1) (by rw [hy, neg_smul, one_smul])
      (by norm_num) h0
  refine ⟨A, i₁, i₂, hA, ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩, fun c => ?_⟩
  have hc : Centralize (T.obj (ι.obj c, 𝟙_ K)) (T.obj (ι.obj ψ, y)) :=
    hT'.centralize_obj_obj (Centralize.map ι (((mugerCenter_iff B).1 hψ c).symm))
      (centralize_unit_left _)
  have hpt : Centralize b.pt (T.obj (ι.obj c, 𝟙_ K)) :=
    Centralize.of_isBilimit (b.toBiconeIsBilimit.symm hb) fun j => by
      rcases j with _ | _
      · exact centralize_unit_left _
      · exact hc.symm
  exact (hpt.of_iso_left e.symm).symm

end Deligne

namespace Sixteen

variable {M : Type u₁} [Category.{v} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {P : Type u₃} [Category.{v} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
  [BraidedCategory P]

open MonObj in
/-- **The diagonal algebra of two minimal extensions of `sVec`.**  Let `ι : sVec ⥤ M` and
`ι' : sVec ⥤ K` be minimal extensions of super vector spaces and `T : M × K ⥤ P` a Deligne
product that is braided for the product braiding.  Then the diagonal fermion
`X = T (ι f, ι' f)` is a boson, and there is a condensable algebra `A` in `P` on a direct sum
of the unit object and `X`, with unit the inclusion of the unit object and multiplication on
`X ⊗ X` an isomorphism `X ⊗ X ≅ 𝟙` followed by the unit, that every object `T (ι c, 𝟙)`
centralizes. -/
theorem exists_isCondensable_diagonal [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    {ι : SVec.1 ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} [ι'.Braided] (hι : IsMinimalExtension ι)
    (hι' : IsMinimalExtension ι') {T : M × K ⥤ P} [T.Monoidal] (hT : IsDeligneProduct ℂ T)
    (hT' : IsProdBraided T) :
    ∃ (A : P) (_ : MonObj A) (_ : IsCommMonObj A), IsCondensable ℂ A ∧
      (∃ (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion)))
          (e : A ≅ b.pt), Nonempty b.IsBilimit ∧ η[A] ≫ e.hom = b.inl ∧
          ∃ φ : T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ⊗
              T.obj (ι.obj SVec.fermion, ι'.obj SVec.fermion) ≅ 𝟙_ P,
            ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) ∧
      ∀ c : SVec.1, Centralize (T.obj (ι.obj c, 𝟙_ K)) A := by
  have := hι.isFusion
  have := hι'.isFusion
  have := hι.additive
  have := hι'.additive
  obtain ⟨ey⟩ := nonempty_map_fermion_tensor_iso_unit ι'
  obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  exact hT.exists_isCondensable_map_fermion hT' (IsFusion.unit_end (k := ℂ) (C := M))
    (IsFusion.unit_end (k := ℂ) (C := K)) ι (by rw [SVec.mugerCenter_eq_top]; trivial)
    SVec.braiding_fermion_fermion t hι.hom_unit_fermion_eq_zero ey (braiding_map_fermion ι')

end Sixteen

end TensorCat
