import Canon.ModularExtension.Product
import Canon.TensorCat.GaussSum.Sanity
import Canon.TensorCat.Unitary.Sanity
import Canon.TensorCat.Witnesses.FdHilb
import Canon.Lemmas.DrinfeldCenter.Factorization
import Canon.Lemmas.DrinfeldCenter.FusionPivotal
import Canon.Lemmas.ModularExtension.Basic
import Canon.Lemmas.ModularExtension.CondensationBoson
import Canon.Lemmas.ModularExtension.MugerMinimal
import Canon.Lemmas.ModularExtension.Sixteen.CentralChargeOfInvariant
import Canon.Lemmas.ModularExtension.Sixteen.ProductLaws
import Canon.Lemmas.ModularExtension.SVecRepSquare
import Canon.Lemmas.ModularExtension.SVecSquareProduct
import Canon.Lemmas.ModularExtension.SVecToricSquare
import Canon.Lemmas.ModularExtension.ThreeFermionToricExtension
import Canon.Lemmas.ModularExtension.ToricBoson
import Canon.Lemmas.ModularExtension.ToricSquare
import Canon.Lemmas.ModularExtension.VecG
import Canon.Lemmas.TensorCat.CenterOfBraided
import Canon.Lemmas.TensorCat.CondensableUnique
import Canon.Lemmas.TensorCat.DeligneGaussSum
import Canon.Lemmas.TensorCat.Functor
import Canon.Lemmas.TensorCat.FusionMultiplicity
import Canon.Lemmas.TensorCat.HomTensor
import Canon.Lemmas.TensorCat.LocalModule.FreeBoson
import Canon.Lemmas.TensorCat.LocalModule.FreeFunctor
import Canon.Lemmas.TensorCat.ProdBraided
import Canon.Lemmas.TensorCat.ProdBraidedUnit
import Canon.Lemmas.TensorCat.SVec
import Canon.Lemmas.TensorCat.SVecCenter
import Canon.Lemmas.TensorCat.VecG.Cohomologous

/-!
# Tests for the product of modular extensions over super vector spaces

The product over `sVec`, `TensorCat.IsProductOverSVec`, is a relation between three modular
extensions: the third is the diagonal condensation, `TensorCat.IsDiagonalCondensation`, of the
first two along the fermion of the base category.

Tests of the diagonal condensation of `(M, ι)` and `(K, ι')` along an object `ψ` of the base
category `B`:

* a diagonal condensation is not the zero category: the condensed algebra is connected, so the
  unit object of the condensation is not a zero object; more precisely that unit object has a
  one-dimensional space of endomorphisms, those of the condensed algebra as a module over
  itself being the left multiplications by the morphisms from the unit object to the algebra;
* being a diagonal condensation is invariant under linear braided equivalence under `B`;
* the condensation contains `B` when the first factor does: the functor `j : B ⥤ Z` is
  faithful when `ι : B ⥤ M` is, and it is full when `ι` is full, the unit object of the second
  factor `K` has only scalar endomorphisms and no non-zero morphism goes from it to the image
  of the fermion in `K`.  Here a morphism `j c ⟶ j c'` is a morphism from `T (ι c, 𝟙)` to
  `T (ι c', 𝟙) ⊗ A`, a direct sum of `T (ι c', 𝟙)` and `T (ι c' ⊗ ι ψ, ι' f)`;
* the construction of the source, from a Deligne product: given a Deligne product
  `T : M × K ⥤ P` of the two factors and a condensable algebra `A` on `𝟙 ⊕ X`, for
  `X = T (ι ψ, ι' f)` with `X ⊗ X ≅ 𝟙`, that the objects `T (ι c, 𝟙)` centralize, the category
  of local `A`-modules in `P` with the free module functor `c ↦ T (ι c, 𝟙) ⊗ A`, a monoidal
  functor, is a diagonal condensation; the unit of such an algebra is the inclusion of `𝟙` and
  its multiplication on `X ⊗ X` is an isomorphism onto `𝟙`, for a suitable decomposition;
* in that situation, when `ι` is a linear braided functor and the free module functor is an
  equivalence from `B` to the local `A`-modules, `B` itself with its identity functor is the
  diagonal condensation;
* an instance: super vector spaces are their own diagonal condensation with themselves along
  the fermion, the source's `E = E ⊠_E E = (E ⊠ E)⁰_{L_E}` for `E = sVec`.  In the matrix model
  of `sVec` (`ℤ/2`-graded vector spaces with trivial associator and the Koszul braiding, braided
  equivalent to `sVec`), the category itself with its identity functor is the diagonal
  condensation along its odd line of itself, embedded by the identity, and itself, in which
  `sVec` is embedded by the inverse of that equivalence.  The Deligne square is the category of
  `ℤ/2 × ℤ/2`-graded vector spaces, the condensed algebra is `δ_(0, 0) ⊕ δ_(1, 1)`, and every
  local module is free on an object of the first factor;
* with the same two factors, super vector spaces with the constant functor to the unit object
  (a monoidal functor) are not a diagonal condensation, along any object: the functor of a
  diagonal condensation is faithful;
* a diagonal condensation is compatible with a change of the base category along a monoidal
  functor, and invariant under a monoidal isomorphism of `ι`, an isomorphism of the image of
  the fermion under `ι'`, an isomorphism of `ψ`, and linear braided equivalences of the two
  factors; so the instance holds for the category `sVec` of super vector spaces itself, with
  identity functors throughout;
* a diagonal condensation contains the bosons of the Deligne product that are compatible with
  the diagonal object: for objects `x` of `M` and `y` of `K` with tensor squares the unit
  objects, whose braidings with themselves, and whose double braidings with `ι ψ` and `ι' f`,
  are scalars with product `1`, the free local module on `T (x, y)` gives an object of the
  condensation with tensor square the unit object and identity braiding with itself, not
  isomorphic to the unit object when `(x, y)` has no non-zero morphism to the pair of unit
  objects or to `(ι ψ, ι' f)`.

Tests of the product of modular extensions:

* a product over `sVec` of modular extensions of `B` condenses a transparent fermion of `B`: an
  object of the Müger centre of `B`, not isomorphic to the unit object, whose tensor square is
  the unit object and whose braiding with itself is `-𝟙`;
* in a braided category with trivial Müger centre there is no such object, so no modular
  extension is a product over `sVec` of modular extensions of such a category; this applies to
  the category of finite-dimensional Hilbert spaces, a unitary modular category and so a
  modular extension of itself;
* the embedding of `sVec` onto the Müger centre of `B` is no choice: two such embeddings send
  the fermion to isomorphic objects, so for any one of them, `η`, a product of modular
  extensions is exactly a diagonal condensation of their embeddings along `η f`; over `sVec`
  itself, along the fermion of `sVec`;
* the isomorphism `X ⊗ X ≅ 𝟙` in the condensed algebra is no choice either: two condensable
  algebras on direct sums of the unit object and the diagonal fermion `X = T (ι (η f), ι' f)`
  are isomorphic as algebras.

Products of modular extensions of `sVec` are computed, for the toric code
(`ℤ/2 × ℤ/2`-graded vector spaces with braiding `(-1)^(a b')`) and the three fermion category
(braiding `(-1)^(a a' + b b' + a b')`), two unitary modular categories in which `sVec` is
embedded diagonally, each a modular extension of `sVec`:

* the toric code is its own square over `sVec`;
* the product of the toric code and the three fermion category, in either order, is the three
  fermion category;
* the square of the three fermion category is the toric code;
* the square of the toric code is not the three fermion category: it contains a boson, coming
  from the pair of electric lines, and the three fermion category has none;
* the additive central charge, for any choice of duals and any ribbon structure that is modular
  with positive dimensions, is `0` for the toric code and `4` modulo `8` for the three fermion
  category; it is additive on the square of the three fermion category, `4 + 4 = 0`, and tells
  that square from its factors.

In each case the Deligne product is the category of `(ℤ/2)^4`-graded vector spaces, the
condensed algebra is `𝟙 ⊕ δ_(f, f)` for the fermions `f = (1, 1)` of the two factors, and the
local modules are the free modules on the image of a section of the quotient of the centralizer
of `(f, f)` by `(f, f)`.

The product of all modular extensions of `sVec`, through the classification of the minimal
extensions of `sVec` by their central charge:

* any two modular extensions of `sVec` have a product, and their products are exactly the
  modular extensions in one class of equivalent extensions, so the product is a map on
  `Mext(sVec)` although the equivalence with the local modules is not asked to be unitary; for
  every base category, a modular extension equivalent to a product is a product;
* for positive spherical structures, the third extension is a product of the first two exactly
  when its multiplicative central charge is the product of theirs; on the sixteen standard
  extensions, one for each sixteenth root of unity, which is its central charge, the product
  is the multiplication of the roots, so there are extensions of order sixteen;
* the product is commutative and associative, the toric code is its unit and every modular
  extension of `sVec` has an inverse;
* the relation is not symmetric in the first and the third extension: the quotient of two
  classes is not their product.

The last sections concern the unit of the group of modular extensions of `sVec`, the Drinfeld
centre with its canonical embedding `ι₀` (Example 4.7 of Lan, Kong and Wen):

* super vector spaces are not their own Drinfeld centre: `ι₀ : sVec ⥤ Z(sVec)` is not
  essentially surjective, since the unit object has a second half-braiding, by the parity
  involutions;
* for a symmetric category `B` the functor `ι₀ : B ⥤ Z(B)` is a full embedding, and the objects
  of the centre that centralize the image of the Müger centre of `B` are those of the image of
  `ι₀`: the centralizer condition of a minimal extension;
* for a symmetric fusion category `B` the functor `ι₀ : B ⥤ Z(B)` is a minimal extension
  (Example 4.7 of Lan, Kong and Wen): the centre is a non-degenerate braided fusion category.

The final section is a product over a base category other than `sVec`, the action of the
modular extensions of `sVec` on those of a category with Müger centre `sVec`:

* the base is the product `sVec ⊠ D` of super vector spaces and the toric code `D`, the graded
  vector spaces on `(ℤ/2)^3` with braiding `(-1)^(a a' + b c')`, which is not braided
  equivalent to `sVec`; its modular extension `T ⊠ D`, the square of the toric code with
  `sVec ⊠ D` embedded by `(a, b, c) ↦ (a, a, b, c)`, is the product over `sVec` of itself and
  the toric code `T`, the unit of the group of modular extensions of `sVec`;
* that product is not the modular extension `F ⊠ D` of `sVec ⊠ D`, for the three fermion
  category `F`: a product of `T ⊠ D` and `T` has an invertible boson that centralizes the
  image of `D`, and `F ⊠ D` has none;
* the Müger centre of the base of a product is braided equivalent to `sVec`, so a transparent
  fermion is not enough: the square of the toric code, a modular extension of the product
  `sVec ⊠ Rep(ℤ/2)`, whose Müger centre has four classes of simple objects, is the diagonal
  condensation of itself and the toric code along the transparent fermion, but has no product
  over `sVec` with a modular extension of `sVec`.

Four conditions of the diagonal condensation are told apart from weaker ones by examples: `T` is
braided and not only monoidal, for the toric code and the three fermion category have the same
tensor product; `P` is the Deligne product and not any category with a bilinear braided functor from
the two factors, as the projection from `sVec ⊠ Rep(ℤ/2)` to `sVec` shows; `Z` consists of all local
modules, not only some, as `sVec` in the toric code shows; and the tensorator of `j` is that of the
free module functor, so that `j` respects the braidings when `ι` does.
-/

namespace TensorCat

open CategoryTheory MonoidalCategory Limits
open CategoryTheory.PivotalCategoryB (pivotalIso pivotalIso_naturality)

universe u u₁ u₂ u₃ u₄

section Unbundled

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- A diagonal condensation is not the zero category: its unit object is not a zero object,
because the condensed algebra is connected. -/
theorem id_unit_ne_zero_of_isDiagonalCondensation {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) : 𝟙 (𝟙_ Z) ≠ 0 := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, -, -, A, _, _, hA, -, H, _, -, _, -,
    -⟩ := h
  intro h0
  have h1 : 𝟙 (H.obj (𝟙_ Z)) = 0 := by rw [← H.map_id, h0, H.map_zero]
  have h2 : 𝟙 (𝟙_ (LocalMod A)) = 0 := by
    rw [← (Functor.Monoidal.εIso H).hom_inv_id, ← Category.id_comp (Functor.Monoidal.εIso H).inv,
      h1, zero_comp, comp_zero]
  have h3 : 𝟙 A = 0 := congrArg (LocalMod.forget A).map h2
  have h4 : Subsingleton (𝟙_ P ⟶ A) :=
    ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h3, comp_zero, comp_zero]⟩
  have h5 := hA.2.2
  rw [Module.finrank_zero_of_subsingleton] at h5
  exact zero_ne_one h5

end Unbundled

section LeftMultiplication

open MonObj

variable {P : Type u} [Category.{0} P] [MonoidalCategory P] {A : P} [MonObj A]

/-- An endomorphism of an algebra `A` that commutes with right multiplication is the left
multiplication by its value on the unit. -/
theorem eq_leftMul_of_mul_comp (f : A ⟶ A) (hf : μ[A] ≫ f = f ▷ A ≫ μ[A]) :
    f = (λ_ A).inv ≫ (η[A] ≫ f) ▷ A ≫ μ[A] := by
  rw [comp_whiskerRight, Category.assoc, ← hf, ← Category.assoc (η[A] ▷ A), MonObj.one_mul,
    Iso.inv_hom_id_assoc]

/-- Left multiplication by a morphism `g : 𝟙 ⟶ A` commutes with right multiplication. -/
theorem mul_comp_leftMul (g : 𝟙_ P ⟶ A) :
    μ[A] ≫ (λ_ A).inv ≫ g ▷ A ≫ μ[A] = ((λ_ A).inv ≫ g ▷ A ≫ μ[A]) ▷ A ≫ μ[A] := by
  rw [comp_whiskerRight, comp_whiskerRight, Category.assoc, Category.assoc, MonObj.mul_assoc,
    leftUnitor_inv_naturality_assoc, whisker_exchange_assoc]
  monoidal

/-- The value on the unit of the left multiplication by `g : 𝟙 ⟶ A` is `g`. -/
theorem one_comp_leftMul (g : 𝟙_ P ⟶ A) : η[A] ≫ (λ_ A).inv ≫ g ▷ A ≫ μ[A] = g := by
  rw [leftUnitor_inv_naturality_assoc, whisker_exchange_assoc, MonObj.mul_one,
    rightUnitor_naturality, ← unitors_equal, Iso.inv_hom_id_assoc]

/-- An endomorphism of an algebra that commutes with right multiplication and vanishes on the
unit is zero. -/
theorem eq_zero_of_one_comp_eq_zero [Preadditive P] [MonoidalPreadditive P] (f : A ⟶ A)
    (hf : μ[A] ≫ f = f ▷ A ≫ μ[A]) (h0 : η[A] ≫ f = 0) : f = 0 := by
  rw [eq_leftMul_of_mul_comp f hf, h0, MonoidalPreadditive.zero_whiskerRight, zero_comp,
    comp_zero]

end LeftMultiplication

section ProductProperties

open MonObj

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]
  {Z' : Type u₄} [Category.{0} Z'] [Preadditive Z'] [Linear ℂ Z'] [MonoidalCategory Z']
  [BraidedCategory Z']

/-- The unit object of a product over `sVec` has only scalar endomorphisms: its endomorphism
space is one-dimensional.  The endomorphisms of the unit of the product are those of the
condensed algebra `A` as a module over itself, which are the left multiplications by the
morphisms `𝟙 ⟶ A`, and `A` is connected. -/
theorem finrank_end_unit_of_isDiagonalCondensation {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) :
    Module.finrank ℂ (𝟙_ Z ⟶ 𝟙_ Z) = 1 := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, -, -, A, _, _, hA, -, H, _, hE, _, _,
    -⟩ := h
  let ε : 𝟙_ (LocalMod A) ≅ H.obj (𝟙_ Z) := Functor.Monoidal.εIso H
  let φ : (𝟙_ Z ⟶ 𝟙_ Z) →ₗ[ℂ] (𝟙_ P ⟶ A) :=
    { toFun := fun f => η[A] ≫ (ε.hom ≫ H.map f ≫ ε.inv).1
      map_add' := fun f g => by
        rw [H.map_add, Preadditive.add_comp, Preadditive.comp_add]
        exact Preadditive.comp_add ..
      map_smul' := fun r f => by
        rw [H.map_smul, Linear.smul_comp, Linear.comp_smul]
        exact Linear.comp_smul .. }
  have hinj : Function.Injective φ := by
    refine (injective_iff_map_eq_zero φ).2 fun f hf => ?_
    have h1 : (ε.hom ≫ H.map f ≫ ε.inv).1 = 0 :=
      eq_zero_of_one_comp_eq_zero (A := A) _ (ε.hom ≫ H.map f ≫ ε.inv).2 hf
    have h2 : ε.hom ≫ H.map f ≫ ε.inv = 0 := Subtype.ext h1
    have h3 : H.map f = 0 := by
      have h4 : H.map f = ε.inv ≫ (ε.hom ≫ H.map f ≫ ε.inv) ≫ ε.hom := by simp
      rw [h4, h2, zero_comp, comp_zero]
    exact H.map_injective (h3.trans (H.map_zero _ _).symm)
  have hsurj : Function.Surjective φ := by
    intro g
    let m : 𝟙_ (LocalMod A) ⟶ 𝟙_ (LocalMod A) :=
      ⟨(λ_ A).inv ≫ g ▷ A ≫ μ[A], mul_comp_leftMul g⟩
    refine ⟨H.preimage (ε.inv ≫ m ≫ ε.hom), ?_⟩
    have h1 : ε.hom ≫ H.map (H.preimage (ε.inv ≫ m ≫ ε.hom)) ≫ ε.inv = m := by
      rw [H.map_preimage]
      simp
    change η[A] ≫ (ε.hom ≫ H.map (H.preimage (ε.inv ≫ m ≫ ε.hom)) ≫ ε.inv).1 = g
    rw [h1]
    exact one_comp_leftMul g
  rw [← hA.2.2]
  exact (LinearEquiv.ofBijective φ ⟨hinj, hsurj⟩).finrank_eq

/-- Being a product over `sVec` is invariant under linear braided equivalence under `B`: if
`(Z, j)` is a product of `(M, ι)` and `(K, ι')`, and `G : Z' ⥤ Z` is a linear braided
equivalence with `j' ⋙ G` monoidally isomorphic to `j`, then `(Z', j')` is a product too. -/
theorem IsDiagonalCondensation.of_equivalence {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {j' : B ⥤ Z'} [j'.Monoidal] {ψ : B}
    (h : IsDiagonalCondensation ι ι' j ψ) (G : Z' ⥤ Z)
    [G.Braided] [G.IsEquivalence] [G.Additive] [G.Linear ℂ] (e : j' ⋙ G ≅ j)
    [NatTrans.IsMonoidal e.hom] : IsDiagonalCondensation ι ι' j' ψ := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA, hb, H, _,
    _, _, _, u, hu, hiso⟩ := h
  let _ := Functor.constUnitMonoidalB B (D := K)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T,
    inferInstance, hT, hT', A, inferInstance, inferInstance, hA, hb, G ⋙ H, inferInstance,
    inferInstance, inferInstance, inferInstance,
    u ≫ Functor.whiskerRight e.inv (H ⋙ LocalMod.forget A) ≫
      (Functor.associator j' G (H ⋙ LocalMod.forget A)).hom ≫
      Functor.whiskerLeft j' (Functor.associator G H (LocalMod.forget A)).inv, ?_, ?_⟩
  · infer_instance
  · intro c
    have key : ∀ {X Y : P} (x : X ⟶ Y) (act : X ⊗ A ⟶ X) (act' : Y ⊗ A ⟶ Y)
        (v : ((Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).obj c) ⟶ X),
        act ≫ x = x ▷ A ≫ act' → (v ≫ x ≫ 𝟙 _ ≫ 𝟙 _) ▷ A ≫ act' = (v ▷ A ≫ act) ≫ x := by
      intro X Y x act act' v h
      rw [Category.comp_id, Category.comp_id, comp_whiskerRight, Category.assoc, Category.assoc, h]
    have hx : IsIso ((LocalMod.forget A).map (H.map (e.inv.app c))) := inferInstance
    have hx' : IsIso (H.map (e.inv.app c)).1 := hx
    have := hiso c
    have hi : IsIso ((u.app c ▷ A ≫ ((j ⋙ H).obj c).act) ≫ (H.map (e.inv.app c)).1) :=
      IsIso.comp_isIso
    exact (congrArg IsIso (key (H.map (e.inv.app c)).1 ((j ⋙ H).obj c).act
      ((j' ⋙ G ⋙ H).obj c).act (u.app c) (H.map (e.inv.app c)).2)).mpr hi

end ProductProperties

section FreeModules

open MonObj

variable {P : Type u} [Category.{0} P] [MonoidalCategory P] [BraidedCategory P] {A : P}
  [MonObj A]

/-- A morphism `v : X ⟶ N` into a local `A`-module is recovered from the module map
`X ⊗ A ⟶ N` that it induces, by restriction along the unit of `A`. -/
theorem LocalMod.whiskerLeft_one_comp_act (N : LocalMod A) {X : P} (v : X ⟶ N.X) :
    X ◁ η[A] ≫ v ▷ A ≫ N.act = (ρ_ X).hom ≫ v := by
  rw [whisker_exchange_assoc, N.act_one, rightUnitor_naturality]

/-- If the unit of the algebra `A` has a retraction, then a morphism `v : X ⟶ N` into a local
`A`-module whose induced module map `X ⊗ A ⟶ N` is an isomorphism can be cancelled on the
right. -/
theorem LocalMod.eq_of_comp_eq_of_isIso (N : LocalMod A) {X : P} (v : X ⟶ N.X)
    (hv : IsIso (v ▷ A ≫ N.act)) (r : A ⟶ 𝟙_ P) (hr : η[A] ≫ r = 𝟙 (𝟙_ P)) {W : P}
    (x y : W ⟶ X) (hxy : x ≫ v = y ≫ v) : x = y := by
  have hfac : v = (ρ_ X).inv ≫ X ◁ η[A] ≫ v ▷ A ≫ N.act := by
    rw [N.whiskerLeft_one_comp_act, Iso.inv_hom_id_assoc]
  have h1 : (x ≫ (ρ_ X).inv ≫ X ◁ η[A]) ≫ v ▷ A ≫ N.act =
      (y ≫ (ρ_ X).inv ≫ X ◁ η[A]) ≫ v ▷ A ≫ N.act := by
    simp only [Category.assoc]
    rw [← hfac]
    exact hxy
  have h2 := congrArg (fun t => t ≫ X ◁ r ≫ (ρ_ X).hom) ((cancel_mono _).1 h1)
  simp only [Category.assoc] at h2
  rw [← MonoidalCategory.whiskerLeft_comp_assoc, hr] at h2
  simpa using h2

/-- Two maps of local `A`-modules out of `N` agree if they agree on a morphism `v : X ⟶ N`
whose induced module map `X ⊗ A ⟶ N` is an isomorphism. -/
theorem LocalMod.hom_ext_of_isIso {N N' : LocalMod A} {X : P} (v : X ⟶ N.X)
    (hv : IsIso (v ▷ A ≫ N.act)) (m m' : N ⟶ N') (h : v ≫ m.1 = v ≫ m'.1) : m = m' := by
  have key : ∀ m : N ⟶ N', (v ▷ A ≫ N.act) ≫ m.1 = (v ≫ m.1) ▷ A ≫ N'.act := fun m => by
    rw [Category.assoc, m.2, comp_whiskerRight, Category.assoc]
  refine Subtype.ext ((cancel_epi (v ▷ A ≫ N.act)).1 ?_)
  rw [key, key, h]

variable [Preadditive P] [Linear ℂ P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]

omit [BraidedCategory P] [MonObj A] [MonoidalPreadditive P] [MonoidalLinear ℂ P] in
/-- The unit object is not zero when the space of morphisms from it to `A` is
one-dimensional. -/
theorem id_unit_ne_zero_of_finrank_eq_one (hA : Module.finrank ℂ (𝟙_ P ⟶ A) = 1) :
    𝟙 (𝟙_ P) ≠ 0 := fun h0 => by
  have : Subsingleton (𝟙_ P ⟶ A) :=
    ⟨fun f g => by rw [← Category.id_comp f, ← Category.id_comp g, h0, zero_comp, zero_comp]⟩
  rw [Module.finrank_zero_of_subsingleton] at hA
  exact zero_ne_one hA

omit [BraidedCategory P] [MonoidalLinear ℂ P] in
/-- If the algebra `A` is a direct sum of the unit object and an object `Y`, and the space of
morphisms from the unit object to `A` is one-dimensional, then the inclusion of the summand `𝟙`
is a multiple of the unit of `A`. -/
theorem exists_smul_one_eq_inl (hA : Module.finrank ℂ (𝟙_ P ⟶ A) = 1) {Y : P}
    (b : BinaryBicone (𝟙_ P) Y) (i : A ≅ b.pt) : ∃ a : ℂ, a • η[A] = b.inl ≫ i.inv := by
  have hinl : b.inl ≫ i.inv ≠ 0 := fun h0 => id_unit_ne_zero_of_finrank_eq_one hA (by
    rw [← b.inl_fst, ← Category.comp_id b.inl, ← i.inv_hom_id, ← Category.assoc, h0, zero_comp,
      zero_comp])
  have hη : η[A] ≠ 0 := fun h0 => hinl (by
    have h2 : 𝟙 A = 0 := by
      rw [← (λ_ A).inv_hom_id, ← MonObj.one_mul, h0, MonoidalPreadditive.zero_whiskerRight,
        zero_comp, comp_zero]
    rw [← Category.comp_id (b.inl ≫ i.inv), h2, comp_zero])
  exact (finrank_eq_one_iff_of_nonzero' η[A] hη).1 hA (b.inl ≫ i.inv)

/-- Let the algebra `A` be a direct sum of the unit object and an object `Y`, the inclusion of
the first summand being a multiple of the unit of `A`, and let `u' : X' ⟶ N'` induce an
isomorphism `X' ⊗ A ≅ N'` of local modules.  A morphism `v : X ⟶ N'` whose component in
`X' ⊗ Y` vanishes factors through `u'`. -/
theorem LocalMod.eq_smul_comp_of_snd_eq_zero {Y : P} (b : BinaryBicone (𝟙_ P) Y)
    (hb : b.IsBilimit) (i : A ≅ b.pt) (a : ℂ) (ha : a • η[A] = b.inl ≫ i.inv) (N' : LocalMod A)
    {X X' : P} (u' : X' ⟶ N'.X) (hu' : IsIso (u' ▷ A ≫ N'.act)) (v : X ⟶ N'.X)
    (h0 : v ≫ inv (u' ▷ A ≫ N'.act) ≫ X' ◁ (i.hom ≫ b.snd) = 0) :
    v = a • ((v ≫ inv (u' ▷ A ≫ N'.act) ≫ X' ◁ (i.hom ≫ b.fst) ≫ (ρ_ X').hom) ≫ u') := by
  have h1 : 𝟙 A = (i.hom ≫ b.fst) ≫ b.inl ≫ i.inv + (i.hom ≫ b.snd) ≫ b.inr ≫ i.inv := by
    rw [Category.assoc, Category.assoc, ← Preadditive.comp_add, ← Category.assoc b.fst,
      ← Category.assoc b.snd, ← Preadditive.add_comp, IsBilimit.binary_total hb, Category.id_comp,
      Iso.hom_inv_id]
  have h2 : v = (v ≫ inv (u' ▷ A ≫ N'.act)) ≫ X' ◁ (𝟙 A) ≫ u' ▷ A ≫ N'.act := by
    rw [MonoidalCategory.whiskerLeft_id, Category.id_comp, Category.assoc, IsIso.inv_hom_id,
      Category.comp_id]
  have h3 : (v ≫ inv (u' ▷ A ≫ N'.act)) ≫ X' ◁ ((i.hom ≫ b.snd) ≫ b.inr ≫ i.inv) = 0 := by
    rw [MonoidalCategory.whiskerLeft_comp, Category.assoc, reassoc_of% h0, zero_comp]
  have h4 : X' ◁ η[A] ≫ u' ▷ A ≫ N'.act = (ρ_ X').hom ≫ u' := N'.whiskerLeft_one_comp_act u'
  conv_lhs => rw [h2, h1]
  rw [MonoidalPreadditive.whiskerLeft_add, Preadditive.add_comp, Preadditive.comp_add,
    ← Category.assoc (v ≫ inv (u' ▷ A ≫ N'.act)) (X' ◁ ((i.hom ≫ b.snd) ≫ b.inr ≫ i.inv)), h3,
    zero_comp, add_zero, ← ha, MonoidalCategory.whiskerLeft_comp, MonoidalLinear.whiskerLeft_smul]
  simp only [Category.assoc, Linear.smul_comp, Linear.comp_smul, h4]

end FreeModules

section Embedding

open MonObj TensorProduct

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- The base category embeds faithfully in a product over `sVec` when it embeds faithfully in
the first factor: the functor `j` of a product is faithful when `ι` is.  The morphism
`T (ι c, 𝟙) ⟶ H (j c)` is a split monomorphism, natural in `c`, and the Deligne product functor
`T` is faithful in its first variable, the unit object of the second factor being non-zero. -/
theorem IsDiagonalCondensation.faithful {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K} {j : B ⥤ Z}
    [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) [ι.Faithful] : j.Faithful := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, -, A, _, _, hA,
    ⟨b, i, -, -, -⟩, H, _, -, _, _, u, -, hiso⟩ := h
  have h1 : 𝟙 (𝟙_ P) ≠ 0 := id_unit_ne_zero_of_finrank_eq_one hA.2.2
  -- the unit object of `K` is not zero
  have hK : 𝟙 (𝟙_ K) ≠ 0 := fun h0 => h1 (by
    obtain ⟨e, he⟩ := hT.exists_homEquiv (𝟙_ M) (𝟙_ M) (𝟙_ K) (𝟙_ K)
    have h2 : T.map (Prod.mkHom (𝟙 (𝟙_ M)) (𝟙 (𝟙_ K))) = 0 := by
      rw [← he, h0, TensorProduct.tmul_zero, map_zero]
    have h3 : 𝟙 (T.obj (𝟙_ (M × K))) = 0 := by
      rw [← h2]
      exact (T.map_id _).symm
    rw [← (Functor.Monoidal.εIso T).hom_inv_id, ← Category.id_comp (Functor.Monoidal.εIso T).inv,
      h3, zero_comp, comp_zero])
  -- the unit of `A` has a retraction
  obtain ⟨a, ha⟩ := exists_smul_one_eq_inl hA.2.2 b i
  have hr : η[A] ≫ (a • (i.hom ≫ b.fst)) = 𝟙 (𝟙_ P) := by
    rw [Linear.comp_smul, ← Linear.smul_comp, ha, Category.assoc, Iso.inv_hom_id_assoc, b.inl_fst]
  let _ := Functor.constUnitMonoidalB B (D := K)
  refine ⟨fun {c c'} f g hfg => ?_⟩
  have h2 : (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).map f ≫ u.app c' =
      (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).map g ≫ u.app c' := by
    rw [u.naturality f, u.naturality g]
    exact congrArg (fun x => u.app c ≫ (H ⋙ LocalMod.forget A).map x) hfg
  have h3 : T.map (Prod.mkHom (ι.map f) (𝟙 (𝟙_ K))) = T.map (Prod.mkHom (ι.map g) (𝟙 (𝟙_ K))) :=
    LocalMod.eq_of_comp_eq_of_isIso ((j ⋙ H).obj c') (u.app c') (hiso c') _ hr _ _ h2
  obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj c) (ι.obj c') (𝟙_ K) (𝟙_ K)
  rw [← he, ← he] at h3
  have h4 : (ι.map f - ι.map g) ⊗ₜ[ℂ] (𝟙 (𝟙_ K)) = 0 := by
    rw [TensorProduct.sub_tmul, e.injective h3, sub_self]
  rcases (tmul_eq_zero_iff _ _).1 h4 with h5 | h5
  · exact ι.map_injective (sub_eq_zero.1 h5)
  · exact absurd h5 hK

/-- The base category is a full subcategory of a product over `sVec` when it is one of the
first factor, provided that the unit object of the second factor `K` has only scalar
endomorphisms and that no non-zero morphism goes from that unit object to the image of the
fermion: then the functor `j` of a product is full when `ι` is.  The two conditions on `K`
hold when `K` is a fusion category and `ι'` embeds `sVec` fully faithfully. -/
theorem IsDiagonalCondensation.full {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K} {j : B ⥤ Z}
    [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) [ι.Full]
    (hK : ∀ t : 𝟙_ K ⟶ 𝟙_ K, ∃ a : ℂ, t = a • 𝟙 (𝟙_ K))
    (hf : ∀ t : 𝟙_ K ⟶ ι'.obj SVec.fermion, t = 0) : j.Full := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, -, A, _, _, hA,
    ⟨b, i, ⟨hb⟩, -, -⟩, H, _, _, _, _, u, -, hiso⟩ := h
  obtain ⟨a, ha⟩ := exists_smul_one_eq_inl hA.2.2 b i
  let _ := Functor.constUnitMonoidalB B (D := K)
  refine ⟨fun {c c'} g => ?_⟩
  -- the component in `T (ι c', 𝟙) ⊗ T (ι ψ, ι' f)` of a morphism out of `T (ι c, 𝟙)` vanishes
  have hsnd : ∀ q : T.obj (ι.obj c, 𝟙_ K) ⟶
      T.obj (ι.obj c', 𝟙_ K) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion), q = 0 := by
    intro q
    obtain ⟨e, -⟩ := hT.exists_homEquiv (ι.obj c) (ι.obj c' ⊗ ι.obj ψ) (𝟙_ K)
      (𝟙_ K ⊗ ι'.obj SVec.fermion)
    have hz : ∀ t : (ι.obj c ⟶ ι.obj c' ⊗ ι.obj ψ) ⊗[ℂ] (𝟙_ K ⟶ 𝟙_ K ⊗ ι'.obj SVec.fermion),
        t = 0 := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => rfl
      | tmul x y =>
        have hy : y = 0 := by
          rw [← Category.comp_id y, ← (λ_ _).hom_inv_id, ← Category.assoc, hf (y ≫ (λ_ _).hom),
            zero_comp]
        rw [hy, TensorProduct.tmul_zero]
      | add x y hx hy => rw [hx, hy, add_zero]
    have hq : q ≫ Functor.LaxMonoidal.μ T (ι.obj c', 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion) = 0 := by
      obtain ⟨t, ht⟩ := e.surjective
        (q ≫ Functor.LaxMonoidal.μ T (ι.obj c', 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion))
      rw [← ht, hz t, map_zero]
    rw [← cancel_mono (Functor.LaxMonoidal.μ T (ι.obj c', 𝟙_ K) (ι.obj ψ, ι'.obj SVec.fermion)),
      hq, zero_comp]
  -- a morphism `T (ι c, 𝟙) ⟶ T (ι c', 𝟙)` is `T (φ, 𝟙)` for a morphism `φ : ι c ⟶ ι c'`
  have hfst : ∀ q : T.obj (ι.obj c, 𝟙_ K) ⟶ T.obj (ι.obj c', 𝟙_ K),
      ∃ φ : ι.obj c ⟶ ι.obj c', q = T.map (Prod.mkHom φ (𝟙 (𝟙_ K))) := by
    intro q
    obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj c) (ι.obj c') (𝟙_ K) (𝟙_ K)
    have hz : ∀ t : (ι.obj c ⟶ ι.obj c') ⊗[ℂ] (𝟙_ K ⟶ 𝟙_ K),
        ∃ φ : ι.obj c ⟶ ι.obj c', t = φ ⊗ₜ[ℂ] 𝟙 (𝟙_ K) := by
      intro t
      induction t using TensorProduct.induction_on with
      | zero => exact ⟨0, (TensorProduct.zero_tmul _ _).symm⟩
      | tmul x y =>
        obtain ⟨r, rfl⟩ := hK y
        exact ⟨r • x, by rw [TensorProduct.tmul_smul, TensorProduct.smul_tmul']⟩
      | add x y hx hy =>
        obtain ⟨φ, rfl⟩ := hx
        obtain ⟨φ', rfl⟩ := hy
        exact ⟨φ + φ', (TensorProduct.add_tmul _ _ _).symm⟩
    obtain ⟨t, ht⟩ := e.surjective q
    obtain ⟨φ, rfl⟩ := hz t
    exact ⟨φ, by rw [← ht, he]⟩
  -- the image of `g`, restricted along `u`, factors through `u`
  have key := LocalMod.eq_smul_comp_of_snd_eq_zero b hb i a ha ((j ⋙ H).obj c') (u.app c')
    (hiso c') (u.app c ≫ (H.map g).1) (hsnd _)
  obtain ⟨φ, hφ⟩ := hfst (((u.app c ≫ (H.map g).1) ≫ inv (u.app c' ▷ A ≫ ((j ⋙ H).obj c').act) ≫
    _ ◁ (i.hom ≫ b.fst) ≫ (ρ_ _).hom))
  obtain ⟨f₀, hf₀⟩ := ι.map_surjective (a • φ)
  refine ⟨f₀, H.map_injective ?_⟩
  refine LocalMod.hom_ext_of_isIso (u.app c) (hiso c) _ _ ?_
  obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj c) (ι.obj c') (𝟙_ K) (𝟙_ K)
  have hsm : T.map (Prod.mkHom (ι.map f₀) (𝟙 (𝟙_ K))) =
      a • T.map (Prod.mkHom φ (𝟙 (𝟙_ K))) := by
    rw [hf₀]
    exact map_smul_left_of_tmul e.toLinearMap he a φ _
  have hnat : u.app c ≫ (H.map (j.map f₀)).1 =
      (a • T.map (Prod.mkHom φ (𝟙 (𝟙_ K)))) ≫ u.app c' :=
    (u.naturality f₀).symm.trans (congrArg (· ≫ u.app c') hsm)
  exact hnat.trans ((Linear.smul_comp _ _ _ a _ _).trans
    ((congrArg (fun q => a • (q ≫ u.app c')) hφ.symm).trans key.symm))

end Embedding

section MapBraiding

variable {B : Type u} [Category.{0} B] [MonoidalCategory B] [BraidedCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- The functor `j` of a diagonal condensation respects the braidings when `ι` does: the free
module functor `c ↦ T (ι c, 𝟙) ⊗ A` is then braided, and `j` is isomorphic to it as a monoidal
functor. -/
theorem IsDiagonalCondensation.map_braiding {ι : B ⥤ M} [ι.Braided] {ι' : SVec.1 ⥤ K} {j : B ⥤ Z}
    [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) (X Y : B) :
    Functor.LaxMonoidal.μ j X Y ≫ j.map (β_ X Y).hom =
      (β_ (j.obj X) (j.obj Y)).hom ≫ Functor.LaxMonoidal.μ j Y X := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    -, H, _, _, -, -, u, hu, hiso⟩ := h
  let _ := Functor.constUnitMonoidalB B (D := K)
  let G := Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T
  let _ : G.Braided := prodConstCompBraided ι T hT'
  -- the comparison in the local modules
  let m : ∀ X Y : B, H.obj (j.obj X) ⊗ H.obj (j.obj Y) ⟶ H.obj (j.obj (X ⊗ Y)) := fun X Y =>
    Functor.LaxMonoidal.μ H (j.obj X) (j.obj Y) ≫ H.map (Functor.LaxMonoidal.μ j X Y)
  have hm : ∀ X Y : B, (u.app X ⊗ₘ u.app Y) ≫
      Functor.LaxMonoidal.μ (LocalMod.forget A) (H.obj (j.obj X)) (H.obj (j.obj Y)) ≫ (m X Y).1 =
      Functor.LaxMonoidal.μ G X Y ≫ u.app (X ⊗ Y) := fun X Y => by
    refine Eq.trans ?_ (hu.tensor X Y).symm
    refine congrArg ((u.app X ⊗ₘ u.app Y) ≫ ·) ?_
    simp only [Functor.LaxMonoidal.comp_μ, Functor.comp_map, Category.assoc,
      ← Functor.map_comp (LocalMod.forget A)]
    rfl
  let v : ∀ X Y : B, G.obj X ⊗ G.obj Y ⟶ (H.obj (j.obj X) ⊗ H.obj (j.obj Y)).X := fun X Y =>
    (u.app X ⊗ₘ u.app Y) ≫
      Functor.LaxMonoidal.μ (LocalMod.forget A) (H.obj (j.obj X)) (H.obj (j.obj Y))
  have hv : ∀ X Y, IsIso (v X Y ▷ A ≫ (H.obj (j.obj X) ⊗ H.obj (j.obj Y)).act) := fun X Y => by
    have h1 : (v X Y ▷ A ≫ (H.obj (j.obj X) ⊗ H.obj (j.obj Y)).act) ≫ (m X Y).1 =
        Functor.LaxMonoidal.μ G X Y ▷ A ≫ u.app (X ⊗ Y) ▷ A ≫ (H.obj (j.obj (X ⊗ Y))).act := by
      rw [Category.assoc, (m X Y).2, ← comp_whiskerRight_assoc]
      have key : ∀ {X Y W : P} (x : X ⟶ Y) (v : Y ⟶ W) (act : W ⊗ A ⟶ W),
          (x ≫ v) ▷ A ≫ act = x ▷ A ≫ v ▷ A ≫ act := by
        intro X Y W x v act
        rw [comp_whiskerRight, Category.assoc]
      exact (congrArg (fun t => t ▷ A ≫ (H.obj (j.obj (X ⊗ Y))).act)
        ((Category.assoc _ _ _).trans (hm X Y))).trans (key _ (u.app (X ⊗ Y)) _)
    have h2 : IsIso ((v X Y ▷ A ≫ (H.obj (j.obj X) ⊗ H.obj (j.obj Y)).act) ≫ (m X Y).1) := by
      rw [h1]
      have := hiso (X ⊗ Y)
      exact IsIso.comp_isIso' inferInstance this
    have h3 : IsIso (m X Y).1 := inferInstanceAs (IsIso ((LocalMod.forget A).map (m X Y)))
    exact IsIso.of_isIso_comp_right _ (m X Y).1
  refine H.map_injective ?_
  rw [← cancel_epi (Functor.LaxMonoidal.μ H (j.obj X) (j.obj Y)), Functor.map_comp,
    Functor.map_comp, Functor.LaxBraided.braided_assoc]
  refine LocalMod.hom_ext_of_isIso (v X Y) (hv X Y) _ _ ?_
  have e1 : ∀ X Y, v X Y ≫ (m X Y).1 = Functor.LaxMonoidal.μ G X Y ≫ u.app (X ⊗ Y) :=
    fun X Y => (Category.assoc _ _ _).trans (hm X Y)
  have e2 : u.app (X ⊗ Y) ≫ (H.map (j.map (β_ X Y).hom)).1 = G.map (β_ X Y).hom ≫ u.app (Y ⊗ X) :=
    (u.naturality _).symm
  have e3 : v X Y ≫ (β_ (H.obj (j.obj X)) (H.obj (j.obj Y))).hom.1 =
      (β_ (G.obj X) (G.obj Y)).hom ≫ v Y X := by
    refine (Category.assoc _ _ _).trans ((congrArg ((u.app X ⊗ₘ u.app Y) ≫ ·)
      (LocalMod.tensorπ_braiding (H.obj (j.obj X)) (H.obj (j.obj Y)))).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    refine (congrArg (· ≫ _) (BraidedCategory.braiding_naturality (u.app X) (u.app Y))).trans ?_
    exact Category.assoc _ _ _
  have hl : v X Y ≫ (m X Y ≫ H.map (j.map (β_ X Y).hom)).1 =
      (β_ (G.obj X) (G.obj Y)).hom ≫ Functor.LaxMonoidal.μ G Y X ≫ u.app (Y ⊗ X) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (e1 X Y)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) e2).trans ?_)
    refine (Category.assoc _ _ _).symm.trans ?_
    exact (congrArg (· ≫ _) (Functor.LaxBraided.braided (F := G) X Y)).trans (Category.assoc _ _ _)
  have hr : v X Y ≫ ((β_ (H.obj (j.obj X)) (H.obj (j.obj Y))).hom ≫ m Y X).1 =
      (β_ (G.obj X) (G.obj Y)).hom ≫ Functor.LaxMonoidal.μ G Y X ≫ u.app (Y ⊗ X) := by
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e3).trans ?_)
    exact (Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (e1 Y X))
  refine Eq.trans ?_ (hl.trans hr.symm)
  simp only [m, Category.assoc]

end MapBraiding

section Construction

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]

/-- The construction of the diagonal condensation.  Let `ψ` be an object of `B`,
`T : M × K ⥤ P` a Deligne product of the two factors that is braided for the product braiding,
and `A` a condensable algebra in `P` on a direct sum of the unit and `X = T (ι ψ, ι' f)`, where
`X ⊗ X ≅ 𝟙`, that is centralized by the objects `T (ι c, 𝟙)`.  Then the category of local
`A`-modules in `P`, with the free module functor `c ↦ T (ι c, 𝟙) ⊗ A`, is the diagonal
condensation of `(M, ι)` and `(K, ι')` along `ψ`: the unit and the multiplication of a
condensable algebra on `𝟙 ⊕ X` are as the diagonal condensation asks. -/
theorem isDiagonalCondensation_freeFunctor {ι : B ⥤ M} [ι.Monoidal] (ι' : SVec.1 ⥤ K) {ψ : B}
    {P : Type (max u₁ u₂)} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (T : M × K ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (A : P) [MonObj A] [IsCommMonObj A] (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, ι'.obj SVec.fermion))) (hb : b.IsBilimit)
    (e : A ≅ b.pt)
    (ε : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (h : ∀ c : B, Centralize (T.obj (ι.obj c, 𝟙_ K)) A) :
    letI := Functor.constUnitMonoidalB B (D := K)
    IsDiagonalCondensation ι ι'
      (LocalMod.freeFunctor (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h) ψ := by
  let _ := Functor.constUnitMonoidalB B (D := K)
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T,
    inferInstance, hT, hT', A, inferInstance, inferInstance, hA,
    (exists_iso_unit_eq_inl_of_isCondensable b hb e ε hA).elim
      fun e' he' => ⟨b, e', ⟨hb⟩, he'⟩,
    𝟭 (LocalMod A), inferInstance, inferInstance, inferInstance, inferInstance,
    LocalMod.freeUnit (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h, ?_, ?_⟩
  · have hm := LocalMod.freeUnit_isMonoidal
      (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h
    refine ⟨?_, fun X Y => ?_⟩
    · refine hm.unit.trans ?_
      simp
    · refine (hm.tensor X Y).trans ?_
      simp
  · exact LocalMod.isIso_freeUnit_app_whiskerRight_act _ h

/-- When the free module functor `c ↦ T (ι c, 𝟙) ⊗ A` of the construction is an equivalence
from `B` to the local `A`-modules, the category `B` itself, with the identity functor, is the
diagonal condensation of `(M, ι)` and `(K, ι')` along `ψ`.  Here `ι` is a linear braided
functor. -/
theorem isDiagonalCondensation_id_of_isEquivalence_freeFunctor [Preadditive B] [Linear ℂ B]
    [BraidedCategory B] {ι : B ⥤ M} [ι.Braided] [ι.Additive] [ι.Linear ℂ] (ι' : SVec.1 ⥤ K) {ψ : B}
    {P : Type (max u₁ u₂)} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P] [HasCoequalizers P]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorLeft X)]
    [∀ X : P, PreservesColimitsOfSize.{0, 0} (tensorRight X)]
    (T : M × K ⥤ P) [T.Monoidal] (hT : IsDeligneProduct ℂ T) (hT' : IsProdBraided T)
    (A : P) [MonObj A] [IsCommMonObj A] (hA : IsCondensable ℂ A)
    (b : BinaryBicone (𝟙_ P) (T.obj (ι.obj ψ, ι'.obj SVec.fermion))) (hb : b.IsBilimit)
    (e : A ≅ b.pt)
    (ε : T.obj (ι.obj ψ, ι'.obj SVec.fermion) ⊗ T.obj (ι.obj ψ, ι'.obj SVec.fermion) ≅ 𝟙_ P)
    (h : ∀ c : B, Centralize (T.obj (ι.obj c, 𝟙_ K)) A)
    (hE : (LocalMod.freeFunctor
      (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h).IsEquivalence) :
    IsDiagonalCondensation ι ι' (𝟭 B) ψ := by
  let _ := Functor.constUnitMonoidalB B (D := K)
  let _ : (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).Braided :=
    prodConstCompBraided ι T hT'
  have : (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).Additive :=
    ⟨fun {X Y f g} => by
      obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj X) (ι.obj Y) (𝟙_ K) (𝟙_ K)
      have := map_add_left_of_tmul (k := ℂ) e.toLinearMap he (ι.map f) (ι.map g) (𝟙 (𝟙_ K))
      rw [← ι.map_add] at this
      exact this⟩
  have : (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T).Linear ℂ :=
    ⟨fun {X Y} f a => by
      obtain ⟨e, he⟩ := hT.exists_homEquiv (ι.obj X) (ι.obj Y) (𝟙_ K) (𝟙_ K)
      have := map_smul_left_of_tmul (k := ℂ) e.toLinearMap he a (ι.map f) (𝟙 (𝟙_ K))
      rw [← ι.map_smul] at this
      exact this⟩
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T,
    inferInstance, hT, hT', A, inferInstance, inferInstance, hA,
    (exists_iso_unit_eq_inl_of_isCondensable b hb e ε hA).elim
      fun e' he' => ⟨b, e', ⟨hb⟩, he'⟩,
    LocalMod.freeFunctor (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h,
    inferInstance, hE, inferInstance, inferInstance,
    LocalMod.freeUnit (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h, ?_, ?_⟩
  · have hm := LocalMod.freeUnit_isMonoidal
      (Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ T) h
    refine ⟨?_, fun X Y => ?_⟩
    · refine hm.unit.trans ?_
      simp
    · refine (hm.tensor X Y).trans ?_
      simp
  · exact LocalMod.isIso_freeUnit_app_whiskerRight_act _ h

end Construction

section TransferIsos

universe w w₁ w₂

variable {B : Type u} [Category.{w} B] [MonoidalCategory B]
  {B' : Type u₄} [Category.{w} B'] [MonoidalCategory B']
  {M : Type u₁} [Category.{w} M] [MonoidalCategory M]
  {M' : Type w₁} [Category.{w} M'] [MonoidalCategory M']
  {K : Type u₂} [Category.{w} K] [MonoidalCategory K]
  {K' : Type w₂} [Category.{w} K'] [MonoidalCategory K']

/-- The comparison between the pairing of a composite `F ⋙ ι` with the constant functor at the
unit object and the composite of `F` with the pairing of `ι` with the constant functor at the
unit object: both send `c` to `(ι (F c), 𝟙)`. -/
def prodConstCompIso (F : B' ⥤ B) (ι : B ⥤ M) :
    Functor.prod' (F ⋙ ι) ((Functor.const B').obj (𝟙_ K)) ≅
      F ⋙ Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) :=
  NatIso.ofComponents (fun _ => Iso.refl _) (fun _ => by
    apply Prod.ext <;> simp)

/-- The comparison `prodConstCompIso` is a monoidal natural transformation, for the monoidal
structures of the constant functors at the unit object. -/
theorem isMonoidal_prodConstCompIso (F : B' ⥤ B) [F.Monoidal] (ι : B ⥤ M) [ι.Monoidal] :
    letI := Functor.constUnitMonoidalB B (D := K)
    letI := Functor.constUnitMonoidalB B' (D := K)
    NatTrans.IsMonoidal (prodConstCompIso (K := K) F ι).hom := by
  let _ := Functor.constUnitMonoidalB B (D := K)
  let _ := Functor.constUnitMonoidalB B' (D := K)
  refine ⟨?_, fun X Y => ?_⟩
  · apply Prod.ext
    · simp [prodConstCompIso]
    · simp [prodConstCompIso]
      rfl
  · apply Prod.ext
    · simp [prodConstCompIso]
    · simp [prodConstCompIso]
      rfl

/-- The comparison between the pairing of `ι` with the constant functor at the unit object
followed by a pair of functors `G₁` and `G₂`, and the pairing of `ι ⋙ G₁` with the constant
functor at the unit object: at `c` it is the identity of `G₁ (ι c)` paired with the unit
comparison `G₂ 𝟙 ≅ 𝟙` of the monoidal functor `G₂`. -/
def prodConstMapIso (ι : B ⥤ M) (G₁ : M ⥤ M') (G₂ : K ⥤ K') [G₂.Monoidal] :
    Functor.prod' ι ((Functor.const B).obj (𝟙_ K)) ⋙ G₁.prod G₂ ≅
      Functor.prod' (ι ⋙ G₁) ((Functor.const B).obj (𝟙_ K')) :=
  NatIso.ofComponents (fun _ => Iso.prod (Iso.refl _) (Functor.Monoidal.εIso G₂).symm)
    (fun _ => by apply Prod.ext <;> simp)

/-- The comparison `prodConstMapIso` is a monoidal natural transformation, for the monoidal
structures of the constant functors at the unit object. -/
theorem isMonoidal_prodConstMapIso (ι : B ⥤ M) [ι.Monoidal] (G₁ : M ⥤ M') [G₁.Monoidal]
    (G₂ : K ⥤ K') [G₂.Monoidal] :
    letI := Functor.constUnitMonoidalB B (D := K)
    letI := Functor.constUnitMonoidalB B (D := K')
    NatTrans.IsMonoidal (prodConstMapIso ι G₁ G₂).hom := by
  let _ := Functor.constUnitMonoidalB B (D := K)
  let _ := Functor.constUnitMonoidalB B (D := K')
  refine ⟨?_, fun X Y => ?_⟩
  · apply Prod.ext
    · simp [prodConstMapIso]
    · have h : Functor.LaxMonoidal.ε G₂ ≫ G₂.map (𝟙 (𝟙_ K)) ≫ Functor.OplaxMonoidal.η G₂ =
          𝟙 (𝟙_ K') := by simp
      simp only [prodConstMapIso, Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj,
        Functor.prod_obj, Functor.LaxMonoidal.comp_ε, Functor.prod_map, prod_comp_snd,
        Functor.prod_ε_snd, Functor.prod'_ε_snd, NatIso.ofComponents_hom_app, Iso.prod_hom,
        Iso.symm_hom, Functor.Monoidal.εIso_inv, Category.assoc]
      exact h
  · apply Prod.ext
    · simp [prodConstMapIso]
    · have h : Functor.LaxMonoidal.μ G₂ (𝟙_ K) (𝟙_ K) ≫ G₂.map (λ_ (𝟙_ K)).hom ≫
          Functor.OplaxMonoidal.η G₂ =
          (Functor.OplaxMonoidal.η G₂ ⊗ₘ Functor.OplaxMonoidal.η G₂) ≫ (λ_ (𝟙_ K')).hom := by
        have h' : Functor.LaxMonoidal.μ G₂ (𝟙_ K) (𝟙_ K) ≫ G₂.map (λ_ (𝟙_ K)).hom =
            Functor.OplaxMonoidal.η G₂ ▷ G₂.obj (𝟙_ K) ≫ (λ_ (G₂.obj (𝟙_ K))).hom := by
          rw [Functor.LaxMonoidal.left_unitality G₂ (𝟙_ K), ← Category.assoc
            (Functor.OplaxMonoidal.η G₂ ▷ _), ← comp_whiskerRight, Functor.Monoidal.η_ε,
            id_whiskerRight, Category.id_comp]
        rw [← Category.assoc, h', MonoidalCategory.tensorHom_def, Category.assoc, Category.assoc,
          leftUnitor_naturality]
      simp only [prodConstMapIso, Functor.comp_obj, Functor.prod'_obj, Functor.const_obj_obj,
        Functor.prod_obj, Functor.LaxMonoidal.comp_μ, Functor.prod_map, prod_comp_snd,
        Functor.prod_μ_snd, Functor.prod'_μ_snd, NatIso.ofComponents_hom_app, Iso.prod_hom,
        Iso.symm_hom, Functor.Monoidal.εIso_inv, prodMonoidal_tensorHom, Category.assoc]
      exact h

open MonObj in
/-- The algebra `𝟙 ⊕ X` is also the algebra `𝟙 ⊕ X'` for any object `X'` isomorphic to `X`: a
decomposition of an algebra `A` as a direct sum of the unit object and `X`, with unit the
inclusion of the unit object and multiplication on `X ⊗ X` an isomorphism `X ⊗ X ≅ 𝟙` followed
by the unit, gives such a decomposition for `X'`. -/
theorem exists_bicone_unit_mul_of_iso {C : Type u} [Category.{w} C] [Preadditive C]
    [MonoidalCategory C] {A X X' : C} [MonObj A] (t : X' ≅ X)
    (h : ∃ (b : BinaryBicone (𝟙_ C) X) (e : A ≅ b.pt), Nonempty b.IsBilimit ∧
      η[A] ≫ e.hom = b.inl ∧
      ∃ φ : X ⊗ X ≅ 𝟙_ C, ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A]) :
    ∃ (b : BinaryBicone (𝟙_ C) X') (e : A ≅ b.pt), Nonempty b.IsBilimit ∧
      η[A] ≫ e.hom = b.inl ∧
      ∃ φ : X' ⊗ X' ≅ 𝟙_ C, ((b.inr ≫ e.inv) ⊗ₘ (b.inr ≫ e.inv)) ≫ μ[A] = φ.hom ≫ η[A] := by
  obtain ⟨b, e, ⟨hb⟩, hη, φ, hφ⟩ := h
  let b' : BinaryBicone (𝟙_ C) X' :=
    { pt := b.pt
      fst := b.fst
      snd := b.snd ≫ t.inv
      inl := b.inl
      inr := t.hom ≫ b.inr
      inl_fst := b.inl_fst
      inl_snd := by rw [← Category.assoc, b.inl_snd, zero_comp]
      inr_fst := by rw [Category.assoc, b.inr_fst, comp_zero]
      inr_snd := by
        rw [Category.assoc, ← Category.assoc b.inr, b.inr_snd, Category.id_comp, Iso.hom_inv_id] }
  refine ⟨b', e, ⟨isBinaryBilimitOfTotal b' ?_⟩, hη, (t ⊗ᵢ t) ≪≫ φ, ?_⟩
  · change b.fst ≫ b.inl + (b.snd ≫ t.inv) ≫ t.hom ≫ b.inr = 𝟙 _
    rw [Category.assoc, Iso.inv_hom_id_assoc]
    exact IsBilimit.binary_total hb
  · change (((t.hom ≫ b.inr) ≫ e.inv) ⊗ₘ ((t.hom ≫ b.inr) ≫ e.inv)) ≫ μ[A] =
      ((t.hom ⊗ₘ t.hom) ≫ φ.hom) ≫ η[A]
    rw [Category.assoc (t.hom ⊗ₘ t.hom), ← hφ, Category.assoc t.hom, ← tensorHom_comp_tensorHom,
      Category.assoc]

end TransferIsos

section Transfer

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {B' : Type u₄} [Category.{0} B'] [MonoidalCategory B']
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {M' : Type u₁} [Category.{0} M'] [Preadditive M'] [Linear ℂ M'] [MonoidalCategory M']
  [BraidedCategory M']
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {K' : Type u₂} [Category.{0} K'] [Preadditive K'] [Linear ℂ K'] [MonoidalCategory K']
  [BraidedCategory K']
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- A diagonal condensation is compatible with a change of the base category along a monoidal
functor: if `(Z, j)` is the diagonal condensation of `(M, ι)` and `(K, ι')` along `ψ` and
`F : B' ⥤ B` is a monoidal functor with `F ψ' ≅ ψ`, then `(Z, F ⋙ j)` is the diagonal
condensation of `(M, F ⋙ ι)` and `(K, ι')` along `ψ'`. -/
theorem IsDiagonalCondensation.precomp {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K} {j : B ⥤ Z}
    [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) (F : B' ⥤ B) [F.Monoidal]
    {ψ' : B'} (e : F.obj ψ' ≅ ψ) : IsDiagonalCondensation (F ⋙ ι) ι' (F ⋙ j) ψ' := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    hb, H, _, hHe, hHa, hHl, u, hu, hiso⟩ := h
  let _ := Functor.constUnitMonoidalB B (D := K)
  let _ := Functor.constUnitMonoidalB B' (D := K)
  have hb' := exists_bicone_unit_mul_of_iso
    (T.mapIso ((ι.mapIso e).prod (Iso.refl (ι'.obj SVec.fermion)))) hb
  have hβ := isMonoidal_prodConstCompIso (K := K) F ι
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T,
    inferInstance, hT, hT', A, inferInstance, inferInstance, hA, hb', H,
    inferInstance, hHe, hHa, hHl,
    Functor.whiskerRight (prodConstCompIso (K := K) F ι).hom T ≫
      (Functor.associator F (Functor.prod' ι ((Functor.const B).obj (𝟙_ K))) T).hom ≫
      Functor.whiskerLeft F u ≫ (Functor.associator F j (H ⋙ LocalMod.forget A)).inv, ?_, ?_⟩
  · infer_instance
  · intro c
    have h1 : T.map (𝟙 (ι.obj (F.obj c), 𝟙_ K)) = 𝟙 _ := T.map_id _
    have h2 := hiso (F.obj c)
    change IsIso ((T.map (𝟙 (ι.obj (F.obj c), 𝟙_ K)) ≫ 𝟙 _ ≫ u.app (F.obj c) ≫ 𝟙 _) ▷ A ≫
      (H.obj (j.obj (F.obj c))).act)
    rw [h1, Category.id_comp, Category.id_comp, Category.comp_id]
    exact h2

/-- A diagonal condensation depends on the embedding `ι : B ⥤ M` only up to monoidal
isomorphism, on the functor `ι' : sVec ⥤ K` only through the image of the fermion, up to
isomorphism, and on the object `ψ` only up to isomorphism. -/
theorem IsDiagonalCondensation.of_iso {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K} {j : B ⥤ Z}
    [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) {ι₂ : B ⥤ M} [ι₂.Monoidal]
    (e : ι₂ ≅ ι) [NatTrans.IsMonoidal e.hom] {ι₂' : SVec.1 ⥤ K}
    (e' : ι₂'.obj SVec.fermion ≅ ι'.obj SVec.fermion) {ψ₂ : B} (eψ : ψ₂ ≅ ψ) :
    IsDiagonalCondensation ι₂ ι₂' j ψ₂ := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    hb, H, _, hHe, hHa, hHl, u, hu, hiso⟩ := h
  let _ := Functor.constUnitMonoidalB B (D := K)
  have hb' := exists_bicone_unit_mul_of_iso
    (T.mapIso ((ι₂.mapIso eψ ≪≫ e.app ψ).prod e')) hb
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, T,
    inferInstance, hT, hT', A, inferInstance, inferInstance, hA, hb', H,
    inferInstance, hHe, hHa, hHl,
    Functor.whiskerRight (NatTrans.prod' e.hom (𝟙 ((Functor.const B).obj (𝟙_ K)))) T ≫ u,
    ?_, ?_⟩
  · infer_instance
  · intro c
    have h1 : IsIso (T.map ((NatTrans.prod' e.hom (𝟙 ((Functor.const B).obj (𝟙_ K)))).app c)) := by
      have : IsIso ((NatTrans.prod' e.hom (𝟙 ((Functor.const B).obj (𝟙_ K)))).app c) :=
        (Iso.prod (e.app c) (Iso.refl (𝟙_ K))).isIso_hom
      infer_instance
    have h2 := hiso c
    have key : ∀ {X Y W : P} (x : X ⟶ Y) (v : Y ⟶ W) (act : W ⊗ A ⟶ W),
        (x ≫ v) ▷ A ≫ act = x ▷ A ≫ v ▷ A ≫ act := by
      intro X Y W x v act
      rw [comp_whiskerRight, Category.assoc]
    have h3 : IsIso ((Functor.whiskerRight
        (NatTrans.prod' e.hom (𝟙 ((Functor.const B).obj (𝟙_ K)))) T).app c) := h1
    exact (congrArg IsIso (key _ (u.app c) ((j ⋙ H).obj c).act)).mpr
      (IsIso.comp_isIso' inferInstance h2)

/-- A diagonal condensation is invariant under linear braided equivalences of the two factors:
if `(Z, j)` is the diagonal condensation of `(M', ι ⋙ G₁)` and `(K', ι' ⋙ G₂)` along `ψ`, for
linear braided equivalences `G₁ : M ⥤ M'` and `G₂ : K ⥤ K'`, then it is the diagonal
condensation of `(M, ι)` and `(K, ι')` along `ψ`. -/
theorem IsDiagonalCondensation.of_comp_equivalence {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {ψ : B} (G₁ : M ⥤ M') [G₁.Braided] [G₁.IsEquivalence]
    [G₁.Additive] [G₁.Linear ℂ] (G₂ : K ⥤ K') [G₂.Braided] [G₂.IsEquivalence] [G₂.Additive]
    [G₂.Linear ℂ] (h : IsDiagonalCondensation (ι ⋙ G₁) (ι' ⋙ G₂) j ψ) :
    IsDiagonalCondensation ι ι' j ψ := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA, hb, H, _,
    hHe, hHa, hHl, u, hu, hiso⟩ := h
  let _ := Functor.constUnitMonoidalB B (D := K)
  let _ := Functor.constUnitMonoidalB B (D := K')
  have hθ := isMonoidal_prodConstMapIso ι G₁ G₂
  refine ⟨P, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    G₁.prod G₂ ⋙ T, inferInstance, IsDeligneProduct.prod_comp ℂ hT G₁ G₂,
    prod_braided_comp_braiding G₁ G₂ T hT', A, inferInstance, inferInstance, hA, hb, H,
    inferInstance, hHe, hHa, hHl,
    (Functor.associator (Functor.prod' ι ((Functor.const B).obj (𝟙_ K))) (G₁.prod G₂) T).inv ≫
      Functor.whiskerRight (prodConstMapIso ι G₁ G₂).hom T ≫ u, ?_, ?_⟩
  · infer_instance
  · intro c
    have h1 : IsIso (T.map ((prodConstMapIso ι G₁ G₂).hom.app c)) := inferInstance
    have h2 := hiso c
    have key : ∀ {X Y W : P} (x : X ⟶ Y) (v : Y ⟶ W) (act : W ⊗ A ⟶ W),
        (𝟙 X ≫ x ≫ v) ▷ A ≫ act = x ▷ A ≫ v ▷ A ≫ act := by
      intro X Y W x v act
      rw [Category.id_comp, comp_whiskerRight, Category.assoc]
    exact (congrArg IsIso (key _ (u.app c) ((j ⋙ H).obj c).act)).mpr
      (IsIso.comp_isIso' inferInstance h2)

/-- Transfer to super vector spaces: if a braided linear category `C` that is braided
equivalent to `sVec`, by a linear equivalence `E`, is its own diagonal condensation with
itself along the image `ψ` of the fermion under the inverse of `E`, for a functor `sVec ⥤ C`
that sends the fermion to that image, then `sVec` is its own diagonal condensation with itself
along the fermion. -/
theorem IsDiagonalCondensation.id_sVec_of_equivalence {C : Type 1} [Category.{0} C]
    [Preadditive C] [Linear ℂ C] [MonoidalCategory C] [BraidedCategory C] (E : C ≌ SVec.1)
    [E.functor.Braided] [E.functor.Additive] [E.functor.Linear ℂ] {ι' : SVec.1 ⥤ C}
    (e : ι'.obj SVec.fermion ≅ E.inverse.obj SVec.fermion) {ψ : C}
    (eψ : E.inverse.obj SVec.fermion ≅ ψ) (h : IsDiagonalCondensation (𝟭 C) ι' (𝟭 C) ψ) :
    IsDiagonalCondensation (𝟭 SVec.1) (𝟭 SVec.1) (𝟭 SVec.1) SVec.fermion := by
  let _ := inverseBraided E
  have : E.inverse.Additive := E.inverse_additive
  have : E.inverse.Linear ℂ := E.inverseLinear ℂ
  have : NatTrans.IsMonoidal (E.inverse.leftUnitor ≪≫ E.inverse.rightUnitor.symm).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (E.inverse.leftUnitor.hom ≫ E.inverse.rightUnitor.inv))
  have h₁ : IsDiagonalCondensation (E.inverse ⋙ 𝟭 C) ι' (E.inverse ⋙ 𝟭 C) SVec.fermion :=
    h.precomp E.inverse eψ
  have h₂ : IsDiagonalCondensation (𝟭 SVec.1 ⋙ E.inverse) (𝟭 SVec.1 ⋙ E.inverse)
      (E.inverse ⋙ 𝟭 C) SVec.fermion :=
    h₁.of_iso (E.inverse.leftUnitor ≪≫ E.inverse.rightUnitor.symm) e.symm (Iso.refl _)
  have h₃ : IsDiagonalCondensation (𝟭 SVec.1) (𝟭 SVec.1) (E.inverse ⋙ 𝟭 C) SVec.fermion :=
    IsDiagonalCondensation.of_comp_equivalence E.inverse E.inverse h₂
  exact h₃.of_equivalence E.inverse (E.inverse.leftUnitor ≪≫ E.inverse.rightUnitor.symm)

end Transfer

section Boson

variable {B : Type u} [Category.{0} B] [MonoidalCategory B]
  {M : Type u₁} [Category.{0} M] [Preadditive M] [Linear ℂ M] [MonoidalCategory M]
  [BraidedCategory M]
  {K : Type u₂} [Category.{0} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [BraidedCategory K]
  {Z : Type u₃} [Category.{0} Z] [Preadditive Z] [Linear ℂ Z] [MonoidalCategory Z]
  [BraidedCategory Z]

/-- A diagonal condensation contains the bosons of the Deligne product that are compatible
with the diagonal object.  Let `x` and `y` be objects of the two factors `M` and `K` with
`x ⊗ x ≅ 𝟙` and `y ⊗ y ≅ 𝟙`, whose braidings with themselves are scalars with product `1`, and
whose double braidings with `ι ψ` and with `ι' f` are scalars with product `1`.  If no non-zero
morphism goes from `(x, y)` to the pair of unit objects, nor to the pair `(ι ψ, ι' f)`, then the
condensation `Z` has an object `Y` with `Y ⊗ Y ≅ 𝟙`, not isomorphic to the unit object, whose
braiding with itself is the identity: the image of the free local module on `T (x, y)`. -/
theorem IsDiagonalCondensation.exists_boson {ι : B ⥤ M} [ι.Monoidal] {ι' : SVec.1 ⥤ K}
    {j : B ⥤ Z} [j.Monoidal] {ψ : B} (h : IsDiagonalCondensation ι ι' j ψ) (x : M) (y : K)
    (ex : x ⊗ x ≅ 𝟙_ M) (ey : y ⊗ y ≅ 𝟙_ K) {a a' c c' : ℂ}
    (hx : (β_ x x).hom = a • 𝟙 (x ⊗ x)) (hy : (β_ y y).hom = a' • 𝟙 (y ⊗ y))
    (haa' : a * a' = 1)
    (hxψ : (β_ x (ι.obj ψ)).hom ≫ (β_ (ι.obj ψ) x).hom = c • 𝟙 (x ⊗ ι.obj ψ))
    (hyf : (β_ y (ι'.obj SVec.fermion)).hom ≫ (β_ (ι'.obj SVec.fermion) y).hom =
      c' • 𝟙 (y ⊗ ι'.obj SVec.fermion))
    (hcc' : c * c' = 1)
    (h₁ : (∀ g : x ⟶ 𝟙_ M, g = 0) ∨ ∀ g : y ⟶ 𝟙_ K, g = 0)
    (h₂ : (∀ g : x ⟶ ι.obj ψ, g = 0) ∨ ∀ g : y ⟶ ι'.obj SVec.fermion, g = 0) :
    ∃ Y : Z, Nonempty (Y ⊗ Y ≅ 𝟙_ Z) ∧ IsEmpty (Y ≅ 𝟙_ Z) ∧ (β_ Y Y).hom = 𝟙 (Y ⊗ Y) := by
  obtain ⟨P, _, _, _, _, _, _, _, _, _, _, T, _, hT, hT', A, _, _, hA,
    ⟨b, i, ⟨hb⟩, -, -⟩, H, _, _, -, -, -⟩ := h
  -- the unit local module is not zero
  have hA0 : 𝟙 (𝟙_ (LocalMod A)) ≠ 0 := fun h2 => by
    have h3 : 𝟙 A = 0 := congrArg (LocalMod.forget A).map h2
    have h4 : Subsingleton (𝟙_ P ⟶ A) :=
      ⟨fun f g => by rw [← Category.comp_id f, ← Category.comp_id g, h3, comp_zero, comp_zero]⟩
    have h5 := hA.2.2
    rw [Module.finrank_zero_of_subsingleton] at h5
    exact zero_ne_one h5
  -- the object `T (x, y)` squares to the unit
  let e : T.obj (x, y) ⊗ T.obj (x, y) ≅ 𝟙_ P :=
    Functor.Monoidal.μIso T _ _ ≪≫ T.mapIso (Iso.prod ex ey) ≪≫ (Functor.Monoidal.εIso T).symm
  -- its braiding with itself is the identity
  have hβ : (β_ (T.obj (x, y)) (T.obj (x, y))).hom = 𝟙 _ := by
    have h1 := hT' x x y y
    rw [hx, hy, hT.map_smul_id_smul_id, haa', one_smul] at h1
    rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (x, y)), Category.id_comp, ← h1]
    exact Category.comp_id _
  -- it centralizes the diagonal object
  have hXW : Centralize (T.obj (x, y)) (T.obj (ι.obj ψ, ι'.obj SVec.fermion)) := by
    have h1 := hT' x (ι.obj ψ) y (ι'.obj SVec.fermion)
    have h2 := hT' (ι.obj ψ) x (ι'.obj SVec.fermion) y
    have h3 : T.map (Prod.mkHom (β_ x (ι.obj ψ)).hom (β_ y (ι'.obj SVec.fermion)).hom) ≫
        T.map (Prod.mkHom (β_ (ι.obj ψ) x).hom (β_ (ι'.obj SVec.fermion) y).hom) =
        𝟙 (T.obj (x ⊗ ι.obj ψ, y ⊗ ι'.obj SVec.fermion)) := by
      rw [← T.map_comp]
      have h4 : (Prod.mkHom (β_ x (ι.obj ψ)).hom (β_ y (ι'.obj SVec.fermion)).hom ≫
          Prod.mkHom (β_ (ι.obj ψ) x).hom (β_ (ι'.obj SVec.fermion) y).hom :
          ((x ⊗ ι.obj ψ, y ⊗ ι'.obj SVec.fermion) : M × K) ⟶ _) =
          Prod.mkHom (c • 𝟙 (x ⊗ ι.obj ψ)) (c' • 𝟙 (y ⊗ ι'.obj SVec.fermion)) := by
        rw [← hxψ, ← hyf]
        rfl
      rw [h4, hT.map_smul_id_smul_id, hcc', one_smul]
    unfold Centralize
    rw [← cancel_mono (Functor.LaxMonoidal.μ T (x, y) (ι.obj ψ, ι'.obj SVec.fermion)),
      Category.assoc, ← h2, ← Category.assoc, ← h1, Category.assoc, Category.id_comp]
    exact (congrArg (fun t => Functor.LaxMonoidal.μ T (x, y) (ι.obj ψ, ι'.obj SVec.fermion) ≫ t)
      h3).trans (Category.comp_id _)
  -- so it centralizes the condensed algebra
  have hXA : Centralize (T.obj (x, y)) A := by
    have hpt : Centralize b.toBicone.pt (T.obj (x, y)) :=
      Centralize.of_isBilimit (b.toBiconeIsBilimit.symm hb) (fun j => by
        rcases j with _ | _
        · exact centralize_unit_left _
        · exact hXW.symm)
    exact Centralize.of_iso_right i.symm hpt.symm
  -- no non-zero morphism goes from it to the condensed algebra
  have h0 : ∀ g : T.obj (x, y) ⟶ A, g = 0 := by
    intro g
    have hz : ∀ q : T.obj (x, y) ⟶ T.obj (𝟙_ M, 𝟙_ K), q = 0 :=
      h₁.elim (fun h => hT.eq_zero_of_left h) (fun h => hT.eq_zero_of_right h)
    have hfst : (g ≫ i.hom) ≫ b.fst = 0 := by
      rw [← cancel_mono (Functor.LaxMonoidal.ε T), zero_comp]
      exact hz _
    have hsnd : (g ≫ i.hom) ≫ b.snd = 0 :=
      h₂.elim (fun h => hT.eq_zero_of_left h _) (fun h => hT.eq_zero_of_right h _)
    have h1 : g ≫ i.hom = 0 := by
      rw [← Category.comp_id (g ≫ i.hom), ← IsBilimit.binary_total hb, Preadditive.comp_add,
        ← Category.assoc, ← Category.assoc, hfst, hsnd, zero_comp, zero_comp, add_zero]
    rw [← Category.comp_id g, ← i.hom_inv_id, ← Category.assoc, h1, zero_comp]
  obtain ⟨Y', h1', h2', h3'⟩ :=
    LocalMod.exists_boson_of_centralize hA0 (T.obj (x, y)) hXA e hβ h0
  exact exists_boson_of_equivalence H Y' h1' h2' h3'

end Boson

section Square

open groupCohomology

/-- Super vector spaces are their own diagonal condensation with themselves, in the matrix
model: the category `Vec_{ℤ/2}` with the Koszul braiding, with its identity functor, is the
diagonal condensation along its odd line of itself, embedded in itself by the identity, and of
itself, in which `sVec` is embedded by the inverse of the braided equivalence from the model to
`sVec`.  The Deligne product is the category of `ℤ/2 × ℤ/2`-graded vector spaces with
`(X, Y) ↦ X ⊠ Y`, the condensed algebra is `δ_(0, 0) ⊕ δ_(1, 1)`, and the free module functor
`c ↦ (c ⊠ 𝟙) ⊗ A` is an equivalence onto its local modules. -/
theorem isDiagonalCondensation_sVecModel :
    IsDiagonalCondensation (𝟭 VecG.SVecModel)
      (VecG.toSVec (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))).inv
      (𝟭 VecG.SVecModel) (VecG.single ℂ _ (Multiplicative.ofAdd 1)) := by
  have := VecG.hasCoequalizers (k := ℂ) (mulAbelianCocycles₃.toCocycle VecG.sVecSqCocycle)
  have : ∀ X : VecG.SVecSq, PreservesColimitsOfSize.{0, 0} (tensorLeft X) :=
    fun X => VecG.preservesColimits_tensorLeft X
  have : ∀ X : VecG.SVecSq, PreservesColimitsOfSize.{0, 0} (tensorRight X) :=
    fun X => VecG.preservesColimits_tensorRight X
  obtain ⟨b, ⟨hb⟩, ⟨e⟩⟩ := VecG.exists_binaryBicone_sVecSqAlg_fermion
  obtain ⟨e'⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  obtain ⟨s⟩ := VecG.nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle VecG.sVecSqCocycle) VecG.sVecSqDiag VecG.sVecSqDiag
  let t := VecG.sVecSqT.mapIso (Iso.prod (Iso.refl _) e') ≪≫ VecG.sVecSqTSingleIso 1 1
  exact isDiagonalCondensation_id_of_isEquivalence_freeFunctor (ι := 𝟭 VecG.SVecModel) _
    VecG.sVecSqT VecG.isDeligneProduct_sVecSqT
    VecG.isProdBraided_sVecSqT VecG.sVecSqAlg VecG.isCondensable_sVecSqAlg b hb e
    ((t ⊗ᵢ t) ≪≫ s ≪≫ eqToIso (by rw [VecG.sVecSqDiag_mul_self]; rfl))
    (fun _ => VecG.centralize_sVecSq _ _) VecG.isEquivalence_freeFunctor_sVecSqT

/-- The constant functor to the unit object is a monoidal functor from the matrix model of
super vector spaces to itself, but the model with this functor is not a diagonal condensation
of the model with itself, along any object: the functor of a diagonal condensation is
faithful. -/
theorem not_isDiagonalCondensation_sVecModel_const (ψ : VecG.SVecModel) :
    letI := Functor.constUnitMonoidalB VecG.SVecModel (D := VecG.SVecModel)
    ¬ IsDiagonalCondensation (𝟭 VecG.SVecModel)
      (VecG.toSVec (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))).inv
      ((Functor.const VecG.SVecModel).obj (𝟙_ VecG.SVecModel)) ψ := by
  intro h
  let _ := Functor.constUnitMonoidalB VecG.SVecModel (D := VecG.SVecModel)
  have := IsDiagonalCondensation.faithful h
  exact VecG.id_single_ne_zero (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ)) (Multiplicative.ofAdd 1)
    (((Functor.const VecG.SVecModel).obj (𝟙_ VecG.SVecModel)).map_injective
      (rfl : _ = 𝟙 (𝟙_ VecG.SVecModel)))

/-- Super vector spaces are their own diagonal condensation with themselves along the fermion:
the category `sVec` with its identity functor is the diagonal condensation of itself with
itself, both embedded by the identity functor.  This is the source's
`E = E ⊠_E E = (E ⊠ E)⁰_{L_E}` for `E = sVec`, obtained from the instance of the matrix model
along the braided equivalence from the model to `sVec`. -/
theorem isDiagonalCondensation_id_sVec :
    IsDiagonalCondensation (𝟭 SVec.1) (𝟭 SVec.1) (𝟭 SVec.1) SVec.fermion := by
  let E := (VecG.toSVec (mulAbelianCocycles₃.toCocycle (VecG.sVecCocycle ℂ))).asEquivalence
  let _ : E.functor.Braided := VecG.toSVecBraidedSVecCocycle
  have : E.functor.Additive := VecG.toSVec_additive
  have : E.functor.Linear ℂ := VecG.toSVec_linear
  obtain ⟨eψ⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  exact IsDiagonalCondensation.id_sVec_of_equivalence E (Iso.refl _) eψ
    isDiagonalCondensation_sVecModel

end Square

section Structures

variable {B : Type u} [Category.{0} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [BraidedCategory B]

/-- A product over `sVec` of modular extensions of `B` condenses a transparent fermion of `B`:
the condensed object `ψ` is in the Müger centre of `B`, it is not isomorphic to the unit
object, `ψ ⊗ ψ` is isomorphic to the unit object, and the braiding of `ψ` with itself is
`-𝟙`. -/
theorem IsProductOverSVec.exists_fermion {E₁ : ModularExtension B}
    {E₂ : ModularExtension SVec.1} {E₃ : ModularExtension B} (h : IsProductOverSVec E₁ E₂ E₃) :
    ∃ ψ : B, mugerCenter B ψ ∧ IsEmpty (ψ ≅ 𝟙_ B) ∧ Nonempty (ψ ⊗ ψ ≅ 𝟙_ B) ∧
      (β_ ψ ψ).hom = -𝟙 (ψ ⊗ ψ) ∧ IsDiagonalCondensation E₁.ι E₂.ι E₃.ι ψ := by
  obtain ⟨η, _, _, _, _, _, hess, h⟩ := h
  refine ⟨η.obj SVec.fermion, ?_, ⟨fun i => ?_⟩, ?_, ?_, h⟩
  · rw [hess]
    exact η.obj_mem_essImage _
  · exact SVec.not_nonempty_fermion_iso_unit
      ⟨η.preimageIso (i ≪≫ Functor.Monoidal.εIso η)⟩
  · obtain ⟨e⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
    exact ⟨Functor.Monoidal.μIso η _ _ ≪≫ η.mapIso e ≪≫ (Functor.Monoidal.εIso η).symm⟩
  · have h1 := Functor.Braided.braided (F := η) SVec.fermion SVec.fermion
    rw [SVec.braiding_fermion_fermion, Functor.map_neg, CategoryTheory.Functor.map_id] at h1
    have h2 : (β_ (η.obj SVec.fermion) (η.obj SVec.fermion)).hom =
        ((β_ (η.obj SVec.fermion) (η.obj SVec.fermion)).hom ≫
          Functor.LaxMonoidal.μ η _ _) ≫ Functor.OplaxMonoidal.δ η _ _ := by
      rw [Category.assoc, Functor.Monoidal.μ_δ, Category.comp_id]
    rw [h2, ← h1, Preadditive.comp_neg, Preadditive.neg_comp, Category.comp_id,
      Functor.Monoidal.μ_δ]

/-- No modular extension is a product over `sVec` of modular extensions of a category with
trivial Müger centre: such a category is not a category over `sVec`, having no fermion to
condense. -/
theorem not_isProductOverSVec_of_hasTrivialMugerCenter (h : HasTrivialMugerCenter B)
    (E₁ : ModularExtension B) (E₂ : ModularExtension SVec.1) (E₃ : ModularExtension B) :
    ¬ IsProductOverSVec E₁ E₂ E₃ := by
  rintro ⟨η, _, _, _, _, _, hess, -⟩
  have hψ : mugerCenter B (η.obj SVec.fermion) := by
    rw [hess]
    exact η.obj_mem_essImage _
  obtain ⟨n, b, ⟨hb⟩, ⟨i⟩⟩ := h _ hψ
  have hz : ∀ g : 𝟙_ B ⟶ η.obj SVec.fermion, g = 0 := by
    intro g
    obtain ⟨g', hg'⟩ := η.map_surjective (Functor.OplaxMonoidal.η η ≫ g)
    have h0 : g' = 0 := by
      by_contra hne
      have := isIso_of_hom_simple hne
      exact SVec.not_nonempty_fermion_iso_unit ⟨(asIso g').symm⟩
    rw [h0, η.map_zero] at hg'
    rw [← Category.id_comp g, ← Functor.Monoidal.ε_η η, Category.assoc, ← hg', comp_zero]
  have hpt : 𝟙 b.pt = 0 := hb.isColimit.hom_ext fun k => by
    have h1 := hz (b.ι k.as ≫ i.inv)
    change b.ι k.as ≫ 𝟙 b.pt = b.ι k.as ≫ 0
    rw [Category.comp_id, comp_zero, ← Category.comp_id (b.ι k.as), ← i.inv_hom_id,
      ← Category.assoc, h1, zero_comp]
  have hid : 𝟙 (η.obj SVec.fermion) = 0 := by
    rw [← i.hom_inv_id, ← Category.id_comp i.inv, hpt, zero_comp, comp_zero]
  exact SVec.id_fermion_ne_zero (η.map_injective (by rw [η.map_id, hid, η.map_zero]))

/-- Finite-dimensional Hilbert spaces, a unitary modular category and so a modular extension
of itself, are not a product over `sVec` of themselves and a modular extension of `sVec`. -/
theorem not_isProductOverSVec_fdHilb (E₂ : ModularExtension SVec.1) :
    haveI := UnitarySanity.isUnitaryModular_fdHilb
    ¬ IsProductOverSVec (ModularExtension.self FdHilb) E₂ (ModularExtension.self FdHilb) :=
  not_isProductOverSVec_of_hasTrivialMugerCenter FdHilb.hasTrivialMugerCenter _ _ _

omit [BraidedCategory B] in
/-- Two full embeddings of `sVec` in `B` with the same essential image send the fermion to
isomorphic objects: in `sVec` an object with one-dimensional endomorphisms is the unit object
or the fermion. -/
theorem SVec.nonempty_obj_fermion_iso_of_essImage_eq (η η' : SVec.1 ⥤ B) [η.Monoidal]
    [η'.Monoidal] [η.Additive] [η.Linear ℂ] [η.Full] [η.Faithful] [η'.Additive] [η'.Linear ℂ]
    [η'.Full] [η'.Faithful] (h : η.essImage = η'.essImage) :
    Nonempty (η'.obj SVec.fermion ≅ η.obj SVec.fermion) := by
  have hmem : η'.essImage (η.obj SVec.fermion) := by
    rw [← h]
    exact η.obj_mem_essImage _
  obtain ⟨X, ⟨i⟩⟩ := hmem
  have h1 : Module.finrank ℂ (X ⟶ X) = 1 := by
    have e1 := (LinearEquiv.ofBijective (η'.mapLinearMap ℂ (X := X) (Y := X))
      ⟨η'.map_injective, η'.map_surjective⟩).finrank_eq
    have e2 := (Linear.homCongr ℂ i i).finrank_eq
    have e3 := (LinearEquiv.ofBijective
      (η.mapLinearMap ℂ (X := SVec.fermion) (Y := SVec.fermion))
      ⟨η.map_injective, η.map_surjective⟩).finrank_eq
    have : FiniteDimensional ℂ (SVec.fermion ⟶ SVec.fermion) :=
      IsLocallyFinite.finite_hom (k := ℂ) _ _
    rw [e1, e2, ← e3]
    exact finrank_endomorphism_simple_eq_one ℂ SVec.fermion
  have hX : Simple X := simple_of_finrank_end_eq_one ℂ X h1
  rcases SVec.nonempty_iso_unit_or_fermion_of_simple X with ⟨⟨e⟩⟩ | ⟨⟨e⟩⟩
  · exact absurd ⟨η.preimageIso (i.symm ≪≫ η'.mapIso e ≪≫ (Functor.Monoidal.εIso η').symm ≪≫
      Functor.Monoidal.εIso η)⟩ SVec.not_nonempty_fermion_iso_unit
  · exact ⟨η'.mapIso e.symm ≪≫ i⟩

/-- The embedding of `sVec` onto the Müger centre of `B` is no choice: if `η` is a full
embedding of `sVec` in `B`, braided and `ℂ`-linear, whose essential image is the Müger centre
of `B`, then a modular extension `E₃` of `B` is a product over `sVec` of the modular extensions
`E₁` of `B` and `E₂` of `sVec` exactly when it is their diagonal condensation along `η f`. -/
theorem isProductOverSVec_iff_of_embedding (η : SVec.1 ⥤ B) [η.Braided] [η.Additive]
    [η.Linear ℂ] [η.Full] [η.Faithful] (hη : mugerCenter B = η.essImage)
    {E₁ : ModularExtension B} {E₂ : ModularExtension SVec.1} {E₃ : ModularExtension B} :
    IsProductOverSVec E₁ E₂ E₃ ↔
      IsDiagonalCondensation E₁.ι E₂.ι E₃.ι (η.obj SVec.fermion) := by
  constructor
  · rintro ⟨η', _, _, _, _, _, hess, h⟩
    obtain ⟨e⟩ := SVec.nonempty_obj_fermion_iso_of_essImage_eq η' η (hess.symm.trans hη)
    have : NatTrans.IsMonoidal (Iso.refl E₁.ι).hom :=
      inferInstanceAs (NatTrans.IsMonoidal (𝟙 E₁.ι))
    exact h.of_iso (Iso.refl E₁.ι) (Iso.refl _) e
  · intro h
    exact ⟨η, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, hη, h⟩

/-- Over `sVec` itself: a modular extension `E₃` of `sVec` is a product over `sVec` of the
modular extensions `E₁` and `E₂` of `sVec` exactly when it is their diagonal condensation
along the fermion of `sVec`. -/
theorem isProductOverSVec_sVec_iff {E₁ E₂ E₃ : ModularExtension SVec.1} :
    IsProductOverSVec E₁ E₂ E₃ ↔ IsDiagonalCondensation E₁.ι E₂.ι E₃.ι SVec.fermion :=
  isProductOverSVec_iff_of_embedding (𝟭 SVec.1) (by
    rw [SVec.mugerCenter_eq_top]
    exact funext fun X => propext ⟨fun _ => ⟨X, ⟨Iso.refl _⟩⟩, fun _ => trivial⟩)

/-- The algebra structure condensed in a product over `sVec` is not data.  Let `E₁` be a
modular extension of `B`, `E₂` a modular extension of `sVec`, `η : sVec ⥤ B` a monoidal
functor and `T` a monoidal functor from `E₁ × E₂` to a braided linear monoidal category `P`.
Any two condensable algebras in `P` whose underlying objects are direct sums of the unit
object and the diagonal fermion `T (ι (η f), ι' f)` are isomorphic as algebras: the diagonal
fermion has tensor square the unit object, as `f ⊗ f ≅ 𝟙` in `sVec`. -/
theorem nonempty_mon_iso_of_isCondensable_diagonal (E₁ : ModularExtension B)
    (E₂ : ModularExtension SVec.1) (η : SVec.1 ⥤ B) [η.Monoidal]
    {P : Type u₃} [Category.{0} P] [Preadditive P] [Linear ℂ P] [MonoidalCategory P]
    [BraidedCategory P] [MonoidalPreadditive P] [MonoidalLinear ℂ P]
    (T : E₁.carrier × E₂.carrier ⥤ P) [T.Monoidal] {A₁ A₂ : P} [MonObj A₁] [MonObj A₂]
    (b₁ b₂ : BinaryBicone (𝟙_ P)
      (T.obj (E₁.ι.obj (η.obj SVec.fermion), E₂.ι.obj SVec.fermion)))
    (hb₁ : b₁.IsBilimit) (e₁ : A₁ ≅ b₁.pt) (hb₂ : b₂.IsBilimit) (e₂ : A₂ ≅ b₂.pt)
    (h₁ : IsCondensable ℂ A₁) (h₂ : IsCondensable ℂ A₂) :
    Nonempty (Mon.mk A₁ ≅ Mon.mk A₂) := by
  obtain ⟨t⟩ := SVec.nonempty_fermion_tensor_fermion_iso_unit
  let ε₁ : E₁.ι.obj (η.obj SVec.fermion) ⊗ E₁.ι.obj (η.obj SVec.fermion) ≅ 𝟙_ E₁.carrier :=
    Functor.Monoidal.μIso (η ⋙ E₁.ι) _ _ ≪≫ (η ⋙ E₁.ι).mapIso t ≪≫
      (Functor.Monoidal.εIso (η ⋙ E₁.ι)).symm
  let ε₂ : E₂.ι.obj SVec.fermion ⊗ E₂.ι.obj SVec.fermion ≅ 𝟙_ E₂.carrier :=
    Functor.Monoidal.μIso E₂.ι _ _ ≪≫ E₂.ι.mapIso t ≪≫ (Functor.Monoidal.εIso E₂.ι).symm
  exact nonempty_mon_iso_of_isCondensable b₁ hb₁ e₁ b₂ hb₂ e₂
    (Functor.Monoidal.μIso T _ _ ≪≫ T.mapIso (Iso.prod ε₁ ε₂) ≪≫
      (Functor.Monoidal.εIso T).symm) h₁ h₂

end Structures

section ModularSquares

open VecG groupCohomology

/-- The toric code as a modular extension of the category `sVec` of super vector spaces: the
unitary modular category of `ℤ/2 × ℤ/2`-graded vector spaces with braiding `(-1)^(a b')`, in
which super vector spaces are embedded diagonally. -/
noncomputable def toricSVecExtension : ModularExtension SVec.1 where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ))
  ι := ofSVec (sVecToToric ℂ)
  isMinimalExtension :=
    isMinimalExtension_sVecToToric.equivalence_comp _ isTensorFunctor_toSVec_inv

/-- The three fermion category as a modular extension of the category `sVec` of super vector
spaces: the unitary modular category of `ℤ/2 × ℤ/2`-graded vector spaces with braiding
`(-1)^(a a' + b b' + a b')`, in which super vector spaces are embedded diagonally. -/
noncomputable def threeFermionSVecExtension : ModularExtension SVec.1 where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ))
  ι := ofSVec (sVecToThreeFermion ℂ)
  isMinimalExtension :=
    isMinimalExtension_sVecToThreeFermion.equivalence_comp _ isTensorFunctor_toSVec_inv

/-- The toric code is its own square over `sVec`: the modular extension `toricSVecExtension`
of `sVec` is the product over `sVec` of itself with itself.  The Deligne square is the category
of `(ℤ/2)^4`-graded vector spaces, the condensed algebra is `𝟙 ⊕ δ_((1,1),(1,1))`, and its local
modules are free on the image of `(a, b) ↦ ((a, b), (a + b, 0))`. -/
theorem isProductOverSVec_toric_toric :
    IsProductOverSVec toricSVecExtension toricSVecExtension toricSVecExtension := by
  obtain ⟨e⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  exact isProductOverSVec_sVec_iff.2 (VecG.isDiagonalCondensation_toric_toric.precomp _ e)

/-- The product over `sVec` of the toric code and the three fermion category is the three
fermion category. -/
theorem isProductOverSVec_toric_threeFermion :
    IsProductOverSVec toricSVecExtension threeFermionSVecExtension
      threeFermionSVecExtension := by
  obtain ⟨e⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  exact isProductOverSVec_sVec_iff.2
    (VecG.isDiagonalCondensation_toric_threeFermion.precomp _ e)

/-- The product over `sVec` of the three fermion category and the toric code is the three
fermion category. -/
theorem isProductOverSVec_threeFermion_toric :
    IsProductOverSVec threeFermionSVecExtension toricSVecExtension
      threeFermionSVecExtension := by
  obtain ⟨e⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  exact isProductOverSVec_sVec_iff.2
    (VecG.isDiagonalCondensation_threeFermion_toric.precomp _ e)

/-- The square over `sVec` of the three fermion category is the toric code. -/
theorem isProductOverSVec_threeFermion_threeFermion :
    IsProductOverSVec threeFermionSVecExtension threeFermionSVecExtension
      toricSVecExtension := by
  obtain ⟨e⟩ := VecG.nonempty_inv_toSVec_fermion_iso
  exact isProductOverSVec_sVec_iff.2
    (VecG.isDiagonalCondensation_threeFermion_threeFermion.precomp _ e)

/-- The product over `sVec` of the toric code with itself is not the three fermion category.
A product of the toric code with itself contains a boson, the image of the free local module
on `e ⊠ e` for the electric line `e` of the toric code: an object with tensor square the unit
object, not isomorphic to the unit object, whose braiding with itself is the identity.  The
three fermion category has no such object. -/
theorem not_isProductOverSVec_toric_toric_threeFermion :
    ¬ IsProductOverSVec toricSVecExtension toricSVecExtension threeFermionSVecExtension := by
  intro h
  obtain ⟨ex⟩ := VecG.nonempty_toricElectric_tensor_self_iso_unit
  obtain ⟨Y, hY, hY', hβ⟩ := (isProductOverSVec_sVec_iff.1 h).exists_boson
    VecG.toricElectric VecG.toricElectric ex ex (a := 1) (a' := 1) (c := -1) (c' := -1)
    (by rw [one_smul]; exact VecG.braiding_toricElectric_self)
    (by rw [one_smul]; exact VecG.braiding_toricElectric_self) (one_mul 1)
    VecG.braiding_toricElectric_comp_braiding_fermion
    VecG.braiding_toricElectric_comp_braiding_fermion (by norm_num)
    (Or.inl VecG.toricElectric_hom_unit_eq_zero)
    (Or.inl VecG.toricElectric_hom_fermion_eq_zero)
  exact hY'.false (VecG.nonempty_iso_unit_of_braiding_self_eq_id_threeFermion Y hY hβ).some

/-- The braidings of the two factors count, not their tensor products alone.  The toric code and
the three fermion category are the graded vector spaces on the same group with the same
associator, and super vector spaces are embedded in both along the diagonal; the three fermion
category is the product over `sVec` of itself and the toric code, and not that of the toric code
and itself. -/
theorem isProductOverSVec_threeFermion_toric_and_not_toric_toric :
    IsProductOverSVec threeFermionSVecExtension toricSVecExtension threeFermionSVecExtension ∧
      ¬ IsProductOverSVec toricSVecExtension toricSVecExtension threeFermionSVecExtension :=
  ⟨isProductOverSVec_threeFermion_toric, not_isProductOverSVec_toric_toric_threeFermion⟩

/-- The category `Z` of a diagonal condensation consists of all local modules.  The toric code is
the diagonal condensation of itself with itself, but super vector spaces, which are embedded in it,
are not: they lack the boson that comes from the pair of electric lines. -/
theorem isDiagonalCondensation_toric_and_not_sVecModel :
    IsDiagonalCondensation (pushforward (sVecToToric ℂ).toCocycleHom) (ofSVec (sVecToToric ℂ))
        (pushforward (sVecToToric ℂ).toCocycleHom) (single ℂ _ (Multiplicative.ofAdd 1)) ∧
      ¬ IsDiagonalCondensation (pushforward (sVecToToric ℂ).toCocycleHom)
        (ofSVec (sVecToToric ℂ)) (𝟭 SVecModel) (single ℂ _ (Multiplicative.ofAdd 1)) := by
  refine ⟨VecG.isDiagonalCondensation_toric_toric, fun h => ?_⟩
  obtain ⟨ex⟩ := nonempty_toricElectric_tensor_self_iso_unit
  obtain ⟨Y, ⟨hY⟩, hY', hβ⟩ := h.exists_boson toricElectric toricElectric ex ex
    (a := 1) (a' := 1) (c := -1) (c' := -1)
    (by rw [one_smul]; exact braiding_toricElectric_self)
    (by rw [one_smul]; exact braiding_toricElectric_self) (one_mul 1)
    (braiding_toricElectric_comp_braiding_of_iso (Iso.refl _))
    braiding_toricElectric_comp_braiding_fermion (by norm_num)
    (Or.inl toricElectric_hom_unit_eq_zero) (Or.inr toricElectric_hom_fermion_eq_zero)
  refine hY'.false (nonempty_iso_unit_of_braiding_self_eq_id (sVecCocycle ℂ) (fun g hg => ?_) Y hY
    hβ).some
  rw [sVecCocycle_braid, zsign_eq_one_iff ℂ two_ne_zero] at hg
  have h0 : ∀ a : ZMod 2, a * a = 0 → a = 0 := by decide
  exact Multiplicative.toAdd.injective (h0 _ hg)

/-- The additive central charge of the toric code is `0`: for every choice of its duals and
every ribbon structure for which it is modular and all simple objects have positive
dimension. -/
theorem additiveCentralCharge_toricSVecExtension
    [r : RightRigidCategory toricSVecExtension.carrier]
    (θ : 𝟭 toricSVecExtension.carrier ≅ 𝟭 toricSVecExtension.carrier) (h : IsModular ℂ θ)
    (hp : IsPositiveTwist (RingHom.id ℂ) θ) : additiveCentralCharge θ = 0 := by
  obtain ⟨h₁, -, -, -, h₅⟩ := GaussSumSanity.centralCharge_vecG_toric
  exact (additiveCentralCharge_eq_of_isPositiveTwist r
    (inferInstanceAs (RightRigidCategory
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (toricCocycle ℂ)))))
    h.1 hp h₁.1 (GaussSumSanity.isPositiveTwist_vecG _)).2.trans h₅

/-- The additive central charge of the three fermion category is `4` modulo `8`: for every
choice of its duals and every ribbon structure for which it is modular and all simple objects
have positive dimension. -/
theorem additiveCentralCharge_threeFermionSVecExtension
    [r : RightRigidCategory threeFermionSVecExtension.carrier]
    (θ : 𝟭 threeFermionSVecExtension.carrier ≅ 𝟭 threeFermionSVecExtension.carrier)
    (h : IsModular ℂ θ) (hp : IsPositiveTwist (RingHom.id ℂ) θ) :
    additiveCentralCharge θ = ((4 : ℚ) : AddCircle (8 : ℚ)) := by
  obtain ⟨h₁, -, -, h₄⟩ := GaussSumSanity.centralCharge_vecG_threeFermion
  exact (additiveCentralCharge_eq_of_isPositiveTwist r
    (inferInstanceAs (RightRigidCategory
      (VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionCocycle ℂ)))))
    h.1 hp h₁.1 (GaussSumSanity.isPositiveTwist_vecG _)).2.trans h₄

/-- The central charge is additive on the square of the three fermion category, whose product
over `sVec` is the toric code: `4 + 4 = 0` in `ℚ/8ℤ`.  The central charge also tells the
product from its factors: `4 ≠ 0`. -/
theorem additiveCentralCharge_add_threeFermion
    [RightRigidCategory threeFermionSVecExtension.carrier]
    [RightRigidCategory toricSVecExtension.carrier]
    (θ : 𝟭 threeFermionSVecExtension.carrier ≅ 𝟭 threeFermionSVecExtension.carrier)
    (θ' : 𝟭 toricSVecExtension.carrier ≅ 𝟭 toricSVecExtension.carrier)
    (h : IsModular ℂ θ) (hp : IsPositiveTwist (RingHom.id ℂ) θ)
    (h' : IsModular ℂ θ') (hp' : IsPositiveTwist (RingHom.id ℂ) θ') :
    IsProductOverSVec threeFermionSVecExtension threeFermionSVecExtension
        toricSVecExtension ∧
      additiveCentralCharge θ + additiveCentralCharge θ = additiveCentralCharge θ' ∧
      additiveCentralCharge θ ≠ additiveCentralCharge θ' := by
  rw [additiveCentralCharge_threeFermionSVecExtension θ h hp,
    additiveCentralCharge_toricSVecExtension θ' h' hp']
  refine ⟨isProductOverSVec_threeFermion_threeFermion, ?_, fun h0 => ?_⟩
  · rw [← AddCircle.coe_add]
    norm_num
  · rw [AddCircle.coe_eq_zero_iff] at h0
    obtain ⟨n, hn⟩ := h0
    rw [zsmul_eq_mul] at hn
    have h2 : ((n * 2 : ℤ) : ℚ) = ((1 : ℤ) : ℚ) := by push_cast; linarith
    have := Int.cast_injective h2
    omega

end ModularSquares

universe v

section Unit

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [BraidedCategory B]

/-- If the unit object of a braided category has a half-braiding other than the braiding, the
canonical embedding of the category into its Drinfeld centre is not essentially surjective:
the category is not its own Drinfeld centre. -/
theorem DrinfeldCenter.not_essSurj_ofBraided_of_halfBraiding_unit (b : HalfBraiding (𝟙_ B))
    (U : B) (hb : (b.β U).hom ≠ (β_ (𝟙_ B) U).hom) :
    ¬ (DrinfeldCenter.ofBraided B).EssSurj := by
  intro hess
  obtain ⟨Y, ⟨g⟩⟩ := hess.mem_essImage (DrinfeldCenter.mk (𝟙_ B) b)
  have hiso : IsIso ((DrinfeldCenter.forget B).map g.hom) := inferInstance
  have h1 := DrinfeldCenter.halfBraiding_comm g.hom U
  have h2 : (DrinfeldCenter.halfBraiding ((DrinfeldCenter.ofBraided B).obj Y) U).hom =
      (β_ Y U).hom := rfl
  rw [h2, DrinfeldCenter.halfBraiding_mk] at h1
  have h3 := BraidedCategory.braiding_naturality_left ((DrinfeldCenter.forget B).map g.hom) U
  have : Epi ((DrinfeldCenter.forget B).map g.hom ▷ U) := inferInstance
  exact hb ((cancel_epi ((DrinfeldCenter.forget B).map g.hom ▷ U)).1 (h1.trans h3.symm))

end Unit

/-- Super vector spaces are not their own Drinfeld centre: the canonical embedding of `sVec`
into its Drinfeld centre, which carries the unit of the group of modular extensions of `sVec`,
is not essentially surjective, because the unit object has a second half-braiding, by the
parity involutions, which is `-1` on the fermion. -/
theorem DrinfeldCenter.not_essSurj_ofBraided_sVec :
    ¬ (DrinfeldCenter.ofBraided SVec.1).EssSurj := by
  refine DrinfeldCenter.not_essSurj_ofBraided_of_halfBraiding_unit SVec.parityHalfBraiding
    SVec.fermion ?_
  intro h
  have h1 : (λ_ SVec.fermion).hom ≫ SVec.parity SVec.fermion ≫ (ρ_ SVec.fermion).inv =
      (λ_ SVec.fermion).hom ≫ (ρ_ SVec.fermion).inv := by
    rw [← braiding_tensorUnit_left]
    exact h
  rw [SVec.parity_fermion, Preadditive.neg_comp, Preadditive.comp_neg, Category.id_comp] at h1
  have h2 : (λ_ SVec.fermion).hom ≫ (ρ_ SVec.fermion).inv = 0 := by
    have h3 : (2 : ℂ) • ((λ_ SVec.fermion).hom ≫ (ρ_ SVec.fermion).inv) = 0 := by
      rw [two_smul]
      nth_rewrite 1 [← h1]
      exact neg_add_cancel _
    exact (smul_eq_zero.1 h3).resolve_left two_ne_zero
  apply id_nonzero SVec.fermion
  rw [← cancel_epi (λ_ SVec.fermion).hom, ← cancel_mono (ρ_ SVec.fermion).inv, Category.comp_id,
    h2, comp_zero, zero_comp]

section UnitSymmetric

variable {B : Type u} [Category.{v} B] [MonoidalCategory B] [SymmetricCategory B]

/-- In the Drinfeld centre of a symmetric category, the objects that centralize the image of
the canonical embedding are those of the image. -/
theorem DrinfeldCenter.centralizer_essImage_ofBraided_of_symmetric :
    centralizer (DrinfeldCenter.ofBraided B).essImage = (DrinfeldCenter.ofBraided B).essImage := by
  rw [DrinfeldCenter.centralizer_essImage_ofBraided]
  have hobj : ∀ X : B, (DrinfeldCenter.ofReverseBraided B).obj X =
      (DrinfeldCenter.ofBraided B).obj X := fun X => by
    have hβ : (fun U : B => (β_ U X).symm) = fun U : B => β_ X U :=
      funext fun U => Iso.ext (SymmetricCategory.braiding_swap_eq_inv_braiding U X).symm
    change (⟨X, ⟨fun U : B => (β_ U X).symm, _, _⟩⟩ : Center B) = ⟨X, ⟨fun U : B => β_ X U, _, _⟩⟩
    simp only [hβ]
  ext Y
  constructor
  · rintro ⟨X, ⟨i⟩⟩
    exact ⟨X, ⟨eqToIso (hobj X).symm ≪≫ i⟩⟩
  · rintro ⟨X, ⟨i⟩⟩
    exact ⟨X, ⟨eqToIso (hobj X) ≪≫ i⟩⟩

/-- Example 4.7 of Lan, Kong and Wen, the centralizer condition: for a symmetric category `B`
the canonical embedding `ι₀ : B ⥤ Z(B)` is a full embedding, and the objects of the Drinfeld
centre that centralize the image of the Müger centre of `B`, which is all of `B`, are those of
the image of `ι₀`.  So `(Z(B), ι₀)` is a minimal extension of `B` as soon as `Z(B)` is a
non-degenerate braided fusion category. -/
theorem DrinfeldCenter.centralizer_map_mugerCenter_ofBraided_of_symmetric :
    (DrinfeldCenter.ofBraided B).Full ∧ (DrinfeldCenter.ofBraided B).Faithful ∧
      centralizer ((mugerCenter B).map (DrinfeldCenter.ofBraided B)) =
        (DrinfeldCenter.ofBraided B).essImage := by
  refine ⟨DrinfeldCenter.full_ofBraided, DrinfeldCenter.faithful_ofBraided, ?_⟩
  have h : (mugerCenter B).map (DrinfeldCenter.ofBraided B) =
      (DrinfeldCenter.ofBraided B).essImage := by
    ext Y
    constructor
    · rintro ⟨X, -, ⟨i⟩⟩
      exact ⟨X, ⟨i⟩⟩
    · rintro ⟨X, ⟨i⟩⟩
      exact ⟨X, (mugerCenter_iff B).2 fun Z => SymmetricCategory.symmetry X Z, ⟨i⟩⟩
  rw [h, DrinfeldCenter.centralizer_essImage_ofBraided_of_symmetric]

end UnitSymmetric

section UnitFusion

variable {B : Type u} [Category.{v} B] [Preadditive B] [Linear ℂ B] [MonoidalCategory B]
  [SymmetricCategory B] [MonoidalPreadditive B] [MonoidalLinear ℂ B]

/-- Example 4.7 of Lan, Kong and Wen: for a symmetric fusion category `B` the canonical
embedding `ι₀ : B ⥤ Z(B)` is a minimal extension.  The Drinfeld centre of a fusion category is
a fusion category with trivial Müger centre; `ι₀` is linear, full and faithful, and the objects
of the centre that centralize the image of `B` are those of the image. -/
theorem DrinfeldCenter.isMinimalExtension_ofBraided [IsFusion ℂ B] :
    IsMinimalExtension (DrinfeldCenter.ofBraided B) := by
  have hZ : IsFusion ℂ (DrinfeldCenter B) := DrinfeldCenter.isFusion_of_isFusion_of_charZero ℂ
  have hZ' : HasTrivialMugerCenter (DrinfeldCenter B) := by
    obtain ⟨R⟩ := IsMultitensor.rigid (k := ℂ) (C := B)
    exact DrinfeldCenter.hasTrivialMugerCenter_of_isFusion ℂ inferInstance
  exact
    { isFusion := hZ
      hasTrivialMugerCenter := hZ'
      additive := DrinfeldCenter.additive_ofBraided
      linear := DrinfeldCenter.linear_ofBraided ℂ
      full := DrinfeldCenter.full_ofBraided
      faithful := DrinfeldCenter.faithful_ofBraided
      centralizer_map_mugerCenter :=
        DrinfeldCenter.centralizer_map_mugerCenter_ofBraided_of_symmetric.2.2 }

end UnitFusion

/-! ### The product of all modular extensions of super vector spaces -/

section GroupLaws

/-- A modular extension that is equivalent, as an extension of the base category, to a product
over `sVec` is a product over `sVec` of the same two modular extensions. -/
theorem IsProductOverSVec.of_isEquivalentExtension {B : Type u} [Category.{0} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    {E₁ : ModularExtension B} {E₂ : ModularExtension SVec.1} {E₃ E₃' : ModularExtension B}
    (h : IsProductOverSVec E₁ E₂ E₃) (he : IsEquivalentExtension E₃'.ι E₃.ι) :
    IsProductOverSVec E₁ E₂ E₃' := by
  obtain ⟨η, _, h₁, h₂, h₃, h₄, h₅, hd⟩ := h
  exact ⟨η, inferInstance, h₁, h₂, h₃, h₄, h₅, hd.of_isEquivalentExtension he⟩

/-- Any two modular extensions of `sVec` have a product over `sVec` (Lemma 4.11 of Lan, Kong
and Wen, for `sVec`). -/
theorem exists_isProductOverSVec_sVec (E₁ E₂ : ModularExtension SVec.1) :
    ∃ E₃ : ModularExtension SVec.1, IsProductOverSVec E₁ E₂ E₃ :=
  Sixteen.exists_isProductOverSVec E₁ E₂

/-- The product over `sVec` is single valued on classes: two products of the same pair of
modular extensions of `sVec` have the same class in `Mext(sVec)`, although the equivalence
with the category of local modules is not asked to be unitary. -/
theorem mk_eq_mk_of_isProductOverSVec {E₁ E₂ E₃ E₃' : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) (h' : IsProductOverSVec E₁ E₂ E₃') :
    Mext.mk E₃ = Mext.mk E₃' :=
  h.mk_eq_mk h' rfl rfl

/-- The products of two modular extensions of `sVec` are the modular extensions in one class
of equivalent extensions of `sVec`. -/
theorem isProductOverSVec_iff_isEquivalentExtension {E₁ E₂ E₃ E₃' : ModularExtension SVec.1}
    (h : IsProductOverSVec E₁ E₂ E₃) :
    IsProductOverSVec E₁ E₂ E₃' ↔ IsEquivalentExtension E₃'.ι E₃.ι :=
  ⟨fun h' => ModularExtension.isEquivalentExtension_of_mk_eq (h'.mk_eq_mk h rfl rfl),
    fun he => h.of_isEquivalentExtension he⟩

/-- The product over `sVec` is the multiplication of central charges: for modular extensions
`E₁`, `E₂`, `E₃` of `sVec` with positive spherical structures, `E₃` is a product of `E₁` and
`E₂` exactly when the multiplicative central charge of `E₃`, for the twist of its spherical
structure, is the product of those of `E₁` and `E₂`. -/
theorem isProductOverSVec_iff_centralCharge_eq_mul {E₁ E₂ E₃ : ModularExtension SVec.1}
    [RightRigidCategory E₁.carrier] [PivotalCategoryB E₁.carrier]
    [RightRigidCategory E₂.carrier] [PivotalCategoryB E₂.carrier]
    [RightRigidCategory E₃.carrier] [PivotalCategoryB E₃.carrier]
    (h₁ : IsPositiveSpherical maxCyclotomicReal.toReal E₁.carrier)
    (h₂ : IsPositiveSpherical maxCyclotomicReal.toReal E₂.carrier)
    (h₃ : IsPositiveSpherical maxCyclotomicReal.toReal E₃.carrier) :
    IsProductOverSVec E₁ E₂ E₃ ↔
      centralCharge (RingHom.id ℂ) (pivotalTwist E₃.carrier pivotalIso pivotalIso_naturality) =
        centralCharge (RingHom.id ℂ) (pivotalTwist E₁.carrier pivotalIso pivotalIso_naturality) *
          centralCharge (RingHom.id ℂ) (pivotalTwist E₂.carrier
            pivotalIso pivotalIso_naturality) := by
  obtain ⟨ξ₁, hξ₁⟩ := E₁.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₂, hξ₂⟩ := E₂.isMinimalExtension.exists_isInvariant
  obtain ⟨ξ₃, hξ₃⟩ := E₃.isMinimalExtension.exists_isInvariant
  rw [E₁.isMinimalExtension.centralCharge_eq_of_isInvariant h₁ hξ₁,
    E₂.isMinimalExtension.centralCharge_eq_of_isInvariant h₂ hξ₂,
    E₃.isMinimalExtension.centralCharge_eq_of_isInvariant h₃ hξ₃]
  exact Sixteen.isProductOverSVec_iff_of_isInvariant hξ₁ hξ₂ hξ₃

/-- The standard modular extension of `sVec` for a sixteenth root of unity `ξ` has
multiplicative central charge `ξ`, for every positive spherical structure. -/
theorem centralCharge_std (ξ : {ξ : ℂ // ξ ^ 16 = 1}) [RightRigidCategory (Sixteen.std ξ).carrier]
    [PivotalCategoryB (Sixteen.std ξ).carrier]
    (h : IsPositiveSpherical maxCyclotomicReal.toReal (Sixteen.std ξ).carrier) :
    centralCharge (RingHom.id ℂ) (pivotalTwist (Sixteen.std ξ).carrier
      pivotalIso pivotalIso_naturality) = ξ.1 :=
  (Sixteen.std ξ).isMinimalExtension.centralCharge_eq_of_isInvariant h
    (Sixteen.hasType_std ξ).isInvariant

/-- The multiplication table of the sixteen standard modular extensions of `sVec` is that of
the sixteenth roots of unity: the product over `sVec` is the group law of `ℤ/16`, with
elements of order sixteen. -/
theorem isProductOverSVec_std_iff (ξ₁ ξ₂ ξ₃ : {ξ : ℂ // ξ ^ 16 = 1}) :
    IsProductOverSVec (Sixteen.std ξ₁) (Sixteen.std ξ₂) (Sixteen.std ξ₃) ↔
      ξ₃.1 = ξ₁.1 * ξ₂.1 :=
  Sixteen.isProductOverSVec_std_iff ξ₁ ξ₂ ξ₃

/-- The toric code is a unit of the product over `sVec`: every modular extension of `sVec` is
the product of itself and the toric code. -/
theorem isProductOverSVec_toric_right (E : ModularExtension SVec.1) :
    IsProductOverSVec E toricSVecExtension E :=
  IsProductOverSVec.of_isInvariant_one E isProductOverSVec_toric_toric.isInvariant_one_of_self

/-- A product of a modular extension `E` of `sVec` with the toric code has the class of
`E`. -/
theorem mk_eq_of_isProductOverSVec_toric {E E' : ModularExtension SVec.1}
    (h : IsProductOverSVec E toricSVecExtension E') : Mext.mk E' = Mext.mk E :=
  h.mk_eq_mk (isProductOverSVec_toric_right E) rfl rfl

/-- The product over `sVec` is commutative (Proposition 4.13 of Lan, Kong and Wen, for
`sVec`). -/
theorem isProductOverSVec_comm {E₁ E₂ E₃ : ModularExtension SVec.1} :
    IsProductOverSVec E₁ E₂ E₃ ↔ IsProductOverSVec E₂ E₁ E₃ :=
  ⟨IsProductOverSVec.comm, IsProductOverSVec.comm⟩

/-- The product over `sVec` is associative (Proposition 4.14 of Lan, Kong and Wen, for
`sVec`). -/
theorem isProductOverSVec_assoc {E₁ E₂ E₃ E₁₂ E₂₃ E : ModularExtension SVec.1}
    (h₁₂ : IsProductOverSVec E₁ E₂ E₁₂) (h₂₃ : IsProductOverSVec E₂ E₃ E₂₃) :
    IsProductOverSVec E₁₂ E₃ E ↔ IsProductOverSVec E₁ E₂₃ E :=
  ⟨fun h => h₁₂.assoc h₂₃ h, fun h => (h₂₃.comm.assoc h₁₂.comm h.comm).comm⟩

/-- Every modular extension of `sVec` has an inverse for the product over `sVec`: the toric
code is a product of it and another modular extension. -/
theorem exists_isProductOverSVec_toric (E : ModularExtension SVec.1) :
    ∃ E' : ModularExtension SVec.1, IsProductOverSVec E E' toricSVecExtension :=
  IsProductOverSVec.exists_inverse E isProductOverSVec_toric_toric.isInvariant_one_of_self

/-- The product over `sVec` is not the quotient: the first and the third extension cannot be
exchanged. -/
theorem exists_isProductOverSVec_and_not_swap : ∃ E₁ E₂ E₃ : ModularExtension SVec.1,
    IsProductOverSVec E₁ E₂ E₃ ∧ ¬ IsProductOverSVec E₃ E₂ E₁ :=
  IsProductOverSVec.exists_not_swap

end GroupLaws

section AnotherBase

open VecG groupCohomology

/-- The square `T ⊠ D` of the toric code as a modular extension of the product `sVec ⊠ D` of
super vector spaces and the toric code `D`: the unitary modular category of `(ℤ/2)^4`-graded
vector spaces with braiding `(-1)^(a₁ a₂' + b c')`, in which `sVec ⊠ D`, the `(ℤ/2)^3`-graded
vector spaces with braiding `(-1)^(a a' + b c')`, is embedded by `(a, b, c) ↦ (a, a, b, c)`:
super vector spaces diagonally in the first factor, `D` as the second factor. -/
noncomputable def toricSqSVecToricExtension :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))
  ι := pushforward (sVecToricToToricSq ℂ).toCocycleHom
  isMinimalExtension := isMinimalExtension_sVecToricToToricSq

/-- A product over a base other than `sVec`: the source's example `B = sVec ⊠ D` with `D`
modular, here the toric code.  The category `B` is not braided equivalent to `sVec`, and its
modular extension `T ⊠ D`, the square of the toric code, is the product over `sVec` of itself
and the toric code `T`, the unit of the group of modular extensions of `sVec`: in
`(T ⊠ D) ⊠ T` the diagonal fermion `((1, 1, 0, 0), (1, 1))` is condensed, and `B` is embedded
by free modules. -/
theorem isProductOverSVec_toricSq_toric :
    IsProductOverSVec toricSqSVecToricExtension toricSVecExtension toricSqSVecToricExtension ∧
      ¬ IsBraidedEquivalent ℂ (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ)))
        SVec.1 := by
  refine ⟨?_, not_isBraidedEquivalent_sVecToric_sVec⟩
  obtain ⟨_, _, _, _, hη⟩ := ofSVec_sVecToSVecToric_embedding
  obtain ⟨e⟩ := nonempty_ofSVec_fermion_iso (sVecToSVecToric ℂ)
  have : NatTrans.IsMonoidal (Iso.refl (pushforward (sVecToricToToricSq ℂ).toCocycleHom)).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 (pushforward (sVecToricToToricSq ℂ).toCocycleHom)))
  exact (isProductOverSVec_iff_of_embedding (ofSVec (sVecToSVecToric ℂ)) hη).2
    (isDiagonalCondensation_sVecToric_toric.of_iso (Iso.refl _) (Iso.refl _) e)

/-- The product `F ⊠ D` of the three fermion category `F` and the toric code `D` as a modular
extension of the product `sVec ⊠ D` of super vector spaces and the toric code: the unitary
modular category of `(ℤ/2)^4`-graded vector spaces with braiding
`(-1)^(a₁ a₁' + a₂ a₂' + a₁ a₂' + b c')`, in which `sVec ⊠ D` is embedded by
`(a, b, c) ↦ (a, a, b, c)`: super vector spaces diagonally in the first factor, `D` as the
second factor. -/
noncomputable def threeFermionToricSVecToricExtension :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (threeFermionToricCocycle ℂ))
  ι := pushforward (sVecToricToThreeFermionToric ℂ).toCocycleHom
  isMinimalExtension := isMinimalExtension_sVecToricToThreeFermionToric

/-- Over the base `sVec ⊠ D` the product is not every modular extension: the product over
`sVec` of the square `T ⊠ D` of the toric code and the toric code `T` is not the modular
extension `F ⊠ D`, for the three fermion category `F`.  A product of `T ⊠ D` and `T` contains
the image `Y` of the free local module on `e ⊠ e`, for the electric lines `e = (1, 0, 0, 0)` of
`T ⊠ D` and `e = (1, 0)` of `T`: an object with `Y ⊗ Y ≅ 𝟙`, not isomorphic to the unit
object, whose braiding with itself is the identity, and which centralizes the image of the
factor `D` of the base, as `e` does in `T ⊠ D`.  In `F ⊠ D` the objects that centralize the
image of `D` lie in the factor `F`, which has no such object. -/
theorem not_isProductOverSVec_toricSq_toric_threeFermionToric :
    ¬ IsProductOverSVec toricSqSVecToricExtension toricSVecExtension
      threeFermionToricSVecToricExtension := by
  intro h
  obtain ⟨_, _, _, _, hη⟩ := ofSVec_sVecToSVecToric_embedding
  obtain ⟨e⟩ := nonempty_ofSVec_fermion_iso (sVecToSVecToric ℂ)
  have : NatTrans.IsMonoidal (Iso.refl toricSqSVecToricExtension.ι).hom :=
    inferInstanceAs (NatTrans.IsMonoidal (𝟙 toricSqSVecToricExtension.ι))
  have hd : IsDiagonalCondensation (pushforward (sVecToricToToricSq ℂ).toCocycleHom)
      (ofSVec (sVecToToric ℂ)) (pushforward (sVecToricToThreeFermionToric ℂ).toCocycleHom)
      (single ℂ (mulAbelianCocycles₃.toCocycle (sVecToricCocycle ℂ))
        (Multiplicative.ofAdd ((1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2))) :=
    ((isProductOverSVec_iff_of_embedding (ofSVec (sVecToSVecToric ℂ)) hη).1 h).of_iso
      (Iso.refl _) (Iso.refl _) e.symm
  -- the electric line of the first factor of `T ⊠ D`
  obtain ⟨ex⟩ := nonempty_single_tensor_single_iso (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))
    (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
    (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
  obtain ⟨ey⟩ := nonempty_toricElectric_tensor_self_iso_unit
  obtain ⟨Y, ⟨eY⟩, hY', hβ, hc⟩ := hd.exists_boson_centralize
    (single ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))
      (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)))
    toricElectric ex ey (a := 1) (a' := 1) (c := -1) (c' := -1)
    (by
      rw [braiding_single_self]
      have h0 : (toricSqCocycle ℂ).1.2 (Multiplicative.ofAdd (1, 0, 0, 0))
          (Multiplicative.ofAdd (1, 0, 0, 0)) = 1 := by
        change zsign ℂ ((1 : ZMod 2) * 0 + 0 * 0) = 1
        rw [mul_zero, mul_zero, add_zero, zsign_zero]
      rw [h0, Units.val_one])
    (by rw [one_smul]; exact braiding_toricElectric_self) (one_mul 1)
    (by
      have h3 := braiding_single_comp_braiding_single (k := ℂ) (toricSqCocycle ℂ)
        (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
        (Multiplicative.ofAdd ((1, 1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
      rw [toricSqCocycle_pairing] at h3
      have h4 : (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.1 *
          (Multiplicative.ofAdd ((1, 1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.2.1 +
          (Multiplicative.ofAdd ((1, 1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.1 *
          (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.2.1 +
          ((Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.2.2.1 *
          (Multiplicative.ofAdd ((1, 1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.2.2.2 +
          (Multiplicative.ofAdd ((1, 1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.2.2.1 *
          (Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)).toAdd.2.2.2) =
          1 := by decide
      rw [h4, zsign_one, Units.val_neg, Units.val_one] at h3
      exact h3)
    braiding_toricElectric_comp_braiding_fermion (by norm_num)
    (Or.inl fun g => single_hom_eq_zero (k := ℂ)
      (ω := mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))
      (g := Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2)) (h := 1)
      (by decide) g)
    (Or.inl fun g => single_hom_eq_zero (k := ℂ)
      (ω := mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))
      (g := Multiplicative.ofAdd ((1, 0, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
      (h := Multiplicative.ofAdd ((1, 1, 0, 0) : ZMod 2 × ZMod 2 × ZMod 2 × ZMod 2))
      (by decide) g)
  refine hY'.false (nonempty_iso_unit_of_centralize (threeFermionToricCocycle ℂ)
    {Multiplicative.ofAdd (0, 0, 1, 0), Multiplicative.ofAdd (0, 0, 0, 1)}
    (fun g hg hS => eq_one_of_threeFermionToricCocycle two_ne_zero g hg (hS _ (Or.inl rfl))
      (hS _ (Or.inr rfl))) Y eY hβ ?_).some
  rintro s (rfl | rfl)
  · exact hc (single ℂ _ (Multiplicative.ofAdd ((0, 1, 0) : ZMod 2 × ZMod 2 × ZMod 2)))
      ((VecG.centralize_iff _ _).2 fun i j => by
        rw [toricSqCocycle_pairing]
        exact zsign_zero ℂ)
  · exact hc (single ℂ _ (Multiplicative.ofAdd ((0, 0, 1) : ZMod 2 × ZMod 2 × ZMod 2)))
      ((VecG.centralize_iff _ _).2 fun i j => by
        rw [toricSqCocycle_pairing]
        exact zsign_zero ℂ)

/-- The base of a product over `sVec` has Müger centre `sVec`, not more: if a modular
extension of `B` is a product over `sVec` of modular extensions, then the full subcategory of
transparent objects of `B` is braided equivalent to the category of super vector spaces. -/
theorem IsProductOverSVec.isBraidedEquivalent_mugerCenter {B : Type u} [Category.{0} B]
    [Preadditive B] [Linear ℂ B] [MonoidalCategory B] [BraidedCategory B]
    {E₁ : ModularExtension B} {E₂ : ModularExtension SVec.1} {E₃ : ModularExtension B}
    (h : IsProductOverSVec E₁ E₂ E₃) :
    IsBraidedEquivalent ℂ SVec.1 (mugerCenter B).FullSubcategory := by
  obtain ⟨η, _, _, _, _, _, hess, -⟩ := h
  exact isBraidedEquivalent_mugerCenter_of_essImage ℂ η hess.symm

/-- The square `T ⊠ T` of the toric code as a modular extension of the product
`sVec ⊠ Rep(ℤ/2)` of super vector spaces and the representations of `ℤ/2`, the
`(ℤ/2)^2`-graded vector spaces with braiding `(-1)^(a a')`, embedded by
`(a, b) ↦ (a, a, b, 0)`: super vector spaces diagonally in the first factor and the
representations of `ℤ/2` as the electric line of the second. -/
noncomputable def toricSqSVecRepExtension :
    ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))) where
  carrier := VecG ℂ (mulAbelianCocycles₃.toCocycle (toricSqCocycle ℂ))
  ι := pushforward (sVecRepToToricSq ℂ).toCocycleHom
  isMinimalExtension := isMinimalExtension_sVecRepToToricSq

/-- A transparent fermion in the base is not enough for a product over `sVec`.  In the product
`sVec ⊠ Rep(ℤ/2)` every object is transparent and the image of the fermion of `sVec`, the
line `(1, 0)`, is a fermion; the square `T ⊠ T` of the toric code is a modular extension of
it, and is the diagonal condensation of itself and the toric code along that fermion.  But
the Müger centre of `sVec ⊠ Rep(ℤ/2)`, with four classes of simple objects, is larger than
`sVec`, and no modular extension of it is a product over `sVec` of `T ⊠ T` and a modular
extension of `sVec`. -/
theorem isDiagonalCondensation_and_not_isProductOverSVec_sVecRep :
    IsDiagonalCondensation toricSqSVecRepExtension.ι toricSVecExtension.ι
        toricSqSVecRepExtension.ι ((ofSVec (sVecToSVecRep ℂ)).obj SVec.fermion) ∧
      ∀ (E₂ : ModularExtension SVec.1)
        (E₃ : ModularExtension (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)))),
        ¬ IsProductOverSVec toricSqSVecRepExtension E₂ E₃ := by
  refine ⟨?_, fun E₂ E₃ h => ?_⟩
  · obtain ⟨e⟩ := nonempty_ofSVec_fermion_iso (sVecToSVecRep ℂ)
    have : NatTrans.IsMonoidal (Iso.refl (pushforward (sVecRepToToricSq ℂ).toCocycleHom)).hom :=
      inferInstanceAs (NatTrans.IsMonoidal (𝟙 (pushforward (sVecRepToToricSq ℂ).toCocycleHom)))
    exact isDiagonalCondensation_sVecRep_toric.of_iso (Iso.refl _) (Iso.refl _) e
  · obtain ⟨F, _, ⟨_, _, _, _, _⟩, _⟩ := h.isBraidedEquivalent_mugerCenter
    have h1 := rank_eq_of_equivalence F.asEquivalence
    rw [SVec.rank_eq_two, rank_mugerCenter_sVecRep] at h1
    exact absurd h1 (by decide)

/-- The projection `(a, b) ↦ a` from the product of super vector spaces and the representations
of `ℤ/2` to super vector spaces. -/
def sVecRepToSVec : AbelianCocycleHom (sVecRepCocycle ℂ) (sVecCocycle ℂ) where
  toMonoidHom := AddMonoidHom.toMultiplicative (AddMonoidHom.fst (ZMod 2) (ZMod 2))
  map_cocycle _ _ _ := rfl
  map_braid _ _ := rfl

/-- The category `P` of a diagonal condensation is the Deligne product of the two factors, not just
a braided category with a bilinear braided functor from them.  Super vector spaces are the diagonal
condensation of themselves with themselves.  The projection from `sVec ⊠ Rep(ℤ/2)` to super vector
spaces is braided, but it does not make them the diagonal condensation of `sVec ⊠ Rep(ℤ/2)` with
`sVec`: the functor of a diagonal condensation is full. -/
theorem isDiagonalCondensation_sVecModel_and_not_sVecRep :
    IsDiagonalCondensation (𝟭 SVecModel)
        (toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).inv (𝟭 SVecModel)
        (single ℂ _ (Multiplicative.ofAdd 1)) ∧
      ¬ IsDiagonalCondensation (𝟭 (VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ))))
        (toSVec (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))).inv
        (pushforward sVecRepToSVec.toCocycleHom) (single ℂ _ (Multiplicative.ofAdd (1, 0))) := by
  refine ⟨isDiagonalCondensation_sVecModel, fun h => ?_⟩
  obtain ⟨e⟩ := nonempty_inv_toSVec_fermion_iso
  have hfull := h.full (fun t => ⟨_, single_hom_eq_smul_id (k := ℂ)
    (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (g := 1) t⟩) (fun t => by
      rw [← cancel_mono e.hom, zero_comp]
      exact single_hom_eq_zero (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
        (g := 1) (h := Multiplicative.ofAdd 1) (by decide) _)
  let b : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)) :=
    single ℂ _ (Multiplicative.ofAdd (0, 1))
  let c : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)) :=
    single ℂ _ (Multiplicative.ofAdd (0, 0))
  obtain ⟨f, hf⟩ := (pushforward sVecRepToSVec.toCocycleHom).map_surjective
    (show (pushforward sVecRepToSVec.toCocycleHom).obj b ⟶
      (pushforward sVecRepToSVec.toCocycleHom).obj c from
      𝟙 (single ℂ (mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ)) (Multiplicative.ofAdd 0)))
  have h0 : f = 0 := single_hom_eq_zero (by decide) f
  rw [h0, Functor.map_zero] at hf
  exact id_single_ne_zero (k := ℂ) (ω := mulAbelianCocycles₃.toCocycle (sVecCocycle ℂ))
    (Multiplicative.ofAdd 0) hf.symm

/-- The sign `(-1)^(a b')` of two elements `(a, b)` and `(a', b')` of `ℤ/2 × ℤ/2`: a bilinear
form, so a 2-cocycle, and not symmetric. -/
def pairSign (p q : Multiplicative (ZMod 2 × ZMod 2)) : ℂˣ :=
  zsign ℂ (p.toAdd.1 * q.toAdd.2)

/-- The identity functor of `sVec ⊠ Rep(ℤ/2)` with the signs `pairSign` as tensorator. -/
noncomputable def signRelabel : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)) ⥤
    VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)) :=
  relabel _

/-- The monoidal structure of `signRelabel`. -/
noncomputable local instance signRelabelMonoidal : signRelabel.Monoidal :=
  relabelMonoidal pairSign fun a b c => by
    have h1 : pairSign a (b * c) = pairSign a b * pairSign a c := by
      refine (congrArg (zsign ℂ) (mul_add _ _ _)).trans (zsign_add ℂ _ _)
    have h2 : pairSign (a * b) c = pairSign a c * pairSign b c := by
      refine (congrArg (zsign ℂ) (add_mul _ _ _)).trans (zsign_add ℂ _ _)
    rw [h1, h2, mul_assoc, mul_assoc, mul_comm (pairSign b c), mul_assoc]

/-- The tensorator of the functor `j` of a diagonal condensation counts, not its values alone.  The
square of the toric code with the embedding of `sVec ⊠ Rep(ℤ/2)` is the diagonal condensation of
itself with the toric code, and it is not when that embedding is preceded by the identity functor
with the signs `(-1)^(a b')` as tensorator, which does not respect the braiding. -/
theorem isDiagonalCondensation_sVecRep_and_not_signRelabel :
    IsDiagonalCondensation (pushforward (sVecRepToToricSq ℂ).toCocycleHom)
        (ofSVec (sVecToToric ℂ)) (pushforward (sVecRepToToricSq ℂ).toCocycleHom)
        (single ℂ _ (Multiplicative.ofAdd (1, 0))) ∧
      ¬ IsDiagonalCondensation (pushforward (sVecRepToToricSq ℂ).toCocycleHom)
        (ofSVec (sVecToToric ℂ)) (signRelabel ⋙ pushforward (sVecRepToToricSq ℂ).toCocycleHom)
        (single ℂ _ (Multiplicative.ofAdd (1, 0))) := by
  refine ⟨isDiagonalCondensation_sVecRep_toric, fun h => ?_⟩
  let j := pushforward (sVecRepToToricSq ℂ).toCocycleHom
  let X : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)) :=
    single ℂ _ (Multiplicative.ofAdd (1, 0))
  let Y : VecG ℂ (mulAbelianCocycles₃.toCocycle (sVecRepCocycle ℂ)) :=
    single ℂ _ (Multiplicative.ofAdd (0, 1))
  have h1 := h.map_braiding X Y
  have h2 : Functor.LaxMonoidal.μ signRelabel X Y ≫ signRelabel.map (β_ X Y).hom =
      (β_ (signRelabel.obj X) (signRelabel.obj Y)).hom ≫ Functor.LaxMonoidal.μ signRelabel Y X := by
    refine j.map_injective ?_
    rw [← cancel_epi (Functor.LaxMonoidal.μ j (signRelabel.obj X) (signRelabel.obj Y)),
      Functor.map_comp, Functor.map_comp, Functor.LaxBraided.braided_assoc]
    simp only [Functor.LaxMonoidal.comp_μ, Category.assoc] at h1
    exact h1
  change (tensorator pairSign X Y).hom ≫ relabelMap _ (braidingIso (sVecRepCocycle ℂ).1.2 X Y).hom =
    (braidingIso (sVecRepCocycle ℂ).1.2 (relabelObj _ X) (relabelObj _ Y)).hom ≫
      (tensorator pairSign Y X).hom at h2
  rw [tensorator_hom, tensorator_hom, braidingIso_hom, relabelMap_mono,
    mono_comp_mono, mono_comp_mono] at h2
  have h3 := congrArg (fun f => mat f (PUnit.unit, PUnit.unit) (PUnit.unit, PUnit.unit)) h2
  simp only [mat_mono_apply] at h3
  have h4 : ((zsign ℂ (1 * 1) : ℂˣ) : ℂ) * (zsign ℂ (1 * 0) : ℂˣ) =
      (zsign ℂ (1 * 0) : ℂˣ) * (zsign ℂ (0 * 0) : ℂˣ) :=
    ((if_pos rfl).symm.trans h3).trans (if_pos rfl)
  rw [mul_one, mul_zero, mul_zero, zsign_zero, zsign_one] at h4
  norm_num at h4

end AnotherBase

end TensorCat
