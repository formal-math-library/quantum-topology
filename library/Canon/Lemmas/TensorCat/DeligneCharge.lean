/-
The twist of a Deligne product of two braided fusion categories with positive ribbon structures,
and its central charge.
-/
import Canon.Lemmas.TensorCat.CentralChargeZero
import Canon.Lemmas.TensorCat.DeligneProductBox
import Canon.Lemmas.TensorCat.GaussSumPositive
import Canon.Lemmas.TensorCat.ModularDeligneProduct
import Canon.Lemmas.TensorCat.RevBraided

/-!
# The positive ribbon structure of a Deligne product

Let a functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two linear categories
(`TensorCat.IsDeligneProduct`).

* `TensorCat.IsDeligneProduct.comp_map_app_eq`: every morphism between objects `T (X, Y)`
  commutes with the pairs of natural endomorphisms of the identity functors of `C` and `D`.
* `TensorCat.IsDeligneProduct.exists_natTrans_app_eq`,
  `TensorCat.IsDeligneProduct.natTrans_ext`: a pair of natural endomorphisms of the identity
  functors of `C` and `D` extends to exactly one natural endomorphism of the identity functor
  of `E`.
* `TensorCat.IsDeligneProduct.exists_isProdTwist`: every pair of twists has a product twist
  (`TensorCat.IsProdTwist`).

When `T` is monoidal and compatible with the braidings of three braided categories with duals:

* `TensorCat.IsProdTwist.isPositiveTwist`: the product of two positive ribbon structures is a
  positive ribbon structure.
* `TensorCat.IsPositiveTwist.isProdTwist`: over `ℂ`, a positive ribbon structure of `E` is the
  product of the positive ribbon structures of `C` and `D`.
* `TensorCat.centralCharge_eq_mul_of_isPositiveTwist`: over `ℂ`, for the positive ribbon
  structures, `ξ(E) = ξ(C) ξ(D)`.
* `TensorCat.centralCharge_eq_inv_mul_of_isPositiveTwist`: if the first factor is the reverse
  of a braided fusion category `N` with trivial Müger centre, `ξ(E) = ξ(N)⁻¹ ξ(D)`.
* `TensorCat.DeligneProduct.centralCharge_eq_mul`,
  `TensorCat.DeligneProduct.centralCharge_eq_inv_mul`: the same for the constructed product
  `TensorCat.DeligneProduct ℂ K L` and its functor `TensorCat.DeligneProduct.box`.
-/

open CategoryTheory CategoryTheory.Limits MonoidalCategory TensorProduct

universe w v u₁ u₂ u₃

namespace TensorCat

section Extension

variable {k : Type w} [Field k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] {T : C × D ⥤ E}

/-- In a Deligne product, every morphism from `T (X, Y)` to `T (X', Y')` commutes with the
images of a pair of natural endomorphisms of the identity functors of the two factors: the
morphism is a sum of morphisms `T (f, g)`, and these commute with them by naturality. -/
theorem IsDeligneProduct.comp_map_app_eq (hT : IsDeligneProduct k T) (φ : 𝟭 C ⟶ 𝟭 C)
    (φ' : 𝟭 D ⟶ 𝟭 D) {X X' : C} {Y Y' : D} (g : T.obj (X, Y) ⟶ T.obj (X', Y')) :
    g ≫ T.map (Prod.mkHom (φ.app X') (φ'.app Y')) =
      T.map (Prod.mkHom (φ.app X) (φ'.app Y)) ≫ g := by
  obtain ⟨e, he⟩ := hT.exists_homEquiv X X' Y Y'
  obtain ⟨t, rfl⟩ := e.surjective g
  induction t using TensorProduct.induction_on with
  | zero => rw [map_zero, zero_comp, comp_zero]
  | tmul f h =>
    rw [he, ← T.map_comp, ← T.map_comp]
    exact congrArg T.map (Prod.ext (φ.naturality f) (φ'.naturality h))
  | add t₁ t₂ h₁ h₂ => rw [map_add, Preadditive.add_comp, Preadditive.comp_add, h₁, h₂]

/-- In a Deligne product, two natural endomorphisms of the identity functor that agree on the
objects `T (X, Y)` are equal. -/
theorem IsDeligneProduct.natTrans_ext (hT : IsDeligneProduct k T) {α β : 𝟭 E ⟶ 𝟭 E}
    (h : ∀ (X : C) (Y : D), α.app (T.obj (X, Y)) = β.app (T.obj (X, Y))) : α = β := by
  ext Z
  obtain ⟨n, X, Y, π, ι, hπι⟩ := hT.exists_sum_comp_eq_id Z
  have key : ∀ γ : 𝟭 E ⟶ 𝟭 E, γ.app Z = ∑ i, π i ≫ γ.app (T.obj (X i, Y i)) ≫ ι i := by
    intro γ
    calc γ.app Z = (∑ i, π i ≫ ι i) ≫ γ.app Z := by rw [hπι, Category.id_comp]
      _ = ∑ i, π i ≫ γ.app (T.obj (X i, Y i)) ≫ ι i := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => by
          rw [Category.assoc]
          exact congrArg (π i ≫ ·) (γ.naturality (ι i))
  rw [key α, key β]
  exact Finset.sum_congr rfl fun i _ => by rw [h]

/-- In a Deligne product, a pair of natural endomorphisms of the identity functors of the two
factors extends to a natural endomorphism of the identity functor of the product: on a direct
sum of objects `T (X i, Y i)` it is the direct sum of the morphisms `T (φ, φ')`. -/
theorem IsDeligneProduct.exists_natTrans_app_eq (hT : IsDeligneProduct k T) (φ : 𝟭 C ⟶ 𝟭 C)
    (φ' : 𝟭 D ⟶ 𝟭 D) :
    ∃ α : 𝟭 E ⟶ 𝟭 E, ∀ (X : C) (Y : D),
      α.app (T.obj (X, Y)) = T.map (Prod.mkHom (φ.app X) (φ'.app Y)) := by
  choose n X Y π ι hπι using hT.exists_sum_comp_eq_id
  let t : ∀ (Z : E) (i : Fin (n Z)), T.obj (X Z i, Y Z i) ⟶ T.obj (X Z i, Y Z i) := fun Z i =>
    T.map (Prod.mkHom (φ.app (X Z i)) (φ'.app (Y Z i)))
  let a : ∀ Z : E, Z ⟶ Z := fun Z => ∑ i, π Z i ≫ t Z i ≫ ι Z i
  have hnat : ∀ {Z W : E} (f : Z ⟶ W), f ≫ a W = a Z ≫ f := by
    intro Z W f
    calc f ≫ a W = (∑ i, π Z i ≫ ι Z i) ≫ f ≫ ∑ j, π W j ≫ t W j ≫ ι W j := by
          rw [hπι, Category.id_comp]
      _ = ∑ i, ∑ j, π Z i ≫ ((ι Z i ≫ f ≫ π W j) ≫ t W j) ≫ ι W j := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Preadditive.comp_sum, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      _ = ∑ i, ∑ j, π Z i ≫ (t Z i ≫ ι Z i ≫ f ≫ π W j) ≫ ι W j := by
          refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
          rw [hT.comp_map_app_eq φ φ' (ι Z i ≫ f ≫ π W j)]
      _ = (∑ i, π Z i ≫ t Z i ≫ ι Z i) ≫ f ≫ ∑ j, π W j ≫ ι W j := by
          rw [Preadditive.sum_comp]
          refine Finset.sum_congr rfl fun i _ => ?_
          rw [Preadditive.comp_sum, Preadditive.comp_sum]
          exact Finset.sum_congr rfl fun j _ => by simp only [Category.assoc]
      _ = a Z ≫ f := by rw [hπι, Category.comp_id]
  refine ⟨{ app := a, naturality := fun _ _ f => hnat f }, fun X₀ Y₀ => ?_⟩
  let Z₀ : E := T.obj (X₀, Y₀)
  let t₀ : Z₀ ⟶ Z₀ := T.map (Prod.mkHom (φ.app X₀) (φ'.app Y₀))
  calc a Z₀ = ∑ i, π Z₀ i ≫ ι Z₀ i ≫ t₀ :=
        Finset.sum_congr rfl fun i _ =>
          congrArg (π Z₀ i ≫ ·) (hT.comp_map_app_eq φ φ' (ι Z₀ i)).symm
    _ = (∑ i, π Z₀ i ≫ ι Z₀ i) ≫ t₀ := by
        rw [Preadditive.sum_comp]
        exact Finset.sum_congr rfl fun i _ => (Category.assoc _ _ _).symm
    _ = t₀ := by rw [hπι, Category.id_comp]

/-- **The twist of a Deligne product.**  In a Deligne product, every pair of automorphisms of
the identity functors of the two factors has a product: an automorphism of the identity functor
of the product whose component at `T (X, Y)` is `T (θ_X, θ'_Y)`. -/
theorem IsDeligneProduct.exists_isProdTwist (hT : IsDeligneProduct k T) (θ : 𝟭 C ≅ 𝟭 C)
    (θ' : 𝟭 D ≅ 𝟭 D) : ∃ θE : 𝟭 E ≅ 𝟭 E, IsProdTwist T θ θ' θE := by
  obtain ⟨α, hα⟩ := hT.exists_natTrans_app_eq θ.hom θ'.hom
  obtain ⟨β, hβ⟩ := hT.exists_natTrans_app_eq θ.inv θ'.inv
  have h1 : α ≫ β = 𝟙 (𝟭 E) := by
    refine hT.natTrans_ext fun X Y => ?_
    rw [NatTrans.comp_app, hα, hβ, ← T.map_comp]
    exact (congrArg T.map (Prod.ext (θ.hom_inv_id_app X) (θ'.hom_inv_id_app Y))).trans
      (T.map_id (X, Y))
  have h2 : β ≫ α = 𝟙 (𝟭 E) := by
    refine hT.natTrans_ext fun X Y => ?_
    rw [NatTrans.comp_app, hα, hβ, ← T.map_comp]
    exact (congrArg T.map (Prod.ext (θ.inv_hom_id_app X) (θ'.inv_hom_id_app Y))).trans
      (T.map_id (X, Y))
  exact ⟨⟨α, β, h1, h2⟩, hα⟩

end Extension

section Positive

variable {k : Type w} [Field k] [IsAlgClosed k]
  {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear k D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear k E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C} {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- **The product of two positive ribbon structures is positive.**  Let a monoidal functor
`T : C × D ⥤ E` exhibit `E` as the Deligne product of two braided fusion categories over an
algebraically closed field, compatibly with the braidings.  If the ribbon structures `θ` of `C`
and `θ'` of `D` give every simple object a positive dimension, so does their product: a simple
object of `E` is some `T (X, Y)` with `X` and `Y` simple, and its dimension is the product of
the dimensions of `X` and `Y`. -/
theorem IsProdTwist.isPositiveTwist (h : IsProdTwist T θ θ' θE) (hT : IsDeligneProduct k T)
    (hb : IsProdBraided T) {φ : k →+* ℂ} (hθ : IsPositiveTwist φ θ)
    (hθ' : IsPositiveTwist φ θ') : IsPositiveTwist φ θE := by
  have := hθ.1.1
  have := hθ'.1.1
  have hE : IsPremodular k θE := isPremodular_of_isDeligneProduct hθ.1 hθ'.1 hT hb h
  have := hE.1
  refine ⟨hE, fun a => ?_⟩
  obtain ⟨X, Y, hX, hY, ⟨e⟩⟩ := (hT.simple_iff_exists_iso_obj a.out).1 inferInstance
  obtain ⟨eX⟩ := SimpleClass.nonempty_out_mk_iso X
  obtain ⟨eY⟩ := SimpleClass.nonempty_out_mk_iso Y
  obtain ⟨r, hr, hd⟩ := hθ.2 (SimpleClass.mk X)
  obtain ⟨r', hr', hd'⟩ := hθ'.2 (SimpleClass.mk Y)
  refine ⟨r * r', mul_pos hr hr', ?_⟩
  rw [ribbonScalarDim_eq_of_iso k θE e,
    ribbonScalarDim_map_prod hT hb h IsTensor.unit_end IsTensor.unit_end X Y,
    ← ribbonScalarDim_eq_of_iso k θ eX, ← ribbonScalarDim_eq_of_iso k θ' eY, map_mul, hd, hd',
    Complex.ofReal_mul]

end Positive

section Complex

variable {C : Type u₁} [Category.{v} C] [Preadditive C] [Linear ℂ C] [MonoidalCategory C]
  [BraidedCategory C] [RightRigidCategory C]
  {D : Type u₂} [Category.{v} D] [Preadditive D] [Linear ℂ D] [MonoidalCategory D]
  [BraidedCategory D] [RightRigidCategory D]
  {E : Type u₃} [Category.{v} E] [Preadditive E] [Linear ℂ E] [MonoidalCategory E]
  [BraidedCategory E] [RightRigidCategory E]
  {θ' : 𝟭 D ≅ 𝟭 D} {θE : 𝟭 E ≅ 𝟭 E}

/-- **The positive ribbon structure of a Deligne product is the product.**  Let a monoidal
functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two braided fusion categories
over `ℂ`, compatibly with the braidings.  A ribbon structure of `E` that gives every simple
object a positive dimension is the product of the ribbon structures of `C` and `D` with that
property: the product is one, and there is only one. -/
theorem IsPositiveTwist.isProdTwist {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C}
    (hθE : IsPositiveTwist (RingHom.id ℂ) θE) (hT : IsDeligneProduct ℂ T)
    (hb : IsProdBraided T) (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hθ' : IsPositiveTwist (RingHom.id ℂ) θ') : IsProdTwist T θ θ' θE := by
  obtain ⟨θ₀, h₀⟩ := hT.exists_isProdTwist θ θ'
  have hp := h₀.isPositiveTwist hT hb hθ hθ'
  rwa [IsPositiveTwist.eq_of_isPremodular hθE.1 hp.1 hθE hp]

/-- **The central charge of a Deligne product, for the positive ribbon structures.**  Let a
monoidal functor `T : C × D ⥤ E` exhibit `E` as the Deligne product of two braided fusion
categories over `ℂ`, compatibly with the braidings.  For the ribbon structures of `C`, `D` and
`E` that give every simple object a positive dimension, `ξ(E) = ξ(C) ξ(D)`. -/
theorem centralCharge_eq_mul_of_isPositiveTwist {T : C × D ⥤ E} [T.Monoidal] {θ : 𝟭 C ≅ 𝟭 C}
    (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T)
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hθ' : IsPositiveTwist (RingHom.id ℂ) θ')
    (hθE : IsPositiveTwist (RingHom.id ℂ) θE) :
    centralCharge (RingHom.id ℂ) θE =
      centralCharge (RingHom.id ℂ) θ * centralCharge (RingHom.id ℂ) θ' :=
  centralCharge_eq_mul_of_isDeligneProduct hθ.1 hθ'.1 hθE.1 hT hb
    (hθE.isProdTwist hT hb hθ hθ') (RingHom.id ℂ)

/-- **The central charge of the Deligne product of a reverse with a second category.**  Let `N`
be a braided fusion category over `ℂ` with trivial Müger centre and let a monoidal functor
`T : N^rev × D ⥤ E` exhibit `E` as the Deligne product of the reverse of `N` and a braided
fusion category `D`, compatibly with the braidings.  For the ribbon structures of `N`, `D` and
`E` that give every simple object a positive dimension, `ξ(E) = ξ(N)⁻¹ ξ(D)`. -/
theorem centralCharge_eq_inv_mul_of_isPositiveTwist {T : RevBraided C × D ⥤ E} [T.Monoidal]
    {θ : 𝟭 C ≅ 𝟭 C} (hT : IsDeligneProduct ℂ T) (hb : IsProdBraided T)
    (hC : HasTrivialMugerCenter C) (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hθ' : IsPositiveTwist (RingHom.id ℂ) θ') (hθE : IsPositiveTwist (RingHom.id ℂ) θE) :
    centralCharge (RingHom.id ℂ) θE =
      (centralCharge (RingHom.id ℂ) θ)⁻¹ * centralCharge (RingHom.id ℂ) θ' := by
  rw [centralCharge_eq_mul_of_isPositiveTwist hT hb
      ((RevBraided.isPositiveTwist_twist_iff (RingHom.id ℂ)).2 hθ) hθ' hθE,
    RevBraided.centralCharge_twist (hθ.isModular hC) hθ]

end Complex

namespace DeligneProduct

attribute [local instance] matCompletionLinear

variable {K : Type u₁} [Category.{v} K] [Preadditive K] [Linear ℂ K] [MonoidalCategory K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] [BraidedCategory K] [RightRigidCategory K]
  {L : Type u₂} [Category.{v} L] [Preadditive L] [Linear ℂ L] [MonoidalCategory L]
  [MonoidalPreadditive L] [MonoidalLinear ℂ L] [BraidedCategory L] [RightRigidCategory L]
  {θ : 𝟭 K ≅ 𝟭 K} {θ' : 𝟭 L ≅ 𝟭 L}

/-- The central charge of the constructed Deligne product of two braided fusion categories over
`ℂ`, for the ribbon structures that give every simple object a positive dimension, is the
product of the central charges of the factors. -/
theorem centralCharge_eq_mul [RightRigidCategory (DeligneProduct ℂ K L)]
    {θP : 𝟭 (DeligneProduct ℂ K L) ≅ 𝟭 (DeligneProduct ℂ K L)}
    (hθ : IsPositiveTwist (RingHom.id ℂ) θ) (hθ' : IsPositiveTwist (RingHom.id ℂ) θ')
    (hθP : IsPositiveTwist (RingHom.id ℂ) θP) :
    centralCharge (RingHom.id ℂ) θP =
      centralCharge (RingHom.id ℂ) θ * centralCharge (RingHom.id ℂ) θ' :=
  centralCharge_eq_mul_of_isPositiveTwist (isDeligneProduct_box ℂ K L)
    (isProdBraided_box ℂ K L) hθ hθ' hθP

/-- The central charge of the constructed Deligne product of the reverse of a braided fusion
category `K` over `ℂ` with trivial Müger centre and a braided fusion category `L`, for the
ribbon structures that give every simple object a positive dimension, is the quotient of the
central charge of `L` by that of `K`. -/
theorem centralCharge_eq_inv_mul [RightRigidCategory (DeligneProduct ℂ (RevBraided K) L)]
    {θP : 𝟭 (DeligneProduct ℂ (RevBraided K) L) ≅ 𝟭 (DeligneProduct ℂ (RevBraided K) L)}
    (hK : HasTrivialMugerCenter K) (hθ : IsPositiveTwist (RingHom.id ℂ) θ)
    (hθ' : IsPositiveTwist (RingHom.id ℂ) θ') (hθP : IsPositiveTwist (RingHom.id ℂ) θP) :
    centralCharge (RingHom.id ℂ) θP =
      (centralCharge (RingHom.id ℂ) θ)⁻¹ * centralCharge (RingHom.id ℂ) θ' :=
  centralCharge_eq_inv_mul_of_isPositiveTwist (isDeligneProduct_box ℂ (RevBraided K) L)
    (isProdBraided_box ℂ (RevBraided K) L) hK hθ hθ' hθP

end DeligneProduct

end TensorCat
