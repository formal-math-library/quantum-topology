import Canon.CategoryTheory.Enriched.Tensored
import Mathlib.CategoryTheory.Monoidal.Closed.Enrichment
import Mathlib.CategoryTheory.Monoidal.Closed.FunctorCategory.Groupoid
import Mathlib.CategoryTheory.Monoidal.Closed.Types
import Mathlib.CategoryTheory.SingleObj
import Mathlib.CategoryTheory.Limits.FunctorCategory.Basic
import Mathlib.CategoryTheory.Limits.Types.Limits
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Data.ZMod.Defs

universe v u

namespace CategoryTheory.EquivariantTopologicalSanity

open MonoidalCategory MonoidalClosed Limits

section Self

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The comparison map of the tensor `m ⊗ v`, transposed twice, is the associator followed by
evaluation. -/
theorem selfTensor_uncurry_uncurry (v m n : V) {T : V} (x : T ⟶ (ihom (m ⊗ v)).obj n) :
    uncurry (uncurry (x ≫ tensorComparison V ((ihom.coev m).app v) n)) =
      (α_ m v T).inv ≫ uncurry x := by
  rw [uncurry_natural_left, tensorComparison, uncurry_curry, uncurry_natural_left,
    uncurry_natural_left, enrichedCategorySelf_comp, comp_eq, uncurry_curry, compTranspose_eq]
  dsimp only [enrichedCategorySelf_hom, Functor.id_obj]
  rw [associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ihom.ev_coev,
    id_whiskerRight, Category.id_comp, associator_inv_naturality_right_assoc, ← uncurry_eq]

/-- In a monoidal closed category over itself, `m ⊗ v` with the unit `v ⟶ [m, m ⊗ v]` of the
closed structure is a tensor of `v` and `m`. -/
noncomputable def selfTensor (v m : V) : EnrichedTensor V v m where
  obj := m ⊗ v
  unit := (ihom.coev m).app v
  isIso_comparison n := by
    apply isIso_of_yoneda_map_bijective
    intro T
    have hU : Function.Bijective fun y : T ⟶ (ihom v).obj ((ihom m).obj n) ↦ uncurry (uncurry y) :=
      ⟨fun a b h ↦ uncurry_injective (uncurry_injective h),
        fun z ↦ ⟨curry (curry z), by simp only [uncurry_curry]⟩⟩
    have hR : Function.Bijective fun x : T ⟶ (ihom (m ⊗ v)).obj n ↦ (α_ m v T).inv ≫ uncurry x :=
      ⟨fun a b h ↦ uncurry_injective ((cancel_epi _).1 h),
        fun z ↦ ⟨curry ((α_ m v T).hom ≫ z), by simp only [uncurry_curry, Iso.inv_hom_id_assoc]⟩⟩
    refine (Function.Bijective.of_comp_iff' hU _).1 ?_
    have e : ((fun y : T ⟶ (ihom v).obj ((ihom m).obj n) ↦ uncurry (uncurry y)) ∘
        fun x : T ⟶ (ihom (m ⊗ v)).obj n ↦ x ≫ tensorComparison V ((ihom.coev m).app v) n) =
        fun x ↦ (α_ m v T).inv ≫ uncurry x :=
      funext fun x ↦ selfTensor_uncurry_uncurry v m n x
    exact e ▸ hR

end Self

section SelfBraided

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]
  [SymmetricCategory V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The counit `v ⟶ [[v, n], n]` of the cotensor `[v, n]` (for `V` symmetric): the transpose of
evaluation, braided. -/
noncomputable def selfCotensorCounit (v n : V) : v ⟶ (ihom ((ihom v).obj n)).obj n :=
  curry ((β_ ((ihom v).obj n) v).hom ≫ (ihom.ev v).app n)

/-- The comparison map of the cotensor `[v, n]`, transposed twice, is a canonical isomorphism
`m ⊗ (v ⊗ T) ≅ v ⊗ (m ⊗ T)` followed by the double transpose. -/
theorem selfCotensor_uncurry_uncurry (v n m : V) {T : V}
    (x : T ⟶ (ihom m).obj ((ihom v).obj n)) :
    uncurry (uncurry (x ≫ cotensorComparison V (selfCotensorCounit v n) m)) =
      (m ◁ (β_ v T).hom ≫ (α_ m T v).inv ≫ (β_ (m ⊗ T) v).hom) ≫ uncurry (uncurry x) := by
  rw [uncurry_natural_left, cotensorComparison, uncurry_curry]
  dsimp only [enrichedCategorySelf_hom, Functor.id_obj]
  rw [BraidedCategory.braiding_naturality_right_assoc, uncurry_natural_left, uncurry_natural_left,
    uncurry_natural_left, enrichedCategorySelf_comp, comp_eq, uncurry_curry, compTranspose_eq]
  dsimp only [enrichedCategorySelf_hom, Functor.id_obj]
  rw [associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← uncurry_eq,
    selfCotensorCounit, uncurry_curry, associator_inv_naturality_middle_assoc,
    ← comp_whiskerRight_assoc, ← uncurry_eq, BraidedCategory.braiding_naturality_left_assoc,
    ← uncurry_eq]
  simp only [Category.assoc]

/-- In a symmetric monoidal closed category over itself, the internal hom `[v, n]` with the
transposed evaluation `v ⟶ [[v, n], n]` is a cotensor of `n` by `v`. -/
noncomputable def selfCotensor (v n : V) : EnrichedCotensor V v n where
  obj := (ihom v).obj n
  counit := selfCotensorCounit v n
  isIso_comparison m := by
    apply isIso_of_yoneda_map_bijective
    intro T
    let φ : m ⊗ v ⊗ T ≅ v ⊗ m ⊗ T :=
      whiskerLeftIso m (β_ v T) ≪≫ (α_ m T v).symm ≪≫ β_ (m ⊗ T) v
    have hU : Function.Bijective fun y : T ⟶ (ihom v).obj ((ihom m).obj n) ↦ uncurry (uncurry y) :=
      ⟨fun a b h ↦ uncurry_injective (uncurry_injective h),
        fun z ↦ ⟨curry (curry z), by simp only [uncurry_curry]⟩⟩
    have hR : Function.Bijective
        fun x : T ⟶ (ihom m).obj ((ihom v).obj n) ↦ φ.hom ≫ uncurry (uncurry x) :=
      ⟨fun a b h ↦ uncurry_injective (uncurry_injective ((cancel_epi _).1 h)),
        fun z ↦ ⟨curry (curry (φ.inv ≫ z)), by simp only [uncurry_curry, Iso.hom_inv_id_assoc]⟩⟩
    refine (Function.Bijective.of_comp_iff' hU _).1 ?_
    have e : ((fun y : T ⟶ (ihom v).obj ((ihom m).obj n) ↦ uncurry (uncurry y)) ∘
        fun x : T ⟶ (ihom m).obj ((ihom v).obj n) ↦
          x ≫ cotensorComparison V (selfCotensorCounit v n) m) =
        fun x ↦ φ.hom ≫ uncurry (uncurry x) :=
      funext fun x ↦ selfCotensor_uncurry_uncurry v n m x
    exact e ▸ hR

omit [SymmetricCategory V] in
variable (V) in
/-- A monoidal closed category is tensored over itself. -/
theorem tensored_self : EnrichedCategory.Tensored V V :=
  ⟨fun v m ↦ ⟨selfTensor v m⟩⟩

variable (V) in
/-- A symmetric monoidal closed category is cotensored over itself. -/
theorem cotensored_self : EnrichedCategory.Cotensored V V :=
  ⟨fun v n ↦ ⟨selfCotensor v n⟩⟩

end SelfBraided

section SelfTensorLeft

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedCategorySelf

/-- The action of `X ⊗ -` on internal homs `[a, b] ⟶ [X ⊗ a, X ⊗ b]`: the transpose of the
associator followed by `X ⊗ ev`. -/
noncomputable def tensorLeftHomMap (X a b : V) : (ihom a).obj b ⟶ (ihom (X ⊗ a)).obj (X ⊗ b) :=
  curry ((α_ X a _).hom ≫ X ◁ (ihom.ev a).app b)

/-- Transposing the action of `X ⊗ -` back gives the associator followed by `X ⊗ ev`. -/
theorem uncurry_tensorLeftHomMap (X a b : V) :
    uncurry (tensorLeftHomMap X a b) = (α_ X a _).hom ≫ X ◁ (ihom.ev a).app b := by
  rw [tensorLeftHomMap, uncurry_curry]

/-- Evaluation after a transpose, whiskered by `X`. -/
@[reassoc]
theorem whiskerLeft_whiskerLeft_curry_ev (X : V) {a Y Z : V} (g : a ⊗ Y ⟶ Z) :
    X ◁ a ◁ curry g ≫ X ◁ (ihom.ev a).app Z = X ◁ g := by
  rw [← whiskerLeft_comp, whiskerLeft_curry_ihom_ev_app]

/-- The `V`-functor `X ⊗ -` of a monoidal closed category over itself, acting on internal homs
by `tensorLeftHomMap`. -/
noncomputable def tensorLeftEnrichedFunctor (X : V) : EnrichedFunctor V V V where
  obj a := X ⊗ a
  map a b := tensorLeftHomMap X a b
  map_id a := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_tensorLeftHomMap, enrichedCategorySelf_id,
      enrichedCategorySelf_id, MonoidalClosed.id_eq, MonoidalClosed.id_eq, uncurry_curry]
    dsimp only [enrichedCategorySelf_hom]
    simp only [tensor_whiskerLeft, Functor.id_obj, Category.assoc, Iso.inv_hom_id_assoc,
      whiskerLeft_whiskerLeft_curry_ev, whiskerLeft_rightUnitor, Iso.hom_inv_id_assoc]
  map_comp a b c := by
    apply uncurry_injective
    rw [uncurry_natural_left, uncurry_tensorLeftHomMap, enrichedCategorySelf_comp,
      enrichedCategorySelf_comp, comp_eq, comp_eq, uncurry_natural_left, uncurry_curry]
    dsimp only [enrichedCategorySelf_hom]
    rw [compTranspose_eq, compTranspose_eq, tensorHom_def', whiskerLeft_comp_assoc,
      associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, ← uncurry_eq,
      uncurry_tensorLeftHomMap, associator_inv_naturality_right_assoc,
      whisker_exchange_assoc]
    dsimp only [Functor.id_obj]
    rw [← uncurry_eq, uncurry_tensorLeftHomMap,
      associator_naturality_right_assoc, whiskerLeft_whiskerLeft_curry_ev]
    simp only [Functor.comp_obj, curriedTensor_obj_obj, whiskerLeft_comp, comp_whiskerRight,
      whisker_assoc, Functor.id_obj, Category.assoc, Iso.inv_hom_id_assoc,
      pentagon_inv_hom_hom_hom_inv_assoc]

/-- The comparison map of `X ⊗ -` at a tensor `T` of `w` and `c`, transposed twice, is the
associator followed by the triple transpose of the comparison map of `T` at `[X, n]`, read
through `[X ⊗ t, n] ≅ [t, [X, n]]`. -/
theorem tensorLeft_uncurry_uncurry (X : V) {w c : V} (T : EnrichedTensor V w c) (n : V) {T' : V}
    (x' : T' ⟶ (ihom T.obj).obj ((ihom X).obj n)) :
    uncurry (uncurry (curry ((α_ X T.obj T').hom ≫ uncurry (uncurry x')) ≫
      tensorComparison V (T.unit ≫ tensorLeftHomMap X c T.obj) n)) =
      (α_ X c (w ⊗ T')).hom ≫ uncurry (uncurry (uncurry
        (x' ≫ tensorComparison V T.unit ((ihom X).obj n)))) := by
  have hL := uncurry_natural_left (curry ((α_ X T.obj T').hom ≫ uncurry (uncurry x')))
    (tensorComparison V (T.unit ≫ tensorLeftHomMap X c T.obj) n)
  rw [hL, tensorComparison, uncurry_curry, uncurry_natural_left, uncurry_natural_left,
    enrichedCategorySelf_comp, comp_eq, uncurry_curry, compTranspose_eq]
  dsimp only [enrichedCategorySelf_hom, Functor.id_obj]
  rw [← whiskerLeft_comp_assoc, whisker_exchange, whiskerLeft_comp_assoc,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← uncurry_eq, uncurry_curry,
    associator_inv_naturality_middle_assoc, ← comp_whiskerRight_assoc, whiskerLeft_comp,
    Category.assoc, ← uncurry_eq, uncurry_tensorLeftHomMap]
  have hR := uncurry_natural_left x' (tensorComparison V T.unit ((ihom X).obj n))
  rw [uncurry_eq (uncurry (uncurry _)), hR, tensorComparison, uncurry_curry,
    uncurry_natural_left, uncurry_natural_left, enrichedCategorySelf_comp, comp_eq,
    uncurry_curry, compTranspose_eq]
  dsimp only [enrichedCategorySelf_hom, Functor.id_obj]
  rw [← whiskerLeft_comp_assoc c, whisker_exchange, whiskerLeft_comp_assoc c,
    associator_inv_naturality_right_assoc, whisker_exchange_assoc, ← uncurry_eq]
  simp only [tensor_whiskerLeft, Category.assoc, Iso.inv_hom_id_assoc, comp_whiskerRight,
    whisker_assoc, whiskerLeft_comp, pentagon_assoc, uncurry_eq, Functor.id_obj]

/-- `X ⊗ -` carries every tensor `T` of `w` and `c` to a tensor: the comparison map of
`X ⊗ T` with the unit `w ⟶ [c, T] ⟶ [X ⊗ c, X ⊗ T]` is an isomorphism, since maps
`X ⊗ T ⟶ n` are maps `T ⟶ [X, n]`. -/
theorem isIso_tensorComparison_tensorLeftHomMap (X : V) {w c : V} (T : EnrichedTensor V w c)
    (n : V) : IsIso (tensorComparison V (T.unit ≫ tensorLeftHomMap X c T.obj) n) := by
  apply isIso_of_yoneda_map_bijective
  intro T'
  have hU : Function.Bijective
      fun y : T' ⟶ (ihom w).obj ((ihom (X ⊗ c)).obj n) ↦ uncurry (uncurry y) :=
    ⟨fun a b h ↦ uncurry_injective (uncurry_injective h),
      fun z ↦ ⟨curry (curry z), by simp only [uncurry_curry]⟩⟩
  have hB : Function.Bijective fun x' : T' ⟶ (ihom T.obj).obj ((ihom X).obj n) ↦
      curry ((α_ X T.obj T').hom ≫ uncurry (uncurry x')) :=
    ⟨fun a b h ↦ uncurry_injective (uncurry_injective ((cancel_epi _).1 (curry_injective h))),
      fun z ↦ ⟨curry (curry ((α_ X T.obj T').inv ≫ uncurry z)), by
        simp only [uncurry_curry, Iso.hom_inv_id_assoc, curry_uncurry]⟩⟩
  have hT := (isIso_iff_yoneda_map_bijective
    (tensorComparison V T.unit ((ihom X).obj n))).1 (T.isIso_comparison _) T'
  have h3 : Function.Bijective fun y : T' ⟶ (ihom w).obj ((ihom c).obj ((ihom X).obj n)) ↦
      (α_ X c (w ⊗ T')).hom ≫ uncurry (uncurry (uncurry y)) :=
    ⟨fun a b h ↦ uncurry_injective (uncurry_injective (uncurry_injective ((cancel_epi _).1 h))),
      fun z ↦ ⟨curry (curry (curry ((α_ X c (w ⊗ T')).inv ≫ z))), by
        simp only [uncurry_curry, Iso.hom_inv_id_assoc]⟩⟩
  refine (Function.Bijective.of_comp_iff' hU _).1 ((Function.Bijective.of_comp_iff _ hB).1 ?_)
  have e : ((fun y : T' ⟶ (ihom w).obj ((ihom (X ⊗ c)).obj n) ↦ uncurry (uncurry y)) ∘
      fun x : T' ⟶ (ihom (X ⊗ T.obj)).obj n ↦
        x ≫ tensorComparison V (T.unit ≫ tensorLeftHomMap X c T.obj) n) ∘
      (fun x' : T' ⟶ (ihom T.obj).obj ((ihom X).obj n) ↦
        curry ((α_ X T.obj T').hom ≫ uncurry (uncurry x'))) =
      (fun y : T' ⟶ (ihom w).obj ((ihom c).obj ((ihom X).obj n)) ↦
        (α_ X c (w ⊗ T')).hom ≫ uncurry (uncurry (uncurry y))) ∘
      fun x' ↦ x' ≫ tensorComparison V T.unit ((ihom X).obj n) :=
    funext fun x' ↦ tensorLeft_uncurry_uncurry X T n x'
  exact e ▸ h3.comp hT

/-- On points `𝟙 ⟶ [a, b]` (the maps `a ⟶ b`), the action of `X ⊗ -` is `f ↦ X ◁ f`. -/
theorem comp_tensorLeftHomMap (X : V) {a b : V} (g : 𝟙_ V ⟶ (ihom a).obj b) :
    g ≫ tensorLeftHomMap X a b = curry' (X ◁ uncurry' g) := by
  apply uncurry_injective
  rw [uncurry_natural_left, uncurry_tensorLeftHomMap, curry', uncurry_curry, uncurry',
    uncurry_eq]
  simp only [tensor_whiskerLeft, Functor.id_obj, Category.assoc, Iso.inv_hom_id_assoc,
    whiskerLeft_comp, whiskerLeft_rightUnitor_inv, Iso.hom_inv_id_assoc]

end SelfTensorLeft

section SelfTensorLeftForget

variable {V : Type u} [Category.{v} V] [MonoidalCategory V] [MonoidalClosed V]

attribute [local instance] MonoidalClosed.enrichedOrdinaryCategorySelf

/-- On maps, `X ⊗ -` is the ordinary `tensorLeft X` transported along
`ForgetEnrichment V V ≌ V`. -/
noncomputable def forgetTensorLeftEnrichedFunctorIso (X : V) :
    (tensorLeftEnrichedFunctor X).forget ≅
      (ForgetEnrichment.equiv V).functor ⋙ tensorLeft X ⋙ (ForgetEnrichment.equiv V).inverse :=
  NatIso.ofComponents (fun _ => Iso.refl _) fun {a b} f => by
    change ForgetEnrichment.homOf V (ForgetEnrichment.homTo V f ≫ tensorLeftHomMap X _ _) ≫ 𝟙 _ =
      𝟙 _ ≫ ForgetEnrichment.homOf V
        (eHomEquiv V (X ◁ (eHomEquiv V).symm (ForgetEnrichment.homTo V f)))
    rw [enrichedOrdinaryCategorySelf_homEquiv, enrichedOrdinaryCategorySelf_homEquiv_symm,
      ← comp_tensorLeftHomMap, Category.comp_id, Category.id_comp]

/-- On maps, `X ⊗ -` preserves finite colimits (`X ⊗ -` is a left adjoint). -/
theorem preservesFiniteColimits_tensorLeftEnrichedFunctor (X : V) :
    PreservesFiniteColimits (tensorLeftEnrichedFunctor X).forget :=
  preservesFiniteColimits_of_natIso (forgetTensorLeftEnrichedFunctorIso X).symm

end SelfTensorLeftForget

section ZTwoSet

/-- `G`-sets for `G = ℤ/2` (written multiplicatively), as functors `SingleObj G ⥤ Type`. -/
abbrev ZTwoSet : Type 1 := SingleObj (Multiplicative (ZMod 2)) ⥤ Type

/-- The regular `ℤ/2`-set: `ℤ/2` acting on itself by translation. -/
def zTwoRegular : ZTwoSet where
  obj _ := Multiplicative (ZMod 2)
  map g := TypeCat.ofHom fun h ↦ (show Multiplicative (ZMod 2) from g) * h
  map_id _ := by ext h; exact one_mul h
  map_comp f g := by
    ext h
    exact mul_assoc (show Multiplicative (ZMod 2) from g) (show Multiplicative (ZMod 2) from f) h

/-- `ℤ/2`-sets, with the pointwise closed structure of functors out of a groupoid, are tensored
over themselves. -/
theorem tensored_zTwoSet :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    EnrichedCategory.Tensored ZTwoSet ZTwoSet := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  exact tensored_self ZTwoSet

/-- `ℤ/2`-sets, with the pointwise closed structure of functors out of a groupoid, are cotensored
over themselves. -/
theorem cotensored_zTwoSet :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    EnrichedCategory.Cotensored ZTwoSet ZTwoSet := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  exact cotensored_self ZTwoSet

/-- The category of `ℤ/2`-sets and `ℤ/2`-maps is complete. -/
theorem hasLimits_zTwoSet : Limits.HasLimits ZTwoSet := inferInstance

/-- The category of `ℤ/2`-sets and `ℤ/2`-maps is cocomplete. -/
theorem hasColimits_zTwoSet : Limits.HasColimits ZTwoSet := inferInstance

/-- Identification: the underlying set of the tensor of `v` and `m` is `m × v` (by `rfl`; the
action is not stated here). -/
theorem selfTensor_obj_obj (v m : ZTwoSet) (x : SingleObj (Multiplicative (ZMod 2))) :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    (selfTensor v m).obj.obj x = (m.obj x × v.obj x) := rfl

/-- Identification: the underlying set of the cotensor of `n` by `v` is the set of functions
`v ⟶ n` (by `rfl`; the action is not stated here). -/
theorem selfCotensor_obj_obj (v n : ZTwoSet) (x : SingleObj (Multiplicative (ZMod 2))) :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    (selfCotensor v n).obj.obj x = (v.obj x ⟶ n.obj x) := rfl

/-- The tensor of the regular `ℤ/2`-set with the point has no `ℤ/2`-fixed point: there is no
`ℤ/2`-map from the point into it. -/
theorem isEmpty_unit_hom_selfTensor_regular :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    IsEmpty (𝟙_ ZTwoSet ⟶ (selfTensor zTwoRegular (𝟙_ ZTwoSet)).obj) := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  refine ⟨fun η ↦ ?_⟩
  have h := congrArg (fun f ↦ (f PUnit.unit).2)
    (η.naturality (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd 1))
  change (show Multiplicative (ZMod 2) from (η.app (SingleObj.star _) PUnit.unit).2) =
    Multiplicative.ofAdd (1 : ZMod 2) *
      (show Multiplicative (ZMod 2) from (η.app (SingleObj.star _) PUnit.unit).2) at h
  generalize (show Multiplicative (ZMod 2) from (η.app (SingleObj.star _) PUnit.unit).2) = a at h
  have h2 : Multiplicative.toAdd a = 1 + Multiplicative.toAdd a := congrArg Multiplicative.toAdd h
  generalize Multiplicative.toAdd a = b at h2
  revert b
  decide

/-- Separation from tensors by sets: the tensor of the regular `ℤ/2`-set with the point is not
isomorphic to a coproduct of copies of the point, whatever the indexing set. A nonempty
coproduct has a fixed point; the empty one is initial, while two `ℤ/2`-maps to the constant
`ℤ/2`-set on `Bool` differ on the tensor. -/
theorem isEmpty_selfTensor_regular_iso_sigma (A : Type) :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    IsEmpty ((selfTensor zTwoRegular (𝟙_ ZTwoSet)).obj ≅ ∐ fun _ : A ↦ 𝟙_ ZTwoSet) := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  refine ⟨fun e ↦ ?_⟩
  by_cases hA : Nonempty A
  · exact isEmpty_unit_hom_selfTensor_regular.false
      (Sigma.ι (fun _ : A ↦ 𝟙_ ZTwoSet) hA.some ≫ e.inv)
  · have hA' : IsEmpty A := not_nonempty_iff.1 hA
    let B : ZTwoSet := (Functor.const _).obj Bool
    let c : Bool → ((selfTensor zTwoRegular (𝟙_ ZTwoSet)).obj ⟶ B) := fun b ↦
      { app := fun _ ↦ TypeCat.ofHom fun _ ↦ b
        naturality := fun _ _ _ ↦ rfl }
    have h : e.inv ≫ c true = e.inv ≫ c false := Sigma.hom_ext _ _ fun a ↦ isEmptyElim a
    have h' : c true = c false := by
      rw [← Category.id_comp (c true), ← Category.id_comp (c false), ← e.hom_inv_id,
        Category.assoc, Category.assoc, h]
    have := congrArg (fun f : _ ⟶ B ↦ f.app (SingleObj.star _)
      (PUnit.unit, (show zTwoRegular.obj (SingleObj.star _) from (1 : Multiplicative (ZMod 2)))))
      h'
    exact Bool.noConfusion this

/-- The two-variable adjunction on `G`-maps, at the tensors and cotensors of `ℤ/2`-sets:
`ℤ/2`-maps `v ⊗ m ⟶ n` correspond to `ℤ/2`-maps `m ⟶ n^v`. -/
theorem nonempty_selfTensor_hom_equiv (v m n : ZTwoSet) :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    Nonempty (((selfTensor v m).obj ⟶ n) ≃ (m ⟶ (selfCotensor v n).obj)) := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  let := MonoidalClosed.enrichedOrdinaryCategorySelf ZTwoSet
  exact ⟨(eHomEquiv ZTwoSet).trans ((Iso.homCongr (Iso.refl _)
    ((selfTensor v m).homIsoCotensor (selfCotensor v n))).trans (eHomEquiv ZTwoSet).symm)⟩

/-- Identification: the underlying set of `zTwoRegular ⊗ a` is `ℤ/2 × a` (by `rfl`; the action
is not stated here). -/
theorem tensorLeftEnrichedFunctor_regular_obj_obj (a : ZTwoSet)
    (x : SingleObj (Multiplicative (ZMod 2))) :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    ((tensorLeftEnrichedFunctor zTwoRegular).obj a).obj x = (zTwoRegular.obj x × a.obj x) := rfl

/-- `zTwoRegular ⊗ -` sends the point to a `ℤ/2`-set with no fixed point: there is no `ℤ/2`-map
from the point into `zTwoRegular ⊗ *`. -/
theorem isEmpty_unit_hom_tensorLeft_regular :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    IsEmpty (𝟙_ ZTwoSet ⟶ (tensorLeftEnrichedFunctor zTwoRegular).obj (𝟙_ ZTwoSet)) := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  refine ⟨fun η ↦ ?_⟩
  have h := congrArg (fun f ↦ (f PUnit.unit).1)
    (η.naturality (X := SingleObj.star _) (Y := SingleObj.star _) (Multiplicative.ofAdd 1))
  change (show Multiplicative (ZMod 2) from (η.app (SingleObj.star _) PUnit.unit).1) =
    Multiplicative.ofAdd (1 : ZMod 2) *
      (show Multiplicative (ZMod 2) from (η.app (SingleObj.star _) PUnit.unit).1) at h
  generalize (show Multiplicative (ZMod 2) from (η.app (SingleObj.star _) PUnit.unit).1) = a at h
  have h2 : Multiplicative.toAdd a = 1 + Multiplicative.toAdd a := congrArg Multiplicative.toAdd h
  generalize Multiplicative.toAdd a = b at h2
  revert b
  decide

/-- Any two tensors of `v` and `m` have the same maps out of them: `G`-maps `T ⟶ n` correspond
to `G`-maps `T' ⟶ n`, through the two defining isomorphisms `C(T, n) ≅ [v, C(m, n)]`. -/
noncomputable def homEquivOfEnrichedTensor {V : Type u} [Category.{v} V] [MonoidalCategory V]
    [MonoidalClosed V] {M : Type*} [Category M] [EnrichedOrdinaryCategory V M] {w : V}
    {m : M} (T T' : EnrichedTensor V w m) (n : M) : (T.obj ⟶ n) ≃ (T'.obj ⟶ n) :=
  (eHomEquiv V).trans ((Iso.homCongr (Iso.refl _) (T.homIso n ≪≫ (T'.homIso n).symm)).trans
    (eHomEquiv V).symm)

/-- Separation from tensors by sets, for every tensor: whatever tensor `t` of the regular
`ℤ/2`-set with the point is chosen, `t` is not isomorphic to a coproduct of copies of the point.
A nonempty coproduct maps to the chosen tensor `selfTensor`, which has no fixed point; the empty
one is initial, while the chosen tensor has two different maps to the constant `ℤ/2`-set on
`Bool`. -/
theorem isEmpty_enrichedTensor_regular_iso_sigma :
    letI : MonoidalClosed ZTwoSet := Functor.monoidalClosed
    letI := MonoidalClosed.enrichedOrdinaryCategorySelf ZTwoSet
    letI := MonoidalClosed.enrichedCategorySelf ZTwoSet
    ∀ (t : EnrichedTensor ZTwoSet zTwoRegular (𝟙_ ZTwoSet)) (A : Type),
      IsEmpty (t.obj ≅ ∐ fun _ : A ↦ 𝟙_ ZTwoSet) := by
  let : MonoidalClosed ZTwoSet := Functor.monoidalClosed
  let := MonoidalClosed.enrichedOrdinaryCategorySelf ZTwoSet
  intro t A
  refine ⟨fun e ↦ ?_⟩
  let S := selfTensor zTwoRegular (𝟙_ ZTwoSet)
  by_cases hA : Nonempty A
  · exact isEmpty_unit_hom_selfTensor_regular.false (Sigma.ι (fun _ : A ↦ 𝟙_ ZTwoSet) hA.some ≫
      e.inv ≫ homEquivOfEnrichedTensor S t S.obj (𝟙 S.obj))
  · have hA' : IsEmpty A := not_nonempty_iff.1 hA
    let B : ZTwoSet := (Functor.const _).obj Bool
    let c : Bool → (S.obj ⟶ B) := fun b ↦
      { app := fun _ ↦ TypeCat.ofHom fun _ ↦ b
        naturality := fun _ _ _ ↦ rfl }
    have hsub : ∀ f g : t.obj ⟶ B, f = g := fun f g ↦ by
      rw [← Category.id_comp f, ← Category.id_comp g, ← e.hom_inv_id, Category.assoc,
        Category.assoc]
      congr 1
      exact Sigma.hom_ext _ _ fun a ↦ isEmptyElim a
    have h' : c true = c false := (homEquivOfEnrichedTensor S t B).injective (hsub _ _)
    have := congrArg (fun f : _ ⟶ B ↦ f.app (SingleObj.star _)
      (PUnit.unit, (show zTwoRegular.obj (SingleObj.star _) from (1 : Multiplicative (ZMod 2)))))
      h'
    exact Bool.noConfusion this

end ZTwoSet

end CategoryTheory.EquivariantTopologicalSanity
