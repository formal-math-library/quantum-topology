/-
The twist of a realised extension by a normalised cocycle.
-/
import Canon.TensorCat.BimoduleBalanced
import Canon.Lemmas.TensorCat.TwistHomogeneous
import Canon.Lemmas.TensorCat.TwistRigid
import Canon.Lemmas.TensorCat.GradedExtension.DefectOfRealisation

/-!
# The twist of a realised extension by a cocycle

Let `R` be a realised extension and `ω` a `3`-cocycle of `G` with values in `k^×` that is `1` as
soon as one argument is `1`.

* `TensorCat.RealisedExtension.twist`: the realised extension with the associativity constraint
  of `R` multiplied by `ω`, all other data unchanged.
* `TensorCat.RealisedExtension.twistEquiv`: the identity functor is a twisted equivalence to it.
-/

noncomputable section

namespace TensorCat

open CategoryTheory MonoidalCategory groupCohomology

open scoped MonoidalLeftAction MonoidalRightAction

open Functor.LaxLeftLinear Functor.OplaxLeftLinear Functor.LaxRightLinear
  Functor.OplaxRightLinear

universe w v₁ u₁ t

variable {k : Type w} [Field k] {C : FinTensorCat.{w, w, w + 1} k} {G : Type t} [Group G]
  [DecidableEq G] {ω : G → G → G → kˣ}

/-- A cocycle that is `1` as soon as one argument is `1`. -/
structure IsUnitalCocycle (ω : G → G → G → kˣ) : Prop where
  isCocycle : IsMulCocycle₃B ω
  map_one_left : ∀ g h, ω 1 g h = 1
  map_one_mid : ∀ g h, ω g 1 h = 1
  map_one_right : ∀ g h, ω g h 1 = 1

namespace GradedExtension

variable (E : GradedExtension C G) (hω : IsUnitalCocycle ω)

/-- The category of an extension with the associativity constraint multiplied by `ω`. -/
abbrev twistTotal : FinTensorCat.{w, w, w + 1} k where
  carrier := E.total.carrier
  monoidal := E.grading.twistMonoidal ω hω.isCocycle
  isFiniteAbelian := E.total.isFiniteAbelian
  tensor_bilinear := E.total.tensor_bilinear
  rigid :=
    letI := E.total.rigid.some
    ⟨Grading.Twist.rigidCategory E.grading ω hω.isCocycle⟩

/-- The grading of the twisted category. -/
abbrev twistGrading : Grading G (E.twistTotal hω).carrier where
  component := E.grading.component
  tensor_mem := E.grading.tensor_mem
  eq_zero_of_ne := E.grading.eq_zero_of_ne
  unit_mem := E.grading.unit_mem
  exists_decomposition := E.grading.exists_decomposition
  biproduct_mem := E.grading.biproduct_mem
  isClosedUnderIsomorphisms := E.grading.isClosedUnderIsomorphisms
  isClosedUnderKernels := E.grading.isClosedUnderKernels
  isClosedUnderCokernels := E.grading.isClosedUnderCokernels
  monoidalPreadditive := (E.twistTotal hω).instMonoidalPreadditive

theorem twist_associator_hom_of_mem {a b c : G} {x y z : E.total.carrier}
    (hx : E.grading.component a x) (hy : E.grading.component b y)
    (hz : E.grading.component c z) :
    (E.grading.twistAssociator ω x y z).hom = (ω a b c : k) • (α_ x y z).hom :=
  Grading.twistAssociator_hom_of_mem E.grading ω hx hy hz

theorem twist_associator_eq {a b c : G} {x y z : E.total.carrier}
    (hx : E.grading.component a x) (hy : E.grading.component b y)
    (hz : E.grading.component c z) (h : ω a b c = 1) :
    E.grading.twistAssociator ω x y z = α_ x y z :=
  Iso.ext (by rw [E.twist_associator_hom_of_mem hx hy hz, h, Units.val_one, one_smul])

include hω in
theorem twist_leftUnitor_eq {a : G} {x : E.total.carrier} (hx : E.grading.component a x) :
    E.grading.twistLeftUnitor ω x = λ_ x :=
  Iso.ext (by
    rw [Grading.twistLeftUnitor_hom_of_mem E.grading ω hx, hω.map_one_left, inv_one,
      Units.val_one, one_smul])

include hω in
theorem twist_rightUnitor_eq {a : G} {x : E.total.carrier} (hx : E.grading.component a x) :
    E.grading.twistRightUnitor ω x = ρ_ x :=
  Iso.ext (by
    change (ρ_ x).hom ≫ E.grading.scale (fun a => (ω a 1 1 : k)) x = _
    rw [Grading.scale_of_mem E.grading _ hx, hω.map_one_right, Units.val_one, one_smul,
      Category.comp_id])

include hω in
theorem twist_leftUnitor_hom (x : E.total.carrier) :
    (E.grading.twistLeftUnitor ω x).hom = (λ_ x).hom := by
  change (λ_ x).hom ≫ _ = _
  simp [Grading.scale, hω.map_one_left, Grading.sum_degrees_proj]

include hω in
theorem twist_rightUnitor_hom (x : E.total.carrier) :
    (E.grading.twistRightUnitor ω x).hom = (ρ_ x).hom := by
  change (ρ_ x).hom ≫ _ = _
  simp [Grading.scale, hω.map_one_right, Grading.sum_degrees_proj]

/-- The monoidal structure of the identification of `C` with the trivial component of the
twisted category: that of the given one. -/
@[instance_reducible]
def twistιMonoidal :
    (show C.carrier ⥤ ((E.twistGrading hω).component 1).FullSubcategory from E.ι).Monoidal :=
  Functor.CoreMonoidal.toMonoidal (F := show C.carrier ⥤
      ((E.twistGrading hω).component 1).FullSubcategory from E.ι)
    { εIso := ObjectProperty.isoMk _
        ((E.grading.component 1).ι.mapIso (Functor.Monoidal.εIso E.ι))
      μIso := fun c c' => ObjectProperty.isoMk _
        ((E.grading.component 1).ι.mapIso (Functor.Monoidal.μIso E.ι c c'))
      μIso_hom_natural_left := fun f c => ObjectProperty.hom_ext _
        (congrArg InducedCategory.Hom.hom (Functor.LaxMonoidal.μ_natural_left E.ι f c) :)
      μIso_hom_natural_right := fun c f => ObjectProperty.hom_ext _
        (congrArg InducedCategory.Hom.hom (Functor.LaxMonoidal.μ_natural_right E.ι c f) :)
      associativity := fun a b c => ObjectProperty.hom_ext _ (by
        refine (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.associativity E.ι a b c)).trans ?_
        change (α_ _ _ _).hom ≫ _ = (E.grading.twistAssociator ω _ _ _).hom ≫ _
        erw [E.twist_associator_eq (E.ι.obj a).property (E.ι.obj b).property (E.ι.obj c).property
          (hω.map_one_left 1 1)]
        rfl)
      left_unitality := fun a => ObjectProperty.hom_ext _ (by
        refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.left_unitality E.ι a))
        change (E.grading.twistLeftUnitor ω _).hom = _
        erw [E.twist_leftUnitor_eq hω (E.ι.obj a).property]
        rfl)
      right_unitality := fun a => ObjectProperty.hom_ext _ (by
        refine Eq.trans ?_ (congrArg InducedCategory.Hom.hom
          (Functor.LaxMonoidal.right_unitality E.ι a))
        change (E.grading.twistRightUnitor ω _).hom = _
        erw [E.twist_rightUnitor_eq hω (E.ι.obj a).property]
        rfl) }

/-- The **twist of an extension** by a cocycle. -/
def twist : GradedExtension C G where
  total := E.twistTotal hω
  isFusion :=
    have := E.isFusion
    { toIsMultitensor := Grading.Twist.isMultitensor E.grading ω hω.isCocycle
      toIsSemisimple := E.isFusion.toIsSemisimple
      enoughProjectives := E.isFusion.enoughProjectives
      finite_simples := E.isFusion.finite_simples
      unit_end := E.isFusion.unit_end }
  grading := E.twistGrading hω
  isFaithful := E.isFaithful
  ι := E.ι
  ιMonoidal := E.twistιMonoidal hω
  ι_isTensorFunctor := E.ι_isTensorFunctor
  ι_isEquivalence := E.ι_isEquivalence

variable {M : FinBimodCat k C C} {g : G} (q : M ⟶ E.toBimod)
  (hq : ∀ m : M.carrier, E.grading.component g (q.toFunctor.obj m))

/-- A bimodule functor into a component of an extension, into that of the twisted extension. -/
def twistComp : M ⟶ (E.twist hω).toBimod :=
  letI := (E.twist hω).leftAction
  letI := (E.twist hω).rightAction
  letI F : M.carrier ⥤ (E.twist hω).total.carrier := q.toFunctor
  haveI hl : ∀ (c : C.carrier) (m : M.carrier), IsIso (δₗ q.toFunctor c m) := inferInstance
  haveI hr : ∀ (m : M.carrier) (c : C.carrier), IsIso (δᵣ q.toFunctor m c) := inferInstance
  { toFunctor := F
    leftLinear := leftLinearOfLineator F (fun c m => @asIso _ _ _ _ (δₗ q.toFunctor c m) (hl c m))
      (fun f m => δₗ_naturality_left q.toFunctor f m)
      (fun c _ _ f => δₗ_naturality_right q.toFunctor c f)
      (fun c c' m => by
        refine Eq.trans ?_ (δₗ_associativity q.toFunctor c c' m)
        refine congrArg (δₗ q.toFunctor (c ⊗ c') m ≫ ·) ?_
        change Functor.OplaxMonoidal.δ E.incl c c' ▷ _ ≫
          (E.grading.twistAssociator ω _ _ _).hom = _ ≫ (α_ _ _ _).hom
        erw [E.twist_associator_eq (E.ι.obj c).property (E.ι.obj c').property (hq m)
          (hω.map_one_left 1 g)]
        rfl)
      (fun m => by
        refine Eq.trans ?_ (δₗ_unitality_hom q.toFunctor m)
        refine congrArg (δₗ q.toFunctor (𝟙_ C.carrier) m ≫ ·) ?_
        change Functor.OplaxMonoidal.η E.incl ▷ _ ≫ (E.grading.twistLeftUnitor ω _).hom =
          _ ≫ (λ_ _).hom
        erw [E.twist_leftUnitor_eq hω (hq m)]
        rfl)
    rightLinear := rightLinearOfLineator F
      (fun m c => @asIso _ _ _ _ (δᵣ q.toFunctor m c) (hr m c))
      (fun m _ _ f => δᵣ_naturality_right q.toFunctor m f)
      (fun f c => δᵣ_naturality_left q.toFunctor f c)
      (fun m c c' => by
        refine Eq.trans ?_ (δᵣ_associativity q.toFunctor m c c')
        refine congrArg (δᵣ q.toFunctor m (c ⊗ c') ≫ ·) ?_
        change _ ◁ Functor.OplaxMonoidal.δ E.incl c c' ≫
          (E.grading.twistAssociator ω _ _ _).inv = _ ≫ (α_ _ _ _).inv
        erw [E.twist_associator_eq (hq m) (E.ι.obj c).property (E.ι.obj c').property
          (hω.map_one_right g 1)]
        rfl)
      (fun m => by
        refine Eq.trans ?_ (δᵣ_unitality_hom q.toFunctor m)
        refine congrArg (δᵣ q.toFunctor m (𝟙_ C.carrier) ≫ ·) ?_
        change _ ◁ Functor.OplaxMonoidal.η E.incl ≫ (E.grading.twistRightUnitor ω _).hom =
          _ ≫ (ρ_ _).hom
        erw [E.twist_rightUnitor_eq hω (hq m)]
        rfl)
    isRightExactLinear := q.isRightExactLinear
    middle := fun c m d => by
      refine (q.middle c m d).trans ?_
      refine congrArg (δᵣ q.toFunctor _ d ≫ ·) (congrArg (_ ≫ ·) ?_)
      change (α_ _ _ _).hom = (E.grading.twistAssociator ω _ _ _).hom
      erw [E.twist_associator_eq (E.ι.obj c).property (hq m) (E.ι.obj d).property
        (hω.map_one_left g 1)]
      rfl }

theorem twistComp_full (h : q.toFunctor.Full) : (E.twistComp hω q hq).toFunctor.Full :=
  h

theorem twistComp_faithful (h : q.toFunctor.Faithful) :
    (E.twistComp hω q hq).toFunctor.Faithful :=
  h

theorem twistComp_essImage (h : ∀ x, E.grading.component g x ↔ q.toFunctor.essImage x)
    (x : (E.twist hω).total.carrier) :
    (E.twist hω).grading.component g x ↔ (E.twistComp hω q hq).toFunctor.essImage x :=
  h x

/-- The identity, as an isomorphism of a functor into a component with the same functor into
that of the twisted extension. -/
def twistCompIso :
    q.toFunctor ⋙ (𝟭 E.total.carrier) ≅
      ((E.twistComp hω q hq).toFunctor : M.carrier ⥤ (E.twist hω).total.carrier) :=
  q.toFunctor.rightUnitor

theorem twistCompIso_δₗ (c : C.carrier) (m : M.carrier) :
    (E.twistCompIso hω q hq).hom.app (c ⊙ₗ m) ≫ δₗ (E.twistComp hω q hq).toFunctor c m =
      leftLineator q c m ≫ 𝟙 (E.incl.obj c ⊗ (intoTotal q).obj m) ≫
        (𝟙 (E.incl.obj c) ⊗ₘ (E.twistCompIso hω q hq).hom.app m) := by
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ (𝟙 (E.incl.obj c) ⊗ₘ 𝟙 ((intoTotal q).obj m))
  erw [Category.id_comp, Category.id_comp, id_tensorHom_id, Category.comp_id]
  rfl

theorem twistCompIso_δᵣ (m : M.carrier) (c : C.carrier) :
    (E.twistCompIso hω q hq).hom.app (m ⊙ᵣ c) ≫ δᵣ (E.twistComp hω q hq).toFunctor m c =
      rightLineator q m c ≫ 𝟙 ((intoTotal q).obj m ⊗ E.incl.obj c) ≫
        ((E.twistCompIso hω q hq).hom.app m ⊗ₘ 𝟙 (E.incl.obj c)) := by
  change 𝟙 _ ≫ _ = _ ≫ 𝟙 _ ≫ (𝟙 ((intoTotal q).obj m) ⊗ₘ 𝟙 (E.incl.obj c))
  erw [Category.id_comp, Category.id_comp, id_tensorHom_id, Category.comp_id]
  rfl

/-- A comparison, for the twisted extension. -/
def Comparison.twist {N Q : FinBimodCat k C C} {c : FinBimodCat.Composite M N Q} {h m : G}
    {b : N ⟶ E.toBimod} {f : Q ⟶ E.toBimod}
    (hb : ∀ v : N.carrier, E.grading.component h (b.toFunctor.obj v))
    (hf : ∀ x : Q.carrier, E.grading.component m (f.toFunctor.obj x))
    (κ : Comparison c q b f) :
    Comparison c (E.twistComp hω q hq) (E.twistComp hω b hb) (E.twistComp hω f hf) where
  iso := κ.iso
  naturality_left := κ.naturality_left
  naturality_right := κ.naturality_right
  balancing u β v := by
    refine (κ.balancing u β v).trans ?_
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    change (α_ _ _ _).hom = (E.grading.twistAssociator ω _ _ _).hom
    erw [E.twist_associator_eq (hq u) (E.ι.obj β).property (hb v) (hω.map_one_mid g h)]
  left d u v := by
    refine (κ.left d u v).trans ?_
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    change (α_ _ _ _).hom = (E.grading.twistAssociator ω _ _ _).hom
    erw [E.twist_associator_eq (E.ι.obj d).property (hq u) (hb v) (hω.map_one_left g h)]
  right u v d := by
    refine (κ.right u v d).trans ?_
    refine congrArg (_ ≫ ·) (congrArg (_ ≫ ·) ?_)
    change (α_ _ _ _).inv = (E.grading.twistAssociator ω _ _ _).inv
    erw [E.twist_associator_eq (hq u) (hb v) (E.ι.obj d).property (hω.map_one_right g h)]

namespace Realisation

variable {G : Type w} [Group G] {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}

/-- A realisation, from comparisons of the tensorators with the tensor product. -/
abbrev ofComparisons {E : GradedExtension C G}
    (comp : ∀ g, (brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩)) ⟶ E.toBimod)
    (hfull : ∀ g, (comp g).toFunctor.Full) (hfaithful : ∀ g, (comp g).toFunctor.Faithful)
    (himage : ∀ g x, E.grading.component g x ↔ (comp g).toFunctor.essImage x)
    (κ : ∀ g h, Comparison ((S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).postcomp
      (S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom) (S.map_isEquiv _).2)
      (comp g) (comp h) (comp (g * h))) :
    E.Realisation S T where
  comp := comp
  comp_full := hfull
  comp_faithful := hfaithful
  comp_essImage := himage
  exists_tensor g h := by
    refine ⟨(κ g h).iso, fun {m m' n n'} f f' => ?_, (κ g h).balancing, fun a m n => ?_,
      fun m n d => ?_⟩
    · let K := intoTotal (comp (g * h))
      let c := (S.tensor (T.obj ⟨g⟩) (T.obj ⟨h⟩)).postcomp
        (S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom) (S.map_isEquiv _).2
      have hs : K.map ((c.functor.functor.map f).app n ≫ (c.functor.functor.obj m').map f') ≫
          ((κ g h).iso m' n').hom =
          ((κ g h).iso m n).hom ≫
            ((intoTotal (comp g)).map f ⊗ₘ (intoTotal (comp h)).map f') := by
        rw [K.map_comp, Category.assoc, (κ g h).naturality_right,
          reassoc_of% (κ g h).naturality_left, MonoidalCategory.tensorHom_def]
      exact (congrArg (fun x => (comp (g * h)).toFunctor.map x ≫ _)
        ((S.map (Functor.Monoidal.μIso T.toFunctor ⟨g⟩ ⟨h⟩).hom).toFunctor.map_comp _ _)).trans hs
    · refine Eq.trans ?_ ((κ g h).left a m n)
      refine Eq.symm ((congrArg (· ≫ _) ((comp (g * h)).toFunctor.map_comp _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)
    · refine Eq.trans ?_ ((κ g h).right m n d)
      refine Eq.symm ((congrArg (· ≫ _) ((comp (g * h)).toFunctor.map_comp _ _)).trans ?_)
      exact (Category.assoc _ _ _).trans (congrArg _ (Category.assoc _ _ _).symm)

end Realisation

end GradedExtension

namespace RealisedExtension


variable {G : Type w} [Group G] [DecidableEq G] {ω : G → G → G → kˣ}
  {P : Type u₁} [Category.{v₁} P] [MonoidalCategory P]
  {S : BrauerPicardPresentation k C P} {T : MonoidalFunctor (Discrete G) P}
  (R : RealisedExtension S T) (hω : IsUnitalCocycle ω)

omit [DecidableEq G] in
private theorem comp_mem (g : G)
    (m : ((brauerPicardClass k C).toBimod (S.obj (T.obj ⟨g⟩))).carrier) :
    R.extension.grading.component g ((R.realisation.comp g).toFunctor.obj m) :=
  (R.realisation.comp_essImage g _).2 (Functor.obj_mem_essImage _ m)

/-- The **twist of a realised extension** by a cocycle. -/
def twist : RealisedExtension S T where
  extension := R.extension.twist hω
  realisation := .ofComparisons
    (fun g => R.extension.twistComp hω (R.realisation.comp g) (R.comp_mem g))
    (fun g => R.extension.twistComp_full hω _ _ (R.realisation.comp_full g))
    (fun g => R.extension.twistComp_faithful hω _ _ (R.realisation.comp_faithful g))
    (fun g => R.extension.twistComp_essImage hω _ _ (R.realisation.comp_essImage g))
    (fun g h => GradedExtension.Comparison.twist R.extension hω (R.realisation.comp g)
      (R.comp_mem g) (R.comp_mem h) (R.comp_mem (g * h))
      (R.realisation.nonempty_comparison_of_eq g h _ rfl).some)

/-- The identity functor is a twisted equivalence to the twist. -/
def twistEquiv : TwistEquiv ω R (R.twist hω) where
  functor := 𝟭 R.extension.total.carrier
  isRightExactLinear := isRightExactLinear_id
  isEquivalence := inferInstanceAs (𝟭 R.extension.total.carrier).IsEquivalence
  map_component _ _ h := h
  tensorIso x y := Iso.refl (x ⊗ y : R.extension.total.carrier)
  tensorIso_naturality f f' := (Category.comp_id _).trans (Category.id_comp _).symm
  tensorIso_assoc {a b c x y z} hx hy hz := by
    have h := R.extension.twist_associator_hom_of_mem (ω := ω) hx hy hz
    refine Eq.trans ?_ ((congrArg (fun f => f ≫ (x ◁ 𝟙 (y ⊗ z)) ≫ 𝟙 _) h).symm)
    change (𝟙 (x ⊗ y : R.extension.total.carrier)) ▷ z ≫ 𝟙 _ ≫ _ = _
    simp
  exists_unitIso := ⟨Iso.refl _, fun (x : R.extension.total.carrier) => by
    constructor
    · refine Eq.trans ?_ (R.extension.twist_leftUnitor_hom hω x).symm
      change 𝟙 (𝟙_ R.extension.total.carrier) ▷ x ≫ 𝟙 _ ≫ (λ_ x).hom = _
      simp
    · refine Eq.trans ?_ (R.extension.twist_rightUnitor_hom hω x).symm
      change x ◁ 𝟙 (𝟙_ R.extension.total.carrier) ≫ 𝟙 _ ≫ (ρ_ x).hom = _
      simp⟩
  inclIso := R.extension.incl.rightUnitor
  inclIso_tensor c c' := by
    change 𝟙 (R.extension.incl.obj c ⊗ R.extension.incl.obj c' : R.extension.total.carrier) ≫
        Functor.LaxMonoidal.μ R.extension.incl c c' ≫ 𝟙 _ =
      (𝟙 (R.extension.incl.obj c) ⊗ₘ 𝟙 (R.extension.incl.obj c')) ≫
        Functor.LaxMonoidal.μ R.extension.incl c c'
    simp
  exists_compIso g := ⟨R.extension.twistCompIso hω (R.realisation.comp g) (R.comp_mem g),
    R.extension.twistCompIso_δₗ hω (R.realisation.comp g) (R.comp_mem g),
    R.extension.twistCompIso_δᵣ hω (R.realisation.comp g) (R.comp_mem g)⟩
  isNormalised := ⟨hω.isCocycle, hω.map_one_mid⟩

end RealisedExtension

end TensorCat
