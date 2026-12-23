import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.MilnorTriangle
import Canon.Lemmas.FurtherNotions.WebsterWilliamson.Levelwise.VanishingObjects
import Mathlib.CategoryTheory.Abelian.FunctorCategory
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Functor.OfSequence

/-!
# Projective systems and the families of their members

Let `B n` be classes of objects of an abelian category, such as the modules over a ring that the
`n`-th power of an ideal kills. The projective systems whose `n`-th member lies in `B n` map to the
families of such objects. If the classes are increasing, then this functor has an exact right
adjoint: its `n`-th member is the sum of the first members of the family.

## Main definitions

* `Supplements.Towers.System B`: the projective systems.
* `Supplements.Towers.Family B`: the families.
* `Supplements.Towers.membersAdjunction hB`: the adjunction.
* `Supplements.Towers.transitions hB`: the transition maps of a system, as a map of families.

## Main result

* `Supplements.Towers.isIso_lift_transitions`: a family and a delayed system of sums add up to a
  system of sums.
-/

open CategoryTheory Limits Opposite ZeroObject

noncomputable section

namespace Supplements.Towers

universe v u

variable {C : Type u} [Category.{v} C] (B : ℕ → ObjectProperty C)

/-- The diagrams whose value at `j` lies in the class `B (r j)`. -/
def diagrams {J : Type} [Category.{0} J] (r : J → ℕ) : ObjectProperty (J ⥤ C) :=
  fun V ↦ ∀ j, B (r j) (V.obj j)

section Closure

variable {J : Type} [Category.{0} J] (r : J → ℕ)

instance [Abelian C] [∀ n, (B n).IsClosedUnderSubobjects] :
    (diagrams B r).IsClosedUnderSubobjects where
  prop_of_mono f _ h j := (B _).prop_of_mono (((evaluation J C).obj j).map f) (h j)

instance [Abelian C] [∀ n, (B n).IsClosedUnderQuotients] :
    (diagrams B r).IsClosedUnderQuotients where
  prop_of_epi f _ h j := (B _).prop_of_epi (((evaluation J C).obj j).map f) (h j)

instance [HasZeroMorphisms C] [HasZeroObject C] [∀ n, (B n).ContainsZero]
    [∀ n, (B n).IsClosedUnderIsomorphisms] :
    (diagrams B r).ContainsZero where
  exists_zero := ⟨0, isZero_zero _, fun j ↦ (B _).prop_of_isZero ((isZero_zero _).obj j)⟩

instance [HasFiniteProducts C] [∀ n, (B n).IsClosedUnderFiniteProducts] :
    (diagrams B r).IsClosedUnderFiniteProducts where
  isClosedUnderLimitsOfShape J _ := ⟨by
    rintro X ⟨c⟩ j
    exact (B _).prop_of_isLimit (isLimitOfPreserves ((evaluation _ _).obj j) c.isLimit)
      fun i ↦ c.prop_diag_obj i j⟩

end Closure

section Cofree

variable [Preadditive C] [HasBinaryBiproducts C]

/-- The sums of the first members of a family. -/
def cofreeObj (W : Discrete ℕ ⥤ C) : ℕ → C
  | 0 => W.obj ⟨0⟩
  | n + 1 => W.obj ⟨n + 1⟩ ⊞ cofreeObj W n

/-- The system of the sums. -/
def cofree (W : Discrete ℕ ⥤ C) : ℕᵒᵖ ⥤ C :=
  .ofOpSequence (X := cofreeObj W) fun _ ↦ biprod.snd

theorem cofree_map (W : Discrete ℕ ⥤ C) (n : ℕ) :
    (cofree W).map (homOfLE n.le_succ).op =
      (biprod.snd : W.obj ⟨n + 1⟩ ⊞ cofreeObj W n ⟶ cofreeObj W n) :=
  Functor.ofOpSequence_map_homOfLE_succ _ n

/-- The last member. -/
def cofreeπ (W : Discrete ℕ ⥤ C) : ∀ n, cofreeObj W n ⟶ W.obj ⟨n⟩
  | 0 => 𝟙 _
  | _ + 1 => biprod.fst

/-- The map to a system of sums. -/
def cofreeLift {V : ℕᵒᵖ ⥤ C} {W : Discrete ℕ ⥤ C} (f : ∀ n, V.obj (op n) ⟶ W.obj ⟨n⟩) :
    ∀ n, V.obj (op n) ⟶ cofreeObj W n
  | 0 => f 0
  | n + 1 => biprod.lift (f (n + 1)) (V.map (homOfLE n.le_succ).op ≫ cofreeLift f n)

/-- The universal property. -/
def cofreeEquiv (V : ℕᵒᵖ ⥤ C) (W : Discrete ℕ ⥤ C) :
    ((((Functor.whiskeringLeft _ _ C).obj (Discrete.functor op)).obj V) ⟶ W) ≃ (V ⟶ cofree W) where
  toFun f := .ofOpSequence (cofreeLift fun n ↦ f.app ⟨n⟩) fun n ↦ by
    rw [cofree_map]
    exact (biprod.lift_snd _ _).symm
  invFun g := Discrete.natTrans fun n ↦ g.app (op n.as) ≫ cofreeπ W n.as
  left_inv f := by
    ext ⟨_ | n⟩
    · exact Category.comp_id _
    · exact biprod.lift_fst _ _
  right_inv g := by
    ext ⟨n⟩
    induction n with
    | zero => exact Category.comp_id _
    | succ n ih =>
      apply biprod.hom_ext
      · exact biprod.lift_fst _ _
      · refine (biprod.lift_snd _ _).trans ((congrArg (_ ≫ ·) ih).trans ?_)
        exact (g.naturality (homOfLE n.le_succ).op).trans (congrArg (_ ≫ ·) (cofree_map W n))

end Cofree

section Categories

variable [Abelian C]

/-- The families of objects of the classes. -/
abbrev Family : Type _ := (diagrams B (Discrete.as : Discrete ℕ → ℕ)).FullSubcategory

/-- The projective systems of objects of the classes. -/
abbrev System : Type _ := (diagrams B (unop : ℕᵒᵖ → ℕ)).FullSubcategory

/-- The members of a system. -/
def members : System B ⥤ Family B :=
  ObjectProperty.lift _ (ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ C).obj
    (Discrete.functor op)) fun V n ↦ V.property (op n.as)

instance : (members B).Additive where

variable {B} [∀ n, (B n).IsClosedUnderQuotients] [∀ n, (B n).IsClosedUnderFiniteProducts]
  (hB : Monotone B)

include hB in
theorem prop_cofreeObj (W : Family B) : ∀ n, B n (cofreeObj W.obj n)
  | 0 => W.property ⟨0⟩
  | n + 1 => (B (n + 1)).prop_of_iso (biprod.isoProd _ _).symm
      ((B (n + 1)).prop_prod _ _ (W.property ⟨n + 1⟩) (hB n.le_succ _ (prop_cofreeObj W n)))

/-- The system of the sums of the first members of a family. -/
def cofreeSystemObj (W : Family B) : System B :=
  ⟨cofree W.obj, fun n ↦ prop_cofreeObj hB W n.unop⟩

/-- The universal property of the systems of sums. -/
def membersEquiv (V : System B) (W : Family B) :
    ((members B).obj V ⟶ W) ≃ (V ⟶ cofreeSystemObj hB W) :=
  (ObjectProperty.fullyFaithfulι _).homEquiv.trans ((cofreeEquiv V.obj W.obj).trans
    ((diagrams B (unop : ℕᵒᵖ → ℕ)).fullyFaithfulι.homEquiv (Y := cofreeSystemObj hB W)).symm)

theorem membersEquiv_naturality {V V' : System B} {W : Family B} (f : V' ⟶ V)
    (g : (members B).obj V ⟶ W) :
    membersEquiv hB V' W ((members B).map f ≫ g) = f ≫ membersEquiv hB V W g := by
  obtain ⟨g, rfl⟩ := (membersEquiv hB V W).symm.surjective g
  rw [Equiv.apply_symm_apply, ← Equiv.eq_symm_apply]
  ext n
  exact (Category.assoc _ _ _).symm

/-- The systems of the sums of the first members of a family. -/
def cofreeSystem : Family B ⥤ System B :=
  Adjunction.rightAdjointOfEquiv (membersEquiv hB) fun _ _ _ f g ↦ membersEquiv_naturality hB f g

/-- The systems of sums are right adjoint to the members. -/
def membersAdjunction : members B ⊣ cofreeSystem hB :=
  Adjunction.adjunctionOfEquivRight (membersEquiv hB) fun _ _ _ f g ↦
    membersEquiv_naturality hB f g

theorem counit_app (W : Family B) (n : ℕ) :
    ((membersAdjunction hB).counit.app W).hom.app ⟨n⟩ = cofreeπ W.obj n :=
  Category.id_comp _

theorem cofreeSystem_map_comp {W W' : Family B} (f : W ⟶ W') (n : ℕ) :
    ((cofreeSystem hB).map f).hom.app (op n) ≫ cofreeπ W'.obj n =
      cofreeπ W.obj n ≫ f.hom.app ⟨n⟩ := by
  have h := congr(($((membersAdjunction hB).counit.naturality f)).hom.app ⟨n⟩)
  rw [← counit_app hB, ← counit_app hB]
  exact h

theorem cofreeSystem_map_zero {W W' : Family B} (f : W ⟶ W') :
    ((cofreeSystem hB).map f).hom.app (op 0) = f.hom.app ⟨0⟩ :=
  (Category.comp_id _).symm.trans ((cofreeSystem_map_comp hB f 0).trans (Category.id_comp _))

theorem cofreeSystem_map_succ {W W' : Family B} (f : W ⟶ W') (n : ℕ) :
    ((cofreeSystem hB).map f).hom.app (op (n + 1)) =
      biprod.map (f.hom.app ⟨n + 1⟩) (((cofreeSystem hB).map f).hom.app (op n)) := by
  apply biprod.hom_ext
  · exact (cofreeSystem_map_comp hB f (n + 1)).trans (biprod.map_fst _ _).symm
  · have h := ((cofreeSystem hB).map f).hom.naturality (homOfLE n.le_succ).op
    exact (congrArg (_ ≫ ·) (cofree_map _ _).symm).trans (h.symm.trans
      ((congrArg (· ≫ _) (cofree_map _ _)).trans (biprod.map_snd _ _).symm))

variable [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).ContainsZero]

instance : Abelian (Family B) := inferInstance
instance : Abelian (System B) := inferInstance

instance : PreservesFiniteLimits (members B) := by
  have : PreservesFiniteLimits (ObjectProperty.ι (diagrams B (unop : ℕᵒᵖ → ℕ)) ⋙
    (Functor.whiskeringLeft _ _ C).obj (Discrete.functor op)) := comp_preservesFiniteLimits _ _
  exact FurtherNotions.WebsterWilliamson.preservesFiniteLimits_lift _ _ _

instance : PreservesFiniteColimits (members B) := by
  have : PreservesFiniteColimits (ObjectProperty.ι (diagrams B (unop : ℕᵒᵖ → ℕ)) ⋙
    (Functor.whiskeringLeft _ _ C).obj (Discrete.functor op)) := comp_preservesFiniteColimits _ _
  exact FurtherNotions.WebsterWilliamson.preservesFiniteColimits_lift _ _ _

instance : (cofreeSystem hB).Additive := (membersAdjunction hB).right_adjoint_additive

instance : PreservesFiniteLimits (cofreeSystem hB) := by
  have : PreservesLimitsOfSize.{0, 0} (cofreeSystem hB) :=
    (membersAdjunction hB).rightAdjoint_preservesLimits
  exact PreservesLimitsOfSize.preservesFiniteLimits _

instance : PreservesFiniteColimits (cofreeSystem hB) := by
  refine (Functor.preservesFiniteColimits_iff_forall_exact_map_and_epi _).2 fun S hS ↦
    ⟨hS.exact.map_of_mono_of_preservesKernel _ hS.mono_f inferInstance, ?_⟩
  have := hS.epi_g
  have h (n : ℕ) : Epi (S.g.hom.app ⟨n⟩) :=
    inferInstanceAs (Epi ((ObjectProperty.ι _ ⋙ (evaluation _ _).obj _).map S.g))
  have (n : ℕᵒᵖ) : Epi (((ObjectProperty.ι _).map ((cofreeSystem hB).map S.g)).app n) := by
    obtain ⟨n⟩ := n
    induction n with
    | zero => exact (cofreeSystem_map_zero hB S.g).symm ▸ h 0
    | succ n ih =>
      have ih : Epi (((cofreeSystem hB).map S.g).hom.app (op n)) := ih
      exact (cofreeSystem_map_succ hB S.g n).symm ▸ biprod.map_epi _ _
  exact (ObjectProperty.ι _).epi_of_epi_map (NatTrans.epi_of_epi_app _)

/-- The families with the same members, each one step later and after a zero object. -/
def delayFamily : Family B ⥤ Family B where
  obj W := ⟨Discrete.functor fun | 0 => 0 | n + 1 => W.obj.obj ⟨n⟩, fun
    | ⟨0⟩ => (B 0).prop_of_isZero (isZero_zero C)
    | ⟨n + 1⟩ => hB n.le_succ _ (W.property ⟨n⟩)⟩
  map f := ObjectProperty.homMk (Discrete.natTrans fun | ⟨0⟩ => 0 | ⟨n + 1⟩ => f.hom.app ⟨n⟩)
  map_id W := by ext ⟨_ | n⟩; exacts [(isZero_zero C).eq_of_src _ _, rfl]
  map_comp f g := by ext ⟨_ | n⟩; exacts [(isZero_zero C).eq_of_src _ _, rfl]

instance : (delayFamily hB).Additive where
  map_add {_ _ _ _} := by ext ⟨_ | n⟩; exacts [(isZero_zero C).eq_of_src _ _, rfl]

variable (B) in
/-- The `n`-th member of a family. -/
abbrev eval (n : ℕ) : Family B ⥤ C :=
  ObjectProperty.ι _ ⋙ (evaluation _ _).obj ⟨n⟩

omit [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderFiniteProducts] in
theorem isZero_delayFamily_eval : IsZero (delayFamily hB ⋙ eval B 0) :=
  Functor.isZero _ fun _ ↦ isZero_zero C

omit [Abelian C] [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero] in
theorem isIso_of_eval {V W : Family B} (f : V ⟶ W) (h : ∀ n, IsIso ((eval B n).map f)) :
    IsIso f := by
  have (n : Discrete ℕ) : IsIso (((ObjectProperty.ι _).map f).app n) := h n.as
  have : IsIso ((ObjectProperty.ι _).map f) := NatIso.isIso_of_isIso_app _
  exact (ObjectProperty.fullyFaithfulι _).isIso_of_isIso_map f

instance : PreservesFiniteLimits (delayFamily hB) where
  preservesFiniteLimits J _ _ := by
    have : PreservesLimitsOfShape J (delayFamily hB ⋙ ObjectProperty.ι _) :=
      preservesLimitsOfShape_of_evaluation _ _ fun
        | ⟨0⟩ => Functor.preservesLimitsOfShape_of_isZero _ (isZero_delayFamily_eval hB) _
        | ⟨n + 1⟩ => inferInstanceAs (PreservesLimitsOfShape J (eval B n))
    exact preservesLimitsOfShape_of_reflects_of_preserves _ (ObjectProperty.ι _)

instance : PreservesFiniteColimits (delayFamily hB) where
  preservesFiniteColimits J _ _ := by
    have : PreservesColimitsOfShape J (delayFamily hB ⋙ ObjectProperty.ι _) :=
      preservesColimitsOfShape_of_evaluation _ _ fun
        | ⟨0⟩ => Functor.preservesColimitsOfShape_of_isZero _ (isZero_delayFamily_eval hB) _
        | ⟨n + 1⟩ => inferInstanceAs (PreservesColimitsOfShape J (eval B n))
    exact preservesColimitsOfShape_of_reflects_of_preserves _ (ObjectProperty.ι _)

instance : (members B).Faithful where
  map_injective h := by
    ext n
    exact congr(($h).hom.app ⟨n.unop⟩)

/-- The transition maps of a system. -/
def transitions : members B ⟶ members B ⋙ delayFamily hB where
  app V := ObjectProperty.homMk (Discrete.natTrans fun
    | ⟨0⟩ => 0
    | ⟨n + 1⟩ => V.obj.map (homOfLE n.le_succ).op)
  naturality V W f := by
    ext ⟨_ | n⟩
    exacts [(isZero_zero C).eq_of_tgt _ _, (f.hom.naturality (homOfLE n.le_succ).op).symm]

/-- A member of the system of sums is the sum of a member of the family and of the member before. -/
theorem isIso_lift_transitions (W : Family B) :
    IsIso (biprod.lift ((membersAdjunction hB).counit.app W)
      ((transitions hB).app ((cofreeSystem hB).obj W))) := by
  refine isIso_of_eval _ fun n ↦ (isIso_map_biprod_lift_iff (eval B n)).2 ?_
  have h : (eval B n).map ((membersAdjunction hB).counit.app W) = cofreeπ W.obj n :=
    counit_app hB W n
  rw [h]
  obtain _ | n := n
  · exact ⟨biprod.fst, biprod.lift_fst _ _, biprod.hom_ext _ _
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (biprod.lift_fst _ _)).trans
        ((Category.comp_id _).trans (Category.id_comp _).symm))) ((isZero_zero C).eq_of_tgt _ _)⟩
  · have h' : (eval B (n + 1)).map ((transitions hB).app ((cofreeSystem hB).obj W)) =
      (biprod.snd : W.obj.obj ⟨n + 1⟩ ⊞ cofreeObj W.obj n ⟶ cofreeObj W.obj n) :=
      cofree_map W.obj n
    have : biprod.lift (biprod.fst : W.obj.obj ⟨n + 1⟩ ⊞ cofreeObj W.obj n ⟶ _) biprod.snd =
        𝟙 _ := by ext <;> simp
    rw [h']
    exact this ▸ inferInstanceAs (IsIso (𝟙 _))

end Categories

end Supplements.Towers
