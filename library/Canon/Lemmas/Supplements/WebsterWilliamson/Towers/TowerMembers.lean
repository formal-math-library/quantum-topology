import Canon.Lemmas.Algebra.Homology.DerivedCategory.TopTriangle
import Canon.Lemmas.Supplements.WebsterWilliamson.Towers.FamilyComplexes

/-!
# The members of a complex of projective systems

A complex of projective systems has a sequence of members in the derived categories, with transition
maps from each member to the one before. Every such sequence comes from a complex of systems, and so
does every compatible sequence of maps. The maps that are zero on all members form the first derived
functor of the limit.

## Main definitions

* `Supplements.Towers.towerMember e n`: the `n`-th member.
* `Supplements.Towers.memberTransition hB e n K`: the transition maps of a complex `K`.

## Main results

* `Supplements.Towers.exists_towerMember_iso`: the sequences of complexes.
* `Supplements.Towers.exists_towerMember_map_eq`: the compatible sequences of maps.
* `Supplements.Towers.exists_addMonoidHom_member`: the maps that are zero on all members.
-/

open CategoryTheory Limits Opposite DerivedCategory Pretriangulated

noncomputable section

namespace Supplements.Towers

section Members

variable {C : Type*} [Category* C] [Abelian C] {B : ℕ → ObjectProperty C}
  [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero] (hB : Monotone B)
  {A : Type*} [Category* A] [Abelian A] (e : A ≌ System B) [e.functor.Additive]

/-- The family of the members of an object. -/
def towerFamily : A ⥤ Family B :=
  e.functor ⋙ members B

instance : (towerFamily e).Additive := inferInstanceAs (e.functor ⋙ members B).Additive

omit [e.functor.Additive] in
instance : (towerFamily e).Faithful := Functor.Faithful.comp _ _

instance : PreservesFiniteLimits (towerFamily e) := comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (towerFamily e) := comp_preservesFiniteColimits _ _

/-- The `n`-th member of an object. -/
def towerMember (n : ℕ) : A ⥤ (B n).FullSubcategory :=
  towerFamily e ⋙ familyMember B n

instance (n : ℕ) : (towerMember e n).Additive :=
  inferInstanceAs (towerFamily e ⋙ familyMember B n).Additive

instance (n : ℕ) : PreservesFiniteLimits (towerMember e n) := comp_preservesFiniteLimits _ _

instance (n : ℕ) : PreservesFiniteColimits (towerMember e n) := comp_preservesFiniteColimits _ _

/-- The inclusion of a class into the next one. -/
abbrev classInclusion (n : ℕ) : (B n).FullSubcategory ⥤ (B (n + 1)).FullSubcategory :=
  ObjectProperty.ιOfLE (hB n.le_succ)

instance (n : ℕ) : (classInclusion hB n).Additive where

instance (n : ℕ) : PreservesFiniteLimits (classInclusion hB n) :=
  FurtherNotions.WebsterWilliamson.preservesFiniteLimits_lift (B (n + 1)) (B n).ι
    fun X ↦ hB n.le_succ _ X.property

instance (n : ℕ) : PreservesFiniteColimits (classInclusion hB n) :=
  FurtherNotions.WebsterWilliamson.preservesFiniteColimits_lift (B (n + 1)) (B n).ι
    fun X ↦ hB n.le_succ _ X.property

/-- The transition maps of an object. -/
def towerTransition (n : ℕ) : towerMember e (n + 1) ⟶ towerMember e n ⋙ classInclusion hB n where
  app V := ObjectProperty.homMk ((e.functor.obj V).obj.map (homOfLE n.le_succ).op)
  naturality V W f := by
    ext
    exact ((e.functor.map f).hom.naturality (homOfLE n.le_succ).op).symm

/-- The right adjoint of the family of the members. -/
abbrev towerCofree : Family B ⥤ A :=
  cofreeSystem hB ⋙ e.inverse

instance : e.inverse.Additive := e.toAdjunction.right_adjoint_additive

instance : PreservesFiniteLimits (towerCofree hB e) := comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (towerCofree hB e) := comp_preservesFiniteColimits _ _

omit [e.functor.Additive] in
/-- The systems of sums are right adjoint to the members. -/
def towerAdjunction : towerFamily e ⊣ towerCofree hB e :=
  e.toAdjunction.comp (membersAdjunction hB)

/-- The transition maps of an object, as a map of families. -/
def familyTransition : towerFamily e ⟶ towerFamily e ⋙ delayFamily hB :=
  Functor.whiskerLeft e.functor (transitions hB)

omit [Abelian A] [e.functor.Additive] in
theorem isIso_lift_familyTransition (W : Family B) :
    IsIso (biprod.lift ((towerAdjunction hB e).counit.app W)
      ((familyTransition hB e).app ((towerCofree hB e).obj W))) := by
  let c := e.counitIso.app ((cofreeSystem hB).obj W)
  have h := isIso_biprod_lift_comp ((members B).map c.hom) (𝟙 _)
    ((delayFamily hB).map ((members B).map c.inv)) (isIso_lift_transitions hB W)
  have h₁ : (towerAdjunction hB e).counit.app W =
      (members B).map c.hom ≫ (membersAdjunction hB).counit.app W ≫ 𝟙 _ := by
    rw [Category.comp_id]
    exact Adjunction.comp_counit_app ..
  have h₂ : (familyTransition hB e).app ((towerCofree hB e).obj W) = (members B).map c.hom ≫
      (transitions hB).app ((cofreeSystem hB).obj W) ≫
        (delayFamily hB).map ((members B).map c.inv) :=
    (((members B).mapIso c).hom_inv_id_assoc _).symm.trans
      (congrArg (_ ≫ ·) ((transitions hB).naturality c.inv))
  rw [h₁, h₂]
  exact h

end Members

section Derived

variable {C : Type*} [Category* C] [Abelian C] {B : ℕ → ObjectProperty C}
  [∀ n, (B n).IsClosedUnderSubobjects] [∀ n, (B n).IsClosedUnderQuotients]
  [∀ n, (B n).IsClosedUnderFiniteProducts] [∀ n, (B n).ContainsZero] (hB : Monotone B)
  {A : Type*} [Category* A] [Abelian A] (e : A ≌ System B) [e.functor.Additive]
  [HasDerivedCategory A] [HasDerivedCategory (Family B)]

instance : (towerFamily e).mapDerivedCategory.ReflectsIsomorphisms where
  reflects f _ := by
    refine (DerivedCategory.isIso_iff _ _).2 fun i ↦ ?_
    have := (isIso_mapDerivedCategory_map_iff (towerFamily e) f).1 inferInstance i
    exact isIso_of_reflects_iso _ (towerFamily e)

theorem isIso_lift_derivedDifference {W : DerivedCategory (Family B)}
    (u : W ⟶ (delayFamily hB).mapDerivedCategory.obj W) :
    IsIso (biprod.lift ((towerAdjunction hB e).mapDerived.counit.app W)
      ((towerFamily e).mapDerivedCategory.map
        (difference (derivedTransition (familyTransition hB e))
          (towerAdjunction hB e).mapDerived u))) :=
  have (n : ℕ) : PreservesFiniteLimits (eval B n) := comp_preservesFiniteLimits _ _
  have (n : ℕ) : PreservesFiniteColimits (eval B n) := comp_preservesFiniteColimits _ _
  isIso_lift_difference_derived (familyTransition hB e) (towerAdjunction hB e) (eval B)
    (isIso_lift_familyTransition hB e) isIso_of_eval (fun {X Y} _ ↦ ⟨0,
      ((isZero_delayFamily_eval hB).obj X).eq_of_src _ _,
        ((isZero_delayFamily_eval hB).obj Y).eq_of_src _ _⟩) (fun _ _ h ↦ h) u

variable [∀ n, HasDerivedCategory (B n).FullSubcategory]

/-- The members of the delayed families. -/
def delayedMember (n : ℕ) : Family B ⥤ (B (n + 1)).FullSubcategory :=
  familyMember B n ⋙ classInclusion hB n

instance (n : ℕ) : (delayedMember hB n).Additive :=
  inferInstanceAs (familyMember B n ⋙ classInclusion hB n).Additive

instance (n : ℕ) : PreservesFiniteLimits (delayedMember hB n) := comp_preservesFiniteLimits _ _

instance (n : ℕ) : PreservesFiniteColimits (delayedMember hB n) := comp_preservesFiniteColimits _ _

/-- The members of a complex, as the members of the complex of families. -/
def memberIso (n : ℕ) : (towerMember e n).mapDerivedCategory ≅
    (towerFamily e).mapDerivedCategory ⋙ (familyMember B n).mapDerivedCategory :=
  derivedTransitionIso (N := towerFamily e) (s := familyMember B n) (Iso.refl _)

/-- The members of a delayed complex of families. -/
def delayIso (n : ℕ) :
    (delayFamily hB).mapDerivedCategory ⋙ (familyMember B (n + 1)).mapDerivedCategory ≅
      (familyMember B n).mapDerivedCategory ⋙ (classInclusion hB n).mapDerivedCategory :=
  (derivedTransitionIso (M := delayedMember hB n) (N := delayFamily hB)
    (s := familyMember B (n + 1)) (Iso.refl _)).symm ≪≫
      derivedTransitionIso (N := familyMember B n) (s := classInclusion hB n) (Iso.refl _)

/-- The transition map of a complex, from a member to the member before. -/
def memberTransition (n : ℕ) (K : DerivedCategory A) :
    (towerMember e (n + 1)).mapDerivedCategory.obj K ⟶
      (classInclusion hB n).mapDerivedCategory.obj ((towerMember e n).mapDerivedCategory.obj K) :=
  (derivedTransition (towerTransition hB e n)).app K

/-- The transition maps of the members are those of the complex of families. -/
theorem memberIso_hom_comp (n : ℕ) (K : DerivedCategory A) :
    (memberIso e (n + 1)).hom.app K ≫ (familyMember B (n + 1)).mapDerivedCategory.map
      ((derivedTransition (familyTransition hB e)).app K) ≫ (delayIso hB n).hom.app _ =
        memberTransition hB e n K ≫
          (classInclusion hB n).mapDerivedCategory.map ((memberIso e n).hom.app K) := by
  let α : towerMember e (n + 1) ⟶ towerFamily e ⋙ delayedMember hB n := towerTransition hB e n
  have h₁ := derivedTransition_app_comp (N := towerFamily e) (T := delayedMember hB n)
    (U := towerFamily e) (s := delayFamily hB) (r := familyMember B (n + 1)) (α := α)
    (β := (Iso.refl _).hom) (γ := (Iso.refl _).hom) (δ := familyTransition hB e)
    (fun V ↦ (Category.comp_id _).trans (Category.id_comp _).symm) K
  have h₂ := derivedTransition_app_comp (N := towerFamily e) (T := delayedMember hB n)
    (U := towerMember e n) (s := familyMember B n) (r := classInclusion hB n) (α := α)
    (β := (Iso.refl _).hom) (γ := towerTransition hB e n) (δ := (Iso.refl _).hom)
    (fun V ↦ (Category.comp_id _).trans (((congrArg (_ ≫ ·) ((classInclusion hB n).map_id _)).trans
      (Category.comp_id _)).symm)) K
  let x := derivedTransitionIso (M := delayedMember hB n) (N := delayFamily hB)
    (s := familyMember B (n + 1)) (Iso.refl _)
  refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h₁.symm).trans ?_)
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ h₂)
  exact congrArg (_ ≫ ·) (x.hom_inv_id_app_assoc _ _)

theorem isZero_familyMember_zero (W : DerivedCategory (Family B)) : IsZero
    ((familyMember B 0).mapDerivedCategory.obj ((delayFamily hB).mapDerivedCategory.obj W)) :=
  (DerivedCategory.isZero_iff_homology _).2 fun i ↦ by
    have h : IsZero ((familyMember B 0).obj ((delayFamily hB).obj ((homologyFunctor _ i).obj W))) :=
      IsZero.of_full_of_faithful_of_isZero (B 0).ι _ (isZero_zero C)
    exact (h.of_iso ((familyMember B 0).mapIso (((delayFamily hB).mapDerivedHomologyIso i).app W))
      ).of_iso (((familyMember B 0).mapDerivedHomologyIso i).app _)

/-- Maps to a delayed complex of families are equal, if they are so on the members after the first
one. -/
theorem delayFamily_hom_ext {V W : DerivedCategory (Family B)}
    {f g : V ⟶ (delayFamily hB).mapDerivedCategory.obj W}
    (h : ∀ n, (familyMember B (n + 1)).mapDerivedCategory.map f =
      (familyMember B (n + 1)).mapDerivedCategory.map g) : f = g :=
  familyMember_map_injective fun
    | 0 => (isZero_familyMember_zero hB W).eq_of_tgt _ _
    | n + 1 => h n

section Maps

variable (K : DerivedCategory A) {W : DerivedCategory (Family B)}
  {V : ∀ n, DerivedCategory (B n).FullSubcategory}
  (i : ∀ n, (familyMember B n).mapDerivedCategory.obj W ≅ V n)

/-- Maps to a complex of families are families of maps between the members. -/
def familyMaps : ((towerFamily e).mapDerivedCategory.obj K ⟶ W) ≃+
    ∀ n, ((towerMember e n).mapDerivedCategory.obj K ⟶ V n) :=
  .ofBijective (AddMonoidHom.mk' (fun φ n ↦ (memberIso e n).hom.app K ≫
    (familyMember B n).mapDerivedCategory.map φ ≫ (i n).hom) fun φ φ' ↦ by ext n; simp)
    ⟨fun φ φ' h ↦ familyMember_map_injective fun n ↦
      (cancel_mono (i n).hom).1 ((cancel_epi ((memberIso e n).hom.app K)).1 (congrFun h n)),
    fun f ↦ by
      obtain ⟨φ, hφ⟩ := exists_familyMember_map_eq fun n ↦
        (memberIso e n).inv.app K ≫ f n ≫ (i n).inv
      exact ⟨φ, funext fun n ↦ by simp [hφ]⟩⟩

theorem familyMaps_apply (φ : (towerFamily e).mapDerivedCategory.obj K ⟶ W) (n : ℕ) :
    familyMaps e K i φ n = (memberIso e n).hom.app K ≫
      (familyMember B n).mapDerivedCategory.map φ ≫ (i n).hom :=
  rfl

/-- Maps to a delayed complex of families are families of maps between the members. -/
def delayedMaps : ((towerFamily e).mapDerivedCategory.obj K ⟶
      (delayFamily hB).mapDerivedCategory.obj W) ≃+
    ∀ n, ((towerMember e (n + 1)).mapDerivedCategory.obj K ⟶
      (classInclusion hB n).mapDerivedCategory.obj (V n)) :=
  let j (n : ℕ) := (delayIso hB n).app W ≪≫ (classInclusion hB n).mapDerivedCategory.mapIso (i n)
  .ofBijective (AddMonoidHom.mk' (fun z n ↦ (memberIso e (n + 1)).hom.app K ≫
    (familyMember B (n + 1)).mapDerivedCategory.map z ≫ (j n).hom) fun z z' ↦ by ext n; simp)
    ⟨fun z z' h ↦ delayFamily_hom_ext hB fun n ↦
      (cancel_mono (j n).hom).1 ((cancel_epi ((memberIso e (n + 1)).hom.app K)).1 (congrFun h n)),
    fun y ↦ by
      obtain ⟨z, hz⟩ := exists_familyMember_map_eq
        (X := (towerFamily e).mapDerivedCategory.obj K)
        (Y := (delayFamily hB).mapDerivedCategory.obj W)
        fun | 0 => 0 | n + 1 => (memberIso e (n + 1)).inv.app K ≫ y n ≫ (j n).inv
      exact ⟨z, funext fun n ↦ by simp [hz]⟩⟩

theorem delayedMaps_apply (z : (towerFamily e).mapDerivedCategory.obj K ⟶
      (delayFamily hB).mapDerivedCategory.obj W) (n : ℕ) :
    delayedMaps hB e K i z n = (memberIso e (n + 1)).hom.app K ≫
      (familyMember B (n + 1)).mapDerivedCategory.map z ≫ (delayIso hB n).hom.app W ≫
        (classInclusion hB n).mapDerivedCategory.map (i n).hom :=
  rfl

/-- The transition maps, followed by a map of complexes of families. -/
theorem delayedMaps_comp_map (φ : (towerFamily e).mapDerivedCategory.obj K ⟶ W) (n : ℕ) :
    delayedMaps hB e K i ((derivedTransition (familyTransition hB e)).app K ≫
      (delayFamily hB).mapDerivedCategory.map φ) n =
        memberTransition hB e n K ≫
          (classInclusion hB n).mapDerivedCategory.map (familyMaps e K i φ n) := by
  have h₁ : (familyMember B (n + 1)).mapDerivedCategory.map
      ((delayFamily hB).mapDerivedCategory.map φ) ≫ (delayIso hB n).hom.app W =
        (delayIso hB n).hom.app _ ≫ (classInclusion hB n).mapDerivedCategory.map
          ((familyMember B n).mapDerivedCategory.map φ) := (delayIso hB n).hom.naturality φ
  have h₂ := memberIso_hom_comp hB e n K
  rw [delayedMaps_apply, familyMaps_apply, Functor.map_comp, Functor.map_comp, Functor.map_comp,
    Category.assoc, reassoc_of% h₁, reassoc_of% h₂]

variable {K} {L : DerivedCategory A}

/-- A map of complexes of families, followed by the transition maps. -/
theorem delayedMaps_comp_app (φ : (towerFamily e).mapDerivedCategory.obj K ⟶
      (towerFamily e).mapDerivedCategory.obj L) (n : ℕ) :
    delayedMaps hB e K (fun n ↦ (memberIso e n).symm.app L)
      (φ ≫ (derivedTransition (familyTransition hB e)).app L) n =
        familyMaps e K (fun n ↦ (memberIso e n).symm.app L) φ (n + 1) ≫
          memberTransition hB e n L := by
  have h := memberIso_hom_comp hB e n L
  rw [delayedMaps_apply, familyMaps_apply, Functor.map_comp, ← cancel_mono
    ((classInclusion hB n).mapDerivedCategory.map ((memberIso e n).hom.app L))]
  simp only [Category.assoc, ← h, ← Functor.map_comp]
  simp

/-- The failure of a map of complexes of families to commute with the transition maps, on the
members. -/
theorem delayedMaps_defect (φ : (towerFamily e).mapDerivedCategory.obj K ⟶
      (towerFamily e).mapDerivedCategory.obj L) (n : ℕ) :
    delayedMaps hB e K (fun n ↦ (memberIso e n).symm.app L) (defect
      (derivedTransition (familyTransition hB e))
        ((derivedTransition (familyTransition hB e)).app L) φ) n =
      memberTransition hB e n K ≫ (classInclusion hB n).mapDerivedCategory.map
          (familyMaps e K (fun n ↦ (memberIso e n).symm.app L) φ n) -
        familyMaps e K (fun n ↦ (memberIso e n).symm.app L) φ (n + 1) ≫
          memberTransition hB e n L := by
  rw [defect, map_sub, Pi.sub_apply, delayedMaps_comp_map, delayedMaps_comp_app]

theorem familyMaps_map (g : K ⟶ L) :
    familyMaps e K (fun n ↦ (memberIso e n).symm.app L) ((towerFamily e).mapDerivedCategory.map g) =
      fun n ↦ (towerMember e n).mapDerivedCategory.map g := by
  ext n
  rw [familyMaps_apply]
  exact NatIso.naturality_2 (memberIso e n) g

omit [HasDerivedCategory (Family B)] in
/-- A compatible family of maps between the members of two complexes comes from a map of the
complexes. -/
theorem exists_towerMember_map_eq
    (f : ∀ n, (towerMember e n).mapDerivedCategory.obj K ⟶
      (towerMember e n).mapDerivedCategory.obj L)
    (hf : ∀ n, memberTransition hB e n K ≫ (classInclusion hB n).mapDerivedCategory.map (f n) =
      f (n + 1) ≫ memberTransition hB e n L) :
    ∃ g : K ⟶ L, ∀ n, (towerMember e n).mapDerivedCategory.map g = f n := by
  let _ : HasDerivedCategory (Family B) := .standard _
  obtain ⟨φ, rfl⟩ := (familyMaps e K fun n ↦ (memberIso e n).symm.app L).surjective f
  obtain ⟨g, rfl⟩ := exists_map_eq (derivedTransition (familyTransition hB e))
    (towerAdjunction hB e).mapDerived (isIso_lift_derivedDifference hB e _) (f := φ)
      ((delayedMaps hB e K fun n ↦ (memberIso e n).symm.app L).map_eq_zero_iff.1 (funext fun n ↦
        (delayedMaps_defect hB e φ n).trans (sub_eq_zero.2 (hf n))))
  exact ⟨g, fun n ↦ (congrFun (familyMaps_map e g) n).symm⟩

variable (K L) in
omit [HasDerivedCategory (Family B)] in
/-- The maps of complexes that are zero on all members: they are the cokernel of the map that takes
a family of maps between the members to its failure to commute with the transition maps. -/
theorem exists_addMonoidHom_member :
    ∃ d : (∀ n, ((towerMember e (n + 1)).mapDerivedCategory.obj (K⟦(1 : ℤ)⟧) ⟶
      (classInclusion hB n).mapDerivedCategory.obj
        ((towerMember e n).mapDerivedCategory.obj L))) →+ (K ⟶ L),
      (∀ y, d y = 0 ↔ ∃ f : ∀ n, (towerMember e n).mapDerivedCategory.obj (K⟦(1 : ℤ)⟧) ⟶
        (towerMember e n).mapDerivedCategory.obj L, ∀ n,
          memberTransition hB e n _ ≫ (classInclusion hB n).mapDerivedCategory.map (f n) -
            f (n + 1) ≫ memberTransition hB e n L = y n) ∧
      ∀ g, (∀ n, (towerMember e n).mapDerivedCategory.map g = 0) ↔ ∃ y, d y = g := by
  let _ : HasDerivedCategory (Family B) := .standard _
  obtain ⟨d, hd, hd'⟩ := exists_addMonoidHom (K := K) (derivedTransition (familyTransition hB e))
    (towerAdjunction hB e).mapDerived (isIso_lift_derivedDifference hB e
      ((derivedTransition (familyTransition hB e)).app L))
  let Φ := familyMaps e (K⟦(1 : ℤ)⟧) fun n ↦ (memberIso e n).symm.app L
  let Ψ := delayedMaps hB e (K⟦(1 : ℤ)⟧) fun n ↦ (memberIso e n).symm.app L
  refine ⟨d.comp Ψ.symm.toAddMonoidHom, fun y ↦ ((hd _).trans (exists_congr fun φ ↦ ?_)).trans
    Φ.surjective.exists.symm, fun g ↦ ?_⟩
  · exact eq_comm.trans (Ψ.symm_apply_eq.trans (eq_comm.trans (funext_iff.trans
      (forall_congr' fun n ↦ by rw [delayedMaps_defect]))))
  · refine (funext_iff.symm.trans ?_).trans ((hd' g).trans Ψ.symm.surjective.exists)
    exact (congrArg (· = 0) (familyMaps_map e g).symm).to_iff.trans
      (familyMaps e K fun n ↦ (memberIso e n).symm.app L).map_eq_zero_iff

end Maps

omit [HasDerivedCategory (Family B)] in
/-- A sequence of complexes with maps from each complex to the one before is the sequence of the
members of a complex. -/
theorem exists_towerMember_iso (K : ∀ n, DerivedCategory (B n).FullSubcategory)
    (u : ∀ n, K (n + 1) ⟶ (classInclusion hB n).mapDerivedCategory.obj (K n)) :
    ∃ (L : DerivedCategory A) (i : ∀ n, (towerMember e n).mapDerivedCategory.obj L ≅ K n),
      ∀ n, memberTransition hB e n L ≫
        (classInclusion hB n).mapDerivedCategory.map (i n).hom = (i (n + 1)).hom ≫ u n := by
  let _ : HasDerivedCategory (Family B) := .standard _
  obtain ⟨W, b⟩ := exists_familyMember_iso K
  replace b := fun n ↦ (b n).some
  obtain ⟨v, hv⟩ := exists_familyMember_map_eq (X := W)
    (Y := (delayFamily hB).mapDerivedCategory.obj W) fun
      | 0 => 0
      | n + 1 => (b (n + 1)).hom ≫ u n ≫ (classInclusion hB n).mapDerivedCategory.map (b n).inv ≫
          (delayIso hB n).inv.app W
  obtain ⟨L, f, δ, hf, hf', -⟩ := exists_distTriang (derivedTransition (familyTransition hB e))
    (towerAdjunction hB e).mapDerived v (isIso_lift_derivedDifference hB e v)
  refine ⟨L, fun n ↦ (memberIso e n).app L ≪≫
    (familyMember B n).mapDerivedCategory.mapIso (asIso f) ≪≫ b n, fun n ↦ ?_⟩
  have h := congrFun (congrArg (delayedMaps hB e L b) (sub_eq_zero.1 hf')) n
  rw [delayedMaps_comp_map, delayedMaps_apply, Functor.map_comp, hv] at h
  exact h.trans (by simp [← Functor.map_comp])

end Derived

end Supplements.Towers
