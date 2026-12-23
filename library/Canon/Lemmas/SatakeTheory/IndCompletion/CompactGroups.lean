import Mathlib.Algebra.Category.Grp.FilteredColimits
import Mathlib.CategoryTheory.Presentable.Type
import Mathlib.CategoryTheory.Presentable.Finite
import Mathlib.GroupTheory.Finiteness
import Mathlib.GroupTheory.FinitelyPresentedGroup

/-!
# Compact objects of the category of groups

Maps out of a group preserve filtered colimits exactly when the group is finitely presented. A
finitely presented group maps to a filtered colimit through one stage, as finitely many generators
and relations reach it. Conversely a group is the filtered colimit of its finitely generated
subgroups, and a quotient of a free group is the filtered colimit of the quotients by finitely many
of its relations, so a compact group is a retract of a finitely presented one.

## Main results

* `SatakeTheory.IndCompletion.isFinitelyPresented_of_retract`
* `SatakeTheory.IndCompletion.preservesFilteredColimits_coyoneda_grpCat_iff`
-/

universe u

open CategoryTheory Limits Opposite

namespace SatakeTheory.IndCompletion

section Types

variable {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ Type u} {c : Cocone F}

/-- Maps out of a finite set preserve filtered colimits. -/
theorem preservesFilteredColimits_coyoneda_of_finite (X : Type u) [Finite X] :
    PreservesFilteredColimits (coyoneda.obj (op X)) := by
  have : Fact Cardinal.aleph0.{u}.IsRegular := ⟨Cardinal.isRegular_aleph0⟩
  rw [← isFinitelyPresentable_iff_preservesFilteredColimits, IsFinitelyPresentable,
    Types.isCardinalPresentable_iff, hasCardinalLT_aleph0_iff]
  infer_instance

/-- A finite family of elements of a filtered colimit comes from one stage. -/
theorem exists_family (hc : IsColimit c) {I : Type u} [Finite I] (x : I → c.pt) :
    ∃ (j : J) (y : I → F.obj j), ∀ i, c.ι.app j (y i) = x i := by
  have := preservesFilteredColimits_coyoneda_of_finite I
  obtain ⟨j, y, hy⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op I)) hc) (↾x)
  exact ⟨j, fun i => (show I ⟶ F.obj j from y) i, fun i => ConcreteCategory.congr_hom hy i⟩

/-- Two finite families at one stage that agree in a filtered colimit agree at a later stage. -/
theorem exists_family_eq (hc : IsColimit c) {I : Type u} [Finite I] {j : J} {x y : I → F.obj j}
    (h : ∀ i, c.ι.app j (x i) = c.ι.app j (y i)) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, F.map f (x i) = F.map f (y i) := by
  have := preservesFilteredColimits_coyoneda_of_finite I
  obtain ⟨k, f, hf⟩ := (Types.FilteredColimit.isColimit_eq_iff'
    (isColimitOfPreserves (coyoneda.obj (op I)) hc) (↾x) (↾y)).1
      (ConcreteCategory.hom_ext _ _ h)
  exact ⟨k, f, fun i => ConcreteCategory.congr_hom hf i⟩

end Types

section Groups

section Diagram

variable {J : Type u} [SmallCategory J] [IsFiltered J] {F : J ⥤ GrpCat.{u}} {c : Cocone F}

/-- A finite family of elements of a filtered colimit of groups comes from one stage. -/
theorem exists_family_grpCat (hc : IsColimit c) {I : Type u} [Finite I] (x : I → c.pt) :
    ∃ (j : J) (y : I → F.obj j), ∀ i, (c.ι.app j).hom (y i) = x i :=
  exists_family (isColimitOfPreserves (forget GrpCat) hc) x

/-- Two finite families at one stage that agree in a filtered colimit of groups agree at a later
stage. -/
theorem exists_family_eq_grpCat (hc : IsColimit c) {I : Type u} [Finite I] {j : J}
    {x y : I → F.obj j} (h : ∀ i, (c.ι.app j).hom (x i) = (c.ι.app j).hom (y i)) :
    ∃ (k : J) (f : j ⟶ k), ∀ i, (F.map f).hom (x i) = (F.map f).hom (y i) :=
  exists_family_eq (isColimitOfPreserves (forget GrpCat) hc) h

/-- A cocone on a filtered diagram of groups is a colimit cocone if every element comes from one
stage, and an element of a stage that becomes trivial is trivial at a later stage. -/
theorem nonempty_isColimit_grpCat (c : Cocone F)
    (hsurj : ∀ x : c.pt, ∃ (j : J) (y : F.obj j), x = (c.ι.app j).hom y)
    (hinj : ∀ (j : J) (x : F.obj j), (c.ι.app j).hom x = 1 →
      ∃ (k : J) (f : j ⟶ k), (F.map f).hom x = 1) : Nonempty (IsColimit c) := by
  have : HasColimitsOfShape J GrpCat.{u} :=
    ⟨fun F => ⟨⟨⟨_, GrpCat.FilteredColimits.colimitCoconeIsColimit.{u, u} F⟩⟩⟩⟩
  have : ReflectsColimitsOfShape J (forget GrpCat.{u}) :=
    reflectsColimitsOfShape_of_reflectsIsomorphisms
  refine ⟨isColimitOfReflects (forget GrpCat) (Types.FilteredColimit.isColimitOf' _ _ hsurj
    fun j x y h => ?_)⟩
  obtain ⟨k, f, hf⟩ := hinj j ((show F.obj j from x)⁻¹ * (show F.obj j from y)) (by
    rw [map_mul, map_inv, inv_mul_eq_one]
    exact h)
  rw [map_mul, map_inv, inv_mul_eq_one] at hf
  exact ⟨k, f, hf⟩

end Diagram

/-- Maps out of a finitely presented group preserve filtered colimits. -/
theorem preservesFilteredColimits_coyoneda_of_isFinitelyPresented (G : GrpCat.{u})
    [hG : Group.IsFinitelyPresented G] : PreservesFilteredColimits (coyoneda.obj (op G)) := by
  refine ⟨fun J _ _ => ⟨fun {F} => ⟨fun {c} hc => ?_⟩⟩⟩
  obtain ⟨n, φ, hφ, S, hS, hker⟩ := hG.out
  refine ⟨Types.FilteredColimit.isColimitOf' _ _ (fun f => ?_) (fun j f g h => ?_)⟩
  · obtain ⟨j, y, hy⟩ := exists_family_grpCat hc (I := ULift.{u} (Fin n))
      fun i => f.hom (φ (FreeGroup.of i.down))
    let ψ : FreeGroup (Fin n) →* F.obj j := FreeGroup.lift fun i => y ⟨i⟩
    have hψ : (c.ι.app j).hom.comp ψ = f.hom.comp φ := by
      ext i
      exact (congrArg _ (FreeGroup.lift_apply_of)).trans (hy ⟨i⟩)
    have : Finite S := hS
    obtain ⟨k, a, ha⟩ := exists_family_eq_grpCat hc (I := ULift.{u} S) (j := j)
      (x := fun r => ψ r.down) (y := fun _ => 1) fun r => by
        have hr : (r.down : FreeGroup (Fin n)) ∈ φ.ker :=
          hker ▸ Subgroup.subset_normalClosure r.down.2
        rw [map_one]
        exact (DFunLike.congr_fun hψ _).trans ((congrArg f.hom hr).trans (map_one _))
    have hle : φ.ker ≤ ((F.map a).hom.comp ψ).ker := by
      rw [← hker]
      exact Subgroup.normalClosure_le_normal fun r hr => (ha ⟨⟨r, hr⟩⟩).trans (map_one _)
    let g := φ.liftOfSurjective hφ ⟨_, hle⟩
    have hg : ∀ x, g (φ x) = (F.map a).hom (ψ x) := fun x =>
      φ.liftOfRightInverse_comp_apply _ _ ⟨_, hle⟩ x
    refine ⟨k, GrpCat.ofHom g, GrpCat.hom_ext (MonoidHom.ext fun z => ?_)⟩
    obtain ⟨x, rfl⟩ := hφ z
    refine Eq.symm ((congrArg (c.ι.app k).hom (hg x)).trans ?_)
    exact (ConcreteCategory.congr_hom (c.w a) (ψ x)).trans (DFunLike.congr_fun hψ x)
  · obtain ⟨k, a, ha⟩ := exists_family_eq_grpCat hc (I := ULift.{u} (Fin n)) (j := j)
      (x := fun i => f.hom (φ (FreeGroup.of i.down)))
      (y := fun i => g.hom (φ (FreeGroup.of i.down))) fun i => ConcreteCategory.congr_hom h _
    refine ⟨k, a, GrpCat.hom_ext (MonoidHom.ext fun z => ?_)⟩
    obtain ⟨x, rfl⟩ := hφ z
    have e : ((F.map a).hom.comp f.hom).comp φ = ((F.map a).hom.comp g.hom).comp φ := by
      ext i
      exact ha ⟨i⟩
    exact DFunLike.congr_fun e x

/-- The finitely generated subgroups of a group, as a diagram of groups. -/
def finitelyGeneratedSubgroups (G : GrpCat.{u}) : {H : Subgroup G // H.FG} ⥤ GrpCat.{u} where
  obj H := GrpCat.of H.1
  map f := GrpCat.ofHom (Subgroup.inclusion (leOfHom f))

/-- A group is the union of its finitely generated subgroups. -/
def finitelyGeneratedSubgroupsCocone (G : GrpCat.{u}) : Cocone (finitelyGeneratedSubgroups G) where
  pt := G
  ι := { app H := GrpCat.ofHom H.1.subtype }

/-- A group out of which maps preserve filtered colimits is finitely generated. -/
theorem fg_of_preservesFilteredColimits_coyoneda (G : GrpCat.{u})
    [PreservesFilteredColimits (coyoneda.obj (op G))] : Group.FG G := by
  have : IsDirectedOrder {H : Subgroup G // H.FG} :=
    ⟨fun H K => ⟨⟨H.1 ⊔ K.1, H.2.sup K.2⟩, (le_sup_left : H.1 ≤ H.1 ⊔ K.1),
      (le_sup_right : K.1 ≤ H.1 ⊔ K.1)⟩⟩
  have : Nonempty {H : Subgroup G // H.FG} := ⟨⟨⊥, ∅, by simp⟩⟩
  obtain ⟨hc⟩ := nonempty_isColimit_grpCat (finitelyGeneratedSubgroupsCocone G)
    (fun (x : G) => ⟨⟨Subgroup.closure {x}, {x}, congrArg _ (Finset.coe_singleton x)⟩,
      ⟨x, Subgroup.subset_closure rfl⟩, rfl⟩)
    fun H x hx => ⟨H, 𝟙 _, Subtype.ext hx⟩
  obtain ⟨H, s, hs⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op G)) hc) (𝟙 G)
  have hH : H.1 = ⊤ := top_le_iff.1 fun x _ => by
    have hx : (((show G ⟶ GrpCat.of H.1 from s).hom x : H.1) : G) = x :=
      ConcreteCategory.congr_hom hs x
    exact hx ▸ Subtype.property _
  exact ⟨hH ▸ H.2⟩

section Relations

variable {G : GrpCat.{u}} {E : Type u} [Group E] (φ : E →* G)

/-- The subgroups of `E` that are the normal closures of finitely many relations holding in `G`. -/
abbrev RelationSubgroup : Type u :=
  {N : Subgroup E // N.IsFinitelyNormallyGenerated ∧ N ≤ φ.ker}

variable {φ}

instance (N : RelationSubgroup φ) : N.1.Normal := by
  obtain ⟨S, -, hS⟩ := N.2.1
  exact hS ▸ Subgroup.normalClosure_normal

variable (φ)

/-- The quotients of `E` by finitely many of the relations that hold in `G`, as a diagram. -/
def relationQuotients : RelationSubgroup φ ⥤ GrpCat.{u} where
  obj N := GrpCat.of (E ⧸ N.1)
  map f := GrpCat.ofHom (QuotientGroup.map _ _ (MonoidHom.id _) (leOfHom f))
  map_id _ := GrpCat.hom_ext (by ext x; rfl)
  map_comp _ _ := GrpCat.hom_ext (by ext x; rfl)

/-- `G` receives compatible maps from these quotients. -/
def relationQuotientsCocone : Cocone (relationQuotients φ) where
  pt := G
  ι :=
    { app N := GrpCat.ofHom (QuotientGroup.lift _ φ N.2.2)
      naturality _ _ _ := GrpCat.hom_ext (MonoidHom.ext fun x => by
        obtain ⟨x, rfl⟩ := QuotientGroup.mk_surjective x
        rfl) }

variable {φ}

/-- A quotient of `E` is the union of its quotients by finitely many relations. -/
theorem nonempty_isColimit_relationQuotientsCocone (hφ : Function.Surjective φ) :
    IsFiltered (RelationSubgroup φ) ∧ Nonempty (IsColimit (relationQuotientsCocone φ)) := by
  have hsup : ∀ N M : RelationSubgroup φ,
      (N.1 ⊔ M.1).IsFinitelyNormallyGenerated ∧ N.1 ⊔ M.1 ≤ φ.ker := fun N M => by
    obtain ⟨S, hS, h⟩ := N.2.1
    obtain ⟨T, hT, h'⟩ := M.2.1
    exact ⟨⟨S ∪ T, hS.union hT, by rw [Subgroup.normalClosure_union, h, h']⟩,
      sup_le N.2.2 M.2.2⟩
  have : IsDirectedOrder (RelationSubgroup φ) :=
    ⟨fun N M => ⟨⟨N.1 ⊔ M.1, hsup N M⟩, (le_sup_left : N.1 ≤ N.1 ⊔ M.1),
      (le_sup_right : M.1 ≤ N.1 ⊔ M.1)⟩⟩
  have : Nonempty (RelationSubgroup φ) := ⟨⟨⊥, .bot, bot_le⟩⟩
  refine ⟨inferInstance, nonempty_isColimit_grpCat _ (fun x => ?_) fun N x hx => ?_⟩
  · obtain ⟨y, rfl⟩ := hφ x
    exact ⟨⟨⊥, .bot, bot_le⟩, (y : E ⧸ (⊥ : Subgroup E)), rfl⟩
  · obtain ⟨y, rfl⟩ := QuotientGroup.mk_surjective x
    have hy : Subgroup.normalClosure {y} ≤ φ.ker :=
      Subgroup.normalClosure_le_normal (Set.singleton_subset_iff.2 hx)
    let M : RelationSubgroup φ := ⟨_, ⟨{y}, Set.finite_singleton y, rfl⟩, hy⟩
    refine ⟨⟨N.1 ⊔ M.1, hsup N M⟩, homOfLE (le_sup_left : N.1 ≤ N.1 ⊔ M.1), ?_⟩
    exact (QuotientGroup.eq_one_iff y).2
      ((le_sup_right : M.1 ≤ N.1 ⊔ M.1) (Subgroup.subset_normalClosure rfl))

end Relations

/-- A retract of a finitely presented group is finitely presented. -/
theorem isFinitelyPresented_of_retract {H G : Type*} [Group H] [Group G]
    [hH : Group.IsFinitelyPresented H] (π : H →* G) (s : G →* H) (h : ∀ x, π (s x) = x) :
    Group.IsFinitelyPresented G := by
  refine Group.IsFinitelyPresented.of_surjective π (fun x => ⟨s x, h x⟩) ?_
  obtain ⟨n, ψ, hψ, -⟩ := hH.out
  obtain ⟨T, hT⟩ := (Group.fg_of_surjective hψ).out
  refine ⟨(fun x => x⁻¹ * s (π x)) '' T, T.finite_toSet.image _, le_antisymm ?_ fun x hx => ?_⟩
  · refine Subgroup.normalClosure_le_normal ?_
    rintro _ ⟨x, -, rfl⟩
    exact (map_mul π _ _).trans (by rw [map_inv, h, inv_mul_cancel])
  · set M := Subgroup.normalClosure ((fun x => x⁻¹ * s (π x)) '' (T : Set H))
    have e : QuotientGroup.mk' M = (QuotientGroup.mk' M).comp (s.comp π) :=
      MonoidHom.eq_of_eqOn_dense hT fun y hy =>
        QuotientGroup.eq.2 (Subgroup.subset_normalClosure ⟨y, hy, rfl⟩)
    have ex := DFunLike.congr_fun e x
    rw [← QuotientGroup.ker_mk' M]
    exact ex.trans ((congrArg (fun z => QuotientGroup.mk' M (s z)) hx).trans (by simp))

/-- **Maps out of a group preserve filtered colimits exactly when it is finitely presented.** -/
theorem preservesFilteredColimits_coyoneda_grpCat_iff (G : GrpCat.{u}) :
    PreservesFilteredColimits (coyoneda.obj (op G)) ↔ Group.IsFinitelyPresented G := by
  refine ⟨fun _ => ?_, fun _ => preservesFilteredColimits_coyoneda_of_isFinitelyPresented G⟩
  obtain ⟨S, hS, φ, hφ⟩ := Group.fg_iff_exists_freeGroup_hom_surjective.1
    (fg_of_preservesFilteredColimits_coyoneda G)
  obtain ⟨_, ⟨hc⟩⟩ := nonempty_isColimit_relationQuotientsCocone hφ
  obtain ⟨N, s, hs⟩ := Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (coyoneda.obj (op G)) hc) (𝟙 G)
  have : Finite S := hS
  have : Group.IsFinitelyPresented (FreeGroup S ⧸ N.1) := .quotient N.1 N.2.1
  exact isFinitelyPresented_of_retract (QuotientGroup.lift N.1 φ N.2.2)
    (show G ⟶ GrpCat.of (FreeGroup S ⧸ N.1) from s).hom fun x => ConcreteCategory.congr_hom hs x

end Groups

end SatakeTheory.IndCompletion
