/-
Functors to abelian groups that preserve filtered colimits.
-/
import Canon.Lemmas.StatementNotions.EtaleCohomology.Covers.Functors

/-!
# Functors that preserve filtered colimits, in terms of elements

A functor `F` to abelian groups preserves filtered colimits if every element of the value at a
colimit comes from one of its members and vanishes at a member as soon as it vanishes at the
colimit.
-/

universe u v w v₁ u₁

open CategoryTheory Limits

namespace StatementNotions.EtaleCohomology

/-- A cocone of abelian groups over a filtered category is a colimit if its maps are jointly
surjective and their kernels die. -/
noncomputable def isColimitOfElements {J : Type u} [SmallCategory J] [IsFiltered J]
    {K : J ⥤ AddCommGrpCat.{v}} (c : Cocone K) (hsurj : ∀ x : c.pt, ∃ j y, c.ι.app j y = x)
    (hinj : ∀ j y, c.ι.app j y = 0 → ∃ (i : J) (f : j ⟶ i), K.map f y = 0) : IsColimit c :=
  let t : IsColimit ((forget AddCommGrpCat).mapCocone c) :=
    Types.FilteredColimit.isColimitOf' _ _ (fun x ↦ by
      obtain ⟨j, y, rfl⟩ := hsurj x
      exact ⟨j, y, rfl⟩) fun j x y h ↦ by
        obtain ⟨i, f, hf⟩ := hinj j (x - y) ((map_sub (c.ι.app j).hom x y).trans (sub_eq_zero.2 h))
        exact ⟨i, f, sub_eq_zero.1 ((map_sub (K.map f).hom x y).symm.trans hf)⟩
  let e (s : Cocone K) (x : c.pt) : s.pt := t.desc ((forget AddCommGrpCat).mapCocone s) x
  have he (s : Cocone K) (j : J) (y : K.obj j) : e s (c.ι.app j y) = s.ι.app j y :=
    ConcreteCategory.congr_hom (t.fac ((forget AddCommGrpCat).mapCocone s) j) y
  { desc s := AddCommGrpCat.ofHom <| AddMonoidHom.mk' (e s) fun x y ↦ by
      obtain ⟨i, x, rfl⟩ := hsurj x
      obtain ⟨j, y, rfl⟩ := hsurj y
      rw [← c.w (IsFiltered.leftToMax i j), ← c.w (IsFiltered.rightToMax i j),
        ConcreteCategory.comp_apply, ConcreteCategory.comp_apply, ← map_add, he, he, he, map_add]
    fac s j := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun y ↦ he s j y
    uniq s m hm := AddCommGrpCat.hom_ext <| AddMonoidHom.ext fun x ↦ by
      obtain ⟨j, y, rfl⟩ := hsurj x
      exact (ConcreteCategory.congr_hom (hm j) y).trans (he s j y).symm }

variable {D : Type u₁} [Category.{v₁} D] {F : D ⥤ AddCommGrpCat.{v}}

/-- A functor preserves filtered colimits if elements come from members and vanish at members. -/
theorem preservesFilteredColimits_of_elements
    (h : ∀ {J : Type u} [SmallCategory J] [IsFiltered J] {K : J ⥤ D} {c : Cocone K}, IsColimit c →
      (∀ x : F.obj c.pt, ∃ j y, F.map (c.ι.app j) y = x) ∧
      ∀ j y, F.map (c.ι.app j) y = 0 → ∃ (i : J) (f : j ⟶ i), F.map (K.map f) y = 0) :
    PreservesFilteredColimitsOfSize.{u, u} F where
  preserves_filtered_colimits _ _ _ :=
    ⟨⟨fun hc ↦ ⟨isColimitOfElements _ (h hc).1 (h hc).2⟩⟩⟩

variable [PreservesFilteredColimitsOfSize.{u, u} F] {J : Type u} [SmallCategory J] [IsFiltered J]
  {K : J ⥤ D} {c : Cocone K} (hc : IsColimit c)

include hc

/-- Every element of the value at a filtered colimit comes from a member. -/
lemma exists_map_eq_of_isColimit (x : F.obj c.pt) : ∃ j y, F.map (c.ι.app j) y = x :=
  Concrete.isColimit_exists_rep _ (isColimitOfPreserves F hc) x

/-- An element that vanishes at a filtered colimit vanishes at a member. -/
lemma exists_map_eq_zero_of_isColimit {j : J} {y : F.obj (K.obj j)}
    (hy : F.map (c.ι.app j) y = 0) : ∃ (i : J) (f : j ⟶ i), F.map (K.map f) y = 0 := by
  obtain ⟨i, f, hf⟩ := (IsColimit.eq_iff' (isColimitOfPreserves F hc) y 0).1
    (hy.trans (map_zero (F.map (c.ι.app j)).hom).symm)
  exact ⟨i, f, hf.trans (map_zero (F.map (K.map f)).hom)⟩

end StatementNotions.EtaleCohomology
