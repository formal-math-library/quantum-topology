import Mathlib.CategoryTheory.Limits.Shapes.End
import Mathlib.CategoryTheory.Limits.Types.Colimits
import Mathlib.Topology.Category.TopCat.Limits.Basic

/-!
# The topology of a coend of topological spaces

For `F : Jᵒᵖ ⥤ J ⥤ TopCat` the coend `∫ʲ F(j, j)` is the quotient of the disjoint union of the
spaces `F(j, j)`: the canonical maps `coend.ι F j` are jointly surjective, a set is closed (open)
exactly when all its preimages under them are, and two points have the same class exactly when
they are joined by a chain of the identifications `F(f, i) z ∼ F(j, f) z`, `f : i ⟶ j`,
`z : F(j, i)`.
-/

universe v u

open CategoryTheory Limits Opposite

namespace TopCat.Coend

variable {J : Type v} [SmallCategory J] (F : Jᵒᵖ ⥤ J ⥤ TopCat.{max v u}) 

/-- Every point of the coend is the class of a point of some `F(j, j)`. -/
theorem exists_ι_eq (p : (coend F : TopCat.{max v u})) :
    ∃ (j : J) (x : ((F.obj (op j)).obj j : TopCat.{max v u})), coend.ι F j x = p := by
  let I := multispanIndexCoend F
  obtain ⟨w, y, hy⟩ := Types.jointly_surjective _
    (isColimitOfPreserves (forget TopCat.{max v u}) (colimit.isColimit I.multispan)) p
  cases w with
  | left a =>
    refine ⟨a.left, (I.fst a) y, ?_⟩
    rw [← hy]
    exact (ConcreteCategory.congr_hom (Multicofork.fst_app_right (Multicoequalizer.multicofork I) a)
      y).symm
  | right b => exact ⟨b, y, hy⟩

/-- A set of the coend is closed exactly when its preimage in every `F(j, j)` is closed: the
coend carries the quotient topology of the disjoint union of the `F(j, j)`. -/
theorem isClosed_iff (C : Set (coend F : TopCat.{max v u})) :
    IsClosed C ↔ ∀ j : J, IsClosed (coend.ι F j ⁻¹' C) := by
  let I := multispanIndexCoend F
  refine (isClosed_iff_of_isColimit (colimit.cocone I.multispan) (colimit.isColimit I.multispan)
    C).trans ⟨fun h j ↦ h (WalkingMultispan.right j), fun h w ↦ ?_⟩
  cases w with
  | left a =>
    have h1 : (colimit.cocone I.multispan).ι.app (WalkingMultispan.left a) =
        I.fst a ≫ coend.ι F a.left :=
      Multicofork.fst_app_right (Multicoequalizer.multicofork I) a
    rw [h1]
    exact (h a.left).preimage (I.fst a).hom.continuous
  | right b => exact h b

/-- A set of the coend is open exactly when its preimage in every `F(j, j)` is open. -/
theorem isOpen_iff (U : Set (coend F : TopCat.{max v u})) :
    IsOpen U ↔ ∀ j : J, IsOpen (coend.ι F j ⁻¹' U) := by
  rw [← isClosed_compl_iff, isClosed_iff]
  simp only [Set.preimage_compl, isClosed_compl_iff]

/-- The map from the disjoint union of the `F(j, j)` onto the coend is a quotient map. -/
theorem isQuotientMap_sigma :
    Topology.IsQuotientMap
      (fun p : Σ j : J, ((F.obj (op j)).obj j : TopCat.{max v u}) ↦ coend.ι F p.1 p.2) := by
  refine ⟨⟨TopologicalSpace.ext_iff.2 fun U ↦ ?_⟩, fun p ↦ ?_⟩
  · rw [isOpen_iff, isOpen_coinduced, isOpen_sigma_iff]
    rfl
  · obtain ⟨j, x, rfl⟩ := exists_ι_eq F p
    exact ⟨⟨j, x⟩, rfl⟩

/-- A map out of the coend is continuous exactly when its composites with all the canonical
maps are. -/
theorem continuous_iff {Y : Type*} [TopologicalSpace Y]
    (g : ((coend F : TopCat.{max v u}) : Type _) → Y) :
    Continuous g ↔ ∀ j : J, Continuous fun x ↦ g (coend.ι F j x) := by
  refine ⟨fun h j ↦ h.comp (coend.ι F j).hom.continuous, fun h ↦ ?_⟩
  refine continuous_def.2 fun U hU ↦ (isOpen_iff F _).2 fun j ↦ ?_
  exact hU.preimage (h j)

/-- The generating identifications of the coend: `a` and `b` are related when, for some
`f : i ⟶ j` and `z : F(j, i)`, `a` is the point `F(f, i) z` of `F(i, i)` and `b` is the point
`F(j, f) z` of `F(j, j)`. -/
def Rel (a b : Σ j : J, ((F.obj (op j)).obj j : TopCat.{max v u})) : Prop :=
  ∃ (f : a.1 ⟶ b.1) (z : ((F.obj (op b.1)).obj a.1 : TopCat.{max v u})),
    (F.map f.op).app a.1 z = a.2 ∧ (F.obj (op b.1)).map f z = b.2

/-- Two points have the same class in the coend exactly when they are joined by a chain of
generating identifications. -/
theorem ι_eq_iff {i j : J} (x : ((F.obj (op i)).obj i : TopCat.{max v u}))
    (y : ((F.obj (op j)).obj j : TopCat.{max v u})) :
    coend.ι F i x = coend.ι F j y ↔ Relation.EqvGen (Rel F) ⟨i, x⟩ ⟨j, y⟩ := by
  constructor
  · intro h
    let Q : TopCat.{max v u} := TopCat.of (Quot (Rel F))
    let q : ∀ j : J, (F.obj (op j)).obj j ⟶ Q := fun j ↦
      TopCat.ofHom ⟨fun x ↦ Quot.mk _ ⟨j, x⟩, continuous_quot_mk.comp continuous_sigmaMk⟩
    let d : coend F ⟶ Q := coend.desc q (fun i j f ↦ by
      ext z
      exact Quot.sound ⟨f, z, rfl, rfl⟩)
    have hd : ∀ (j : J) (x : ((F.obj (op j)).obj j : TopCat.{max v u})),
        d (coend.ι F j x) = Quot.mk _ ⟨j, x⟩ := fun j x ↦
      ConcreteCategory.congr_hom (coend.ι_desc q _ j) x
    have := congrArg d h
    rw [hd, hd] at this
    exact Quot.eq.1 this
  · intro h
    have key : ∀ a b : Σ j : J, ((F.obj (op j)).obj j : TopCat.{max v u}),
        Relation.EqvGen (Rel F) a b → coend.ι F a.1 a.2 = coend.ι F b.1 b.2 := by
      intro a b hab
      induction hab with
      | rel a b r =>
        obtain ⟨f, z, ha, hb⟩ := r
        rw [← ha, ← hb]
        exact ConcreteCategory.congr_hom (coend.condition F f) z
      | refl a => rfl
      | symm a b _ ih => exact ih.symm
      | trans a b c _ _ ih₁ ih₂ => exact ih₁.trans ih₂
    exact key _ _ h

end TopCat.Coend
