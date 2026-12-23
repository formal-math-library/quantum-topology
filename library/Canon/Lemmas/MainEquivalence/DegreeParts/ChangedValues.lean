import Canon.Lemmas.CategoryTheory.UniversalArrowSquare
import Canon.Lemmas.MainEquivalence.DegreeParts.SymmetricObjects
import Mathlib.CategoryTheory.Monoidal.Functor

/-!
# Universal arrows and products with values

Let `r` be a monoidal functor and `π = Q ⋙ r`.  The product of an arrow from `c` to a value of `π`
with a value `r J` goes to a value of `(Q ⋙ tensorRight J) ⋙ r`.  If `r J` is invertible, universal
arrows stay universal, and a group that acts on `c` acts on the targets in the same way.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Adámek, Herrlich and Strecker, Abstract and Concrete Categories: The Joy of Cats,
Definition 8.30; Stacks Project, Tag 0FFL; Freed, Bordism: old and new, Remark 17.19.

## Main definitions

* `SatakeTheory.MainEquivalence.timesValue`: products with values.

## Main results

* `ActedObject.exists_isUniversalArrowTo_timesValue`: universal arrows and actions.
-/

open CategoryTheory MonoidalCategory Functor.LaxMonoidal

namespace SatakeTheory.MainEquivalence

variable {A C D : Type*} [Category* A] [Category* C] [Category* D] [MonoidalCategory C]
  [MonoidalCategory D] (r : C ⥤ D) [r.Monoidal] (J : C)

theorem whiskerLeft_comp_μ {X Y : C} {c : D} (x : c ⟶ r.obj X) (φ : X ⟶ Y) :
    r.obj J ◁ (x ≫ r.map φ) ≫ μ r J Y = (r.obj J ◁ x ≫ μ r J X) ≫ r.map (J ◁ φ) := by
  simp

/-- The product of an arrow to a value of a functor `π = Q ⋙ r` with a value of `r`. -/
def timesValue {Q : A ⥤ C} {π : A ⥤ D} (w : Q ⋙ r = π) {N : A} {c : D} (x : c ⟶ π.obj N) :
    c ⊗ r.obj J ⟶ ((Q ⋙ tensorRight J) ⋙ r).obj N :=
  (x ≫ eqToHom (Functor.congr_obj w N).symm) ▷ r.obj J ≫ μ r (Q.obj N) J

variable {H : Type*} [Group H] {P : H → D ⥤ D} {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}
  {c R : ActedObject P hP} {Q : A ⥤ C} {π : A ⥤ D} (w : Q ⋙ r = π) (hπ : ∀ σ, π ⋙ P σ = π)
  (hr : ∀ σ, r ⋙ P σ = r) (h : ∀ σ, ((Q ⋙ tensorRight J) ⋙ r) ⋙ P σ = (Q ⋙ tensorRight J) ⋙ r)
  {φ : R.obj ≅ c.obj ⊗ r.obj J} (hφ : ∀ σ {Y : C} (x : c.obj ⟶ r.obj Y),
    (R.onArrows hr).act σ (φ.hom ≫ x ▷ r.obj J ≫ μ r Y J) =
      φ.hom ≫ (c.onArrows hr).act σ x ▷ r.obj J ≫ μ r Y J)

include hφ in
/-- **Universal arrows stay universal in products** with an invertible value, and the group acts on
their targets in the same way. -/
theorem ActedObject.exists_isUniversalArrowTo_timesValue [(tensorRight (r.obj J)).IsEquivalence]
    {G : A} {u : c.obj ⟶ π.obj G} (hu : π.IsUniversalArrowTo u) :
    ∃ (v : R.obj ⟶ ((Q ⋙ tensorRight J) ⋙ r).obj G)
      (hv : ((Q ⋙ tensorRight J) ⋙ r).IsUniversalArrowTo v),
      (∀ σ, (R.onArrows h).move hv σ = (c.onArrows hπ).move hu σ) ∧
      ∀ {Y : A} (y : G ⟶ Y), v ≫ ((Q ⋙ tensorRight J) ⋙ r).map y =
        φ.hom ≫ timesValue r J w (u ≫ π.map y) := by
  subst w
  have hρ {Y Y' : C} (x : c.obj ⟶ r.obj Y) (y : Y ⟶ Y') : (x ≫ r.map y) ▷ r.obj J ≫ μ r Y' J =
      (x ▷ r.obj J ≫ μ r Y J) ≫ r.map (y ▷ J) := by simp
  have hv : ((Q ⋙ tensorRight J) ⋙ r).IsUniversalArrowTo
      (φ.hom ≫ (u ▷ r.obj J ≫ μ r (Q.obj G) J)) := fun Y => by
    have h₁ := ((Functor.Monoidal.μIso r (Q.obj Y) J).homToEquiv.bijective.comp
      ((Functor.FullyFaithful.ofFullyFaithful (tensorRight (r.obj J))).map_bijective c.obj
        (r.obj (Q.obj Y)))).comp (hu Y)
    refine (congrArg Function.Bijective (funext fun y => ?_)).mp
      ((φ.symm.homFromEquiv (Z := r.obj (Q.obj Y ⊗ J))).bijective.comp h₁)
    exact (congrArg (φ.hom ≫ ·) (hρ u (Q.map y))).trans (Category.assoc _ _ _).symm
  refine ⟨_, hv, fun σ => (hv _).1 ?_, fun y => ?_⟩
  · simp only
    rw [(R.onArrows h).comp_move]
    refine (hφ σ u).trans (Eq.trans ?_ (Category.assoc _ _ _).symm)
    refine congrArg (φ.hom ≫ ·) (Eq.trans ?_ (hρ u (Q.map _)))
    exact congrArg (fun x => x ▷ r.obj J ≫ μ r (Q.obj G) J) ((c.onArrows hπ).comp_move hu σ).symm
  · rw [Category.assoc, timesValue, eqToHom_refl, Category.comp_id]
    exact congrArg (φ.hom ≫ ·) (hρ u (Q.map y)).symm

end SatakeTheory.MainEquivalence
