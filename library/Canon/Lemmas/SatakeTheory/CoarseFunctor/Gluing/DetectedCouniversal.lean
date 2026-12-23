import Mathlib.CategoryTheory.HomCongr

/-!
# Couniversal arrows seen by a family of functors

An arrow `p : F P ⟶ N` is couniversal for a functor `F` when every arrow from a value of `F` to `N`
factors through it in one way.  Let the values of functors `Φ j` detect isomorphisms.  If two
objects have the same couniversal arrows for the `Φ j`, compatible with arrows of their images to
`N`, then one of these arrows is couniversal as soon as the other is.

## Main results

* `SatakeTheory.CoarseFunctor.couniversal_of_detects`
-/

open CategoryTheory

namespace SatakeTheory.CoarseFunctor

variable {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D}

/-- **Couniversal arrows are seen by functors whose values detect isomorphisms.** -/
theorem couniversal_of_detects {J : Type*} {A : J → Type*} [∀ j, Category* (A j)]
    {Φ : ∀ j, A j ⥤ C} (hΦ : ∀ {M P : C} (f : M ⟶ P),
      (∀ j Z, Function.Bijective fun g : (Φ j).obj Z ⟶ M => g ≫ f) → IsIso f)
    {M P : C} {N : D} {p : F.obj P ⟶ N} (hp : ∀ Z, Function.Bijective fun g : Z ⟶ P => F.map g ≫ p)
    {Q : ∀ j, A j} {a : ∀ j, (Φ j).obj (Q j) ⟶ P}
    (ha : ∀ j Z, Function.Bijective fun g : Z ⟶ Q j => (Φ j).map g ≫ a j)
    {a' : ∀ j, (Φ j).obj (Q j) ⟶ M}
    (ha' : ∀ j Z, Function.Bijective fun g : Z ⟶ Q j => (Φ j).map g ≫ a' j) {p' : F.obj M ⟶ N}
    (h : ∀ j, F.map (a j) ≫ p = F.map (a' j) ≫ p') :
    ∀ Z, Function.Bijective fun g : Z ⟶ M => F.map g ≫ p' := by
  obtain ⟨f, rfl⟩ := (hp M).2 p'
  have hf (j) : a' j ≫ f = a j := (hp _).1 (by simp [h])
  have : IsIso f := hΦ f fun j Z => (Function.Bijective.of_comp_iff _ (ha' j Z)).1
    (Eq.mp (congrArg Function.Bijective (funext fun g => by simp [hf])) (ha j Z))
  refine fun Z => Eq.mp (congrArg Function.Bijective (funext fun g => ?_))
    ((hp Z).comp (asIso f).homToEquiv.bijective)
  simp

/-- A couniversal arrow followed by an isomorphism. -/
theorem couniversal_comp_iso {V V' : D} {M : C} {a : F.obj M ⟶ V}
    (ha : ∀ Z, Function.Bijective fun g : Z ⟶ M => F.map g ≫ a) (i : V ≅ V') :
    ∀ Z, Function.Bijective fun g : Z ⟶ M => F.map g ≫ a ≫ i.hom := fun Z =>
  Eq.mp (congrArg Function.Bijective (funext fun g => by simp))
    (i.homToEquiv.bijective.comp (ha Z))

/-- Arrows with the same image under `F`, up to arrows to one object, after a common arrow. -/
theorem map_comp_comp_congr {A A' V V' W W' : C} {N : D} {m : A ⟶ V} {m' : A ⟶ W} {i : V ⟶ V'}
    {j : W ⟶ W'} {p : F.obj V' ⟶ N} {p' : F.obj W' ⟶ N} (t : A' ⟶ A)
    (h : F.map (m ≫ i) ≫ p = F.map (m' ≫ j) ≫ p') :
    F.map ((t ≫ m) ≫ i) ≫ p = F.map ((t ≫ m') ≫ j) ≫ p' := by
  simp only [Functor.map_comp, Category.assoc] at h ⊢
  rw [h]

/-- An arrow followed by a conjugate. -/
theorem comp_conjugate {A V W V' W' : C} {m : A ⟶ V} {m' : A ⟶ W} {i : V ⟶ V'} {j : W ≅ W'}
    {φ : V' ⟶ W'} (h : (m ≫ i) ≫ φ = m' ≫ j.hom) : m ≫ i ≫ φ ≫ j.inv = m' := by
  rw [← Category.assoc, ← Category.assoc, h, Category.assoc, j.hom_inv_id, Category.comp_id]

end SatakeTheory.CoarseFunctor
