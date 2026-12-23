/-
Morphisms that are equal up to equalities of their ends.
-/
import Canon.FieldTheoryResults.Dicategory
import Mathlib.CategoryTheory.Discrete.Basic

/-!
# Morphisms equal up to equalities of their ends

The diagrams of a dicategory object are composites along equalities of objects. The relation
`IsEqUpTo`, equality of morphisms once their ends are identified, is compatible with composition,
with such composites, with functors and with pairs, so a diagram can be read piece by piece.

## Main results

* `StatementNotions.isEqUpTo_comp`, `StatementNotions.isEqUpTo_glue`: composition.
* `StatementNotions.isEqUpTo_strictPullback`: pairs.
* `StatementNotions.naturality_of_isTwoIso`: naturality of an invertible 2-morphism.
-/

universe u v

open CategoryTheory FieldTheoryResults FieldTheoryResults.ConcreteTwoCategory FieldTheoryResults.Dicategory

namespace StatementNotions

section

variable {A B : Type*} [Category A] [Category B] {x y z x' y' z' : A}

/-- A morphism is equal to itself. -/
theorem isEqUpTo_refl (f : x ⟶ y) : IsEqUpTo f f := ⟨rfl, rfl, by simp⟩

/-- Equal morphisms are equal up to equalities of their ends. -/
theorem isEqUpTo_of_eq {f g : x ⟶ y} (h : f = g) : IsEqUpTo f g := h ▸ isEqUpTo_refl f

/-- Between the same ends, equality up to equalities of ends is equality. -/
theorem eq_of_isEqUpTo {f g : x ⟶ y} (h : IsEqUpTo f g) : f = g := by
  obtain ⟨h, h', e⟩ := h
  simpa using e

/-- The identities of equal objects are equal. -/
theorem isEqUpTo_id (h : x = y) : IsEqUpTo (𝟙 x) (𝟙 y) := by
  subst h
  exact isEqUpTo_refl _

/-- Morphisms of a discrete category with equal sources are equal. -/
theorem isEqUpTo_discrete {β : Type*} {a b a' b' : Discrete β} {f : a ⟶ b} {g : a' ⟶ b'}
    (h : a = a') : IsEqUpTo f g := by
  obtain rfl := h
  obtain rfl := Discrete.ext (Discrete.eq_of_hom f)
  obtain rfl := Discrete.ext (Discrete.eq_of_hom g)
  exact isEqUpTo_of_eq (Subsingleton.elim f g)

/-- Composites of equal morphisms are equal. -/
theorem isEqUpTo_comp {f : x ⟶ y} {g : y ⟶ z} {f' : x' ⟶ y'} {g' : y' ⟶ z'} (h : IsEqUpTo f f')
    (k : IsEqUpTo g g') : IsEqUpTo (f ≫ g) (f' ≫ g') := by
  obtain ⟨rfl, rfl, rfl⟩ := h
  obtain ⟨_, rfl, rfl⟩ := k
  exact ⟨rfl, rfl, by simp⟩

/-- A composite equals a composite of equal isomorphisms along an equality of objects. -/
theorem isEqUpTo_glue {a b c d : A} {f : x ⟶ y} {g : y ⟶ z} {p : a ≅ b} {q : c ≅ d} {e : b = c}
    (h : IsEqUpTo f p.hom) (k : IsEqUpTo g q.hom) : IsEqUpTo (f ≫ g) (glue e p q).hom := by
  subst e
  simpa using isEqUpTo_comp h k

/-- Isomorphisms that agree are equal up to equalities of their ends. -/
theorem isEqUpTo_of_agree {a b c d : A} {p : a ≅ b} {q : c ≅ d} {e : a = c} {e' : b = d}
    (h : Agree p q e e') : IsEqUpTo p.hom q.hom := by
  subst e e'
  exact ⟨rfl, rfl, by simpa [Agree] using h⟩

/-- An isomorphism composed with equalities of objects is equal to it. -/
theorem isEqUpTo_eqToIso_trans (e : x' = x) (f : x ≅ y) (e' : y = y') :
    IsEqUpTo (eqToIso e ≪≫ f ≪≫ eqToIso e').hom f.hom := ⟨e, e', by simp⟩

/-- Equal functors have equal values at a morphism. -/
theorem isEqUpTo_map {F G : A ⥤ B} (h : F = G) (f : x ⟶ y) : IsEqUpTo (F.map f) (G.map f) := by
  subst h
  exact isEqUpTo_refl _

/-- Identities of equal objects compose. -/
theorem isEqToHom_comp {f : x ⟶ y} {g : y ⟶ z} (h : IsEqToHom f) (k : IsEqToHom g) :
    IsEqToHom (f ≫ g) := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  exact ⟨rfl, by simp⟩

/-- Identities of equal objects commute with equalities of objects. -/
theorem comp_eqToHom_of_isEqToHom {f : x ⟶ y} {g : x' ⟶ y'} (h : IsEqToHom f) (k : IsEqToHom g)
    (e : x = x') (e' : y = y') : f ≫ eqToHom e' = eqToHom e ≫ g := by
  obtain ⟨rfl, rfl⟩ := h
  obtain ⟨rfl, rfl⟩ := k
  simp

/-- Pairs of equal morphisms are equal. -/
theorem isEqUpTo_strictPullback {C : Type*} [Category C] {F : A ⥤ B} {G : C ⥤ B}
    {x y x' y' : StrictPullback F G} {m : x ⟶ y} {m' : x' ⟶ y'} (h₁ : IsEqUpTo m.fst m'.fst)
    (h₂ : IsEqUpTo m.snd m'.snd) : IsEqUpTo m m' := by
  obtain ⟨a, c, e⟩ := x
  obtain ⟨b, d, e'⟩ := y
  obtain ⟨a', c', f⟩ := x'
  obtain ⟨b', d', f'⟩ := y'
  obtain ⟨m, n, w⟩ := m
  obtain ⟨m', n', w'⟩ := m'
  obtain ⟨e₁, e₂, e₃⟩ := h₁
  obtain ⟨g₁, g₂, g₃⟩ := h₂
  dsimp only at e₁ e₂ e₃ g₁ g₂ g₃
  subst e₁ e₂ g₁ g₂
  refine ⟨rfl, rfl, StrictPullback.hom_ext ?_ ?_⟩
  · simpa using e₃
  · simpa using g₃

end

/-- The components of an invertible 2-morphism are natural. -/
theorem naturality_of_isTwoIso {K : ConcreteTwoCategory.{u, v}} {X Y : K.Obj} {f g : X ⟶ Y}
    {φ : ∀ x, Hom.obj f x ≅ Hom.obj g x} (h : IsTwoIso f g φ) {x y : X.carrier} (m : x ⟶ y) :
    f.toFunctor.map m ≫ (φ y).hom = (φ x).hom ≫ g.toFunctor.map m := by
  obtain ⟨a, -, ha⟩ := h
  rw [← ha, ← ha]
  exact a.hom.naturality m

end StatementNotions
