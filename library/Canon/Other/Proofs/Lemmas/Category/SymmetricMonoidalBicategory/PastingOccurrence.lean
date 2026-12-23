import Canon.Other.Proofs.Lemmas.Category.SymmetricMonoidalBicategory.ClosedPasting

/-!
# Occurrences of a 2-morphism up to pastings

A 2-morphism is an occurrence of another when each of its closings is, up to pastings, a closing of
the other. Occurrences are kept by whiskering, tensor products with identities and pastings before
and after.

## Main definitions

* `SymmetricMonoidalPresentation.Free.IsOccurrence`.

## Main results

* `SymmetricMonoidalPresentation.Free.IsOccurrence.exists_inContext`: a closed occurrence is
  conjugate to a closing.
-/

namespace Canon.SymmetricMonoidalPresentation.Free

open CategoryTheory Bicategory SymmetricMonoidalBicategoryData SymmetricMonoidalComputad

universe u

variable {P : SymmetricMonoidalPresentation.{u}} {p : GeneratorClass P}

variable (p) in
/-- Every closing of the second 2-morphism is conjugate to one of the first. -/
def IsOccurrence {a₀ b₀ : Free P} {u v : a₀ ⟶ b₀} (η : u ⟶ v) {a b : Free P} {f g : a ⟶ b}
    (x : f ⟶ g) : Prop :=
  ∀ (c : Free P) (h : unit ⟶ tensorObj a c) (k : tensorObj b c ⟶ unit),
    ∃ (c' : Free P) (h' : unit ⟶ tensorObj a₀ c') (k' : tensorObj b₀ c' ⟶ unit),
      IsConjugate p (inContext c h k x) (inContext c' h' k' η)

namespace IsOccurrence

variable {a₀ b₀ : Free P} {u v : a₀ ⟶ b₀} {η : u ⟶ v} {a b : Free P} {f g : a ⟶ b} {x : f ⟶ g}

/-- A 2-morphism occurs in itself. -/
theorem refl (η : u ⟶ v) : IsOccurrence p η η :=
  fun c h k => ⟨c, h, k, .refl _⟩

/-- Conjugates of occurrences are occurrences. -/
theorem of_isConjugate {f' g' : a ⟶ b} {x' : f' ⟶ g'} (e : IsConjugate p x' x)
    (hx : IsOccurrence p η x) : IsOccurrence p η x' := fun c h k =>
  let ⟨c', h', k', e'⟩ := hx c h k
  ⟨c', h', k', (((e.tensor (.refl _)).whiskerRight k).whiskerLeft h).trans e'⟩

/-- An occurrence after a pasting is one. -/
theorem pasting_comp (hx : IsOccurrence p η x) {f' : a ⟶ b} {i : f' ≅ f}
    (hi : IsPastingIso p i) : IsOccurrence p η (i.hom ≫ x) :=
  hx.of_isConjugate ⟨i, Iso.refl g, hi, .refl g, by simp⟩

/-- An occurrence before a pasting is one. -/
theorem comp_pasting (hx : IsOccurrence p η x) {g' : a ⟶ b} {j : g ≅ g'}
    (hj : IsPastingIso p j) : IsOccurrence p η (x ≫ j.hom) :=
  hx.of_isConjugate ⟨Iso.refl f, j.symm, .refl f, hj.symm, by simp⟩

/-- A whiskered occurrence is one. -/
theorem whiskerLeft {c : Free P} (hx : IsOccurrence p η x) (k : c ⟶ a) :
    IsOccurrence p η (k ◁ x) := fun w s t =>
  let ⟨c', h', k', e⟩ := hx w (s ≫ tensorHom k (𝟙 w)) t
  ⟨c', h', k', (IsConjugate.inContext_whiskerLeft k x w s t).trans e⟩

/-- A whiskered occurrence is one. -/
theorem whiskerRight {c : Free P} (hx : IsOccurrence p η x) (k : b ⟶ c) :
    IsOccurrence p η (x ▷ k) := fun w s t =>
  let ⟨c', h', k', e⟩ := hx w s (tensorHom k (𝟙 w) ≫ t)
  ⟨c', h', k', (IsConjugate.inContext_whiskerRight x k w s t).trans e⟩

/-- An occurrence beside an identity is one. -/
theorem tensor_id_obj (hx : IsOccurrence p η x) (y : Free P) :
    IsOccurrence p η (tensorHom₂ x (𝟙 (𝟙 y))) := fun w s t =>
  let ⟨c', h', k', e⟩ := hx _ (s ≫ (associator a y w).hom) ((associator b y w).inv ≫ t)
  ⟨c', h', k', (IsConjugate.inContext_tensor_id_obj x y w s t).trans e⟩

/-- An occurrence beside a 1-morphism is one. -/
theorem tensor_id {c d : Free P} (hx : IsOccurrence p η x) (k : c ⟶ d) :
    IsOccurrence p η (tensorHom₂ x (𝟙 k)) :=
  ((hx.tensor_id_obj c).whiskerRight _).of_isConjugate (IsConjugate.tensor_id x k)

/-- An occurrence in the second factor is one. -/
theorem id_tensor {c d : Free P} (hx : IsOccurrence p η x) (k : c ⟶ d) :
    IsOccurrence p η (tensorHom₂ (𝟙 k) x) :=
  (((hx.tensor_id k).whiskerLeft _).whiskerRight _).of_isConjugate (IsConjugate.id_tensor k x)

/-- A closed occurrence is conjugate to a closing. -/
theorem exists_inContext {f g : (unit : Free P) ⟶ unit} {x : f ⟶ g} (hx : IsOccurrence p η x) :
    ∃ (c : Free P) (h : unit ⟶ tensorObj a₀ c) (k : tensorObj b₀ c ⟶ unit),
      IsConjugate p x (inContext c h k η) := by
  obtain ⟨s, t, e⟩ := IsConjugate.closed_inContext (p := p) x
  obtain ⟨c, h, k, e'⟩ := hx unit s t
  exact ⟨c, h, k, e.trans e'⟩

end IsOccurrence

end Canon.SymmetricMonoidalPresentation.Free
