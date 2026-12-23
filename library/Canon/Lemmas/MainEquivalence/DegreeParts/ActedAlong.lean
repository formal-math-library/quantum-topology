import Canon.Lemmas.MainEquivalence.DegreeParts.UniversalInvariants

/-!
# Actions along a homomorphism

A homomorphism `f : H' → H` carries actions of `H` on objects to actions of `H'`.  If it is
surjective, then both groups have the same invariant arrows, and the same universal ones.

Original citation: Mac Lane, Categories for the Working Mathematician.
See more: Shinder, Group actions on categories and Elagin's theorem revisited, arXiv:1706.01714,
2.1 and 2.4.

## Main definition

* `SatakeTheory.MainEquivalence.ActedObject.comap`: the action along a homomorphism.

## Main result

* `SatakeTheory.MainEquivalence.isUniversalInvariant_comap`
-/

open CategoryTheory

namespace SatakeTheory.MainEquivalence

section

variable {C H H' : Type*} [Category* C] [Group H] [Group H'] {P : H → C ⥤ C}
  {hP : ∀ σ τ, P τ ⋙ P σ = P (σ * τ)}

/-- **The action along a homomorphism.** -/
def ActedObject.comap (c : ActedObject P hP) (f : H' →* H) :
    ActedObject (fun σ => P (f σ)) fun σ τ => (hP _ _).trans (congrArg P (f.map_mul σ τ).symm) where
  obj := c.obj
  move σ := c.move (f σ)
  move_mul σ τ := by
    have (ρ) (h : f σ * f τ = ρ) : (c.move ρ).hom = (c.move (f σ)).hom ≫
        restrictArrow (P (f σ)) ((hP _ _).trans (congrArg P h)) (c.move (f τ)).hom := by
      subst h
      exact c.move_mul _ _
    exact this _ (f.map_mul σ τ).symm

end

variable {B I : Type*} [Category* B] {C : I → Type*} [∀ i, Category* (C i)] {H H' : I → Type*}
  [∀ i, Group (H i)] [∀ i, Group (H' i)] {P : ∀ i, H i → C i ⥤ C i}
  {hP : ∀ i σ τ, P i τ ⋙ P i σ = P i (σ * τ)}

/-- **Surjective homomorphisms keep universal invariant arrows.** -/
theorem isUniversalInvariant_comap (c : ∀ i, ActedObject (P i) (hP i)) {f : ∀ i, H' i →* H i}
    (hf : ∀ i, Function.Surjective (f i)) {s : ∀ i, B ⥤ C i} (hs : ∀ i σ, s i ⋙ P i σ = s i)
    {X : B} {t : ∀ i, (c i).obj ⟶ (s i).obj X} :
    IsUniversalInvariant (fun i => ((c i).comap (f i)).onArrows fun σ => hs i (f i σ)) t ↔
      IsUniversalInvariant (fun i => (c i).onArrows (hs i)) t := by
  have h {R : B} (x : ∀ i, (c i).obj ⟶ (s i).obj R) :
      (∀ i, (((c i).comap (f i)).onArrows fun σ => hs i (f i σ)).IsInvariant (x i)) ↔
        ∀ i, ((c i).onArrows (hs i)).IsInvariant (x i) :=
    forall_congr' fun i => ((hf i).forall (p := fun σ =>
      ((c i).onArrows (hs i)).act σ (x i) = x i)).symm
  exact and_congr (h t) (forall_congr' fun R => forall_congr' fun x => imp_congr_left (h x))

end SatakeTheory.MainEquivalence
