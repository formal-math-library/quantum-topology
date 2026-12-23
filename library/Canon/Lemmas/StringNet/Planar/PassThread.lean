/-
A strand that passes the legs of a vertex and is closed around it.
-/
import Canon.Lemmas.StringNet.Planar.Crossing
import Canon.Lemmas.StringNet.ThreadAppend

/-!
# A strand that passes the legs of a vertex and is closed around it

The strand of `StringNet.crossThread`, closed around the vertex, is that of `StringNet.passThread`,
and the latter depends only on the legs and on the way in which they are passed.

## Main results

* `StringNet.comp_crossThread_close`: the comparison.
* `StringNet.heq_passThread`: two orbits that correspond to each other.
-/

universe v u t t'

namespace StringNet

open CategoryTheory MonoidalCategory Autonomous

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] {ι : Type t}

private theorem close_zero_aux {P Q : C} (ev : P ⊗ Q ⟶ 𝟙_ C) :
    (α_ P (𝟙_ C) Q).inv ≫ ((ρ_ P).hom ≫ (λ_ P).inv) ▷ Q ≫ (α_ (𝟙_ C) P Q).hom ≫
      𝟙_ C ◁ ev ≫ (ρ_ (𝟙_ C)).hom = P ◁ (λ_ Q).hom ≫ ev := by
  rw [← unitors_equal, leftUnitor_naturality]
  monoidal

/-- A strand that passes the legs of a vertex, joined to a strand behind them. -/
theorem crossThread_close {A B P : ι → C} (s : ι → ι) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i)) {Q : C} :
    ∀ (n : ℕ) (i : ι) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C),
      (α_ (P i) (listObj A (List.iterate s i n)) Q).inv ≫ crossThread s T n i ▷ Q ≫
          (α_ _ (P (s^[n] i)) Q).hom ≫ listObj B (List.iterate s i n) ◁ ev ≫ (ρ_ _).hom =
        passThread s T n i ev
  | 0, _, ev => close_zero_aux ev
  | n + 1, i, ev => by
    rw [passThread, ← crossThread_close s T n (s i) ev]
    change (α_ (P i) (A i ⊗ listObj A (List.iterate s (s i) n)) Q).inv ≫
      ((α_ _ _ _).inv ≫ T i ▷ _ ≫ (α_ _ _ _).hom ≫ B i ◁ crossThread s T n (s i) ≫
        (α_ _ _ _).inv) ▷ Q ≫ (α_ (B i ⊗ listObj B (List.iterate s (s i) n)) _ Q).hom ≫
          (B i ⊗ listObj B (List.iterate s (s i) n)) ◁ ev ≫ (ρ_ _).hom = _
    monoidal

/-- A vertex whose legs are passed by a strand that is closed around it. -/
theorem comp_crossThread_close {A B P : ι → C} (s : ι → ι) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i))
    {Q : C} (n : ℕ) (i : ι) (cl : 𝟙_ C ⟶ P i ⊗ Q) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C)
    (ψ : 𝟙_ C ⟶ listObj A (List.iterate s i n)) :
    cl ≫ ((ρ_ _).inv ≫ P i ◁ ψ ≫ crossThread s T n i) ▷ Q ≫ (α_ _ _ _).hom ≫ _ ◁ ev ≫
        (ρ_ _).hom = cl ≫ P i ◁ ((λ_ Q).inv ≫ ψ ▷ Q) ≫ passThread s T n i ev := by
  rw [← crossThread_close]
  monoidal

private theorem heq_step {P A B P' P'' W W' Z Z' Q : C} (hP : P' = P'') (hW : W = W') (hZ : Z = Z')
    {T : P ⊗ A ⟶ B ⊗ P'} {T' : P ⊗ A ⟶ B ⊗ P''} (hT : HEq T T') {t : P' ⊗ (W ⊗ Q) ⟶ Z}
    {t' : P'' ⊗ (W' ⊗ Q) ⟶ Z'} (ht : HEq t t') :
    HEq (P ◁ (α_ A W Q).hom ≫ (α_ P A _).inv ≫ T ▷ (W ⊗ Q) ≫ (α_ B P' _).hom ≫ B ◁ t)
      (P ◁ (α_ A W' Q).hom ≫ (α_ P A _).inv ≫ T' ▷ (W' ⊗ Q) ≫ (α_ B P'' _).hom ≫ B ◁ t') := by
  subst hP hW hZ hT ht
  rfl

/-- Legs that correspond to each other are passed in the same way. -/
theorem heq_passThread {ι' : Type t'} {g : ι' → ι} {s' : ι' → ι'} {s : ι → ι}
    (hs : ∀ x, g (s' x) = s (g x)) {A B P : ι → C}
    (T' : ∀ x, P (g x) ⊗ A (g x) ⟶ B (g x) ⊗ P (g (s' x))) (T : ∀ i, P i ⊗ A i ⟶ B i ⊗ P (s i))
    (hT : ∀ x, HEq (T' x) (T (g x))) {Q : C} : ∀ (n : ℕ) (x : ι') (i : ι) (_ : g x = i)
      (ev' : P (g (s'^[n] x)) ⊗ Q ⟶ 𝟙_ C) (ev : P (s^[n] i) ⊗ Q ⟶ 𝟙_ C) (_ : HEq ev' ev),
      HEq (passThread (A := fun x => A (g x)) (B := fun x => B (g x)) (P := fun x => P (g x)) s' T'
        n x ev') (passThread s T n i ev)
  | 0, x, _, rfl, ev', ev, h => by
    obtain rfl := eq_of_heq h
    rfl
  | n + 1, x, _, rfl, ev', ev, h => by
    have hi (m : ℕ) : g (s'^[m] (s' x)) = s^[m] (s (g x)) := by
      rw [Function.Semiconj.iterate_right (f := g) hs, hs]
    exact heq_step (congrArg P (hs x)) (listObj_iterate_eq s' s n _ _ fun m _ => congrArg A (hi m))
      (listObj_iterate_eq s' s n _ _ fun m _ => congrArg B (hi m)) (hT x)
      (heq_passThread hs T' T hT n (s' x) (s (g x)) (hs x) ev' ev h)

end StringNet
