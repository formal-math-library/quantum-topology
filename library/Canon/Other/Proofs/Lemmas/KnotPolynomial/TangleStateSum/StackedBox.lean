import Canon.Other.Proofs.Lemmas.DiagramAlgebra.PlanarMatching
import Canon.Other.Proofs.Lemmas.Knot.DiagramCode.Contraction
import Canon.Other.Proofs.Lemmas.Knot.GridCable.Basic

/-!
# Circles through two stacked boxes

A picture consists of points `V` outside and a box with bottom and top ends, joined outside by a
step `f` and inside `V` by a step `h`. When the box is filled with a stack of two planar matchings
`D₁`, `D₂`, its circles are those through the composite matching together with the loops of the
stack.
-/

namespace Canon.StackedBox

open Function Sum PlanarMatching

variable {V : Type*} {n m k : ℕ}

/-- The ends of the box and the outside points among the points of the stacked picture. -/
def outerPoint : V ⊕ (Fin n ⊕ Fin k) → V ⊕ (Fin n ⊕ (Fin m ⊕ Fin k)) :=
  Sum.map id PlanarMatching.outer

/-- The pieces of the stacked picture: points are joined by a step `f` outside the middle line, by
a step `h` outside the box and by the arcs of the two matchings. -/
def setoid (f : V ⊕ (Fin n ⊕ Fin k) → V ⊕ (Fin n ⊕ Fin k)) (h : V → V)
    (D₁ : PlanarMatching n m) (D₂ : PlanarMatching m k) :
    Setoid (V ⊕ (Fin n ⊕ (Fin m ⊕ Fin k))) :=
  Relation.EqvGen.setoid fun a b =>
    (∃ x, a = outerPoint x ∧ b = outerPoint (f x)) ∨ (∃ v, a = inl v ∧ b = inl (h v)) ∨
      ∃ u, a = inr u ∧ (b = inr (D₁.lowerStep u) ∨ b = inr (D₂.upperStep u))

variable {f : V ⊕ (Fin n ⊕ Fin k) → V ⊕ (Fin n ⊕ Fin k)} {h : V → V}
  {D₁ : PlanarMatching n m} {D₂ : PlanarMatching m k}

theorem rel_outside (x : V ⊕ (Fin n ⊕ Fin k)) :
    setoid f h D₁ D₂ (outerPoint x) (outerPoint (f x)) :=
  .rel _ _ (.inl ⟨x, rfl, rfl⟩)

theorem rel_pairing (v : V) : setoid f h D₁ D₂ (inl v) (inl (h v)) :=
  .rel _ _ (.inr (.inl ⟨v, rfl, rfl⟩))

theorem rel_stack {u w : Fin n ⊕ (Fin m ⊕ Fin k)} (huw : (stackSetoid D₁ D₂).r u w) :
    setoid f h D₁ D₂ (inr u) (inr w) := by
  have : stackSetoid D₁ D₂ ≤ (setoid f h D₁ D₂).comap inr := by
    refine Setoid.eqvGen_le ?_
    rintro a b (rfl | rfl)
    exacts [.rel _ _ (.inr (.inr ⟨a, rfl, .inl rfl⟩)), .rel _ _ (.inr (.inr ⟨a, rfl, .inr rfl⟩))]
  exact this huw

/-- A relation that holds the three kinds of steps holds the pieces. -/
theorem le_of_steps {S : Setoid (V ⊕ (Fin n ⊕ (Fin m ⊕ Fin k)))}
    (hf : ∀ x, S (outerPoint x) (outerPoint (f x))) (hh : ∀ v, S (inl v) (inl (h v)))
    (hlow : ∀ u, S (inr u) (inr (D₁.lowerStep u))) (hupp : ∀ u, S (inr u) (inr (D₂.upperStep u))) :
    setoid f h D₁ D₂ ≤ S := by
  refine Setoid.eqvGen_le ?_
  rintro a b (⟨x, rfl, rfl⟩ | ⟨v, rfl, rfl⟩ | ⟨u, rfl, rfl | rfl⟩)
  exacts [hf x, hh v, hlow u, hupp u]

/-- The circles through two stacked boxes are those through their composite and the loops of the
stack. -/
theorem card_quotient_eq [Finite V] :
    Nat.card (Quotient (setoid f h D₁ D₂)) =
      Nat.card (Quotient (generatedSetoid f (Sum.map h (D₁.comp D₂).partner))) +
        D₁.loopCount D₂ := by
  classical
  set B := setoid f h D₁ D₂
  set S := generatedSetoid f (Sum.map h (D₁.comp D₂).partner)
  let P := {c : Quotient (stackSetoid D₁ D₂) //
    ∀ x : Fin n ⊕ Fin k, Quotient.mk (stackSetoid D₁ D₂) (outer x) ≠ c}
  have up : S ≤ B.comap outerPoint := by
    refine Setoid.eqvGen_le ?_
    rintro (v | x) b (rfl | rfl)
    · exact rel_outside _
    · exact rel_pairing v
    · exact rel_outside _
    · exact rel_stack ((stackSetoid_outer_iff D₁ D₂ x _).2 (.inr rfl))
  -- where a point of the stack goes
  let G₀ : Fin n ⊕ (Fin m ⊕ Fin k) → Quotient S ⊕ P := fun u =>
    if hu : ∃ x, (stackSetoid D₁ D₂).r u (outer x) then inl (Quotient.mk S (inr hu.choose))
    else inr ⟨Quotient.mk _ u, fun x hx => hu ⟨x, .symm _ _ (Quotient.exact hx)⟩⟩
  have G₀_out : ∀ u x, (stackSetoid D₁ D₂).r u (outer x) →
      G₀ u = inl (Quotient.mk S (inr x)) := by
    intro u x hux
    have hu : ∃ y, (stackSetoid D₁ D₂).r u (outer y) := ⟨x, hux⟩
    simp only [G₀, dif_pos hu]
    refine congrArg inl (Quotient.sound ?_)
    rcases (stackSetoid_outer_iff D₁ D₂ x hu.choose).1
      (.trans _ _ _ (.symm _ _ hux) hu.choose_spec) with e | e
    · rw [e]
    · rw [e]
      exact .symm _ _ (.rel _ _ (.inr rfl))
  have G₀_rel : ∀ u w, (stackSetoid D₁ D₂).r u w → G₀ u = G₀ w := by
    intro u w huw
    by_cases hu : ∃ x, (stackSetoid D₁ D₂).r u (outer x)
    · obtain ⟨x, hx⟩ := hu
      rw [G₀_out u x hx, G₀_out w x (.trans _ _ _ (.symm _ _ huw) hx)]
    · have hw : ¬∃ x, (stackSetoid D₁ D₂).r w (outer x) := fun ⟨x, hx⟩ =>
        hu ⟨x, .trans _ _ _ huw hx⟩
      simp only [G₀, dif_neg hu, dif_neg hw]
      exact congrArg inr (Subtype.ext (Quotient.sound huw))
  let G : V ⊕ (Fin n ⊕ (Fin m ⊕ Fin k)) → Quotient S ⊕ P :=
    Sum.elim (fun v => inl (Quotient.mk S (inl v))) G₀
  have G_outer : ∀ x, G (outerPoint x) = inl (Quotient.mk S x) := by
    rintro (v | x)
    exacts [rfl, G₀_out _ x (.refl _)]
  have G_step : B ≤ Setoid.ker G := le_of_steps
    (fun x => by
      show G _ = G _
      rw [G_outer, G_outer]
      exact congrArg inl (Quotient.sound (.rel _ _ (.inl rfl))))
    (fun v => congrArg inl (Quotient.sound (.rel _ _ (.inr rfl))))
    (fun u => G₀_rel _ _ (.rel _ _ (.inl rfl))) (fun u => G₀_rel _ _ (.rel _ _ (.inr rfl)))
  let e : Quotient B ≃ Quotient S ⊕ P :=
    { toFun := Quotient.lift G fun _ _ hab => G_step hab
      invFun := Sum.elim (Quotient.map' outerPoint fun _ _ hab => up hab)
        fun c => Quotient.map' inr (fun _ _ hab => rel_stack hab) c.1
      left_inv := by
        intro q
        induction q using Quotient.inductionOn with | _ a => ?_
        rcases a with v | u
        · rfl
        · show Sum.elim _ _ (G₀ u) = _
          by_cases hu : ∃ x, (stackSetoid D₁ D₂).r u (outer x)
          · obtain ⟨x, hx⟩ := hu
            rw [G₀_out u x hx]
            exact Quotient.sound (.symm _ _ (rel_stack hx))
          · simp only [G₀, dif_neg hu]
            rfl
      right_inv := by
        rintro (q | ⟨c, hc⟩)
        · induction q using Quotient.inductionOn with | _ x => ?_
          exact G_outer x
        · induction c using Quotient.inductionOn with | _ u => ?_
          exact dif_neg fun ⟨x, hx⟩ => hc x (Quotient.sound (.symm _ _ hx)) }
  rw [Nat.card_congr e, Nat.card_sum]
  rfl

end Canon.StackedBox
