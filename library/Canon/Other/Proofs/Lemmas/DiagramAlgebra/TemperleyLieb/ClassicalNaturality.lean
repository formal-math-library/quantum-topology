import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.ClassicalEquivariance
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.TemperleyLieb.PetalComb

/-!
# Change of scalars for strands at `A = -1`

A homomorphism of complex algebras carries the cups, caps and what is made of them to themselves,
and the closings of petals by forms to the closings by the image forms.

## Main definitions

* `Canon.Intertwines`: two operators agreeing through a homomorphism.
-/

noncomputable section

namespace Canon

open Finset Matrix StrandShift

variable {R R' : Type*} [CommRing R] [Algebra ℂ R] [CommRing R'] [Algebra ℂ R'] (π : R →ₐ[ℂ] R')

/-- The homomorphism carries one operator to the other. -/
def Intertwines (X : StrandOperator R) (Y : StrandOperator R') : Prop :=
  ∀ (φ : (ℕ → Fin 2) → R) (s : ℕ → Fin 2), π (X φ s) = Y (π ∘ φ) s

namespace Intertwines

variable {π} {X X' : StrandOperator R} {Y Y' : StrandOperator R'}

theorem one : Intertwines π 1 1 := fun _ _ => rfl

theorem mul (h : Intertwines π X Y) (h' : Intertwines π X' Y') :
    Intertwines π (X * X') (Y * Y') := fun φ s => by
  rw [Module.End.mul_apply, Module.End.mul_apply, h,
    show π ∘ X' φ = Y' (π ∘ φ) from funext (h' φ)]

theorem add (h : Intertwines π X Y) (h' : Intertwines π X' Y') :
    Intertwines π (X + X') (Y + Y') := fun φ s => by
  simp [LinearMap.add_apply, h φ s, h' φ s]

theorem smul (c : ℂ) (h : Intertwines π X Y) : Intertwines π (c • X) (c • Y) := fun φ s => by
  simp [LinearMap.smul_apply, h φ s]

theorem sh (h : Intertwines π X Y) (i : ℕ) :
    Intertwines π ((classicalStrands R).sh i X) ((classicalStrands R').sh i Y) := fun φ s => by
  rw [classicalStrands_sh_apply, classicalStrands_sh_apply, h]
  rfl

theorem cup : Intertwines π (classicalStrands R).cup (classicalStrands R').cup := fun φ s => by
  rw [classicalStrands_cup_apply, classicalStrands_cup_apply, map_mul]
  generalize s 0 = x
  generalize s 1 = y
  fin_cases x <;> fin_cases y <;> simp [skewForm]

theorem cap : Intertwines π (classicalStrands R).cap (classicalStrands R').cap := fun φ s => by
  simp [classicalStrands_cap_apply, Fin.sum_univ_two, skewForm]

theorem projection (q : ℂˣ) : ∀ n : ℕ, Intertwines π
    ((classicalStrands R).projection q n) ((classicalStrands R').projection q n)
  | 0 => one
  | n + 1 => (projection q n).add
      ((((projection q n).mul ((cup.mul cap).sh _)).mul (projection q n)).smul _)

theorem arcCup : ∀ x : ℕ,
    Intertwines π ((classicalStrands R).arcCup x) ((classicalStrands R').arcCup x)
  | 0 => one
  | x + 1 => (cup.sh x).mul (arcCup x)

theorem comb (q : ℂˣ) {g j : ℕ} (σ : Fin g ⊕ Fin (2 * g - 3) → ℤ) (l : Fin (j + 1)) :
    ∀ t : ℕ, Intertwines π
      ((classicalStrands R).comb q j σ l t) ((classicalStrands R').comb q j σ l t)
  | 0 => projection q j
  | t + 1 => (comb q σ l t).mul
      ((((projection q _).mul ((projection q _).sh _)).mul ((arcCup _).sh _)).mul (projection q _))

theorem formCap (M : Matrix (Fin 2) (Fin 2) R) :
    Intertwines π (formCap M) (formCap (M.map π)) := fun φ s => by
  simp [formCap_apply]

theorem twistedArcs {C : StrandOperator R} {D : StrandOperator R'} (h : Intertwines π C D) :
    ∀ x : ℕ, Intertwines π ((classicalStrands R).twistedArcs C x)
      ((classicalStrands R').twistedArcs D x)
  | 0 => one
  | x + 1 => (twistedArcs h x).mul (h.sh x)

theorem petalClosure {g : ℕ} {C : Fin g → StrandOperator R} {D : Fin g → StrandOperator R'}
    (h : ∀ i, Intertwines π (C i) (D i)) (a : Fin g → ℕ) :
    ∀ n : ℕ, Intertwines π ((classicalStrands R).petalClosure C a n)
      ((classicalStrands R').petalClosure D a n)
  | 0 => one
  | n + 1 => by
    refine (petalClosure h a n).mul ?_
    split_ifs
    · exact (twistedArcs (h _) _).sh _
    · exact one

end Intertwines

end Canon

end
