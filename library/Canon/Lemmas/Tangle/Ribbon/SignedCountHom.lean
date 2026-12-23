/-
Framed tangles exist between all rows of ends with the same signed count.
-/
import Canon.Lemmas.Tangle.Ribbon.SignedCount
import Canon.Tangle.FramedRibbon

/-!
# Between which rows there are framed tangles

A framed tangle keeps the number of upward minus downward ends, and this is the only condition on
the two rows.

## Main definitions and results

* `TangleB.FT.degree`: the number of upward minus downward ends of a row.
* `TangleB.FT.nonempty_hom_iff`: there are framed tangles between rows of the same degree.
-/

open CategoryTheory MonoidalCategory

namespace TangleB.FT

/-- The number of upward minus downward ends of a row. -/
def degree (v : FT) : ℤ :=
  signedCount v

theorem degree_tensor (v w : FT) : degree (v ⊗ w) = degree v + degree w :=
  signedCount_append v w

theorem degree_eq {v w : FT} (f : v ⟶ w) : degree v = degree w :=
  FramedHom.signedCount_eq f

/-- The shortest row of degree `n`. -/
def shortRow : ℤ → FT
  | .ofNat n => of (List.replicate n false)
  | .negSucc n => of (List.replicate (n + 1) true)

/-- A further end changes the shortest row by one end: there are tangles both ways. -/
theorem nonempty_hom_shortRow_cons (s : Bool) (n : ℤ) :
    Nonempty (of [s] ⊗ shortRow n ⟶ shortRow (degree (of [s]) + n)) ∧
      Nonempty (shortRow (degree (of [s]) + n) ⟶ of [s] ⊗ shortRow n) := by
  have key : ∀ (s : Bool) (u : FT), Nonempty (of [s] ⊗ (of [!s] ⊗ u) ⟶ u) ∧
      Nonempty (u ⟶ of [s] ⊗ (of [!s] ⊗ u)) := fun s u =>
    ⟨⟨(α_ _ _ _).inv ≫ (strandPairing' s).evaluation' ▷ u ≫ (λ_ u).hom⟩,
      ⟨(λ_ u).inv ≫ (strandPairing s).coevaluation' ▷ u ≫ (α_ _ _ _).hom⟩⟩
  have h1 : ∀ m : ℕ, (1 : ℤ) + .negSucc (m + 1) = .negSucc m := fun m => by omega
  have h2 : ∀ m : ℕ, (-1 : ℤ) + .negSucc m = .negSucc (m + 1) := fun m => by omega
  have h3 : ∀ m : ℕ, (-1 : ℤ) + .ofNat (m + 1) = .ofNat m := fun m => by
    simp only [Int.ofNat_eq_natCast]; omega
  have h4 : ∀ m : ℕ, (1 : ℤ) + .ofNat m = .ofNat (m + 1) := fun m => by
    simp only [Int.ofNat_eq_natCast]; omega
  cases s
  · rw [show degree (of [false]) = 1 from rfl]
    rcases n with n | _ | n
    · rw [h4]
      exact ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩
    · exact key false (of [])
    · rw [h1]
      exact key false _
  · rw [show degree (of [true]) = -1 from rfl]
    rcases n with (_ | n) | n
    · exact ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩
    · rw [h3]
      exact key true _
    · rw [h2]
      exact ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩

/-- There are tangles both ways between a row and the shortest row of the same degree. -/
theorem nonempty_hom_shortRow : ∀ v : List Bool,
    Nonempty (of v ⟶ shortRow (degree (of v))) ∧ Nonempty (shortRow (degree (of v)) ⟶ of v)
  | [] => ⟨⟨𝟙 _⟩, ⟨𝟙 _⟩⟩
  | s :: v => by
    obtain ⟨⟨f⟩, ⟨g⟩⟩ := nonempty_hom_shortRow v
    obtain ⟨⟨f'⟩, ⟨g'⟩⟩ := nonempty_hom_shortRow_cons s (degree (of v))
    rw [show degree (of (s :: v)) = degree (of [s]) + degree (of v) from
      degree_tensor (of [s]) (of v)]
    exact ⟨⟨(of [s] ◁ f) ≫ f'⟩, ⟨g' ≫ (of [s] ◁ g)⟩⟩

/-- **There is a framed tangle from one row to another exactly when they have the same degree.** -/
theorem nonempty_hom_iff {v w : FT} : Nonempty (v ⟶ w) ↔ degree v = degree w := by
  refine ⟨fun ⟨f⟩ => degree_eq f, fun h => ?_⟩
  obtain ⟨⟨f⟩, -⟩ := nonempty_hom_shortRow v
  obtain ⟨-, ⟨g⟩⟩ := nonempty_hom_shortRow w
  exact ⟨(show v ⟶ shortRow (degree w) from h ▸ f) ≫ g⟩

/-- There is a row of every degree. -/
theorem exists_degree_eq (n : ℤ) : ∃ v : FT, degree v = n := by
  refine ⟨shortRow n, ?_⟩
  cases n <;> simp [shortRow, degree, signedCount, List.count_replicate, Int.negSucc_eq]

end TangleB.FT
