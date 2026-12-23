import Canon.Braid.LabelledClosure
import Canon.Lemmas.Braid.ExponentSum
import Canon.Soergel.Rouquier
import Canon.Soergel.YifiedHomology

/-!
# The relation of braid words that the tautological operators respect

Two braid words are related when the permutation of one is a single cycle exactly if that of the
other is, and then, for every choice of base points, their y-ified homologies are isomorphic
after the shift of the three gradings that the numbers of strands and the exponent sums determine,
compatibly with the actions of `x`, `y` and `θ` at the base points and with all tautological
operators.

## Main definitions

* `Soergel.IsMarkovShift x y Δa Δj Δb`: the shift between two braid words.
* `Soergel.TautologicalRel k x y`.

## Main results

* `Soergel.IsMarkovShift.symm`, `Soergel.IsMarkovShift.trans`,
  `Soergel.isMarkovShift_stabilisation`.
-/

noncomputable section

namespace Soergel

open BimoduleComplex TwistedAction

/-- The shift of the three gradings between two braid words: with `Dn` and `De` the differences of
the numbers of strands and of the exponent sums, `2 Δj = Dn - De`, `Δa = De - 2 Dn` and
`2 Δb = Dn + De`. -/
def IsMarkovShift {ι : Type} (x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
    (Δa Δj Δb : ℤ) : Prop :=
  let e := fun z : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι) => Multiplicative.toAdd
    (Braid.BraidGroup.exponentSum z.1 (Braid.BraidGroup.mk z.1 (FreeGroup.mk z.2.1)))
  2 * Δj = ((y.1 : ℤ) - x.1) - (e y - e x) ∧ Δa = (e y - e x) - 2 * ((y.1 : ℤ) - x.1) ∧
    2 * Δb = ((y.1 : ℤ) - x.1) + (e y - e x)

theorem IsMarkovShift.symm {ι : Type} {x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)}
    {Δa Δj Δb : ℤ} (h : IsMarkovShift x y Δa Δj Δb) : IsMarkovShift y x (-Δa) (-Δj) (-Δb) := by
  simp only [IsMarkovShift] at h ⊢
  omega

theorem IsMarkovShift.trans {ι : Type}
    {x y z : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)} {Δa Δj Δb Δa' Δj' Δb' : ℤ}
    (h : IsMarkovShift x y Δa Δj Δb) (h' : IsMarkovShift y z Δa' Δj' Δb') :
    IsMarkovShift x z (Δa + Δa') (Δj + Δj') (Δb + Δb') := by
  simp only [IsMarkovShift] at h h' ⊢
  omega

/-- Two words of one braid differ by the trivial shift. -/
theorem isMarkovShift_of_exponentSum_eq {ι : Type} {n : ℕ}
    {w w' : List (Fin (n - 1) × Bool)} (lab lab' : Fin n → ι)
    (h : Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w)) =
      Braid.BraidGroup.exponentSum n (Braid.BraidGroup.mk n (FreeGroup.mk w'))) :
    IsMarkovShift (⟨n, w, lab⟩ : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι))
      ⟨n, w', lab'⟩ 0 0 0 := by
  simp [IsMarkovShift, h]

/-- The shift from a stabilised word to the word. -/
theorem isMarkovShift_stabilisation {ι : Type} {n : ℕ} (w : List (Fin (n - 1) × Bool))
    (i : Fin (n + 1 - 1)) (f : Fin (n - 1) → Fin (n + 1 - 1)) (e : Bool) (lab : Fin n → ι)
    (lab' : Fin (n + 1) → ι) :
    IsMarkovShift (⟨n + 1, (i, e) :: w.map fun x => (f x.1, x.2), lab'⟩ :
        (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) ⟨n, w, lab⟩
      (if e then 1 else 3) (if e then 0 else -1) (if e then -1 else 0) := by
  simp only [IsMarkovShift]
  rw [Braid.BraidGroup.toAdd_exponentSum_mk, Braid.BraidGroup.toAdd_exponentSum_mk]
  simp only [List.countP_cons, List.countP_map, Function.comp_def]
  cases e <;> simp

/-- The relation of braid words described in this file; the labels of the strands play no role,
they are carried along for the induction over labelled Markov moves. -/
def TautologicalRel (k : Type) [CommRing k] {ι : Type}
    (x y : (n : ℕ) × List (Fin (n - 1) × Bool) × (Fin n → ι)) : Prop :=
  let T := rouquierAction k x.1 x.2.1
  let T' := rouquierAction k y.1 y.2.1
  let σ := (Braid.BraidGroup.toPerm x.1 (Braid.BraidGroup.mk x.1 (FreeGroup.mk x.2.1)))⁻¹
  let σ' := (Braid.BraidGroup.toPerm y.1 (Braid.BraidGroup.mk y.1 (FreeGroup.mk y.2.1)))⁻¹
  ((∃ r, ∀ i, σ.SameCycle r i) ↔ ∃ r, ∀ i, σ'.SameCycle r i) ∧
  ∀ (r : Fin x.1) (hσ : ∀ i, σ.SameCycle r i) (r' : Fin y.1) (hσ' : ∀ i, σ'.SameCycle r' i),
    ∃ (Δa Δj Δb : ℤ) (e : T.YifiedHomology ≃ₗ[k] T'.YifiedHomology),
      IsMarkovShift x y Δa Δj Δb ∧
      (∀ a j b : ℤ, (T.homologyPiece a j b).map e.toLinearMap =
        T'.homologyPiece (a + Δa) (j + Δj) (b + Δb)) ∧
      e.toLinearMap ∘ₗ T.xAct r = T'.xAct r' ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T.yAct (Quotient.mk _ r) = T'.yAct (Quotient.mk _ r') ∘ₗ e.toLinearMap ∧
      e.toLinearMap ∘ₗ T.thetaAct r = T'.thetaAct r' ∘ₗ e.toLinearMap ∧
      ∀ l : ℕ, e.toLinearMap ∘ₗ
          T.tautologicalHomology (fun _ => r) (mk_eq_of_forall_sameCycle hσ) l =
        T'.tautologicalHomology (fun _ => r') (mk_eq_of_forall_sameCycle hσ') l ∘ₗ e.toLinearMap

end Soergel
