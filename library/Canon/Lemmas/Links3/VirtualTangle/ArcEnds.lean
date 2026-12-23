/-
The places of a tangle diagram when diagrams are put side by side and when ends are joined.
-/
import Canon.BarNatan.ArcDiagram
import Canon.Diagram.Rational
import Canon.Lemmas.Diagram.Detach

/-!
# The places of a virtual tangle diagram

The places of a virtual tangle diagram are its ends and the darts of its crossings
(`BarNatan.ArcEnd`).  This file numbers the places of two diagrams side by side, and treats the
diagram that is left when its last two ends are joined by an arc.

## Main definitions

* `Published3.Links.juxtaposeEnd`: the places of two diagrams as places of one diagram.
* `Published3.Links.joinIncl`, `Published3.Links.joinProj`: the places other than the last two ends.
-/

namespace Published3

namespace Links

open BarNatan

variable {k : ℕ}

/-- A pairing that an injective map carries to another one is still carried to it after a pair is
cut out. -/
theorem map_detach {α β : Type*} [DecidableEq α] [DecidableEq β] {φ : α → β}
    (hφ : Function.Injective φ) {σ : α → α} {τ : β → β} (h : ∀ x, φ (σ x) = τ (φ x)) (a b x : α) :
    φ (Diagram.detach σ a b x) = Diagram.detach τ (φ a) (φ b) (φ x) := by
  simp only [Diagram.detach, hφ.map_swap, h]

/-- The places of two tangle diagrams, one with `m` crossings and `k` ends and one with `n`
crossings and `l` ends, as the places of a diagram with `m + n` crossings and `k + l` ends: the
crossings and the ends of the first diagram are numbered before those of the second. -/
def juxtaposeEnd (m n k l : ℕ) :
    ArcEnd (Fin m) (fun _ => 4) k ⊕ ArcEnd (Fin n) (fun _ => 4) l ≃
      ArcEnd (Fin (m + n)) (fun _ => 4) (k + l) :=
  (Equiv.sumSumSumComm _ _ _ _).trans (Equiv.sumCongr finSumFinEquiv
    (((Equiv.sumSigmaDistrib fun _ : Fin m ⊕ Fin n => Fin 4).symm).trans
      (finSumFinEquiv.sigmaCongr fun _ => Equiv.refl (Fin 4))))

/-- The places of a diagram with `k + 2` ends other than its last two ends. -/
def joinIncl (n k : ℕ) :
    ArcEnd (Fin n) (fun _ => 4) k → ArcEnd (Fin n) (fun _ => 4) (k + 2) :=
  Sum.map (Fin.castAdd 2) id

/-- Different places have different images under `joinIncl`. -/
theorem joinIncl_injective (n k : ℕ) : Function.Injective (joinIncl n k) :=
  Sum.map_injective.2 ⟨Fin.castAdd_injective _ _, Function.injective_id⟩

/-- The partial inverse of `joinIncl`, undefined at the last two ends. -/
def joinProj (n k : ℕ) :
    ArcEnd (Fin n) (fun _ => 4) (k + 2) → Option (ArcEnd (Fin n) (fun _ => 4) k)
  | Sum.inl p => if h : p.val < k then some (Sum.inl ⟨p.val, h⟩) else none
  | Sum.inr y => some (Sum.inr y)

/-- `joinProj` is a left inverse of `joinIncl`. -/
theorem joinProj_joinIncl (n k : ℕ) (x : ArcEnd (Fin n) (fun _ => 4) k) :
    joinProj n k (joinIncl n k x) = some x := by
  rcases x with p | y
  · simp [joinIncl, joinProj]
  · rfl

/-- After the last two ends are joined, the partner of every other place is such a place. -/
theorem exists_detach_joinIncl {n : ℕ} (A : ArcDiagram (Fin n) (fun _ => 4) (k + 2))
    (x : ArcEnd (Fin n) (fun _ => 4) k) :
    ∃ y, Diagram.detach A.pair (Sum.inl (Fin.natAdd k 0)) (Sum.inl (Fin.natAdd k 1))
      (joinIncl n k x) = joinIncl n k y := by
  have hx : ∀ i : Fin 2, joinIncl n k x ≠ Sum.inl (Fin.natAdd k i) := by
    intro i h
    rcases x with p | y
    · exact (Nat.lt_of_lt_of_le p.isLt (Nat.le_add_right k i)).ne
        (congrArg Fin.val (Sum.inl_injective h))
    · exact Sum.inr_ne_inl h
  have h2 := Diagram.detach_detach A.pair_pair (Sum.inl (Fin.natAdd k 0))
    (Sum.inl (Fin.natAdd k 1)) (joinIncl n k x)
  rcases hy : Diagram.detach A.pair (Sum.inl (Fin.natAdd k 0)) (Sum.inl (Fin.natAdd k 1))
    (joinIncl n k x) with p | y
  · rw [hy] at h2
    induction p using Fin.addCases with
    | left q => exact ⟨Sum.inl q, rfl⟩
    | right i =>
      fin_cases i
      · exact absurd (h2.symm.trans (Diagram.detach_left A.pair_pair A.pair_ne
          (by simp))) (hx 1)
      · exact absurd (h2.symm.trans (Diagram.detach_right A.pair_ne (by simp))) (hx 0)
  · exact ⟨Sum.inr y, rfl⟩

end Links

end Published3
