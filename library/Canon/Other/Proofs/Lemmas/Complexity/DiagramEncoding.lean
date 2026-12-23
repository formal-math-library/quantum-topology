import Canon.Other.Proofs.Complexity.DiagramEncoding
import Canon.Other.Proofs.Lemmas.Complexity.ListCode
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Data.Num.Lemmas
import Mathlib.Tactic.Linarith

/-!
# The code of a diagram determines the diagram and measures its size

The codes are injective, and their lengths lie between the number of crossings plus the number of
free circles and a polynomial in both.
-/

namespace Canon

open Complexity Computability

theorem length_encodePosNum (p : PosNum) : (encodePosNum p).length = p.natSize := by
  induction p with
  | one => rfl
  | bit0 p ih => simp [encodePosNum, PosNum.natSize, ih]
  | bit1 p ih => simp [encodePosNum, PosNum.natSize, ih]

/-- The binary code of a natural number has as many bits as the number has binary digits. -/
theorem length_encodeNat (m : ℕ) : (encodeNat m).length = m.size := by
  have h : ∀ n : Num, (encodeNum n).length = n.natSize := by
    intro n
    cases n with
    | zero => rfl
    | pos p => exact length_encodePosNum p
  unfold encodeNat
  rw [h, Num.natSize_to_nat]
  simp

theorem encodeNat_injective : Function.Injective encodeNat := fun a b h => by
  simpa using congrArg decodeNat h

theorem length_unaryEncodeNat (m : ℕ) : (unaryEncodeNat m).length = m :=
  unary_decode_encode_nat m

theorem slotCode_injective {n : ℕ} : Function.Injective (slotCode (n := n)) := by
  intro x y h
  obtain ⟨h₁, h₂⟩ := pairCode_inj.1 h
  exact Prod.ext (Fin.ext (encodeNat_injective h₁)) (Fin.ext (encodeNat_injective h₂))

theorem listCode_length_le {α : Type*} {c : α → List Bool} {l : List α} {B : ℕ}
    (h : ∀ a ∈ l, (c a).length ≤ B) : (listCode c l).length ≤ l.length * (2 * B + 1) := by
  induction l with
  | nil => simp [listCode]
  | cons a l ih =>
    have h₁ := h a (by simp)
    have h₂ := ih fun b hb => h b (by simp [hb])
    simp only [listCode, length_pairCode, List.length_cons, Nat.add_mul, one_mul]
    omega

namespace UnorientedDiagram

theorem length_partnerList (D : UnorientedDiagram) :
    D.partnerList.length = D.numCrossings * 4 := by
  simp [partnerList, List.length_flatMap, List.map_const']

theorem mem_slotList {n : ℕ} (x : Fin n × Fin 4) :
    x ∈ (List.finRange n).flatMap fun c => (List.finRange 4).map fun s => (c, s) := by
  simp

/-- The code of an unoriented diagram determines it. -/
theorem code_injective : Function.Injective code := by
  rintro ⟨n, k, e, he, he'⟩ ⟨n', k', e', hf, hf'⟩ h
  obtain ⟨h₁, h₂⟩ := pairCode_inj.1 h
  have hk : k = k' := unaryEncodeNat_injective h₁
  subst hk
  obtain rfl : n = n' := by
    have key : ∀ {n m : ℕ} (l : List (Fin n × Fin 4)) (l' : List (Fin m × Fin 4)),
        listCode slotCode l = listCode slotCode l' → l.length = l'.length := by
      intro n m l
      induction l with
      | nil =>
        intro l' h
        cases l' with
        | nil => rfl
        | cons b r => exact absurd h.symm (pairCode_ne_nil _ _)
      | cons a r ih =>
        intro l' h
        cases l' with
        | nil => exact absurd h (pairCode_ne_nil _ _)
        | cons b r' => simp [ih r' (pairCode_inj.1 h).2]
    have := key _ _ h₂
    rw [length_partnerList, length_partnerList] at this
    simpa using this
  have h₄ := listCode_injective slotCode_injective h₂
  simp only [partnerList] at h₄
  have h₅ : ∀ x, e x = e' x := fun x => List.map_inj_left.1 h₄ x (mem_slotList x)
  obtain rfl : e = e' := Equiv.ext h₅
  rfl

/-- The length of the code is bounded by a polynomial in crossings and free circles. -/
theorem length_code_le (D : UnorientedDiagram) :
    D.code.length ≤ 2 * D.numFreeCircles + 1 + 4 * D.numCrossings *
      (4 * D.numCrossings.size + 9) := by
  have h : ∀ x ∈ D.partnerList, (slotCode x).length ≤ 2 * D.numCrossings.size + 4 := by
    intro x _
    simp only [slotCode, length_pairCode, length_encodeNat]
    have h₁ : (x.1 : ℕ).size ≤ D.numCrossings.size := Nat.size_le_size x.1.isLt.le
    have h₂ : (x.2 : ℕ).size ≤ 2 := Nat.size_le.2 (by have := x.2.isLt; omega)
    omega
  have := listCode_length_le h
  simp only [code, length_pairCode, length_unaryEncodeNat, length_partnerList] at *
  nlinarith

/-- The code is at least as long as the crossings and free circles are many. -/
theorem add_le_length_code (D : UnorientedDiagram) :
    D.numCrossings + D.numFreeCircles ≤ D.code.length := by
  have := length_le_length_listCode slotCode D.partnerList
  simp only [code, length_pairCode, length_unaryEncodeNat, length_partnerList] at *
  omega

end UnorientedDiagram

namespace LinkDiagram

/-- The code of an oriented diagram determines it. -/
theorem code_injective : Function.Injective code := by
  rintro ⟨U, s, hs⟩ ⟨U', s', hs'⟩ h
  obtain ⟨h₁, h₂⟩ := pairCode_inj.1 h
  obtain rfl : U = U' := UnorientedDiagram.code_injective h₂
  obtain rfl : s = s' := List.ofFn_injective h₁
  rfl

/-- The length of the code is bounded by a polynomial in crossings and free circles. -/
theorem length_code_le (D : LinkDiagram) :
    D.code.length ≤ 2 * D.numFreeCircles + 2 + D.numCrossings *
      (16 * D.numCrossings.size + 38) := by
  have := D.toUnorientedDiagram.length_code_le
  simp only [code, length_pairCode, List.length_ofFn]
  nlinarith

/-- The code is at least as long as the crossings and free circles are many. -/
theorem add_le_length_code (D : LinkDiagram) :
    D.numCrossings + D.numFreeCircles ≤ D.code.length := by
  have := D.toUnorientedDiagram.add_le_length_code
  simp only [code, length_pairCode]
  omega

end LinkDiagram

end Canon
