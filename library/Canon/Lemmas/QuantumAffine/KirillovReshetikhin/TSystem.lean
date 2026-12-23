import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.Module
import Canon.Lemmas.QuantumAffine.KirillovReshetikhin.TSystemIdentity
import Canon.Lemmas.QuantumAffine.TensorCharacter
import Canon.Lemmas.QuantumAffine.TrivialModule
import Canon.QuantumGroup.QuantumAffineTSystem

/-!
# The T-system from tensor products

The q-characters of Kirillov–Reshetikhin modules satisfy the T-system, and when tensor products of
type 1 modules exist, so do those of lists, with the products of the q-characters.
-/

namespace QuantumGroup.QuantumAffine

open _root_.QuantumAffine

variable {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I} {q : ℂˣ}

/-- The tensor product of a list exists when binary ones do. -/
theorem exists_isTensorProductList
    (h : ∀ V W : TypeOneModule C q, ∃ T, IsTensorProduct C q V W T) :
    ∀ l : List (TypeOneModule C q), ∃ T, IsTensorProductList C q l T
  | [] => exists_isTrivialModule
  | V :: l => by
    obtain ⟨U, hU⟩ := exists_isTensorProductList h l
    obtain ⟨T, hT⟩ := h V U
    exact ⟨T, U, hU, hT⟩

/-- The q-character of the tensor product of a list is the product of the q-characters. -/
theorem qCharacter_of_isTensorProductList (hC : C.IsFiniteType) (hind : C.IsIndecomposable)
    (hq : ¬ IsOfFinOrder q) :
    ∀ (l : List (TypeOneModule C q)) (T : TypeOneModule C q), IsTensorProductList C q l T →
      qCharacter C q T = (l.map fun V : TypeOneModule C q => qCharacter C q V).prod
  | [], T, h => qCharacter_of_isTrivialModule hq T h
  | V :: l, T, ⟨U, hU, hT⟩ => by
    rw [qCharacter_of_isTensorProduct hC hind hq V U T hT,
      qCharacter_of_isTensorProductList hC hind hq l U hU, List.map_cons, List.prod_cons]

/-- The string character of every Kirillov–Reshetikhin family satisfies the T-system. -/
theorem qCharacter_tSystem (hC : C.IsFiniteType) (hq : ¬ IsOfFinOrder q)
    (W : I → ℕ → ℂˣ → TypeOneModule C q)
    (hW : ∀ i k a, IsKirillovReshetikhin C q (W i k a) i k a) (i : I) {k : ℕ} (hk : 1 ≤ k)
    (a : ℂˣ) {L : List I} (hnd : L.Nodup) (hL : ∀ j, j ∈ L ↔ j ≠ i ∧ C.cartan j i ≠ 0) :
    qCharacter C q (W i k a) * qCharacter C q (W i k (a * q ^ (2 * C.d i))) =
      qCharacter C q (W i (k + 1) a) * qCharacter C q (W i (k - 1) (a * q ^ (2 * C.d i))) +
        ((L.flatMap fun j => (tSystemParameters C q i j k a).map fun p => W j p.1 p.2).map
          fun V : TypeOneModule C q => qCharacter C q V).prod := by
  obtain ⟨p, rfl⟩ : ∃ p, k = p + 1 := ⟨k - 1, by omega⟩
  have h := IsStringCharacter.tSystem (W := fun j n b => qCharacter C q (W j n b)) hC hq
    (fun j n b => isStringCharacter_qCharacter hC hq (hW j n b)) p a hnd hL
  rw [show qPow C q i ^ 2 = q ^ (2 * C.d i) by rw [qPow, ← pow_mul, mul_comm]] at h
  simpa [List.map_flatMap, List.map_map, Function.comp_def] using h

/-- A Kirillov–Reshetikhin module as a type 1 module. -/
theorem exists_typeOneModule_isKirillovReshetikhin (hC : C.IsFiniteType)
    (hq : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1) (i : I) (k : ℕ) (a : ℂˣ) :
    ∃ V : TypeOneModule C q, IsKirillovReshetikhin C q V i k a := by
  obtain ⟨V, _, _, _, _, hV⟩ := exists_isKirillovReshetikhin (C := C) hC hq i k a
  exact ⟨@TypeOneModule.mk I C q V _ _ _ _ hV.1 hV.2.1, hV⟩

end QuantumGroup.QuantumAffine
