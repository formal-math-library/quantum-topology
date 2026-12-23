import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.BoxMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SlotMoves
import Canon.Other.Proofs.Lemmas.FiniteType.YGraph.Universal.SplitRingBox
import Mathlib.Data.List.FinRange

/-!
# Relations between boxes in a closed braid

Modulo the next step two boxes that differ in one leg add up to one with that leg on a ring whose
meridian goes around both strands.

## Main definitions

* `Canon.BraidGroup.bundleRing`: a ring with a meridian around two strands.

## Main results

* `Canon.BraidGroup.boxValue_add`
* `Canon.BraidGroup.boxValue_add_ring_last`
-/

noncomputable section

namespace Canon

namespace BraidGroup

open MonoidAlgebra

variable {m n : ℕ} {φ : Fin m → ℤ} {β : BraidGroup m}

/-- Two boxes that multiply to a third modulo weight two add up. -/
theorem boxValue_add (hF : RespectsWeight) (t₁ t₂ : Fin (n + 1) → Fin 3 → Fin m)
    (he : ∀ i : Fin n, t₁ i.castSucc = t₂ i.castSucc) {x : BraidGroup m}
    (hx : x * (tripleBox (t₁ (Fin.last n) 0) (t₁ (Fin.last n) 1) (t₁ (Fin.last n) 2) *
      tripleBox (t₂ (Fin.last n) 0) (t₂ (Fin.last n) 1) (t₂ (Fin.last n) 2))⁻¹ ∈
        pureSeries m 2) :
    (Submodule.Quotient.mk (classMap m φ (of ℚ _ β * augmentationProd ℚ (List.ofFn
        fun i : Fin n => tripleBox (t₁ i.castSucc 0) (t₁ i.castSucc 1) (t₁ i.castSucc 2)) *
          (of ℚ _ x - 1))) : YGraphQuotient (n + 1)) =
      boxValue φ β t₁ + boxValue φ β t₂ := by
  set l := List.ofFn fun i : Fin n =>
    tripleBox (t₁ i.castSucc 0) (t₁ i.castSucc 1) (t₁ i.castSucc 2) with hl'
  set b₁ := tripleBox (t₁ (Fin.last n) 0) (t₁ (Fin.last n) 1) (t₁ (Fin.last n) 2) with hb₁
  set b₂ := tripleBox (t₂ (Fin.last n) 0) (t₂ (Fin.last n) 1) (t₂ (Fin.last n) 2) with hb₂
  have hl : ∀ y ∈ l, y ∈ pureSeries m 1 := fun y hy => by
    obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
    exact tripleBox_mem _ _ _
  have hlen : l.length = n := List.length_ofFn
  have hexp : ∀ y, augmentationProd ℚ (l ++ [y]) = augmentationProd ℚ l * (of ℚ _ y - 1) :=
    fun y => by simp [augmentationProd]
  have hadd := augmentationProd_mul_sub_mem (R := ℚ) (N := pureSeries m) (l₁ := l) (l₂ := [])
    hl (by simp) (a := b₁) (b := b₂) (tripleBox_mem _ _ _) (tripleBox_mem _ _ _)
  have hcongr := augmentationProd_sub_mem_of_forall₂ (R := ℚ) (N := pureSeries m)
    (pureSeries_antitone m one_le_two) (l := l ++ [x]) (l' := l ++ [b₁ * b₂])
    (List.rel_append (List.forall₂_same.2 fun y hy => ⟨hl y hy, by simp [one_mem]⟩)
      (.cons ⟨mul_mem (tripleBox_mem _ _ _) (tripleBox_mem _ _ _), hx⟩ .nil))
  simp only [List.length_append, List.length_singleton, List.length_nil, hlen, add_zero]
    at hadd hcongr
  have := mk_classMap_eq_zero hF φ β (n := n + 1) (add_mem hadd hcongr)
  rw [mul_add, mul_sub, mul_sub, mul_add, map_add, map_sub, map_sub, map_add,
    Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_sub, Submodule.Quotient.mk_sub, Submodule.Quotient.mk_add,
    sub_add_sub_cancel', sub_eq_zero] at this
  rw [hexp x, ← mul_assoc] at this
  refine this.trans (congrArg₂ (· + ·) ?_ ?_)
  all_goals
    refine congrArg (fun a => Submodule.Quotient.mk (classMap m φ (of ℚ _ β *
      augmentationProd ℚ a))) ?_
    rw [List.ofFn_succ', List.concat_eq_append]
  simp only [hl', hb₂, he]

/-- The braid of a meridian around two strands and of a ring around the meridian. -/
def bundleRing (a₁ a₂ : Fin m) : BraidGroup (m + 2) :=
  ((chosenBand (Fin.castLE (Nat.le_add_right m 2) a₁) (Fin.last m).castSucc *
    chosenBand (Fin.castLE (Nat.le_add_right m 2) a₂) (Fin.last m).castSucc *
      (chosenBand (Fin.last m).castSucc (Fin.last (m + 1)))⁻¹ : pureBraidGroup (m + 2)) :
        BraidGroup (m + 2))

/-- Two boxes on different first legs add up to one on a ring with a meridian around both. -/
theorem boxValue_add_ring_last (hF : RespectsWeight)
    (t : Fin (n + 1) → Fin 3 → Fin m) (ht : ∀ i, Function.Injective (t i)) {a : Fin m}
    (h0 : t (Fin.last n) 0 ≠ a) (h1 : a ≠ t (Fin.last n) 1) (h2 : a ≠ t (Fin.last n) 2) :
    boxValue φ β t +
        boxValue φ β (Function.update t (Fin.last n) (Function.update (t (Fin.last n)) 0 a)) =
      boxValue (Fin.snoc (Fin.snoc φ 0) 0)
        (inclusion (Nat.le_add_right m 2) β * bundleRing (t (Fin.last n) 0) a)
          (Function.update (fun i k => Fin.castLE (Nat.le_add_right m 2) (t i k)) (Fin.last n)
            ![Fin.last (m + 1), Fin.castLE (Nat.le_add_right m 2) (t (Fin.last n) 1),
              Fin.castLE (Nat.le_add_right m 2) (t (Fin.last n) 2)]) := by
  obtain ⟨A, x, x', hA, hx, hx', hcl⟩ := exists_bundleRing h0
    ((ht _).ne (show (0 : Fin 3) ≠ 1 by simp)) ((ht _).ne (show (0 : Fin 3) ≠ 2 by simp)) h1 h2
    ((ht _).ne (show (1 : Fin 3) ≠ 2 by simp))
  rw [← boxValue_ring_aux hF t ht (M := bundleRing (t (Fin.last n) 0) a)
    (MonoidHom.mem_ker.1 (SetLike.coe_mem _)) hA (hcl φ) (x' := x') (by simpa using hx'),
    boxValue_add hF t (Function.update t (Fin.last n) (Function.update (t (Fin.last n)) 0 a))
      (fun i => (Function.update_of_ne (Fin.castSucc_ne_last i) _ _).symm) (x := x)
      (by simpa [Function.update_apply] using hx)]

end BraidGroup

end Canon
