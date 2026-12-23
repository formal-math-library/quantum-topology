/-
Two labellings of a braid word.
-/
import Canon.Lemmas.FurtherTheory.GraphHQFT.PlainPresentation

/-!
# Two labellings of a braid word

If the strands have the same degrees for two labellings of a braid word, then a strand that has the
same label for both at one end has the same label for both at the other end.

## Main results

* `Supplements.GraphHQFT.getElem?_wordRow_eq_iff`: the labels at the ends of a strand.
-/

open Braid DefectTQFT
open FurtherTheory.GraphHQFT.PlainPresentation (length_wordRow)

universe w'

namespace Supplements.GraphHQFT

variable {G : Type w'} [Group G] {ι : Type} {d : ι → G}

/-- The degree of a strand after a further detour. -/
theorem strandDegree_mul (g : G) (a : G × ι) :
    strandDegree d (g * a.1, a.2) = g * strandDegree d a * g⁻¹ := by
  simp [strandDegree, mul_assoc]

/-- Two labellings of a crossing. -/
theorem getElem?_crossRow_eq_iff : ∀ (i : ℕ) (e : Bool) (r r' : List (G × ι)),
    r.length = r'.length → i + 1 < r.length →
    (crossRow d i e r).map (strandDegree d) = (crossRow d i e r').map (strandDegree d) →
      r.map (strandDegree d) = r'.map (strandDegree d) ∧ ∀ p,
        (crossRow d i e r)[p]? = (crossRow d i e r')[p]? ↔
          r[Equiv.swap i (i + 1) p]? = r'[Equiv.swap i (i + 1) p]?
  | 0, true, a :: b :: r, a' :: b' :: r', _, _, h => by
    simp only [crossRow, List.map_cons, List.cons.injEq, strandDegree_mul] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    rw [h₂, mul_left_inj, mul_right_inj] at h₁
    refine ⟨by simp [h₁, h₂, h₃], fun p => ?_⟩
    rcases p with _ | _ | p
    · simp [crossRow, h₂, Prod.ext_iff]
    · simp [crossRow]
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [crossRow]
  | 0, false, a :: b :: r, a' :: b' :: r', _, _, h => by
    simp only [crossRow, List.map_cons, List.cons.injEq, strandDegree_mul] at h
    obtain ⟨h₁, h₂, h₃⟩ := h
    rw [h₁, mul_left_inj, mul_right_inj] at h₂
    refine ⟨by simp [h₁, h₂, h₃], fun p => ?_⟩
    rcases p with _ | _ | p
    · simp [crossRow]
    · simp [crossRow, h₁, Prod.ext_iff]
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [crossRow]
  | i + 1, e, a :: r, a' :: r', hl, hi, h => by
    simp only [crossRow, List.map_cons, List.cons.injEq] at h
    obtain ⟨h₁, h₂⟩ := getElem?_crossRow_eq_iff i e r r' (by simpa using hl) (by simpa using hi) h.2
    refine ⟨by simp [h.1, h₁], fun p => ?_⟩
    rcases p with _ | p
    · rw [Equiv.swap_apply_of_ne_of_ne (by omega) (by omega)]
      simp [crossRow]
    · have hs : Equiv.swap (i + 1) (i + 1 + 1) (p + 1) = Equiv.swap i (i + 1) p + 1 := by
        simp only [Equiv.swap_apply_def]
        split_ifs <;> omega
      rw [hs]
      simpa [crossRow] using h₂ p
  | _, _, [], _, _, hi, _ => by simp at hi
  | 0, _, [_], _, _, hi, _ => by simp at hi
  | _, _, _ :: _, [], hl, _, _ => by simp at hl
  | 0, _, _ :: _ :: _, [_], hl, _, _ => by simp at hl

/-- **Two labellings of a braid word** for which the strands have the same degrees agree at the top
of a strand if and only if they agree at its bottom. -/
theorem getElem?_wordRow_eq_iff {n : ℕ} : ∀ (w : List (Fin (n - 1) × Bool)) (r r' : List (G × ι)),
    r.length = n → r'.length = n →
    (wordRow d w r).map (strandDegree d) = (wordRow d w r').map (strandDegree d) → ∀ y : Fin n,
      (wordRow d w r)[y.val]? = (wordRow d w r')[y.val]? ↔
        r[(strandPerm w y).val]? = r'[(strandPerm w y).val]?
  | [], _, _, _, _, _, _ => Iff.rfl
  | a :: w, r, r', hr, hr', h, y => by
    have ha : a.1.val + 1 < n := by omega
    have hl : (wordRow d w r).length = n := (length_wordRow w r).trans hr
    have hl' : (wordRow d w r').length = n := (length_wordRow w r').trans hr'
    obtain ⟨h₁, h₂⟩ := getElem?_crossRow_eq_iff a.1 a.2 (wordRow d w r) (wordRow d w r')
      (hl.trans hl'.symm) (by rwa [hl]) h
    have ih := getElem?_wordRow_eq_iff w r r' hr hr' h₁ (BraidGroup.adjSwap n a.1 y)
    rw [strandPerm_cons, Equiv.Perm.mul_apply, ← ih]
    have hs : Equiv.swap a.1.val (a.1.val + 1) y.val = (BraidGroup.adjSwap n a.1 y).val :=
      Fin.val_injective.swap_apply (⟨a.1.val, by omega⟩ : Fin n) ⟨a.1.val + 1, ha⟩ y
    rw [← hs]
    exact h₂ y

end Supplements.GraphHQFT
