/-
The curves of a least surface cross every edge once at most.
-/
import Canon.Lemmas.NormalSurfaces.Knottedness.DeletePair
import Canon.Lemmas.NormalSurfaces.Knottedness.Least

/-!
# Edges are crossed once by a curve

A curve on the sphere of a cell that crosses an edge twice has, by parity, two neighbouring points
there or encloses another such curve. Deleting neighbours lowers the rank, so in a least surface
no curve crosses an edge twice.

## Main results

* `PatternedComplex.Pattern.exists_neighbours_sameCurve`.
* `PatternedComplex.Pattern.IsLeastSurface.eq_of_sameCurve`: the curves cross an edge once.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex

open Equiv Function StateCircles

variable {C : PatternedComplex}

namespace Pattern

variable {P : C.Pattern}

/-- **A curve crossing an edge twice** leaves neighbouring points of some curve there. -/
theorem exists_neighbours_sameCurve (hC : C.IsSpherical) {d : Fin C.size} {i j : Fin (P.count d)}
    (hij : i < j) (hsame : P.SameCurve ⟨d, i⟩ ⟨d, j⟩) :
    ∃ k l : Fin (P.count d), l.1 = k.1 + 1 ∧ P.SameCurve ⟨d, k⟩ ⟨d, l⟩ := by
  induction hn : j.1 - i.1 using Nat.strong_induction_on generalizing i j with
  | _ n ih =>
    subst hn
    have hij' : i.1 < j.1 := hij
    rcases (Nat.succ_le_of_lt hij').eq_or_lt with h | h
    · exact ⟨i, j, h.symm, hsame⟩
    let k : Fin (P.count d) := ⟨i.1 + 1, by omega⟩
    by_cases hik : P.SameCurve ⟨d, i⟩ ⟨d, k⟩
    · exact ⟨i, k, rfl, hik⟩
    by_cases hno : ∃ m : Fin (P.count d), k.1 < m.1 ∧ m.1 < j.1 ∧ P.SameCurve ⟨d, k⟩ ⟨d, m⟩
    · obtain ⟨m, hkm, hmj, hs⟩ := hno
      exact ih (m.1 - k.1) (by simp only [k]; omega) hkm hs rfl
    exfalso
    let S := P.SameCurve ⟨d, k⟩
    have harc : ∀ x, S (P.arc x) ↔ S x := fun x =>
      ⟨fun e => e.trans (P.sameCurve_arc x).symm, fun e => e.trans (P.sameCurve_arc x)⟩
    have hflip : ∀ x, S (P.flipPoint x) ↔ S x := fun x =>
      ⟨fun e => e.trans (P.sameCurve_flipPoint x).symm, fun e => e.trans (P.sameCurve_flipPoint x)⟩
    obtain ⟨ℓ, hℓ⟩ := exists_isSideLabel hC harc hflip
    have hSi : ¬ S ⟨d, i⟩ := fun e => hik e.symm
    have hgap : ∀ m : ℕ, ∀ hm : m + 1 < P.count d,
        P.gapBefore (⟨d, ⟨m + 1, hm⟩⟩ : Point P.count) =
          Point.place (⟨d, ⟨m, by omega⟩⟩ : Point P.count) := fun m hm => Place.ext_val rfl rfl
    have hwalk : ∀ m : ℕ, ∀ hm : m < P.count d, k.1 ≤ m → m ≤ j.1 →
        ℓ (Point.place (⟨d, ⟨m, hm⟩⟩ : Point P.count)) =
          ℓ (Point.place (⟨d, i⟩ : Point P.count)) + 1 := by
      intro m
      induction m with
      | zero => intro hm hk; exact absurd hk (by simp [k])
      | succ m ihm =>
        intro hm hk hj
        rcases hk.eq_or_lt with e | e
        · have hk' : (⟨d, ⟨m + 1, hm⟩⟩ : Point P.count) = ⟨d, k⟩ := Point.ext_val rfl e.symm
          rw [hℓ.cross _ (hk' ▸ SameCurve.refl _), hgap]
          refine congrArg (fun x => ℓ x + 1) (congrArg Point.place ?_)
          exact Point.ext_val rfl (show m = i.1 by have e' : i.1 + 1 = m + 1 := e; omega)
        · have hS : ¬ S ⟨d, ⟨m + 1, hm⟩⟩ := fun hs => by
            rcases hj.eq_or_lt with e' | e'
            · refine hSi ?_
              have : (⟨d, ⟨m + 1, hm⟩⟩ : Point P.count) = ⟨d, j⟩ := Point.ext_val rfl e'
              rw [this] at hs
              exact hs.trans hsame.symm
            · exact hno ⟨⟨m + 1, hm⟩, e, e', hs⟩
          rw [hℓ.pass _ hS, hgap]
          exact ihm (by omega) (by omega) (by omega)
    have e := hℓ.eq_of_sameCurve harc hflip hSi hsame
    rw [hwalk j.1 j.2 (by simp only [k]; omega) le_rfl] at e
    exact one_ne_zero (add_eq_left.1 e)

/-- Fewer points make no more crossings. -/
theorem crossings_le_of_count_le {Q : C.Pattern} (h : ∀ d, Q.count d ≤ P.count d) :
    Q.crossings ≤ P.crossings :=
  Nat.div_le_div_right (Finset.sum_le_sum fun d _ => h d)

/-- **The curves of a least surface cross an edge once at most.** -/
theorem IsLeastSurface.eq_of_sameCurve (h : P.IsLeastSurface) (hC : C.IsSpherical)
    {d : Fin C.size} {i j : Fin (P.count d)} (hs : P.SameCurve ⟨d, i⟩ ⟨d, j⟩) : i = j := by
  classical
  by_contra hne
  obtain ⟨k, l, hkl, hs'⟩ : ∃ k l : Fin (P.count d),
      l.1 = k.1 + 1 ∧ P.SameCurve ⟨d, k⟩ ⟨d, l⟩ := by
    rcases lt_or_gt_of_ne hne with hlt | hlt
    · exact exists_neighbours_sameCurve hC hlt hs
    · exact exists_neighbours_sameCurve hC hlt hs.symm
  obtain ⟨s, hs₁, hn⟩ := h.1
  obtain ⟨Q, t, ht, hsig, hdef, hcount⟩ := exists_deletePair hC hs₁ (p := ⟨d, k⟩) (q := ⟨d, l⟩)
    rfl hkl hs'
  have hle : ∀ e, Q.count e ≤ P.count e := fun e => by
    rw [hcount]
    split_ifs <;> omega
  have hcr := crossings_le_of_count_le hle
  refine h.false_of_rank_lt ht (hsig ▸ hn) (rank_lt_of_count_le ?_ hle ⟨d, ?_⟩)
  · unfold cost
    omega
  · rw [hcount, if_pos (Setoid.refl' _ d)]
    have := k.2
    omega

end Pattern

end NormalSurfaces.Knottedness.PatternedComplex
