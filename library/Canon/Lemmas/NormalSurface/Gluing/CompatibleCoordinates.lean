/-
In one tetrahedron the squares and octagon of a surface are all of one type.
-/
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique

/-!
# Compatibility of coordinates

A square separates two opposite edges of its tetrahedron.  A connected set which is disjoint from
it lies on one side, so it cannot meet both edges, but a square of another type and every octagon
does.

## Main results

* `TetrahedralGluing.HasPieceCoordinates.isCompatible`: coordinates with at most one octagon in
  each tetrahedron are compatible.
-/

open Set

namespace NormalSurface

/-- A connected set off a disc which separates `P` does not meet both an edge within `P` and an
edge off `P`. -/
theorem IsDiscSeparating.not_meets_both {P : Finset (Fin 4)} {D E : Set (stdSimplex ℝ (Fin 4))}
    (hD : IsDiscSeparating P D) (hE : IsPreconnected E) (hd : Disjoint E D) {a b c d : Fin 4}
    (hab : a ≠ b) (hcd : c ≠ d) (ha : a ∈ P) (hb : b ∈ P) (hc : c ∉ P) (hd' : d ∉ P) :
    ¬((E ∩ edgeOf a b).Nonempty ∧ (E ∩ edgeOf c d).Nonempty) := by
  obtain ⟨φ, v, hφ, hneg, hpos, rfl⟩ := hD
  rintro ⟨⟨p, hpE, hp⟩, ⟨q, hqE, hq⟩⟩
  have hcont : Continuous fun y => affineValue v (φ.symm y) :=
    (continuous_affineValue v).comp φ.symm.continuous
  have hp' : φ.symm p ∈ edgeOf a b :=
    (hφ.mem_edgeOf_iff a b _).1 (by rwa [φ.apply_symm_apply])
  have hq' : φ.symm q ∈ edgeOf c d :=
    (hφ.mem_edgeOf_iff c d _).1 (by rwa [φ.apply_symm_apply])
  have hpn : affineValue v (φ.symm p) ≤ 0 := by
    rw [eq_edgePoint_of_mem hab hp', affineValue_edgePoint]
    nlinarith [hneg a ha, hneg b hb, coord_nonneg (φ.symm p) a, coord_le_one (φ.symm p) a]
  have hqn : 0 ≤ affineValue v (φ.symm q) := by
    rw [eq_edgePoint_of_mem hcd hq', affineValue_edgePoint]
    nlinarith [hpos c hc, hpos d hd', coord_nonneg (φ.symm q) c, coord_le_one (φ.symm q) c]
  obtain ⟨y, hy, hy0⟩ := hE.intermediate_value hpE hqE hcont.continuousOn ⟨hpn, hqn⟩
  exact Set.disjoint_left.1 hd hy ⟨φ.symm y, hy0, φ.apply_symm_apply y⟩

/-- A square and a piece of another middle type meet. -/
theorem not_disjoint_square_middle {s : Fin 7} {l : Fin 10} (hs : 4 ≤ s.val)
    (hl : IsMiddleType l) (hne : l ≠ s.castLE (by norm_num)) {D E : Set (stdSimplex ℝ (Fin 4))}
    (hD : IsPieceOfType (s.castLE (by norm_num)) D) (hE : IsPieceOfType l E) : ¬Disjoint E D := by
  intro hd
  rw [isPieceOfType_disc] at hD
  obtain ⟨a, b, c, d, hab, hcd, ha, hb, hc, hd', hmeet⟩ := (by decide : ∀ s : Fin 7, 4 ≤ s.val →
    ∃ a b c d : Fin 4, a ≠ b ∧ c ≠ d ∧ a ∈ separatedCorners s ∧ b ∈ separatedCorners s ∧
      c ∉ separatedCorners s ∧ d ∉ separatedCorners s ∧ ∀ r : Fin 7, 4 ≤ r.val → r ≠ s →
        (a ∈ separatedCorners r ↔ b ∉ separatedCorners r) ∧
          (c ∈ separatedCorners r ↔ d ∉ separatedCorners r)) s hs
  refine hD.not_meets_both (isPieceOfType_topology hE).2.2 hd hab hcd ha hb hc hd' ?_
  induction l using Fin.addCases (m := 7) (n := 3) with
  | left r =>
    rw [show Fin.castAdd 3 r = r.castLE (by norm_num) from rfl, isPieceOfType_disc] at hE
    obtain ⟨h1, h2⟩ := hmeet r hl fun e => hne (e ▸ rfl)
    exact ⟨(hE.inter_edgeOf_nonempty_iff hab).2 h1, (hE.inter_edgeOf_nonempty_iff hcd).2 h2⟩
  | right j =>
    rw [isPieceOfType_octagon] at hE
    exact ⟨IsOctagon.inter_edgeOf_nonempty ⟨_, hE⟩ hab,
      IsOctagon.inter_edgeOf_nonempty ⟨_, hE⟩ hcd⟩

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {τ : Type} (g : TetrahedralGluing τ)

/-- Coordinates of a surface with at most one octagon in each tetrahedron are compatible. -/
theorem HasPieceCoordinates.isCompatible {S : Set g.space} {x : τ × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (hoct : ∀ t, ∑ k : Fin 3, x (t, k.natAdd 7) ≤ 1) :
    IsCompatible x := by
  intro t k l hk hl hkl
  by_contra hne
  push Not at hne
  obtain ⟨D, hD, hdisj, -⟩ := h t
  let p : Σ k : Fin 10, Fin (x (t, k)) := ⟨k, ⟨0, Nat.pos_of_ne_zero hne.1⟩⟩
  let q : Σ k : Fin 10, Fin (x (t, k)) := ⟨l, ⟨0, Nat.pos_of_ne_zero hne.2⟩⟩
  have hpq : Disjoint (D p) (D q) := hdisj fun e => hkl (congrArg Sigma.fst e)
  rcases lt_or_ge k.val 7 with hk7 | hk7
  · exact not_disjoint_square_middle (s := ⟨k.val, hk7⟩) hk hl hkl.symm (hD p) (hD q) hpq.symm
  rcases lt_or_ge l.val 7 with hl7 | hl7
  · exact not_disjoint_square_middle (s := ⟨l.val, hl7⟩) hl hk hkl (hD q) (hD p) hpq
  obtain ⟨i, rfl⟩ : ∃ i : Fin 3, i.natAdd 7 = k := ⟨⟨k.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
  obtain ⟨j, rfl⟩ : ∃ j : Fin 3, j.natAdd 7 = l := ⟨⟨l.val - 7, by omega⟩, Fin.ext (by simp; omega)⟩
  have hij : i ≠ j := fun e => hkl (e ▸ rfl)
  have h2 := Finset.sum_le_sum_of_subset (f := fun k : Fin 3 => x (t, k.natAdd 7))
    (Finset.subset_univ {i, j})
  rw [Finset.sum_pair hij] at h2
  have := hoct t
  omega

end TetrahedralGluing
