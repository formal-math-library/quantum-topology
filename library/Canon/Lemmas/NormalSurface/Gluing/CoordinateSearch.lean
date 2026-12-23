/-
The computable list of the piece coordinates of a given weight.
-/
import Canon.Lemmas.NormalSurface.Gluing.CoordinateEquations
import Canon.Lemmas.NormalSurface.Gluing.CellStructure
import Canon.Lemmas.NormalSurface.Gluing.CoordinatesUnique
import Canon.Lemmas.NormalSurface.Gluing.EdgeSearch
import Canon.Lemmas.NormalSurface.Gluing.NoReversedEdge
import Canon.Lemmas.NormalSurface.Gluing.PieceTypes
import Canon.Lemmas.NormalSurface.Gluing.WeightPieces

/-!
# The list of coordinates of almost normal surfaces

A square keeps its two pairs of corners on different sides, and every other square and every
octagon has points on the edges of both pairs, so disjoint pieces of a tetrahedron have at most one
kind of square or octagon.  Hence the coordinates of an octagonal almost normal surface of weight
`w` are among finitely many lists, found by a computable search from the list of the gluing.

## Main definitions and results

* `NormalSurface.coordinateSearch`: the search; `NormalSurface.computable_coordinateSearch`.
* `TetrahedralGluing.IsAdmissibleCoordinates`: the conditions searched for, with
  `TetrahedralGluing.mem_coordinateSearch_iff`.
* `TetrahedralGluing.IsOctagonalAlmostNormalSurface.exists_mem_coordinateSearch`: the search finds
  the coordinates of every surface.
-/

open Set

namespace NormalSurface

/-- A connected set with points on the edge of two corners on the one side of a disc and on the
edge of two corners on the other side meets the disc. -/
theorem IsDiscSeparating.not_disjoint {P : Finset (Fin 4)} {D D' : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) (hconn : IsPreconnected D') {a b c d : Fin 4} (ha : a ∈ P)
    (hb : b ∈ P) (hc : c ∉ P) (hd : d ∉ P) (hab : (D' ∩ edgeOf a b).Nonempty)
    (hcd : (D' ∩ edgeOf c d).Nonempty) : ¬ Disjoint D D' := by
  obtain ⟨φ, w, hφ, hneg, hpos, rfl⟩ := h
  obtain ⟨y, hy, hye⟩ := hab
  obtain ⟨z, hz, hze⟩ := hcd
  let f : stdSimplex ℝ (Fin 4) → ℝ := fun u => affineValue w (φ.symm u)
  have hf : Continuous f := (continuous_finsetSum _ fun i _ => continuous_const.mul
    ((continuous_apply i).comp continuous_subtype_val)).comp φ.symm.continuous
  have hzero : ∀ u : stdSimplex ℝ (Fin 4), ∀ i, (u : Fin 4 → ℝ) i = 0 →
      (φ.symm u : Fin 4 → ℝ) i = 0 := fun u i hu =>
    (hφ (φ.symm u) i).1 (by rwa [φ.apply_symm_apply])
  have hsum : ∀ u : stdSimplex ℝ (Fin 4), ∑ i, (u : Fin 4 → ℝ) i = 1 := fun u => u.2.2
  have hfy : f y < 0 := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum]; norm_num : ∑ i, (φ.symm y : Fin 4 → ℝ) i ≠ 0)
    refine Finset.sum_neg' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = a ∨ j = b
      · exact mul_nonpos_of_nonpos_of_nonneg
          (hneg j (by rcases hj with rfl | rfl <;> assumption)).le
          ((φ.symm y).2.1 j)
      · push Not at hj
        rw [hzero y j (hye j hj.1 hj.2), mul_zero]
    · by_cases hj : i = a ∨ i = b
      · exact mul_neg_of_neg_of_pos (hneg i (by rcases hj with rfl | rfl <;> assumption))
          (((φ.symm y).2.1 i).lt_of_ne' hi)
      · push Not at hj
        exact absurd (hzero y i (hye i hj.1 hj.2)) hi
  have hfz : 0 < f z := by
    obtain ⟨i, -, hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero
      (by rw [hsum]; norm_num : ∑ i, (φ.symm z : Fin 4 → ℝ) i ≠ 0)
    refine Finset.sum_pos' (fun j _ => ?_) ⟨i, Finset.mem_univ i, ?_⟩
    · by_cases hj : j = c ∨ j = d
      · exact mul_nonneg (hpos j (by rcases hj with rfl | rfl <;> assumption)).le
          ((φ.symm z).2.1 j)
      · push Not at hj
        rw [hzero z j (hze j hj.1 hj.2), mul_zero]
    · by_cases hj : i = c ∨ i = d
      · exact mul_pos (hpos i (by rcases hj with rfl | rfl <;> assumption))
          (((φ.symm z).2.1 i).lt_of_ne' hi)
      · push Not at hj
        exact absurd (hzero z i (hze i hj.1 hj.2)) hi
  obtain ⟨u, hu, hu0⟩ := hconn.intermediate_value hy hz hf.continuousOn ⟨hfy.le, hfz.le⟩
  exact Set.not_disjoint_iff.2 ⟨u, ⟨φ.symm u, hu0, φ.apply_symm_apply u⟩, hu⟩

/-- A square and a piece of another square or octagon type are not disjoint. -/
theorem not_disjoint_pieces {i j : Fin 10} (hi : 4 ≤ i.val) (hi' : i.val < 7) (hj : 4 ≤ j.val)
    (hij : i ≠ j) {D D' : Set (stdSimplex ℝ (Fin 4))} (hD : IsPieceOfType i D)
    (hD' : IsPieceOfType j D') : ¬ Disjoint D D' := by
  obtain ⟨k, rfl⟩ : ∃ k : Fin 7, i = k.castLE (by norm_num) := ⟨⟨i, hi'⟩, rfl⟩
  rw [isPieceOfType_disc] at hD
  obtain ⟨a, b, c, d, ha, hb, hc, hd, hab, hcd, n1, n2⟩ :=
    (by decide : ∀ (k : Fin 7) (j : Fin 10), 4 ≤ k.val → 4 ≤ j.val →
      Fin.castLE (m := 10) (Nat.le.intro rfl : 7 ≤ 7 + 3) k ≠ j → ∃ a b c d : Fin 4,
          a ∈ separatedCorners k ∧
        b ∈ separatedCorners k ∧ c ∉ separatedCorners k ∧ d ∉ separatedCorners k ∧ a ≠ b ∧ c ≠ d ∧
          0 < arcNumber j c a + arcNumber j c b ∧ 0 < arcNumber j a c + arcNumber j a d)
      k j hi hj hij
  refine hD.not_disjoint (isPieceOfType_topology hD').2.2 ha hb hc hd ?_ ?_ <;>
    rw [← encard_pos]
  · rw [encard_inter_edgeOf hD' (a := c) (fun e => hc (e.symm ▸ ha))
      (fun e => hc (e.symm ▸ hb)) hab]
    exact_mod_cast n1
  · rw [encard_inter_edgeOf hD' (a := a) (b := c) (c := d) (fun e => hc (e ▸ ha))
      (fun e => hd (e ▸ ha)) hcd]
    exact_mod_cast n2

/-- The lists that can be the coordinates of an octagonal almost normal surface of weight `w`. -/
def coordinateSearch (p : List ℕ × ℕ) : List (List ℕ) :=
  (boxList (10 * p.1.headI) (24 * p.2)).filter fun l =>
    isMatchingList p.1 l && (isOctagonalList p.1 l && (doubleWeightList p.1 l == 2 * p.2))

/-- The search is computable. -/
theorem computable_coordinateSearch : Computable coordinateSearch := by
  have hc : Primrec fun q : (List ℕ × ℕ) × List ℕ => q.1.1 := Primrec.fst.comp Primrec.fst
  have hl : Primrec fun q : (List ℕ × ℕ) × List ℕ => q.2 := Primrec.snd
  have hw : Primrec fun q : (List ℕ × ℕ) × List ℕ => 2 * q.1.2 :=
    Primrec.nat_mul.comp (Primrec.const 2) (Primrec.snd.comp Primrec.fst)
  have hp : Primrec fun q : (List ℕ × ℕ) × List ℕ =>
      bif isMatchingList q.1.1 q.2 && (isOctagonalList q.1.1 q.2 &&
        (doubleWeightList q.1.1 q.2 == 2 * q.1.2)) then some q.2 else none :=
    Primrec.cond (Primrec.and.comp (primrec_isMatchingList.comp hc hl)
      (Primrec.and.comp (primrec_isOctagonalList.comp hc hl)
        (Primrec.beq.comp (primrec_doubleWeightList.comp hc hl) hw)))
      (Primrec.option_some.comp hl) (Primrec.const none)
  refine (Primrec.listFilterMap (primrec_boxList.comp
    (Primrec.nat_mul.comp (Primrec.const 10) (Primrec.list_headI.comp Primrec.fst))
    (Primrec.nat_mul.comp (Primrec.const 24) Primrec.snd)) hp.to₂).to_comp.of_eq fun p => ?_
  rw [coordinateSearch, ← List.filterMap_eq_filter]
  exact List.filterMap_congr fun l _ => by simp [Option.guard, Bool.cond_eq_ite]

end NormalSurface

namespace TetrahedralGluing

open NormalSurface

variable {n : ℕ} (g : TetrahedralGluing (Fin n))

/-- The coordinates solve the matching equations, have one octagon in all and one kind of square
or octagon at most in each tetrahedron, are at most `24 * w`, and give twice the weight `2 * w`. -/
def IsAdmissibleCoordinates (w : ℕ) (x : Fin n × Fin 10 → ℕ) : Prop :=
  SolvesAll g.matchingEquations x ∧ ∑ t, (x (t, 7) + x (t, 8) + x (t, 9)) = 1 ∧
    IsCompatible x ∧
      (∀ t k, x (t, k) ≤ 24 * w) ∧ doubleWeightList g.numberList (coordinateList x) = 2 * w

/-- The search lists exactly the admissible coordinates. -/
theorem mem_coordinateSearch_iff (w : ℕ) (l : List ℕ) :
    l ∈ coordinateSearch (g.numberList, w) ↔
      ∃ x, coordinateList x = l ∧ g.IsAdmissibleCoordinates w x := by
  simp only [coordinateSearch, List.mem_filter, mem_boxList, headI_numberList, Bool.and_eq_true,
    beq_iff_eq]
  constructor
  · rintro ⟨⟨hlen, hle⟩, h1, h2, h3⟩
    obtain ⟨x, rfl⟩ := exists_coordinateList_eq hlen
    rw [g.isMatchingList_iff] at h1
    rw [g.isOctagonalList_iff] at h2
    refine ⟨x, rfl, h1, h2.1, h2.2, fun t k => hle _ ?_, h3⟩
    exact List.mem_flatMap.2 ⟨t, List.mem_finRange t, List.mem_ofFn.2 ⟨k, rfl⟩⟩
  · rintro ⟨x, rfl, h1, h2, h3, h4, h5⟩
    refine ⟨⟨length_coordinateList x, ?_⟩, (g.isMatchingList_iff x).2 h1,
      (g.isOctagonalList_iff x).2 ⟨h2, h3⟩, h5⟩
    intro v hv
    simp only [coordinateList, List.mem_flatMap, List.mem_ofFn] at hv
    obtain ⟨t, -, k, rfl⟩ := hv
    exact h4 t k

/-- Disjoint pieces with a single octagon have one kind of square or octagon in each
tetrahedron. -/
theorem HasPieceCoordinates.isCompatible_of_octagon {S : Set g.space} {x : Fin n × Fin 10 → ℕ}
    (h : g.HasPieceCoordinates S x) (hoct : ∑ t, (x (t, 7) + x (t, 8) + x (t, 9)) = 1) :
    IsCompatible x := by
  intro t i j (hi : 4 ≤ i.val) (hj : 4 ≤ j.val) hij
  by_contra hne
  push Not at hne
  obtain ⟨D, hD, hdisj, -⟩ := h t
  have key : ∀ i j : Fin 10, 4 ≤ i.val → i.val < 7 → 4 ≤ j.val → i ≠ j → x (t, i) ≠ 0 →
      x (t, j) ≠ 0 → False := fun i j hi hi' hj hij h₁ h₂ =>
    not_disjoint_pieces hi hi' hj hij (hD ⟨i, ⟨0, Nat.pos_of_ne_zero h₁⟩⟩)
      (hD ⟨j, ⟨0, Nat.pos_of_ne_zero h₂⟩⟩) (hdisj fun e => hij (congrArg Sigma.fst e))
  rcases lt_or_ge i.val 7 with hi' | hi'
  · exact key i j hi hi' hj hij hne.1 hne.2
  rcases lt_or_ge j.val 7 with hj' | hj'
  · exact key j i hj hj' hi hij.symm hne.2 hne.1
  have hle : x (t, 7) + x (t, 8) + x (t, 9) ≤ 1 :=
    (Finset.single_le_sum (f := fun t => x (t, 7) + x (t, 8) + x (t, 9))
      (fun _ _ => Nat.zero_le _) (Finset.mem_univ t)).trans hoct.le
  obtain ⟨hi7, hj7⟩ : (i = 7 ∨ i = 8 ∨ i = 9) ∧ (j = 7 ∨ j = 8 ∨ j = 9) := by
    simp only [Fin.ext_iff]
    omega
  rcases hi7 with rfl | rfl | rfl <;> rcases hj7 with rfl | rfl | rfl <;>
    first | exact hij rfl | omega

/-- **The search finds every octagonal almost normal surface of the weight.** -/
theorem IsOctagonalAlmostNormalSurface.exists_mem_coordinateSearch {S : Set g.space}
    (hS : g.IsOctagonalAlmostNormalSurface S) (hM : TopManifold.IsClosedManifold 3 g.space)
    {w : ℕ} (hw : g.surfaceWeight S = w) :
    ∃ x, coordinateList x ∈ coordinateSearch (g.numberList, w) ∧ g.HasPieceCoordinates S x := by
  obtain ⟨x, hx, hoct'⟩ := IsOctagonalAlmostNormalSurface.exists_hasPieceCoordinates g hS
  have hoct : ∑ t, (x (t, 7) + x (t, 8) + x (t, 9)) = 1 := by
    simp only [Fin.sum_univ_three] at hoct'
    exact hoct'
  refine ⟨x, (g.mem_coordinateSearch_iff w _).2 ⟨x, rfl, g.solvesAll_of_hasPieceCoordinates hx,
    hoct, hx.isCompatible_of_octagon g hoct, fun t k => ?_, ?_⟩, hx⟩
  · have := hx.apply_le g t k
    rw [hw] at this
    exact_mod_cast this
  · have := hx.two_mul_surfaceWeight_eq_list g (g.hasNoReversedEdge_of_isClosedManifold hM)
    rw [hw] at this
    exact_mod_cast this.symm

end TetrahedralGluing
