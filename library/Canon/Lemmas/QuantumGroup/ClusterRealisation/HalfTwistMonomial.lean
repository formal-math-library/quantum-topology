import Canon.Lemmas.QuantumGroup.ClusterRealisation.CartanShift
import Canon.Lemmas.QuantumGroup.ClusterRealisation.HalfTwistFinal

/-!
# The monomial part of the half twist

On the exponents of the `Z_n`-quiver the flip of the shift by the Cartan factor is the final
tropical seed of the half twist, read through the permutation of the half twist.

## Main result

* `swapExponent_cartanShift_unit`: this equality at the vertices.
-/

namespace QuantumGroup.ClusterRealisation

open Cluster FlipSeed

variable {n : ℕ}

/-- The unit vector at the point with the first two weights `a`, `b` of a triangle of a punctured
disc, zero if `b = 0` or there is no such point. -/
def discUnit (n : ℕ) (s : Bool) (a b : ℕ) : DiscVertex n → ℤ :=
  if h : 0 < b ∧ a + b ≤ n + 1 ∧ b ≤ n then
    Pi.single ⟨s, .of a b (n + 1 - a - b) (by omega), h.1⟩ 1
  else 0

/-- The unit vector at a point. -/
theorem discUnit_eq (s : Bool) {a b : ℕ} (p : TriangleVertex (n + 1)) (hp : 0 < p.y) (ha : p.x = a)
    (hb : p.y = b) : discUnit n s a b = Pi.single ⟨s, p, hp⟩ 1 := by
  subst ha hb
  have := p.sum_eq; have := p.y_lt
  rw [discUnit, dif_pos (by omega)]
  congr 1
  ext <;> simp only
  omega

/-- The pull-back of a unit vector, vertex by vertex. -/
theorem exponentPullback_single (a : TwiceVertex n) (u : DiscVertex n ⊕ DiscVertex n) :
    exponentPullback n (Pi.single a 1) u = if amalgMap n u = a then 1 else 0 := by
  show (Pi.single a 1 : TwiceVertex n → ℤ) (amalgMap n u) = _
  rw [Pi.single_apply]

/-- A point of the outer left triangle in the two discs. -/
theorem pullback_unitPoint_zero {a b : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hab : a + b ≤ n + 1) :
    exponentPullback n (unitPoint n 0 a b) = Sum.elim (discUnit n false a b) 0 := by
  let p : TriangleVertex (n + 1) := .of a b (n + 1 - a - b) (by omega)
  have hp : 0 < p.y := hb
  rw [unitPoint_eq 0 p rfl rfl, discUnit_eq false p hp rfl rfl]
  ext (⟨s, q, hq⟩ | ⟨s, q, hq⟩) <;> rw [exponentPullback_single] <;> cases s <;>
    by_cases h : q.x = 0 <;>
    simp [Pi.single_apply, p, initialTriangle, discLabel, hb, amalgMap, TwiceVertex.ext_iff,
      DiscVertex.ext_iff, TriangleVertex.ext_iff, h]

/-- A point of the inner left triangle in the two discs. -/
theorem pullback_unitPoint_one {a b : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hab : a + b ≤ n + 1) :
    exponentPullback n (unitPoint n 1 a b) =
      Sum.elim (discUnit n true a b) (if a = 0 then discUnit n false 0 (n + 1 - b) else 0) := by
  let p : TriangleVertex (n + 1) := .of a b (n + 1 - a - b) (by omega)
  have hp : 0 < p.y := hb
  rw [unitPoint_eq 1 p rfl rfl, discUnit_eq true p hp rfl rfl]
  by_cases ha : a = 0
  · subst ha
    let r : TriangleVertex (n + 1) := .of 0 (n + 1 - b) b (by omega)
    rw [if_pos rfl, discUnit_eq false r (show 0 < n + 1 - b by omega) rfl rfl]
    ext (⟨s, q, hq⟩ | ⟨s, q, hq⟩) <;> have := q.sum_eq <;> rw [exponentPullback_single] <;>
      cases s <;> by_cases h : q.x = 0 <;>
      simp [Pi.single_apply, p, r, initialTriangle, discLabel, hb, amalgMap, TwiceVertex.ext_iff,
        DiscVertex.ext_iff, TriangleVertex.ext_iff, h]
    split_ifs <;> omega
  · rw [if_neg ha]
    ext (⟨s, q, hq⟩ | ⟨s, q, hq⟩) <;> rw [exponentPullback_single] <;> cases s <;>
      by_cases h : q.x = 0 <;>
      simp [Pi.single_apply, p, initialTriangle, discLabel, hb, amalgMap, TwiceVertex.ext_iff,
        DiscVertex.ext_iff, TriangleVertex.ext_iff, h, Ne.symm ha]

/-- A point of the inner right triangle in the two discs. -/
theorem pullback_unitPoint_two {a b : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hab : a + b ≤ n + 1) :
    exponentPullback n (unitPoint n 2 a b) =
      Sum.elim (if a = 0 then discUnit n true 0 (n + 1 - b) else 0) (discUnit n false a b) := by
  let p : TriangleVertex (n + 1) := .of a b (n + 1 - a - b) (by omega)
  have hp : 0 < p.y := hb
  by_cases ha : a = 0
  · subst ha
    let r : TriangleVertex (n + 1) := .of 0 (n + 1 - b) b (by omega)
    have h12 : unitPoint n 2 0 b = unitPoint n 1 0 (n + 1 - b) := by
      rw [unitPoint_eq 2 p rfl rfl, unitPoint_eq 1 r rfl rfl,
        initial_one_eq_two r p rfl rfl rfl]
    rw [h12, pullback_unitPoint_one (by omega) (by omega) (by omega), if_pos rfl, if_pos rfl,
      show n + 1 - (n + 1 - b) = b by omega]
  · rw [unitPoint_eq 2 p rfl rfl, discUnit_eq false p hp rfl rfl, if_neg ha]
    ext (⟨s, q, hq⟩ | ⟨s, q, hq⟩) <;> rw [exponentPullback_single] <;> cases s <;>
      by_cases h : q.x = 0 <;>
      simp [Pi.single_apply, p, initialTriangle, discLabel, hb, amalgMap, TwiceVertex.ext_iff,
        DiscVertex.ext_iff, TriangleVertex.ext_iff, h, ha, Ne.symm ha]

/-- A point of the outer right triangle in the two discs. -/
theorem pullback_unitPoint_three {a b : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hab : a + b ≤ n + 1) :
    exponentPullback n (unitPoint n 3 a b) =
      Sum.elim (0 : DiscVertex n → ℤ) (discUnit n true a b) := by
  let p : TriangleVertex (n + 1) := .of a b (n + 1 - a - b) (by omega)
  have hp : 0 < p.y := hb
  rw [unitPoint_eq 3 p rfl rfl, discUnit_eq true p hp rfl rfl]
  ext (⟨s, q, hq⟩ | ⟨s, q, hq⟩) <;> rw [exponentPullback_single] <;> cases s <;>
    by_cases h : q.x = 0 <;>
    simp [Pi.single_apply, p, initialTriangle, discLabel, hb, amalgMap, TwiceVertex.ext_iff,
      DiscVertex.ext_iff, TriangleVertex.ext_iff, h]

/-- A sum of pairs of exponents of the two factors. -/
theorem sum_elim_sum {ι : Type*} (S : Finset ι) (f g : ι → DiscVertex n → ℤ) :
    ∑ j ∈ S, Sum.elim (f j) (g j) = Sum.elim (∑ j ∈ S, f j) (∑ j ∈ S, g j) := by
  ext (u | u) <;> simp [Finset.sum_apply]

/-- The weight of a point of a triangle: only those on the side `x = 0` have one. -/
theorem pathWeight_discUnit (s : Bool) {a b : ℕ} (hb : 0 < b) (hb' : b ≤ n) (hab : a + b ≤ n + 1) :
    pathWeight n (discUnit n s a b) =
      if a = 0 then pieceWeight s ⟨n - b, by omega⟩ 1 else 0 := by
  let p : TriangleVertex (n + 1) := .of a b (n + 1 - a - b) (by omega)
  have hp : 0 < p.y := hb
  have hu : (⟨s, p, hp⟩ : DiscVertex n) =
      pathVertex s ⟨n - b, by omega⟩ ⟨a, by simp only; omega⟩ := by
    unfold pathVertex
    rw [dif_pos (by simp only; omega)]
    ext <;> simp [p] <;> omega
  rw [discUnit_eq s p hp rfl rfl, hu, pathWeight_pathVertex]
  simp only [pieceWeight]
  by_cases ha : a = 0
  · subst ha
    simp
  · rw [if_neg ha]
    simp (disch := omega) only [if_pos, sub_self]

/-- A whole path by the points of the two triangles it crosses. -/
theorem pathExponent_full (s : Bool) (i : Fin n) :
    pathExponent s i (2 * (i : ℕ) + 3) =
      (∑ l ∈ Finset.range ((i : ℕ) + 2), discUnit n s l (n - i)) +
        ∑ l ∈ Finset.range ((i : ℕ) + 1), discUnit n (!s) l ((i : ℕ) + 1 - l) := by
  have := i.isLt
  have hg : ∀ l : Fin (2 * (i : ℕ) + 3), (Pi.single (pathVertex s i l) 1 : DiscVertex n → ℤ) =
      if (l : ℕ) ≤ i + 1 then discUnit n s l (n - i)
      else discUnit n (!s) (2 * i + 2 - l) (l - (i + 1)) := by
    intro l
    have := l.isLt
    unfold pathVertex
    split_ifs with h
    · exact (discUnit_eq s _ _ rfl rfl).symm
    · exact (discUnit_eq (!s) _ _ rfl rfl).symm
  rw [pathExponent, Finset.filter_true_of_mem fun l _ => l.isLt, 
    Finset.sum_congr rfl fun l _ => hg l,
    Fin.sum_univ_eq_sum_range (fun l => if l ≤ (i : ℕ) + 1 then discUnit n s l (n - i)
      else discUnit n (!s) (2 * i + 2 - l) (l - (i + 1))),
    show 2 * (i : ℕ) + 3 = ((i : ℕ) + 2) + ((i : ℕ) + 1) by omega, Finset.sum_range_add]
  congr 1
  · exact Finset.sum_congr rfl fun l hl => if_pos (by have := Finset.mem_range.1 hl; omega)
  · rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun l hl => ?_
    rw [Finset.mem_range] at hl
    rw [if_neg (by omega)]
    congr 1 <;> omega

/-- The combination of whole paths by a weight concentrated at one node. -/
theorem sum_single_smul (f : Fin n → DiscVertex n → ℤ) (j : Fin n) :
    ∑ i, (Pi.single j 1 : Fin n → ℤ) i • f i = f j := by
  simp [Pi.single_apply]

/-- The whole `Λ`-path of `θ i`, for a node given by a number. -/
theorem exponentK'_eq_discUnit {y : ℕ} (hy : 0 < y) (hy' : y ≤ n) :
    exponentK' (⟨n - y, by omega⟩ : Fin n) =
      (∑ l ∈ Finset.range (y + 1), discUnit n true l (n + 1 - y)) +
        ∑ l ∈ Finset.range y, discUnit n false l (y - l) := by
  rw [exponentK', pathExponent_full]
  simp only [Fin.val_rev, Bool.not_true, show n - (n - y + 1) + 2 = y + 1 by omega,
    show n - (n - y + 1) + 1 = y by omega, show n - (n - (n - y + 1)) = n + 1 - y by omega]

/-- The whole `V`-path of a node given by a number. -/
theorem exponentK_eq_discUnit {y : ℕ} (hy : 0 < y) (hy' : y ≤ n) :
    exponentK (⟨y - 1, by omega⟩ : Fin n) =
      (∑ l ∈ Finset.range (y + 1), discUnit n false l (n + 1 - y)) +
        ∑ l ∈ Finset.range y, discUnit n true l (y - l) := by
  rw [exponentK, pathExponent_full]
  simp only [Bool.not_false, show y - 1 + 2 = y + 1 by omega, show y - 1 + 1 = y by omega,
    show n - (y - 1) = n + 1 - y by omega]

variable (hn : 1 ≤ n) {σ : Equiv.Perm (TwiceVertex n)}
include hn

/-- **The monomial part.** The flipped shift of a vertex by the Cartan factor is the final
tropical seed at its image under the half twist. -/
theorem swapExponent_cartanShift_unit (hσ : IsHalfTwistPermutation n σ) (a : TwiceVertex n) :
    swapExponent n (cartanShift (exponentPullback n (Pi.single a 1))) =
      exponentPullback n (stageFour n (σ a)) := by
  obtain ⟨⟨s, p, hp⟩ | ⟨s, p, hp⟩, ha⟩ := a <;> cases s <;>
    have := p.sum_eq <;> have := p.x_lt <;> have := p.y_lt <;> have := p.z_lt
  · -- the outer left triangle
    have e : (⟨Sum.inl ⟨false, p, hp⟩, ha⟩ : TwiceVertex n) = initialTriangle n 0 p :=
      (initialTriangle_vertex _).symm
    rw [e, hσ, ← unitPoint_eq 0 p rfl rfl,
      pullback_unitPoint_zero hp (by omega) (by omega), swapExponent_cartanShift,
      Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero,
      pathWeight_discUnit false hp (by omega) (by omega)]
    by_cases hx : p.x = 0
    · rw [if_pos hx, show pieceWeight false (⟨n - p.y, by omega⟩ : Fin n) 1 =
        Pi.single ⟨n - p.y, by omega⟩ 1 by simp [pieceWeight], sum_single_smul,
        exponentK'_eq_discUnit hp (by omega), stageFour_zero_boundary hn p hx, map_add,
        map_sum, map_sum]
      rw [Finset.sum_congr rfl fun j hj => pullback_unitPoint_zero (a := j) (b := p.y - j)
          (by have := Finset.mem_range.1 hj; omega) (by omega)
          (by have := Finset.mem_range.1 hj; omega),
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_one (a := j) (b := p.z)
          (by omega) (by omega) (by have := Finset.mem_range.1 hj; omega),
        sum_elim_sum, sum_elim_sum, ← Sum.elim_add_add, show n + 1 - p.y = p.z by omega,
        show n + 1 - p.z = p.y by omega]
      simp [add_comm, hx, Finset.sum_ite_eq']
    · rw [if_neg hx]
      rcases Nat.eq_zero_or_pos p.z with hz | hz
      · rw [stageFour_zero_side hn p hz, pullback_unitPoint_two hp (by omega) (by omega),
          if_neg hx]
        simp
      · rw [stageFour_zero_inner hn p (by omega) hz,
          pullback_unitPoint_two hp (by omega) (by omega), if_neg hx]
        simp
  · -- the inner left triangle
    have e : (⟨Sum.inl ⟨true, p, hp⟩, ha⟩ : TwiceVertex n) = initialTriangle n 1 p :=
      (initialTriangle_vertex _).symm
    rw [e, hσ, ← unitPoint_eq 1 p rfl rfl,
      pullback_unitPoint_one hp (by omega) (by omega), swapExponent_cartanShift,
      Sum.elim_comp_inl, Sum.elim_comp_inr, pathWeight_discUnit true hp (by omega) (by omega)]
    by_cases hx : p.x = 0
    · rw [if_pos hx, if_pos hx, pathWeight_discUnit false (by omega) (by omega) (by omega),
        if_pos rfl]
      have hw : pieceWeight true (⟨n - p.y, by omega⟩ : Fin n) 1 =
          -Pi.single (⟨n - p.z, by omega⟩ : Fin n) 1 := by
        simp only [pieceWeight, Nat.zero_lt_one, true_and, if_true]
        rw [if_pos (by omega)]
        congr 2
        ext
        simp only [Fin.val_rev]
        omega
      have hw' : pieceWeight false (⟨n - (n + 1 - p.y), by omega⟩ : Fin n) 1 =
          Pi.single (⟨p.y - 1, by omega⟩ : Fin n) 1 := by
        simp only [pieceWeight, Nat.zero_lt_one, true_and, Bool.false_eq_true, if_false]
        rw [if_pos (by omega)]
        congr 1
        ext
        simp only
        omega
      simp only [hw, hw', Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sum_single_smul]
      rw [exponentK'_eq_discUnit (by omega) (by omega), exponentK_eq_discUnit hp (by omega),
        stageFour_one_middle hn p hx, map_neg, map_add, map_add, map_add, map_sum, map_sum,
        map_sum, map_sum,
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_zero (a := j + 1)
          (b := p.z - 1 - j) (by have := Finset.mem_range.1 hj; omega) (by omega)
          (by have := Finset.mem_range.1 hj; omega),
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_one (a := j + 1) (b := p.y)
          hp (by omega) (by have := Finset.mem_range.1 hj; omega),
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_two (a := j) (b := p.z)
          (by omega) (by omega) (by have := Finset.mem_range.1 hj; omega),
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_three (a := p.y - 1 - j) (b := j + 1)
          (Nat.succ_pos j) (by have := Finset.mem_range.1 hj; omega)
          (by have := Finset.mem_range.1 hj; omega),
        sum_elim_sum, sum_elim_sum, sum_elim_sum, sum_elim_sum, ← Sum.elim_add_add,
        ← Sum.elim_add_add, ← Sum.elim_add_add, ← Sum.elim_neg_neg,
        show n + 1 - p.z = p.y by omega, show n + 1 - p.y = p.z by omega]
      simp only [Nat.succ_ne_zero, if_false, Finset.sum_const_zero, add_zero, zero_add,
        Finset.sum_ite_eq', Finset.mem_range, Nat.succ_pos, if_true, hx]
      have h1 : ∑ l ∈ Finset.range p.z, discUnit n false l (p.z - l) =
          discUnit n false 0 p.z +
            ∑ j ∈ Finset.range (p.z - 1), discUnit n false (j + 1) (p.z - 1 - j) := by
        obtain ⟨z, hz⟩ : ∃ z, p.z = z + 1 := ⟨p.z - 1, by omega⟩
        rw [hz, Finset.sum_range_succ', add_comm, Nat.sub_zero, Nat.add_sub_cancel]
        simp
      have h2 : ∑ l ∈ Finset.range p.y, discUnit n true l (p.y - l) =
          discUnit n true 0 p.y +
            ∑ j ∈ Finset.range (p.y - 1), discUnit n true (p.y - 1 - j) (j + 1) := by
        obtain ⟨y, hy⟩ : ∃ y, p.y = y + 1 := ⟨p.y - 1, by omega⟩
        rw [hy, Finset.sum_range_succ', add_comm, Nat.sub_zero, Nat.add_sub_cancel,
          ← Finset.sum_range_reflect]
        congr 1
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [Finset.mem_range] at hj
        congr 1 <;> omega
      rw [h1, h2, Finset.sum_range_succ' (fun l => discUnit n true l p.y) p.z]
      congr 1 <;> abel
    · rw [if_neg hx, if_neg hx, map_zero, stageFour_one hn p (by omega) hp,
        pullback_unitPoint_three hp (by omega) (by omega)]
      simp
  · -- the inner right triangle, off the middle arc
    have hx : ¬ p.x = 0 := fun h => ha ⟨rfl, h⟩
    have e : (⟨Sum.inr ⟨false, p, hp⟩, ha⟩ : TwiceVertex n) = initialTriangle n 2 p :=
      (initialTriangle_vertex _).symm
    rw [e, hσ, ← unitPoint_eq 2 p rfl rfl,
      pullback_unitPoint_two hp (by omega) (by omega), if_neg hx, swapExponent_cartanShift,
      Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero,
      pathWeight_discUnit false hp (by omega) (by omega), if_neg hx,
      stageFour_two hn p (by omega) hp, pullback_unitPoint_zero hp (by omega) (by omega)]
    simp
  · -- the outer right triangle
    have e : (⟨Sum.inr ⟨true, p, hp⟩, ha⟩ : TwiceVertex n) = initialTriangle n 3 p :=
      (initialTriangle_vertex _).symm
    rw [e, hσ, ← unitPoint_eq 3 p rfl rfl,
      pullback_unitPoint_three hp (by omega) (by omega), swapExponent_cartanShift,
      Sum.elim_comp_inl, Sum.elim_comp_inr, map_zero,
      pathWeight_discUnit true hp (by omega) (by omega)]
    by_cases hx : p.x = 0
    · have hw : pieceWeight true (⟨n - p.y, by omega⟩ : Fin n) 1 =
          -Pi.single (⟨p.y - 1, by omega⟩ : Fin n) 1 := by
        simp only [pieceWeight, Nat.zero_lt_one, true_and, if_true]
        rw [if_pos (by omega)]
        congr 2
        ext
        simp only [Fin.val_rev]
        omega
      rw [if_pos hx, hw]
      simp only [Pi.neg_apply, neg_smul, Finset.sum_neg_distrib, sum_single_smul]
      rw [exponentK_eq_discUnit hp (by omega), stageFour_three_boundary hn p hx, map_add, map_sum,
        map_sum,
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_three (a := j) (b := p.y - j)
          (by have := Finset.mem_range.1 hj; omega) (by omega)
          (by have := Finset.mem_range.1 hj; omega),
        Finset.sum_congr rfl fun j hj => pullback_unitPoint_two (a := j) (b := p.z)
          (by omega) (by omega) (by have := Finset.mem_range.1 hj; omega),
        sum_elim_sum, sum_elim_sum, ← Sum.elim_add_add, show n + 1 - p.y = p.z by omega,
        show n + 1 - p.z = p.y by omega]
      simp [add_comm, hx, Finset.sum_ite_eq']
    · rw [if_neg hx]
      rcases Nat.eq_zero_or_pos p.z with hz | hz
      · rw [stageFour_three_side hn p hz, pullback_unitPoint_one hp (by omega) (by omega),
          if_neg hx]
        simp
      · rw [stageFour_three_inner hn p (by omega) hz,
          pullback_unitPoint_one hp (by omega) (by omega), if_neg hx]
        simp

end QuantumGroup.ClusterRealisation
