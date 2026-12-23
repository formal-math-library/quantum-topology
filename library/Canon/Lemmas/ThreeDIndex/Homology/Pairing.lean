/-
The intersection pairing of fluxes on dart surfaces.
-/
import Canon.Lemmas.ThreeDIndex.Homology.LevelLift
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.LinearCombination

/-!
# The pairing of turnings and fluxes

The sum over the darts of a turning times a flux is antisymmetric, does not see vertex and
triangle weights, and is even: it is twice the intersection number.  Against values carried by the
crossings of a system of curves it counts the places where the values jump.
-/

noncomputable section

open Finset

namespace TuraevViro.DartSurface

open LevelSelect

variable {D Δ V : Type*} {K : DartSurface D Δ V}

/-- The flux of signed corner numbers through the side of a dart. -/
def flux (K : DartSurface D Δ V) (w : D → ℤ) (s : D) : ℤ :=
  w (K.next s) - w (K.next (K.next s))

/-- Outward fluxes with sum zero in every triangle and opposite on glued sides. -/
structure IsCycle (K : DartSurface D Δ V) (F : D → ℤ) : Prop where
  /-- Glued sides have opposite fluxes. -/
  glue : ∀ s, F (K.glue s) = -F s
  /-- Nothing is gained in a triangle. -/
  tri : ∀ s, F s + F (K.next s) + F (K.next (K.next s)) = 0

/-- The flux of any corner numbers sums to zero in a triangle. -/
theorem flux_tri (w : D → ℤ) (s : D) :
    K.flux w s + K.flux w (K.next s) + K.flux w (K.next (K.next s)) = 0 := by
  simp only [flux, K.next_three]
  ring

/-- The flux of a system of curves is a cycle. -/
theorem Curves.isCycle_flux (A : K.Curves) : K.IsCycle (K.flux A.turn) :=
  ⟨A.turn_glue, flux_tri _⟩

variable [Fintype D]

/-- The pairing is antisymmetric. -/
theorem sum_mul_flux (a b : D → ℤ) :
    ∑ s, a s * K.flux b s = -∑ s, b s * K.flux a s := by
  have e1 : ∑ s, a s * b (K.next s) = ∑ s, b s * a (K.next (K.next s)) := by
    rw [← Equiv.sum_comp K.next fun s => b s * a (K.next (K.next s))]
    exact sum_congr rfl fun s _ => by rw [K.next_three, mul_comm]
  have e2 : ∑ s, a s * b (K.next (K.next s)) = ∑ s, b s * a (K.next s) := by
    rw [← Equiv.sum_comp K.next fun s => a s * b (K.next (K.next s))]
    exact sum_congr rfl fun s _ => by rw [K.next_three, mul_comm]
  simp only [flux, mul_sub, sum_sub_distrib, e1, e2, neg_sub]

/-- Vertex weights pair to zero with cycles. -/
theorem IsCycle.sum_vertex_mul {F : D → ℤ} (hF : K.IsCycle F) (u : V → ℤ) :
    ∑ s, u (K.vert s) * F s = 0 := by
  set T := ∑ s, F s * (u (K.vert (K.next s)) + u (K.vert (K.next (K.next s)))) with hTdef
  have h1 : ∑ s, u (K.vert s) * F s = -T := by
    have e1 : ∑ s, u (K.vert s) * F (K.next s) = ∑ s, F s * u (K.vert (K.next (K.next s))) := by
      rw [← Equiv.sum_comp K.next fun s => F s * u (K.vert (K.next (K.next s)))]
      exact sum_congr rfl fun s _ => by rw [K.next_three, mul_comm]
    have e2 : ∑ s, u (K.vert s) * F (K.next (K.next s)) = ∑ s, F s * u (K.vert (K.next s)) := by
      rw [← Equiv.sum_comp K.next fun s => u (K.vert s) * F (K.next (K.next s))]
      exact sum_congr rfl fun s _ => by rw [K.next_three, mul_comm]
    simp only [hTdef, mul_add, sum_add_distrib, ← e1, ← e2, ← sum_neg_distrib, neg_add_rev]
    rw [← sum_add_distrib]
    exact sum_congr rfl fun s _ => by linear_combination u (K.vert s) * hF.tri s
  have hg : Function.Involutive K.glue := K.glue_glue
  have h2 : T = -T := by
    conv_lhs => rw [hTdef, ← Equiv.sum_comp (hg.toPerm _)]
    rw [hTdef, ← sum_neg_distrib]
    refine sum_congr rfl fun s _ => ?_
    have e := K.vert_glue (K.glue s)
    rw [K.glue_glue] at e
    simp only [Function.Involutive.coe_toPerm, hF.glue, K.vert_glue, ← e]
    ring
  omega

/-- The pairing of two systems of cycles is even. -/
theorem even_sum_mul_flux {a b : D → ℤ} (ha : K.IsCycle (K.flux a)) (hb : K.IsCycle (K.flux b)) :
    Even (∑ s, a s * K.flux b s) := by
  have hpair : Even (∑ s, K.flux a s * K.flux b s) := by
    rw [Int.even_iff, ← Int.dvd_iff_emod_eq_zero]
    refine (ZMod.intCast_zmod_eq_zero_iff_dvd _ 2).1 ?_
    push_cast
    refine sum_involution (fun s _ => K.glue s) (fun s _ => ?_) (fun s _ _ => K.glue_ne s)
      (fun _ _ => mem_univ _) (fun s _ => K.glue_glue s)
    rw [ha.glue, hb.glue]
    push_cast
    rw [neg_mul_neg]
    exact CharTwo.add_self_eq_zero _
  -- pairwise products in a triangle
  have key : ∑ s, K.flux a s * K.flux b s =
      ∑ s, a s * K.flux b s + 2 * (∑ s, a s * b s - ∑ s, a s * b (K.next s)) := by
    have e1 : ∑ s, a (K.next s) * b (K.next s) = ∑ s, a s * b s :=
      Equiv.sum_comp K.next fun s => a s * b s
    have e2 : ∑ s, a (K.next (K.next s)) * b (K.next (K.next s)) = ∑ s, a s * b s :=
      (Equiv.sum_comp K.next fun s => a (K.next s) * b (K.next s)).trans e1
    have e3 : ∑ s, a (K.next s) * b (K.next (K.next s)) = ∑ s, a s * b (K.next s) :=
      Equiv.sum_comp K.next fun s => a s * b (K.next s)
    have e4 : ∑ s, a (K.next (K.next s)) * b (K.next s) = ∑ s, a s * b (K.next (K.next s)) := by
      rw [← Equiv.sum_comp K.next fun s => a s * b (K.next (K.next s)),
        ← Equiv.sum_comp K.next fun s => a (K.next s) * b (K.next (K.next (K.next s)))]
      exact sum_congr rfl fun s _ => by simp [K.next_three]
    simp only [flux, sub_mul, mul_sub, sum_sub_distrib, e1, e2, e3, e4]
    ring
  rw [key] at hpair
  simpa [Int.even_add] using hpair

section Crossings

variable (A : K.Curves)

/-- The direction of a crossing seen from the triangle, out of it for `true`. -/
def crossingDir (s : D) (j : ℕ) : Bool :=
  (K.sideList not A.arcs s).getD j true

/-- The side and position where the arc `a` leaves its triangle for `true`, enters for `false`. -/
def arcEnd (a : D × ℕ) (β : Bool) : D × ℕ :=
  if (A.arcs a.1).getD a.2 true = β then (K.next (K.next a.1), a.2)
  else (K.next a.1, A.counts.sideLen (K.next a.1) - 1 - a.2)

omit [Fintype D]

/-- At the first corner of a side the crossings are those of its arcs. -/
theorem crossing_first (c : D) {i : ℕ} (hi : i < (A.arcs c).length) :
    i < A.counts.sideLen (K.next (K.next c)) ∧
      crossingArc A (K.next (K.next c)) i = (c, i) ∧
      crossingDir A (K.next (K.next c)) i = (A.arcs c).getD i true := by
  refine ⟨?_, ?_, ?_⟩
  · simp only [ArcCounts.sideLen, Curves.counts, K.next_three]
    omega
  · simp [crossingArc, K.next_three, hi]
  · simp [crossingDir, sideList, K.next_three, List.getD_eq_getElem?_getD,
      List.getElem?_append_left hi]

/-- At the second corner of a side the crossings are those of its arcs, reversed. -/
theorem crossing_second (c : D) {i : ℕ} (hi : i < (A.arcs c).length) :
    A.counts.sideLen (K.next c) - 1 - i < A.counts.sideLen (K.next c) ∧
      crossingArc A (K.next c) (A.counts.sideLen (K.next c) - 1 - i) = (c, i) ∧
      crossingDir A (K.next c) (A.counts.sideLen (K.next c) - 1 - i) =
        !(A.arcs c).getD i true := by
  have hn : A.counts.sideLen (K.next c) =
      (A.arcs (K.next (K.next c))).length + (A.arcs c).length := by
    simp [ArcCounts.sideLen, Curves.counts, K.next_three]
  refine ⟨by omega, ?_, ?_⟩
  · rw [crossingArc, if_neg (by omega)]
    simp only [K.next_three, Prod.mk.injEq, true_and]
    omega
  · simp only [crossingDir, sideList, K.next_three, List.getD_eq_getElem?_getD]
    rw [List.getElem?_append_right (by omega), List.getElem?_map,
      List.getElem?_reverse (by omega),
      show (A.arcs c).length - 1 - (A.counts.sideLen (K.next c) - 1 - i -
        (A.arcs (K.next (K.next c))).length) = i by omega, List.getElem?_eq_getElem hi]
    rfl

/-- The end of an arc is a crossing of that arc with that direction. -/
theorem arcEnd_spec {a : D × ℕ} (ha : a.2 < (A.arcs a.1).length) (β : Bool) :
    (arcEnd A a β).2 < A.counts.sideLen (arcEnd A a β).1 ∧
      crossingArc A (arcEnd A a β).1 (arcEnd A a β).2 = a ∧
      crossingDir A (arcEnd A a β).1 (arcEnd A a β).2 = β := by
  unfold arcEnd
  split_ifs with h
  · obtain ⟨h1, h2, h3⟩ := crossing_first A a.1 ha
    exact ⟨h1, h2, h3.trans h⟩
  · obtain ⟨h1, h2, h3⟩ := crossing_second A a.1 ha
    refine ⟨h1, h2, h3.trans ?_⟩
    cases β <;> simp_all

/-- Every crossing is the end of its arc with its direction. -/
theorem crossing_eq_arcEnd {s : D} {j : ℕ} (hj : j < A.counts.sideLen s) :
    (crossingArc A s j).2 < (A.arcs (crossingArc A s j).1).length ∧
      arcEnd A (crossingArc A s j) (crossingDir A s j) = (s, j) := by
  have hn : A.counts.sideLen s =
      (A.arcs (K.next s)).length + (A.arcs (K.next (K.next s))).length := rfl
  by_cases h : j < (A.arcs (K.next s)).length
  · obtain ⟨-, h2, h3⟩ := crossing_first A (K.next s) h
    rw [K.next_three] at h2 h3
    rw [h2]
    refine ⟨h, ?_⟩
    rw [arcEnd, if_pos h3.symm, K.next_three]
  · have hi : A.counts.sideLen s - 1 - j < (A.arcs (K.next (K.next s))).length := by omega
    obtain ⟨-, h2, h3⟩ := crossing_second A (K.next (K.next s)) hi
    rw [K.next_three, show A.counts.sideLen s - 1 - (A.counts.sideLen s - 1 - j) = j by omega]
      at h2 h3
    rw [h2]
    refine ⟨hi, ?_⟩
    rw [arcEnd, if_neg (by rw [h3]; simp), K.next_three]
    simp only [Prod.mk.injEq, true_and]
    omega

/-- A crossing seen from the other side has the other direction. -/
theorem crossingDir_glue {s : D} {j : ℕ} (hj : j < A.counts.sideLen s) :
    crossingDir A (K.glue s) (A.counts.sideLen s - 1 - j) = !crossingDir A s j := by
  have hl := A.length_sideList s
  simp only [crossingDir, List.getD_eq_getElem?_getD, A.arcs_glue, List.getElem?_map]
  rw [List.getElem?_reverse (by omega), hl,
    show A.counts.sideLen s - 1 - (A.counts.sideLen s - 1 - j) = j by omega,
    List.getElem?_eq_getElem (by omega)]
  rfl

/-- The value at a crossing of values at the ends of the arcs, counted out of the triangle. -/
def crossingValue (nin nout : D × ℕ → ℤ) (s : D) (j : ℕ) : ℤ :=
  if crossingDir A s j then nout (crossingArc A s j) else -nin (crossingArc A s j)

/-- The values of all crossings with a side. -/
def crossingFlux (nin nout : D × ℕ → ℤ) (s : D) : ℤ :=
  ∑ j ∈ range (A.counts.sideLen s), crossingValue A nin nout s j

/-- The gain at the arcs of a corner. -/
def cornerGain (nin nout : D × ℕ → ℤ) (c : D) : ℤ :=
  ∑ i ∈ range (A.arcs c).length, (nout (c, i) - nin (c, i))

/-- A sum over the crossings of a side, corner by corner. -/
theorem sum_range_sideLen {R : Type*} [AddCommMonoid R] (f : ℕ → R) (s : D) :
    ∑ j ∈ range (A.counts.sideLen s), f j =
      (∑ i ∈ range (A.arcs (K.next s)).length, f i) +
        ∑ i ∈ range (A.arcs (K.next (K.next s))).length, f (A.counts.sideLen s - 1 - i) := by
  have hn : A.counts.sideLen s =
      (A.arcs (K.next s)).length + (A.arcs (K.next (K.next s))).length := rfl
  conv_lhs => rw [hn, sum_range_add, ← sum_range_reflect
    (fun i => f ((A.arcs (K.next s)).length + i))]
  exact congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => congrArg f (by
    rw [mem_range] at hi; omega))

/-- Fitting values have opposite sums on glued sides. -/
theorem crossingFlux_glue (nin nout : D × ℕ → ℤ)
    (hfit : ∀ s j, j < A.counts.sideLen s →
      crossingValue A nin nout (K.glue s) (A.counts.sideLen s - 1 - j) =
        -crossingValue A nin nout s j) (s : D) :
    crossingFlux A nin nout (K.glue s) = -crossingFlux A nin nout s := by
  rw [crossingFlux, crossingFlux, A.counts.sideLen_glue, ← sum_range_reflect, ← sum_neg_distrib]
  exact sum_congr rfl fun j hj => hfit s j (mem_range.1 hj)

/-- Twice the descent before a crossing, from the middle of its side. -/
def crossingLevel (s : D) (j : ℕ) : ℤ :=
  2 * descent id ((K.sideList not A.arcs s).take j) + stepValue (crossingDir A s j) -
    descent id (K.sideList not A.arcs s)

/-- The level of a crossing is the same from both sides. -/
theorem crossingLevel_glue {s : D} {j : ℕ} (hj : j < A.counts.sideLen s) :
    crossingLevel A (K.glue s) (A.counts.sideLen s - 1 - j) = crossingLevel A s j := by
  have hl := A.length_sideList s
  set L := K.sideList not A.arcs s with hL
  have hL' : L = L.take j ++ L[j] :: L.drop (j + 1) := by
    rw [← List.drop_eq_getElem_cons (by omega), List.take_append_drop]
  have hd : crossingDir A s j = L[j] := List.getD_eq_getElem _ _ _
  have hsum : descent id L = descent id (L.take j) +
      (stepValue L[j] + descent id (L.drop (j + 1))) := by
    conv_lhs => rw [hL']
    rw [descent_append, descent_cons]
    rfl
  rw [crossingLevel, crossingLevel, crossingDir_glue A hj, A.arcs_glue, ← hL, ← List.map_take,
    List.take_reverse, hl,
    show A.counts.sideLen s - (A.counts.sideLen s - 1 - j) = j + 1 by omega,
    descent_reverse id not (fun _ => rfl), descent_reverse id not (fun _ => rfl), hd, hsum]
  cases L[j] <;> simp [stepValue] <;> ring

/-- The levels of the crossings of an arc. -/
theorem crossingLevel_corner (c : D) {i : ℕ} (hi : i < (A.arcs c).length) :
    crossingLevel A (K.next (K.next c)) i =
        2 * descent id ((A.arcs c).take i) + stepValue ((A.arcs c).getD i true) -
          A.turn c + A.turn (K.next c) ∧
      crossingLevel A (K.next c) (A.counts.sideLen (K.next c) - 1 - i) =
        2 * descent id ((A.arcs c).take i) + stepValue ((A.arcs c).getD i true) -
          A.turn c + A.turn (K.next (K.next c)) := by
  constructor
  · rw [crossingLevel, (crossing_first A c hi).2.2,
      Curves.descent_sideList id not (fun _ => rfl), sideList, K.next_three,
      List.take_append_of_le_length hi.le]
    simp only [Curves.turn]
    ring
  · have hsecond := (crossing_second A c hi).2.2
    have hn : A.counts.sideLen (K.next c) =
        (A.arcs (K.next (K.next c))).length + (A.arcs c).length := by
      simp [ArcCounts.sideLen, Curves.counts, K.next_three]
    have hdrop : descent id (A.arcs c) = descent id ((A.arcs c).take i) +
        (stepValue ((A.arcs c).getD i true) + descent id ((A.arcs c).drop (i + 1))) := by
      conv_lhs => rw [← List.take_append_drop i (A.arcs c), List.drop_eq_getElem_cons hi]
      rw [descent_append, descent_cons, List.getD_eq_getElem _ _ hi]
      rfl
    rw [crossingLevel, hsecond, Curves.descent_sideList id not (fun _ => rfl), sideList,
      K.next_three, List.take_append, List.take_of_length_le (by omega), descent_append,
      ← List.map_take, List.take_reverse,
      show (A.arcs c).length - (A.counts.sideLen (K.next c) - 1 - i -
        (A.arcs (K.next (K.next c))).length) = i + 1 by omega,
      descent_reverse id not (fun _ => rfl)]
    simp only [Curves.turn, hdrop]
    cases (A.arcs c).getD i true <;> simp [stepValue] <;> ring

/-- The values at the crossings of a side are a flux and the gains at its second corner. -/
theorem crossingFlux_eq (nin nout : D × ℕ → ℤ) (s : D) :
    crossingFlux A nin nout s =
      K.flux (fun c => ∑ i ∈ range (A.arcs c).length,
        crossingValue A nin nout (K.next (K.next c)) i) s +
        cornerGain A nin nout (K.next (K.next s)) := by
  rw [crossingFlux, sum_range_sideLen A]
  simp only [flux, cornerGain, K.next_three]
  rw [sub_add_eq_add_sub, add_sub_assoc, ← sum_sub_distrib]
  refine congrArg₂ (· + ·) rfl (sum_congr rfl fun i hi => ?_)
  obtain ⟨-, h2, h3⟩ := crossing_first A (K.next (K.next s)) (mem_range.1 hi)
  obtain ⟨-, h4, h5⟩ := crossing_second A (K.next (K.next s)) (mem_range.1 hi)
  simp only [K.next_three] at h2 h3 h4 h5
  simp only [crossingValue, h2, h3, h4, h5]
  cases (A.arcs (K.next (K.next s))).getD i true <;> simp

/-- The values in a triangle sum to the gains at its corners. -/
theorem crossingFlux_tri (nin nout : D × ℕ → ℤ) (s : D) :
    crossingFlux A nin nout s + crossingFlux A nin nout (K.next s) +
        crossingFlux A nin nout (K.next (K.next s)) =
      cornerGain A nin nout s + cornerGain A nin nout (K.next s) +
        cornerGain A nin nout (K.next (K.next s)) := by
  simp only [crossingFlux_eq, flux, K.next_three]
  ring

variable [Fintype D]

/-- **The pairing counts jumps:** let values at the ends of the arcs fit, jump only at last arcs,
and be continued by `x` through sides where the curves have no flux and no turning; then the
pairing with the turning is minus the signed jumps. -/
theorem sum_turn_mul_crossingFlux (nin nout : D × ℕ → ℤ) (x : D → ℤ)
    (hfit : ∀ s j, j < A.counts.sideLen s →
      crossingValue A nin nout (K.glue s) (A.counts.sideLen s - 1 - j) =
        -crossingValue A nin nout s j)
    (hlast : ∀ c i, i + 1 < (A.arcs c).length → nout (c, i) = nin (c, i))
    (hx : ∀ s, x s ≠ 0 → A.turn (K.next s) = 0 ∧ A.turn (K.next (K.next s)) = 0)
    (hsum : ∀ s, x s + x (K.next s) + x (K.next (K.next s)) =
      -(cornerGain A nin nout s + cornerGain A nin nout (K.next s) +
        cornerGain A nin nout (K.next (K.next s)))) :
    ∑ s, A.turn s * (crossingFlux A nin nout s + x s) =
      -∑ c, ∑ i ∈ range (A.arcs c).length,
        stepValue ((A.arcs c).getD i true) * (nout (c, i) - nin (c, i)) := by
  set J := cornerGain A nin nout with hJ
  set a := A.turn
  set W : D → ℤ := fun s => a s + a (K.next s) + a (K.next (K.next s)) with hW
  set w : D → ℤ := fun c => ∑ i ∈ range (A.arcs c).length,
    crossingValue A nin nout (K.next (K.next c)) i with hw
  -- the values at the two ends of an arc
  have hends : ∀ c i, i < (A.arcs c).length →
      crossingValue A nin nout (K.next (K.next c)) i +
        crossingValue A nin nout (K.next c) (A.counts.sideLen (K.next c) - 1 - i) =
          nout (c, i) - nin (c, i) := fun c i hi => by
    simp only [crossingValue, (crossing_first A c hi).2.1, (crossing_first A c hi).2.2,
      (crossing_second A c hi).2.1, (crossing_second A c hi).2.2]
    cases (A.arcs c).getD i true <;> simp <;> ring
  have hΦ : ∀ s, crossingFlux A nin nout s = K.flux w s + J (K.next (K.next s)) :=
    crossingFlux_eq A nin nout
  -- the levels cancel in pairs
  set G := ∑ s, ∑ j ∈ range (A.counts.sideLen s),
    crossingValue A nin nout s j * crossingLevel A s j with hGdef
  have hG : G = 0 := by
    have hg : Function.Involutive K.glue := K.glue_glue
    have : G = -G := by
      conv_lhs => rw [hGdef, ← Equiv.sum_comp (hg.toPerm _)]
      rw [hGdef, ← sum_neg_distrib]
      refine sum_congr rfl fun s _ => ?_
      rw [Function.Involutive.coe_toPerm, A.counts.sideLen_glue, ← sum_range_reflect,
        ← sum_neg_distrib]
      refine sum_congr rfl fun j hj => ?_
      rw [hfit s j (mem_range.1 hj), crossingLevel_glue A (mem_range.1 hj)]
      ring
    omega
  have hG' : G = ∑ c, (w c * K.flux a c + J c * (W c - 2 * a c - a (K.next c)) +
      ∑ i ∈ range (A.arcs c).length,
      (nout (c, i) - nin (c, i)) * (2 * descent id ((A.arcs c).take i) +
        stepValue ((A.arcs c).getD i true))) := by
    rw [hGdef]
    simp only [sum_range_sideLen A]
    rw [sum_add_distrib, ← Equiv.sum_comp (K.next.trans K.next) (fun s => ∑ i ∈
      range (A.arcs (K.next s)).length, crossingValue A nin nout s i * crossingLevel A s i),
      ← Equiv.sum_comp K.next (fun s => ∑ i ∈ range (A.arcs (K.next (K.next s))).length,
        crossingValue A nin nout s (A.counts.sideLen s - 1 - i) *
          crossingLevel A s (A.counts.sideLen s - 1 - i)), ← sum_add_distrib]
    refine sum_congr rfl fun c _ => ?_
    simp only [Equiv.trans_apply, K.next_three, hJ, cornerGain, hw, sum_mul, ← sum_add_distrib]
    refine sum_congr rfl fun i hi => ?_
    obtain ⟨e1, e2⟩ := crossingLevel_corner A c (mem_range.1 hi)
    rw [e1, e2]
    simp only [hW, flux]
    linear_combination (2 * descent id ((A.arcs c).take i) +
      stepValue ((A.arcs c).getD i true) - a c + a (K.next (K.next c))) * hends c i (mem_range.1 hi)
  have hjump : ∀ c, ∑ i ∈ range (A.arcs c).length,
      (nout (c, i) - nin (c, i)) * (2 * descent id ((A.arcs c).take i) +
        stepValue ((A.arcs c).getD i true)) = J c * (2 * a c) - ∑ i ∈ range (A.arcs c).length,
          stepValue ((A.arcs c).getD i true) * (nout (c, i) - nin (c, i)) := fun c => by
    simp only [hJ, cornerGain, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    rcases lt_or_eq_of_le (Nat.succ_le_iff.2 (mem_range.1 hi)) with h | h
    · rw [hlast c i h]; ring
    · have : a c = descent id ((A.arcs c).take i) + stepValue ((A.arcs c).getD i true) := by
        show descent id (A.arcs c) = _
        conv_lhs => rw [← List.take_append_drop i (A.arcs c),
          List.drop_eq_getElem_cons (mem_range.1 hi), List.drop_eq_nil_of_le h.ge]
        rw [descent_append, descent_cons, descent_nil, add_zero,
          List.getD_eq_getElem _ _ (mem_range.1 hi)]
        rfl
      rw [this]; ring
  simp only [hjump, sum_add_distrib, sum_sub_distrib] at hG'
  -- the continuation pairs with the sum in each triangle
  have hxW : ∑ s, a s * x s = -∑ c, J c * W c := by
    have e : ∀ s, a s * x s = x s * W s := fun s => by
      by_cases h : x s = 0
      · simp [h]
      · obtain ⟨h1, h2⟩ := hx s h
        simp only [hW]
        rw [h1, h2]
        ring
    simp only [e]
    have inv : ∀ s, W (K.next s) = W s := fun s => by simp only [hW, K.next_three]; ring
    have hrot : ∀ f : D → ℤ, 3 * ∑ s, f s * W s =
        ∑ s, (f s + f (K.next s) + f (K.next (K.next s))) * W s := fun f => by
      have e1 : ∑ s, f (K.next s) * W s = ∑ s, f s * W s := by
        conv_rhs => rw [← Equiv.sum_comp K.next]
        exact sum_congr rfl fun s _ => by rw [inv]
      have e2 : ∑ s, f (K.next (K.next s)) * W s = ∑ s, f s * W s := by
        conv_rhs => rw [← e1, ← Equiv.sum_comp K.next]
        exact sum_congr rfl fun s _ => by rw [inv]
      simp only [add_mul, sum_add_distrib, e1, e2]
      ring
    have e3 := hrot x
    have e4 := hrot J
    simp only [hsum, neg_mul, sum_neg_distrib] at e3
    omega
  have hwa : ∑ s, a s * crossingFlux A nin nout s =
      -∑ c, w c * K.flux a c + ∑ c, J c * a (K.next c) := by
    simp only [hΦ, mul_add, sum_add_distrib, sum_mul_flux (K := K) a w]
    congr 1
    rw [← Equiv.sum_comp K.next fun s => a s * J (K.next (K.next s))]
    exact sum_congr rfl fun s _ => by rw [K.next_three, mul_comm]
  simp only [mul_add, sum_add_distrib, hxW, hwa]
  simp only [mul_sub, sum_sub_distrib, hW, mul_add, sum_add_distrib] at hG' ⊢
  linarith

end Crossings

end TuraevViro.DartSurface

end
