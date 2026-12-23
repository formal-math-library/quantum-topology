import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceStrips
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Realisation.Link
import Canon.Other.Proofs.Lemmas.Knot.Polygon.LevelField
import Canon.Other.Proofs.Lemmas.Knot.PolygonDiagram.Linking

/-!
# The spokes along the routes in the frame of the level field

Seen from the other end of an edge the spokes of a subdivided route are those of this end with
their level parts turned round. Along an alternating code the spokes on the side of one colour
stand at the quarter turns of the push-off into that colour, halved inside the first and the last
step, against the interpolated sums of the directions of the steps at the vertices.

## Main definitions

* `Canon.UnorientedDiagram.Layout.flipLevel`, `Canon.UnorientedDiagram.Layout.routeSum`.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.stripSpoke_edge`
* `Canon.UnorientedDiagram.Layout.IsValid.stripSpoke_eq_turned`
* `Canon.UnorientedDiagram.Layout.IsValid.levelSum_routeDrawing`
-/

noncomputable section

open Set Real

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- A vector with its level part turned round. -/
def flipLevel (v : EuclideanSpace ℝ (Fin 3)) : EuclideanSpace ℝ (Fin 3) := !₂[-v 0, -v 1, v 2]

/-- The sum of the directions of the two steps at a vertex of a route, twice that of the only one
at its ends. -/
def routeSum (x : Fin D.numCrossings × Fin 4) (a : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  levelVector (P.routeStep x (a - 1)) 1 0 +
    levelVector (P.routeStep x (if a < P.routeLength x then a else a - 1)) 1 0

variable {P}

/-- Turning the level part round commutes with scalars. -/
theorem flipLevel_smul (c : ℝ) (v : EuclideanSpace ℝ (Fin 3)) :
    flipLevel (c • v) = c • flipLevel v := by
  ext i; fin_cases i <;> simp [flipLevel]

/-- Turning the level part round respects sums. -/
theorem flipLevel_add (v w : EuclideanSpace ℝ (Fin 3)) :
    flipLevel (v + w) = flipLevel v + flipLevel w := by
  ext i; fin_cases i <;> simp [flipLevel] <;> ring

/-- Twice turned round is as at first. -/
theorem flipLevel_flipLevel (v : EuclideanSpace ℝ (Fin 3)) : flipLevel (flipLevel v) = v := by
  ext i; fin_cases i <;> simp [flipLevel]

/-- A level vector turned round points the other way. -/
theorem flipLevel_levelVector (d : Fin 4) :
    flipLevel (levelVector d 0 1) = levelVector (d + 2) 0 1 := by
  ext i
  fin_cases d <;> fin_cases i <;> simp [flipLevel, levelVector, spacePoint, axisVector]

/-- A vertical vector is not changed. -/
theorem flipLevel_inwardVector (x : Fin D.numCrossings × Fin 4) :
    flipLevel (inwardVector x) = inwardVector x := by
  ext i; fin_cases i <;> simp [flipLevel, inwardVector, spacePoint]

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The spokes at the vertices of a route seen from the other end. -/
theorem vertexSpoke_edge (x : Fin D.numCrossings × Fin 4) {b : ℕ} (hb : b ≤ P.routeLength x) :
    P.vertexSpoke (D.edge x) (P.routeLength x - b) = flipLevel (P.vertexSpoke x b) := by
  have hl := hP.two_lt_routeLength x
  simp only [vertexSpoke, hP.routeLength_edge, D.edge_edge]
  rcases b.eq_zero_or_pos with rfl | h0
  · rw [if_pos rfl, Nat.sub_zero, if_neg (by omega), if_neg (lt_irrefl _), flipLevel_inwardVector]
  rcases hb.lt_or_eq with h | rfl
  · rw [if_neg (by omega), if_pos (by omega), if_neg h0.ne', if_pos h, flipLevel_smul,
      flipLevel_add, flipLevel_levelVector, flipLevel_levelVector,
      hP.routeStep_edge x (by omega), hP.routeStep_edge x (by omega),
      show P.routeLength x - 1 - (P.routeLength x - b - 1) = b by omega,
      show P.routeLength x - 1 - (P.routeLength x - b) = b - 1 by omega, add_comm]
  · rw [Nat.sub_self, if_pos rfl, if_neg h0.ne', if_neg (lt_irrefl _), flipLevel_inwardVector]

/-- The spokes inside the steps of a route seen from the other end. -/
theorem innerSpoke_edge (x : Fin D.numCrossings × Fin 4) {a : ℕ} (ha : a < P.routeLength x)
    (τ : ℝ) :
    P.innerSpoke (D.edge x) (P.routeLength x - 1 - a) (1 - τ) =
      flipLevel (P.innerSpoke x a τ) := by
  have hl := hP.two_lt_routeLength x
  have hv := hP.vertexSpoke_edge x (b := a + 1) (by omega)
  rw [show P.routeLength x - (a + 1) = P.routeLength x - 1 - a by omega] at hv
  simp only [innerSpoke, hP.routeLength_edge, D.edge_edge]
  rcases a.eq_zero_or_pos with rfl | h0
  · rw [if_pos rfl, if_neg (by omega), if_pos (by omega), flipLevel_add, flipLevel_levelVector,
      flipLevel_inwardVector, hP.routeStep_edge x (by omega), Nat.sub_zero, Nat.sub_self]
  rcases (show a + 1 < P.routeLength x ∨ a + 1 = P.routeLength x by omega) with h | h
  · rw [if_neg (by omega), if_neg (by omega), if_neg h0.ne', if_neg h.ne, flipLevel_add,
      flipLevel_smul, flipLevel_smul, ← hv, ← hP.vertexSpoke_edge x ha.le,
      show P.routeLength x - 1 - a + 1 = P.routeLength x - a by omega, sub_sub_cancel, add_comm]
  · rw [if_pos (by omega), if_neg h0.ne', if_pos h, flipLevel_add, flipLevel_levelVector,
      flipLevel_inwardVector, hP.routeStep_edge x (by omega),
      show P.routeLength x - 1 - 0 = a by omega]

/-- **A subdivided route seen from the other end**: the same nodes, the spokes turned round. -/
theorem stripSpoke_edge {κ : ℝ} {m : ℕ} (hm : 0 < m) (x : Fin D.numCrossings × Fin 4) {k : ℕ}
    (hk : k ≤ P.routeLength x * (2 * m)) :
    P.stripNode m (D.edge x) (P.routeLength x * (2 * m) - k) = P.stripNode m x k ∧
      P.stripSpoke κ m (D.edge x) (P.routeLength x * (2 * m) - k) =
        flipLevel (P.stripSpoke κ m x k) := by
  have hl := hP.two_lt_routeLength x
  obtain ⟨a, j, ha, hj, rfl⟩ : ∃ a j, a < P.routeLength x ∧ j ≤ 2 * m ∧ k = a * (2 * m) + j := by
    rcases hk.lt_or_eq with h | h
    · exact ⟨k / (2 * m), k % (2 * m), Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm]),
        (Nat.mod_lt _ (by omega)).le, by rw [Nat.mul_comm]; exact (Nat.div_add_mod k _).symm⟩
    · refine ⟨P.routeLength x - 1, 2 * m, by omega, le_rfl, ?_⟩
      rw [h, Nat.sub_mul, Nat.one_mul, Nat.sub_add_cancel (Nat.le_mul_of_pos_left _ (by omega))]
  have hsplit : P.routeLength x * (2 * m) - (a * (2 * m) + j) =
      (P.routeLength x - 1 - a) * (2 * m) + (2 * m - j) := by
    have : P.routeLength x * (2 * m) =
        (P.routeLength x - 1 - a) * (2 * m) + a * (2 * m) + 2 * m := by
      rw [← Nat.add_mul, ← Nat.succ_mul]
      congr 1
      omega
    omega
  have h0 : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  have hdiv : ((2 * m - j : ℕ) : ℝ) / (2 * m : ℕ) = 1 - (j : ℝ) / (2 * m : ℕ) := by
    rw [Nat.cast_sub hj, sub_div, div_self h0]
  rw [hsplit]
  constructor
  · rw [stripNode_eq hm _ _ (Nat.sub_le _ _), stripNode_eq hm _ _ hj, hdiv,
      show P.routeLength x - 1 - a = P.routeLength x - (a + 1) by omega,
      hP.routeSpot_edge ha, show P.routeLength x - (a + 1) + 1 = P.routeLength x - a by omega,
      hP.routeSpot_edge ha.le, sub_sub_cancel, add_comm]
  · rw [stripSpoke_eq hm _ _ (Nat.sub_le _ _), stripSpoke_eq hm _ _ hj, flipLevel_smul, hdiv,
      show P.routeLength x - 1 - a + 1 = P.routeLength x - a by omega]
    congr 1
    split_ifs with h1 h2 h3 h4 h5 <;> try omega
    · rw [show P.routeLength x - 1 - a = P.routeLength x - (a + 1) by omega,
        hP.vertexSpoke_edge x ha]
    · exact hP.vertexSpoke_edge x ha.le
    · exact hP.innerSpoke_edge x ha _

omit hP in
/-- A vertex spoke between the ends is half the left normal of the sum of the steps. -/
theorem vertexSpoke_eq_routeSum (x : Fin D.numCrossings × Fin 4) {b : ℕ} (h0 : 0 < b)
    (hb : b < P.routeLength x) :
    P.vertexSpoke x b =
      (1 / 2 : ℝ) • !₂[-P.routeSum x b 1, P.routeSum x b 0, 0] := by
  rw [vertexSpoke, if_neg h0.ne', if_pos hb, routeSum, if_pos hb]
  congr 1
  ext i
  generalize P.routeStep x (b - 1) = d
  generalize P.routeStep x b = d'
  fin_cases d <;> fin_cases d' <;> fin_cases i <;>
    simp [levelVector, spacePoint, axisVector]

/-- **The spokes to the left in the frame of the level field.** With the quarter turns of the
push-off into the colour on the left, `e` at the start and `q` on the step, a spoke of a step is
`κ` times the pieces long times half the root of `1 + sin² (π q')`, where `q'` is the part of the
turn made, and points at that angle against the interpolated sum of the steps, level to the left
at nought and up at one. The sign `ε` turns it round for a route that starts under. -/
theorem stripSpoke_eq_turned (halt : D.IsAlternating) {κ : ℝ} {m : ℕ} (hm : 0 < m)
    (x : Fin D.numCrossings × Fin 4) {a j : ℕ} (ha : a < P.routeLength x) (hj : j ≤ 2 * m)
    {τ δ : ℝ} (hτ : τ = (j : ℝ) / (2 * m : ℕ))
    (hδ : δ = (if τ = 0 then 0 else if τ = 1 then 1 else 1 / 2) *
      ((if a = 0 then 1 else 0) + if a + 1 = P.routeLength x then 1 else 0))
    {e : ℤ} (he : e = if a = 0 then (if (x.2 : ℕ) % 2 = 1 then 3 else 1)
      else if (x.2 : ℕ) % 2 = 1 then 0 else 2) :
    let W := (1 - τ) • P.routeSum x a + τ • P.routeSum x (a + 1)
    let A := π / 2 * (e + δ)
    (if (x.2 : ℕ) % 2 = 1 then P.stripSpoke κ m x (a * (2 * m) + j)
      else flipLevel (P.stripSpoke κ m x (a * (2 * m) + j))) =
      (κ / (2 * m : ℕ) * (1 / 2) * √(1 + sin (π * δ) ^ 2)) •
        !₂[-(W 1) * cos A, W 0 * cos A, ‖W‖ * sin A] := by
  intro W A
  have hl := hP.two_lt_routeLength x
  have h0 : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  have hj0 : τ = 0 ↔ j = 0 := by rw [hτ, div_eq_zero_iff]; simp [hm.ne']
  have hj1 : τ = 1 ↔ j = 2 * m := by rw [hτ, div_eq_one_iff_eq h0, Nat.cast_inj]
  have hup : upperSign x = if (x.2 : ℕ) % 2 = 1 then 1 else -1 := rfl
  have hup' : upperSign (D.edge x) = if (x.2 : ℕ) % 2 = 1 then -1 else 1 := by
    have := halt x
    rw [upperSign]
    split_ifs <;> first | rfl | omega
  -- the interpolated sum on the first and the last step
  have hend : ∀ b, (b = 0 ∨ b + 1 = P.routeLength x) → ∀ c, c = b ∨ c = b + 1 →
      P.routeSum x c = (2 : ℝ) • levelVector (P.routeStep x b) 1 0 := fun b hb c hc => by
    have h1 := hP.routeStep_one x
    have h2 := hP.routeStep_sub_two x
    rw [routeSum, two_smul]
    rcases hb with rfl | hb <;> rcases hc with rfl | rfl
    · simp [show 0 < P.routeLength x by omega]
    · simp [show 1 < P.routeLength x by omega, h1]
    · rw [if_pos (by omega), show c - 1 = P.routeLength x - 2 by omega, h2,
        show c = P.routeLength x - 1 by omega]
    · rw [if_neg (by omega), Nat.add_sub_cancel]
  have hWend : (a = 0 ∨ a + 1 = P.routeLength x) →
      W = (2 : ℝ) • levelVector (P.routeStep x a) 1 0 ∧ ‖W‖ = 2 := fun hb => by
    have e : W = (2 : ℝ) • levelVector (P.routeStep x a) 1 0 := by
      simp only [W, hend a hb a (.inl rfl), hend a hb _ (.inr rfl), ← add_smul, sub_add_cancel,
        one_smul]
    refine ⟨e, ?_⟩
    rw [e, norm_smul, EuclideanSpace.norm_eq, Fin.sum_univ_three]
    generalize P.routeStep x a = d
    fin_cases d <;> simp [levelVector, spacePoint, axisVector]
  have hval : P.stripSpoke κ m x (a * (2 * m) + j) = (κ / (2 * m : ℕ) : ℝ) •
      if j = 0 then P.vertexSpoke x a
      else if j = 2 * m then P.vertexSpoke x (a + 1)
      else P.innerSpoke x a τ := by rw [stripSpoke_eq hm x a hj, hτ]
  rw [hval, flipLevel_smul]
  rcases (show a = 0 ∨ (0 < a ∧ a + 1 < P.routeLength x) ∨ (0 < a ∧ a + 1 = P.routeLength x) by
    omega) with rfl | ⟨ha0, ha1⟩ | ⟨ha0, ha1⟩
  · -- the first step
    obtain ⟨eW, nW⟩ := hWend (.inl rfl)
    rw [if_pos rfl, if_neg (show ¬0 + 1 = P.routeLength x by omega), add_zero, mul_one] at hδ
    rw [if_pos rfl] at he
    have hv : P.vertexSpoke x 1 = levelVector (P.routeStep x 0) 0 1 := by
      rw [vertexSpoke, if_neg one_ne_zero, if_pos (by omega), hP.routeStep_one, smul_add,
        ← add_smul]
      norm_num
    rw [nW, eW]
    rcases eq_or_ne j 0 with rfl | hne0
    · rw [if_pos (hj0.2 rfl)] at hδ
      subst hδ
      simp only [if_true, vertexSpoke, A, he, add_zero]
      split_ifs with hx <;> push_cast
      · rw [show π / 2 * 3 = π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_two,
          sin_pi_div_two]
        ext i
        fin_cases i <;> simp [inwardVector, spacePoint, hup, hx]
      · rw [mul_one, cos_pi_div_two, sin_pi_div_two]
        ext i
        fin_cases i <;> simp [inwardVector, spacePoint, flipLevel, hup, hx]
    rw [if_neg (mt hj0.1 hne0)] at hδ
    simp only [if_neg hne0]
    rcases eq_or_ne j (2 * m) with rfl | hne1
    · rw [if_pos (hj1.2 rfl)] at hδ
      subst hδ
      simp only [if_true, hv, A, he]
      split_ifs with hx <;> push_cast
      · rw [show π / 2 * (3 + 1) = 2 * π by ring, cos_two_pi, sin_two_pi, mul_one π, sin_pi]
        ext i
        generalize P.routeStep x 0 = d
        fin_cases d <;> fin_cases i <;> simp [levelVector, spacePoint, axisVector]
      · rw [show π / 2 * (1 + 1) = π by ring, cos_pi, sin_pi, mul_one π, sin_pi]
        ext i
        generalize P.routeStep x 0 = d
        fin_cases d <;> fin_cases i <;>
          simp [levelVector, spacePoint, flipLevel, axisVector]
    rw [if_neg (mt hj1.1 hne1)] at hδ
    subst hδ
    simp only [if_neg hne1, innerSpoke, if_true, A, he]
    have hc : √(1 + sin (π * (1 / 2)) ^ 2) * (√2 / 2) = 1 := by
      rw [mul_one_div, sin_pi_div_two, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, ← mul_div_assoc,
        mul_self_sqrt (by norm_num)]
      norm_num
    split_ifs with hx <;> push_cast
    · rw [show π / 2 * (3 + 1 / 2) = -(π / 4) + 2 * π by ring, cos_add_two_pi, sin_add_two_pi,
        cos_neg, sin_neg, cos_pi_div_four, sin_pi_div_four]
      ext i
      generalize P.routeStep x 0 = d
      generalize √(1 + sin (π * (1 / 2)) ^ 2) = f at hc ⊢
      fin_cases d <;> fin_cases i <;>
        simp [levelVector, inwardVector, spacePoint, axisVector, hup, hx] <;>
        first | linear_combination (κ / (2 * (m : ℝ))) * hc |
          linear_combination -(κ / (2 * (m : ℝ))) * hc
    · rw [show π / 2 * (1 + 1 / 2) = π - π / 4 by ring, cos_pi_sub, sin_pi_sub,
        cos_pi_div_four, sin_pi_div_four]
      ext i
      generalize P.routeStep x 0 = d
      generalize √(1 + sin (π * (1 / 2)) ^ 2) = f at hc ⊢
      fin_cases d <;> fin_cases i <;>
        simp [levelVector, inwardVector, spacePoint, flipLevel, axisVector, hup, hx] <;>
        first | linear_combination (κ / (2 * (m : ℝ))) * hc |
          linear_combination -(κ / (2 * (m : ℝ))) * hc
  · -- a level step
    rw [if_neg ha0.ne', if_neg ha1.ne, add_zero, mul_zero] at hδ
    rw [if_neg ha0.ne'] at he
    subst hδ
    have hmid : (if j = 0 then P.vertexSpoke x a
        else if j = 2 * m then P.vertexSpoke x (a + 1) else P.innerSpoke x a τ) =
        (1 / 2 : ℝ) • !₂[-(W 1), W 0, 0] := by
      have hmix : (if j = 0 then P.vertexSpoke x a
          else if j = 2 * m then P.vertexSpoke x (a + 1) else P.innerSpoke x a τ) =
          (1 - τ) • P.vertexSpoke x a + τ • P.vertexSpoke x (a + 1) := by
        split_ifs with h1 h2
        · simp [hj0.2 h1]
        · simp [hj1.2 h2]
        · rw [innerSpoke, if_neg ha0.ne', if_neg ha1.ne]
      rw [hmix, vertexSpoke_eq_routeSum x ha0 ha, vertexSpoke_eq_routeSum x (by omega) ha1]
      ext i
      fin_cases i <;> simp [W] <;> ring
    rw [hmid]
    simp only [A, he, add_zero, mul_zero, sin_zero]
    split_ifs with hx <;> push_cast
    · ext i
      fin_cases i <;> simp <;> ring
    · rw [show π / 2 * 2 = π by ring, cos_pi, sin_pi]
      ext i
      fin_cases i <;> simp [flipLevel] <;> ring
  · -- the last step
    obtain ⟨eW, nW⟩ := hWend (.inr ha1)
    rw [if_neg ha0.ne', if_pos ha1, zero_add, mul_one] at hδ
    rw [if_neg ha0.ne'] at he
    rw [nW, eW]
    rcases eq_or_ne j 0 with rfl | hne0
    · rw [if_pos (hj0.2 rfl)] at hδ
      subst hδ
      simp only [if_true, vertexSpoke, if_neg ha0.ne', if_pos ha, A, he, add_zero]
      have h2 := hP.routeStep_sub_two x
      rw [show P.routeLength x - 2 = a - 1 by omega,
        show P.routeLength x - 1 = a by omega] at h2
      rw [h2]
      split_ifs with hx <;> push_cast
      · ext i
        generalize P.routeStep x a = d
        fin_cases d <;> fin_cases i <;> simp [levelVector, spacePoint, axisVector] <;> ring
      · rw [show π / 2 * 2 = π by ring, cos_pi, sin_pi]
        ext i
        generalize P.routeStep x a = d
        fin_cases d <;> fin_cases i <;>
          simp [levelVector, spacePoint, flipLevel, axisVector] <;> ring
    rw [if_neg (mt hj0.1 hne0)] at hδ
    simp only [if_neg hne0]
    rcases eq_or_ne j (2 * m) with rfl | hne1
    · rw [if_pos (hj1.2 rfl)] at hδ
      subst hδ
      simp only [if_true, vertexSpoke, if_neg (show a + 1 ≠ 0 by omega),
        if_neg (show ¬a + 1 < P.routeLength x by omega), A, he, mul_one π, sin_pi]
      split_ifs with hx <;> push_cast
      · rw [show π / 2 * (0 + 1) = π / 2 by ring, cos_pi_div_two, sin_pi_div_two]
        ext i
        fin_cases i <;> simp [inwardVector, spacePoint, hup', hx]
      · rw [show π / 2 * (2 + 1) = π / 2 + π by ring, cos_add_pi, sin_add_pi, cos_pi_div_two,
          sin_pi_div_two]
        ext i
        fin_cases i <;> simp [inwardVector, spacePoint, flipLevel, hup', hx]
    rw [if_neg (mt hj1.1 hne1)] at hδ
    subst hδ
    simp only [if_neg hne1, innerSpoke, if_neg ha0.ne', if_pos ha1, A, he]
    have hc : √(1 + sin (π * (1 / 2)) ^ 2) * (√2 / 2) = 1 := by
      rw [mul_one_div, sin_pi_div_two, show (1 : ℝ) + 1 ^ 2 = 2 by norm_num, ← mul_div_assoc,
        mul_self_sqrt (by norm_num)]
      norm_num
    split_ifs with hx <;> push_cast
    · rw [show π / 2 * (0 + 1 / 2) = π / 4 by ring, cos_pi_div_four, sin_pi_div_four]
      ext i
      generalize P.routeStep x a = d
      generalize √(1 + sin (π * (1 / 2)) ^ 2) = f at hc ⊢
      fin_cases d <;> fin_cases i <;>
        simp [levelVector, inwardVector, spacePoint, axisVector, hup', hx] <;>
        first | linear_combination (κ / (2 * (m : ℝ))) * hc |
          linear_combination -(κ / (2 * (m : ℝ))) * hc
    · rw [show π / 2 * (2 + 1 / 2) = π / 4 + π by ring, cos_add_pi, sin_add_pi,
        cos_pi_div_four, sin_pi_div_four]
      ext i
      generalize P.routeStep x a = d
      generalize √(1 + sin (π * (1 / 2)) ^ 2) = f at hc ⊢
      fin_cases d <;> fin_cases i <;>
        simp [levelVector, inwardVector, spacePoint, flipLevel, axisVector, hup', hx] <;>
        first | linear_combination (κ / (2 * (m : ℝ))) * hc |
          linear_combination -(κ / (2 * (m : ℝ))) * hc

section Drawing

variable {E : LinkDiagram} (e : Fin E.numCrossings ≃ Fin D.numCrossings)
  (r : Fin E.numCrossings → Bool)
  (hedge : ∀ x, slotEquiv e r (E.edge x) = D.edge (slotEquiv (D := E.toUnorientedDiagram) e r x))

/-- The level sums of the polygons are the sums along the routes. -/
theorem levelSum_routeDrawing (i : Fin (hP.routeDrawing e r hedge).numPolygons) {k : ℕ}
    {p : (hP.routeDrawing e r hedge).Place} (hp : (hP.routeDrawing e r hedge).place i k = p) :
    let Q := hP.routeDrawing e r hedge
    let x := slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut p.1)
    Polygon.levelSum (Q.size i) (Q.polygon i) k = P.routeSum x p.2 ∧
      Polygon.levelSum (Q.size i) (Q.polygon i) (k + 1) = P.routeSum x (p.2 + 1) := by
  intro Q x
  let S : Q.Place → EuclideanSpace ℝ (Fin 3) := fun y =>
    levelVector (P.routeStep (slotEquiv (D := E.toUnorientedDiagram) e r (E.visitOut y.1)) y.2) 1 0
  have hhor : ∀ (d : Fin 4) (c : ℝ), 0 < c →
      ‖!₂[c * ((axisVector d).1 : ℝ), c * ((axisVector d).2 : ℝ), 0]‖⁻¹ •
        !₂[c * ((axisVector d).1 : ℝ), c * ((axisVector d).2 : ℝ), 0] = levelVector d 1 0 := by
    intro d c hc
    have e : (!₂[c * ((axisVector d).1 : ℝ), c * ((axisVector d).2 : ℝ), 0] :
        EuclideanSpace ℝ (Fin 3)) = c • levelVector d 1 0 := by
      ext j; fin_cases j <;> simp [levelVector, spacePoint]
    have n1 : ‖levelVector d 1 0‖ = 1 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three]
      fin_cases d <;> simp [levelVector, spacePoint, axisVector]
    rw [e, norm_smul, n1, mul_one, smul_smul, Real.norm_of_nonneg hc.le, inv_mul_cancel₀ hc.ne',
      one_smul]
  have hm : (0 : ℝ) < Q.size i := Nat.cast_pos.2 (Q.size_pos i)
  have hedgeVal : ∀ l, Polygon.levelEdge (Q.size i) (Q.polygon i) l = S (Q.place i l) := fun l => by
    have hs := hP.step_routeDrawing e r hedge (Q.place i l)
    rw [LinkDiagram.PathDrawing.step] at hs
    have h0 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) hs
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) hs
    simp only [PiLp.sub_apply, (LinkDiagram.planar_apply _).1, Matrix.cons_val_zero] at h0
    simp only [PiLp.sub_apply, (LinkDiagram.planar_apply _).2, Matrix.cons_val_one,
      Matrix.cons_val_zero] at h1
    rw [Polygon.levelEdge, LinkDiagram.PathDrawing.velocity_polygon]
    simp only [PiLp.smul_apply, PiLp.sub_apply, smul_eq_mul]
    rw [h0, h1]
    exact hhor _ _ hm
  have hpred : ∀ l, Polygon.levelSum (Q.size i) (Q.polygon i) l =
      S (Q.place i l) + S (Q.next.symm (Q.place i l)) := fun l => by
    rw [Polygon.levelSum, hedgeVal, hedgeVal]
    congr 2
    rw [eq_comm, Equiv.symm_apply_eq, ← Q.place_succ, Nat.add_assoc,
      Nat.sub_add_cancel (Q.size_pos i), Q.place_add_size]
  have hstraight : ∀ w, S (Q.next.symm (Q.atVisit w)) = S (Q.atVisit w) := fun w => by
    have h := Q.step_pred_atVisit w
    rw [hP.step_routeDrawing, hP.step_routeDrawing] at h
    have h1 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 0) h
    have h2 := congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h
    simp at h1 h2
    ext j
    fin_cases j <;> simp [S, levelVector, spacePoint, h1, h2]
  obtain ⟨w, b, hb⟩ := p
  have hb' : b < P.routeLength x := hb
  have hS : ∀ c hc, S ⟨w, c, hc⟩ = levelVector (P.routeStep x c) 1 0 := fun _ _ => rfl
  refine ⟨?_, ?_⟩
  · rw [hpred, hp, hS, routeSum, if_pos hb', add_comm]
    congr 1
    rcases b with _ | c
    · exact (hstraight w).trans (hS 0 _)
    · have : Q.next ⟨w, c, Nat.lt_of_succ_lt hb⟩ = ⟨w, c + 1, hb⟩ := by
        show Q.nextFun _ = _
        rw [LinkDiagram.PathDrawing.nextFun, dif_pos hb]
      rw [(Equiv.symm_apply_eq Q.next).2 this.symm, hS, Nat.add_sub_cancel]
  · suffices key : S (Q.next ⟨w, b, hb⟩) = levelVector
        (P.routeStep x (if b + 1 < P.routeLength x then b + 1 else b)) 1 0 by
      rw [hpred, Q.place_succ, hp, Equiv.symm_apply_apply, hS, key, routeSum, add_comm]
      simp only [Nat.add_sub_cancel]
    by_cases h : b + 1 < P.routeLength x
    · have e : Q.next ⟨w, b, hb⟩ = ⟨w, b + 1, h⟩ := by
        show Q.nextFun _ = _
        exact dif_pos h
      rw [e, hS (b + 1) h, if_pos h]
    · have e : Q.next ⟨w, b, hb⟩ = Q.atVisit (E.visitPerm w) := by
        show Q.nextFun _ = _
        exact dif_neg h
      rw [e, if_neg h, ← hstraight, ← e, Equiv.symm_apply_apply, hS]

end Drawing

end IsValid

end Canon.UnorientedDiagram.Layout
