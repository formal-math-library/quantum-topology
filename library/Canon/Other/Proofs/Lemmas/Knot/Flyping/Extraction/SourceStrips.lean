import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceCover
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.SourceRoutes
import Canon.Other.Proofs.Lemmas.Knot.StripComplex.Basic

/-!
# Strips in the pushed surfaces along the routes of a layout

Each step of a route is cut into an even number of pieces. At their ends spokes point to the left,
level along the flat steps, down the slanted face along the end steps and straight down or up at
the visits. The strip of these spokes, with diagonals from the even ends, lies in the surface
over the region to the left of the route, once that is pushed at its creases. The pushes move no
point of the routes.

## Main definitions

* `Canon.UnorientedDiagram.Layout.stripNode`, `Canon.UnorientedDiagram.Layout.stripSpoke`: the
  subdivided route and its spokes.

## Main results

* `Canon.UnorientedDiagram.Layout.IsValid.exists_sourceStrips`
-/

noncomputable section

open Set

namespace Canon.UnorientedDiagram.Layout

variable {D : UnorientedDiagram} (P : D.Layout)

/-- The level vector with given parts along a direction and to its left. -/
def levelVector (d : Fin 4) (α β : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (α * (axisVector d).1 + β * (axisVector (d + 1)).1,
    α * (axisVector d).2 + β * (axisVector (d + 1)).2) 0

/-- The vertical vector from the start of a route towards its crossing. -/
def inwardVector (x : Fin D.numCrossings × Fin 4) : EuclideanSpace ℝ (Fin 3) :=
  spacePoint (0, 0) (-upperSign x)

/-- The direction of a spoke at a vertex of a route: vertical at the two visits, else between the
normals to the left of the two steps. -/
def vertexSpoke (x : Fin D.numCrossings × Fin 4) (a : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  if a = 0 then inwardVector x
  else if a < P.routeLength x then
    (1 / 2 : ℝ) • (levelVector (P.routeStep x (a - 1)) 0 1 + levelVector (P.routeStep x a) 0 1)
  else inwardVector (D.edge x)

/-- The direction of a spoke inside a step: down the slanted face on the end steps. -/
def innerSpoke (x : Fin D.numCrossings × Fin 4) (a : ℕ) (τ : ℝ) : EuclideanSpace ℝ (Fin 3) :=
  if a = 0 then levelVector (P.routeStep x 0) 0 1 + inwardVector x
  else if a + 1 = P.routeLength x then levelVector (P.routeStep x a) 0 1 + inwardVector (D.edge x)
  else (1 - τ) • P.vertexSpoke x a + τ • P.vertexSpoke x (a + 1)

/-- The vertices of a route with each step cut into `2 * m` equal pieces. -/
def stripNode (m : ℕ) (x : Fin D.numCrossings × Fin 4) (k : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  (1 - (k % (2 * m) : ℕ) / (2 * m : ℕ) : ℝ) • P.spotPoint (P.routeSpot x (k / (2 * m))) +
    ((k % (2 * m) : ℕ) / (2 * m : ℕ) : ℝ) • P.spotPoint (P.routeSpot x (k / (2 * m) + 1))

/-- The spokes at the vertices of a subdivided route, a share `κ` of a piece long. -/
def stripSpoke (κ : ℝ) (m : ℕ) (x : Fin D.numCrossings × Fin 4) (k : ℕ) :
    EuclideanSpace ℝ (Fin 3) :=
  (κ / (2 * m : ℕ) : ℝ) •
    if k % (2 * m) = 0 then P.vertexSpoke x (k / (2 * m))
    else P.innerSpoke x (k / (2 * m)) ((k % (2 * m) : ℕ) / (2 * m : ℕ))

variable {P}

/-- A point of a subdivided step. -/
theorem stripNode_eq {m : ℕ} (hm : 0 < m) (x : Fin D.numCrossings × Fin 4) (a : ℕ) {j : ℕ}
    (hj : j ≤ 2 * m) :
    P.stripNode m x (a * (2 * m) + j) =
      (1 - (j : ℝ) / (2 * m : ℕ)) • P.spotPoint (P.routeSpot x a) +
        ((j : ℝ) / (2 * m : ℕ)) • P.spotPoint (P.routeSpot x (a + 1)) := by
  have h0 : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  rcases hj.lt_or_eq with h | rfl
  · have e1 : (a * (2 * m) + j) % (2 * m) = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]
    have e2 : (a * (2 * m) + j) / (2 * m) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
    rw [stripNode, e1, e2]
  · rw [stripNode, show a * (2 * m) + 2 * m = (a + 1) * (2 * m) by ring, Nat.mul_mod_left,
      Nat.mul_div_cancel _ (by omega), div_self h0]
    simp

/-- A spoke of a subdivided step. -/
theorem stripSpoke_eq {κ : ℝ} {m : ℕ} (hm : 0 < m) (x : Fin D.numCrossings × Fin 4) (a : ℕ)
    {j : ℕ} (hj : j ≤ 2 * m) :
    P.stripSpoke κ m x (a * (2 * m) + j) = (κ / (2 * m : ℕ) : ℝ) •
      if j = 0 then P.vertexSpoke x a
      else if j = 2 * m then P.vertexSpoke x (a + 1)
      else P.innerSpoke x a ((j : ℝ) / (2 * m : ℕ)) := by
  rcases hj.lt_or_eq with h | rfl
  · have e1 : (a * (2 * m) + j) % (2 * m) = j := by
      rw [Nat.mul_add_mod_self_right, Nat.mod_eq_of_lt h]
    have e2 : (a * (2 * m) + j) / (2 * m) = a := by
      rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt h, Nat.zero_add]
    rw [stripSpoke, e1, e2]
    split_ifs with h1 h2 <;> first | rfl | omega
  · rw [stripSpoke, show a * (2 * m) + 2 * m = (a + 1) * (2 * m) by ring, Nat.mul_mod_left,
      Nat.mul_div_cancel _ (by omega), if_pos rfl, if_neg (by omega), if_pos rfl]

/-- The tip of the spoke at a node of a slanted step, by the coordinates of its flank. -/
def slantedTip (y : Flank D) (κ : ℝ) (m j : ℕ) : EuclideanSpace ℝ (Fin 3) :=
  P.flankPoint y ((j : ℝ) / (2 * m : ℕ))
    (if j = 0 then 0 else κ / (2 * m : ℕ))
    (1 - (j : ℝ) / (2 * m : ℕ) - if j = 2 * m then 0 else κ / (2 * m : ℕ))

/-- Points of a flank combine coordinatewise. -/
theorem flankPoint_combo (y : Flank D) {r s t : ℝ} (h : r + s + t = 1)
    (A B Z A' B' Z' A'' B'' Z'' : ℝ) :
    r • P.flankPoint y A B Z + s • P.flankPoint y A' B' Z' + t • P.flankPoint y A'' B'' Z'' =
      P.flankPoint y (r * A + s * A' + t * A'') (r * B + s * B' + t * B'')
        (r * Z + s * Z' + t * Z'') := by
  obtain rfl : t = 1 - r - s := by linarith
  ext i
  fin_cases i <;> simp [flankPoint, spacePoint] <;> ring

/-- Level points combine coordinatewise. -/
theorem levelPoint_combo (v : ℤ × ℤ) (d : Fin 4) {r s t : ℝ} (h : r + s + t = 1)
    (A B A' B' A'' B'' : ℝ) :
    r • levelPoint v d A B + s • levelPoint v d A' B' + t • levelPoint v d A'' B'' =
      levelPoint v d (r * A + s * A' + t * A'') (r * B + s * B' + t * B'') := by
  obtain rfl : t = 1 - r - s := by linarith
  ext i
  fin_cases i <;> simp [levelPoint, spacePoint] <;> ring

/-- Half the sum of two left normals, of which neither direction turns back on the other. -/
theorem exists_halfTurn_eq {d e : Fin 4} (h : e ≠ d + 2) :
    ∃ α β : ℝ, -(1 / 2) ≤ α ∧ α ≤ 1 / 2 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      (1 / 2 : ℝ) • (levelVector d 0 1 + levelVector e 0 1) = levelVector d α β ∧
      (α < 0 → e = d + 1) ∧ (0 < α → e = d - 1) := by
  rcases (show e = d ∨ e = d + 1 ∨ e = d - 1 by omega) with he | he | he <;> subst he
  · refine ⟨0, 1, by norm_num, by norm_num, by norm_num, le_rfl, ?_,
      fun g => absurd g (lt_irrefl 0), fun g => absurd g (lt_irrefl 0)⟩
    ext i; fin_cases i <;> simp [levelVector, spacePoint] <;> ring
  · refine ⟨-(1 / 2), 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_, fun _ => rfl,
      fun g => absurd g (by norm_num)⟩
    ext i; fin_cases d <;> fin_cases i <;> simp [levelVector, axisVector, spacePoint]
  · refine ⟨1 / 2, 1 / 2, by norm_num, by norm_num, by norm_num, by norm_num, ?_,
      fun g => absurd g (by norm_num), fun _ => rfl⟩
    ext i; fin_cases d <;> fin_cases i <;> simp [levelVector, axisVector, spacePoint]

/-- A triangle is in a set that has all combinations of its corners. -/
theorem triangle_subset {E : Type*} [AddCommGroup E] [Module ℝ E] {a b c : E} {T : Set E}
    (h : ∀ r s t : ℝ, 0 ≤ r → 0 ≤ s → 0 ≤ t → r + s + t = 1 → r • a + s • b + t • c ∈ T) :
    convexHull ℝ {a, b, c} ⊆ T := fun p hp => by
  classical
  obtain ⟨r, s, t, hr, hs, ht, h1, rfl⟩ :=
    exists_weights_of_mem_triangle (p := id) (a := a) (b := b) (c := c) (x := p) (by simpa using hp)
  exact h r s t hr hs ht h1

namespace IsValid

variable (hP : P.IsValid)
include hP

/-- The vertices at the two ends of a first step. -/
theorem spotPoint_routeSpot_first (x : Fin D.numCrossings × Fin 4) (σ : Bool) :
    P.spotPoint (P.routeSpot x 0) = P.flankPoint (x, σ) 0 0 1 ∧
      P.spotPoint (P.routeSpot x 1) = P.flankPoint (x, σ) 1 0 0 := by
  have hl := hP.two_lt_routeLength x
  refine ⟨by rw [routeSpot, if_pos rfl]; exact (spotPoint_endSpot (x, σ)).1, ?_⟩
  rw [routeSpot, if_neg one_ne_zero, if_pos (by omega),
    show P.routePoint x 1 = P.crossingPoint x.1 + axisVector (P.armDirection x) by
      rw [IsValid.routePoint_succ (show 0 < P.routeLength x by omega), IsValid.routePoint_zero,
        hP.routeStep_zero]]
  ext i
  fin_cases i <;> simp [spotPoint, flankPoint, spacePoint, toPlane]

omit hP in
/-- The tip at a node of a level step, given the spokes at its two ends. -/
theorem exists_levelTip {v : ℤ × ℤ} {d : Fin 4} {κ : ℝ} {n j : ℕ} {α₀ β₀ α₁ β₁ : ℝ}
    (h8 : 1 / (n : ℝ) ≤ 1 / 8) (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) (hj : j ≤ n)
    (l0 : -(1 / 2) ≤ α₀) (u0 : α₀ ≤ 1 / 2) (n0 : 0 ≤ β₀) (m0 : β₀ ≤ 1)
    (l1 : -(1 / 2) ≤ α₁) (u1 : α₁ ≤ 1 / 2) (n1 : 0 ≤ β₁) (m1 : β₁ ≤ 1) :
    let h := 1 / (n : ℝ)
    ∃ A B, levelPoint v d (j * h) 0 + (κ * h) • (if j = 0 then levelVector d α₀ β₀
        else if j = n then levelVector d α₁ β₁
        else (1 - j * h) • levelVector d α₀ β₀ + (j * h) • levelVector d α₁ β₁) =
          levelPoint v d A B ∧
      0 ≤ B ∧ B ≤ 1 / 2 ∧ -(1 / 2) ≤ A ∧ A ≤ 3 / 2 ∧ (A < 0 → α₀ < 0) ∧ (1 < A → 0 < α₁) := by
  intro h
  have h0 : 0 ≤ h := by positivity
  set k := κ * h with hk
  have k0 : 0 ≤ k := mul_nonneg hκ.le h0
  have k1 : k ≤ 1 / 16 := by nlinarith
  have k2 : k ≤ h / 2 := by nlinarith
  have add : ∀ α β : ℝ, levelPoint v d (j * h) 0 + k • levelVector d α β =
      levelPoint v d (j * h + k * α) (k * β) := fun α β => by
    ext i; fin_cases i <;> simp [levelPoint, levelVector, spacePoint] <;> ring
  split_ifs with e0 en
  · subst e0
    have t0 : -(1 / 2 : ℝ) ≤ k * α₀ ∧ k * α₀ ≤ 1 / 2 :=
      ⟨by nlinarith, by nlinarith⟩
    refine ⟨_, _, add α₀ β₀, mul_nonneg k0 n0, by nlinarith, ?_, ?_, fun hA => ?_,
      fun hA => absurd hA ?_⟩ <;> simp only [Nat.cast_zero, zero_mul, zero_add] at *
    · exact t0.1
    · linarith [t0.2]
    · exact neg_of_mul_neg_right hA k0
    · linarith [t0.2]
  · subst en
    have one : (j : ℝ) * h = 1 := by
      simp only [h]
      rw [mul_one_div, div_self (Nat.cast_ne_zero.2 e0)]
    have t1 : -(1 / 2 : ℝ) ≤ k * α₁ ∧ k * α₁ ≤ 1 / 2 :=
      ⟨by nlinarith, by nlinarith⟩
    refine ⟨_, _, add α₁ β₁, mul_nonneg k0 n1, by nlinarith, ?_, ?_, fun hA => absurd hA ?_,
      fun hA => ?_⟩ <;> rw [one] at *
    · linarith [t1.1]
    · linarith [t1.2]
    · linarith [t1.1]
    · exact pos_of_mul_pos_right (by linarith) k0
  · set τ := (j : ℝ) * h with hτ
    have j1 : h ≤ τ := le_mul_of_one_le_left h0 (by exact_mod_cast Nat.pos_of_ne_zero e0)
    have j2 : τ + h ≤ 1 := by
      have hn : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
      have : ((j : ℝ) + 1) * h ≤ n * h := mul_le_mul_of_nonneg_right
        (by exact_mod_cast (show j + 1 ≤ n by omega)) h0
      rw [show (n : ℝ) * h = 1 by simp only [h]; field_simp] at this
      linarith
    have a1 : -(1 / 2) ≤ (1 - τ) * α₀ + τ * α₁ := by nlinarith
    have a2 : (1 - τ) * α₀ + τ * α₁ ≤ 1 / 2 := by nlinarith
    have b0 : 0 ≤ (1 - τ) * β₀ + τ * β₁ := by nlinarith
    have b1 : (1 - τ) * β₀ + τ * β₁ ≤ 1 := by nlinarith
    have mix : (1 - τ) • levelVector d α₀ β₀ + τ • levelVector d α₁ β₁ =
        levelVector d ((1 - τ) * α₀ + τ * α₁) ((1 - τ) * β₀ + τ * β₁) := by
      ext i; fin_cases i <;> simp [levelVector, spacePoint] <;> ring
    have lo := mul_le_mul_of_nonneg_left a1 k0
    have up := mul_le_mul_of_nonneg_left a2 k0
    refine ⟨_, _, (congrArg _ (congrArg _ mix)).trans (add _ _), mul_nonneg k0 b0, by nlinarith,
      by linarith, by linarith, fun hA => absurd hA (by linarith),
      fun hA => absurd hA (by linarith)⟩

section Pushed

variable {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2) {m : Fin D.numCrossings × Fin 4 → ℕ}
  (hm : ∀ x, 4 ≤ m x) {G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3)}
  (hG : ⇑G.symm = pushes (P.cellFun fun x => 1 / ((2 * m x : ℕ) : ℝ))
    (P.creaseTarget κ fun x => 1 / ((2 * m x : ℕ) : ℝ))
    (P.creasePoint fun x => 1 / ((2 * m x : ℕ) : ℝ)))

include hm

omit hP in
/-- The pieces are short. -/
theorem mesh_bounds (x : Fin D.numCrossings × Fin 4) :
    0 < 1 / ((2 * m x : ℕ) : ℝ) ∧ 1 / ((2 * m x : ℕ) : ℝ) ≤ 1 / 8 := by
  have h8 : (8 : ℝ) ≤ ((2 * m x : ℕ) : ℝ) := by
    have := hm x; exact_mod_cast (show 8 ≤ 2 * m x by omega)
  exact ⟨one_div_pos.2 (by linarith), one_div_le_one_div_of_le (by norm_num) h8⟩

include hκ hκ' hG

/-- The strip on a piece of a slanted step lies in the pushed surface on its side. -/
theorem slanted_piece_subset (y : Flank D) {e o : ℕ} (he : Even e) (heo : o = e + 1 ∨ e = o + 1)
    (hle : e ≤ 2 * m y.1) (hlo : o ≤ 2 * m y.1) :
    let p := fun j : ℕ =>
      P.flankPoint y ((j : ℝ) / (2 * m y.1 : ℕ)) 0 (1 - (j : ℝ) / (2 * m y.1 : ℕ))
    let T := G '' P.regionSpace (P.flankSquare y)
    convexHull ℝ {p o, p e, P.slantedTip y κ (m y.1) o} ⊆ T ∧
      convexHull ℝ {p e, P.slantedTip y κ (m y.1) e, P.slantedTip y κ (m y.1) o} ⊆ T := by
  intro p T
  have hl' : κ ≤ 1 / 2 := hκ'
  have hb : ∀ x, 0 < 1 / ((2 * m x : ℕ) : ℝ) := fun x => (mesh_bounds hm x).1
  have hb' : ∀ x, 1 / ((2 * m x : ℕ) : ℝ) ≤ 1 / 8 := fun x => (mesh_bounds hm x).2
  obtain ⟨q, rfl⟩ := he
  set n := 2 * m y.1 with hn
  set h : ℝ := 1 / (n : ℝ) with hh
  have h0 : 0 < h := hb y.1
  have hnh : (n : ℝ) * h = 1 := by
    rw [hh]; field_simp; exact div_self (by
      have := hm y.1; exact_mod_cast (show n ≠ 0 by omega))
  have hdiv : ∀ j : ℕ, (j : ℝ) / (n : ℝ) = j * h := fun j => by rw [hh]; ring
  have ho0 : o ≠ 0 := by omega
  have hon : o ≠ n := by omega
  have o1 : (1 : ℝ) ≤ (o : ℝ) := by exact_mod_cast Nat.one_le_iff_ne_zero.2 ho0
  have o2 : (o : ℝ) + 1 ≤ n := by exact_mod_cast (show o + 1 ≤ n by omega)
  have hκh : κ / (n : ℝ) = κ * h := by rw [hh]; ring
  simp only [slantedTip, p, hdiv, hκh, if_neg ho0, if_neg hon, ← hn]
  constructor
  · refine triangle_subset fun r s t hr hs ht h1 => ?_
    rw [flankPoint_combo y h1]
    have e1 : ((q + q : ℕ) : ℝ) ≤ n := by exact_mod_cast hle
    have e0 : (0 : ℝ) ≤ ((q + q : ℕ) : ℝ) := Nat.cast_nonneg _
    refine hP.slanted_mem_pushed hκ hl' hb hb' hG y ?_ ?_ ?_ ?_
    · linear_combination h1
    · nlinarith [mul_nonneg (mul_nonneg ht hκ.le) h0.le]
    · have : t ≤ r * o + s * ((q + q : ℕ) : ℝ) + t * o := by nlinarith
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hκ.le h0.le)]
    · have : t ≤ (r + s + t) * n - (r * o + s * ((q + q : ℕ) : ℝ) + t * o) := by nlinarith
      rw [h1, one_mul] at this
      nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hκ.le h0.le)]
  · refine triangle_subset fun r s t hr hs ht h1 => ?_
    rw [flankPoint_combo y h1]
    rcases Nat.eq_zero_or_pos (q + q) with hq | hq
    · obtain rfl : o = 1 := by omega
      rw [hq, if_pos rfl, if_neg (show 0 ≠ n by omega)]
      convert hP.visit_mem_pushed hκ hl' hb hb' hG y ht hs (show t + s ≤ 1 by linarith) hκ.le
        (show κ ≤ 2 by linarith) using 2 <;> simp only [← hn, ← hh] <;> push_cast
      · ring
      · ring
      · linear_combination h1
    rcases hle.lt_or_eq with hqn | hqn
    · rw [if_neg hq.ne', if_neg hqn.ne]
      have e1 : ((q + q : ℕ) : ℝ) + 1 ≤ n := by exact_mod_cast hqn
      have e0 : (1 : ℝ) ≤ ((q + q : ℕ) : ℝ) := by exact_mod_cast hq
      refine hP.slanted_mem_pushed hκ hl' hb hb' hG y ?_ ?_ ?_ ?_
      · linear_combination h1
      · nlinarith [mul_nonneg (mul_nonneg hs hκ.le) h0.le, mul_nonneg (mul_nonneg ht hκ.le) h0.le]
      · have : s + t ≤ r * ((q + q : ℕ) : ℝ) + s * ((q + q : ℕ) : ℝ) + t * o := by nlinarith
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hκ.le h0.le)]
      · have : s + t ≤ (r + s + t) * n -
            (r * ((q + q : ℕ) : ℝ) + s * ((q + q : ℕ) : ℝ) + t * o) := by nlinarith
        rw [h1, one_mul] at this
        nlinarith [mul_le_mul_of_nonneg_left this (mul_nonneg hκ.le h0.le)]
    · rw [if_neg hq.ne', if_pos hqn]
      have hne : ∀ c, P.crossingPoint y.1.1 + axisVector (P.armDirection y.1) +
          axisVector (P.flankAxis y) ≠ P.crossingPoint c := fun c hc => by
        have hlen := hP.two_lt_routeLength y.1
        have e := IsValid.routePoint_succ (show 0 < P.routeLength y.1 by omega)
        rw [IsValid.routePoint_zero, hP.routeStep_zero] at e
        rw [← e] at hc
        rcases hP.eq_of_add_eq_crossingPoint (by omega) hc with ⟨-, hk⟩ | ⟨hk, -⟩
        · rw [hP.routeStep_zero, flankAxis] at hk
          split_ifs at hk <;> omega
        · omega
      have ecast : ((q + q : ℕ) : ℝ) = n := by exact_mod_cast hqn
      have eo : (o : ℝ) = n - 1 := by
        rw [eq_sub_iff_add_eq]; exact_mod_cast (show o + 1 = n by omega)
      convert hP.foot_mem_pushed hκ hl' hb hb' hG y ht hs (show t + s ≤ 1 by linarith) hκ.le
        (show κ ≤ 2 by linarith) hne using 2 <;> simp only [← hn, ← hh, ecast, eo]
      · linear_combination (r + s + t) * hnh + h1
      · ring
      · linear_combination (-(r + s + t)) * hnh

omit hκ hκ' hm hG in
/-- The spoke at an inner vertex, in the coordinates of either of its steps. -/
theorem exists_vertexSpoke_eq {x : Fin D.numCrossings × Fin 4} {a : ℕ}
    (ha : a + 1 < P.routeLength x) (d : Fin 4)
    (hd : d = P.routeStep x a ∨ d = P.routeStep x (a + 1)) :
    ∃ α β : ℝ, -(1 / 2) ≤ α ∧ α ≤ 1 / 2 ∧ 0 ≤ β ∧ β ≤ 1 ∧
      P.vertexSpoke x (a + 1) = levelVector d α β ∧
      (d = P.routeStep x (a + 1) → α < 0 → P.routeStep x a = d + 1) ∧
      (d = P.routeStep x a → 0 < α → P.routeStep x (a + 1) = d - 1) := by
  have hne := (hP.routePoint_ne a.succ_pos ha).2
  rw [show a.succ - 1 = a from rfl, Nat.succ_eq_add_one] at hne
  rw [vertexSpoke, if_neg a.succ_ne_zero, if_pos ha, Nat.add_sub_cancel]
  rcases hd with rfl | rfl
  · obtain ⟨α, β, b1, b2, b3, b4, e, g1, g2⟩ := exists_halfTurn_eq hne
    refine ⟨α, β, b1, b2, b3, b4, e, fun hw hα => ?_, fun _ => g2⟩
    have := g1 hα
    omega
  · obtain ⟨α, β, b1, b2, b3, b4, e, g1, g2⟩ :=
      exists_halfTurn_eq (d := P.routeStep x (a + 1)) (e := P.routeStep x a) (by omega)
    refine ⟨α, β, b1, b2, b3, b4, by rw [add_comm]; exact e, fun _ => g1, fun hu hα => ?_⟩
    have := g2 hα
    omega

/-- A point by a level step, to its left, lies in the pushed surface. -/
theorem level_step_mem {x : Fin D.numCrossings × Fin 4} {a : ℕ} (ha : a + 2 < P.routeLength x)
    {A B : ℝ} (hB : 0 ≤ B) (hB' : B ≤ 1 / 2) (hA : -(1 / 2) ≤ A) (hA' : A ≤ 3 / 2)
    (hlo : A < 0 → P.routeStep x a = P.routeStep x (a + 1) + 1)
    (hhi : 1 < A → P.routeStep x (a + 2) = P.routeStep x (a + 1) - 1) :
    levelPoint (P.routePoint x (a + 1)) (P.routeStep x (a + 1)) A B ∈
      G '' P.regionSpace (P.sectorSquare x) := by
  have hb : ∀ x, 0 < 1 / ((2 * m x : ℕ) : ℝ) := fun x => (mesh_bounds hm x).1
  have hb' : ∀ x, 1 / ((2 * m x : ℕ) : ℝ) ≤ 1 / 8 := fun x => (mesh_bounds hm x).2
  set v := P.routePoint x (a + 1) with hv
  set d := P.routeStep x (a + 1) with hd
  have hw : P.routePoint x (a + 2) = v + axisVector d := IsValid.routePoint_succ (by omega)
  have hvc := (hP.routePoint_ne a.succ_pos (show a + 1 < P.routeLength x by omega)).1
  have hwc := (hP.routePoint_ne (a + 1).succ_pos (show a + 2 < P.routeLength x by omega)).1
  have hvs : P.IsSide v d := hP.isSide_routeStep (by omega)
  have hws : P.IsSide (v + axisVector d) (P.routeStep x (a + 2)) :=
    hw ▸ hP.isSide_routeStep (show a + 2 < P.routeLength x by omega)
  have hreg : P.SameRegion (squareAt v d) (P.sectorSquare x) :=
    hP.sameRegion_leftSquare (i := a + 1) (by omega)
  have hnv : ∀ c, v + axisVector (d + 1) ≠ P.crossingPoint c := fun c hc => by
    rcases hP.eq_of_add_eq_crossingPoint (show a + 1 < P.routeLength x by omega) hc with
      ⟨h0, hk⟩ | ⟨-, hk⟩
    · subst h0; have := hP.routeStep_one x; simp only [hd, zero_add] at hk; omega
    · rw [← hd] at hk; omega
  have hnw : ∀ c, v + axisVector d + axisVector (d + 1) ≠ P.crossingPoint c := fun c hc => by
    rw [← hw] at hc
    rcases hP.eq_of_add_eq_crossingPoint (i := a + 1) (show a + 2 < P.routeLength x from ha) hc
      with ⟨h0, -⟩ | ⟨h0, hk⟩
    · omega
    · have := hP.routeStep_sub_two x
      rw [show P.routeLength x - 2 = a + 1 by omega,
        show P.routeLength x - 1 = a + 2 by omega, ← hd] at this
      rw [show a + 1 + 1 = a + 2 from rfl] at hk
      omega
  have hback : v + axisVector d + axisVector (d + 1 + 1) = v := by
    rw [show d + 1 + 1 = d + 2 by omega, axisVector_add_two, add_neg_cancel_right]
  have convert_mem : ∀ {u : ℤ × ℤ} {q : Fin 4} {α β : ℝ}, P.SameRegion (squareAt u q)
      (P.sectorSquare x) → levelPoint v d A B = levelPoint u q α β →
      levelPoint u q α β ∈ G '' P.regionSpace (squareAt u q) →
      levelPoint v d A B ∈ G '' P.regionSpace (P.sectorSquare x) := fun hr he hm' => by
    rwa [regionSpace_congr hr, ← he] at hm'
  rcases lt_or_ge A 0 with h0 | h0
  · have hp := hlo h0
    have undrawn : ∀ k, (k = d + 1 ∨ k = d + 2) → ¬P.IsSide v k := fun k hk hs => by
      rcases hP.eq_or_eq_of_isSide_route (show a + 1 < P.routeLength x by omega) hs with g | g <;>
        rw [← hd] at * <;> omega
    have hnc : ∀ k, (k = d + 1 ∨ k = d + 2) → ∀ c, v + axisVector k ≠ P.crossingPoint c :=
      fun k hk c hc => undrawn k hk (by rw [← isSide_add, hc]; exact hP.isSide_crossingPoint c _)
    refine convert_mem (u := v) (q := d + 1) (α := B) (β := -A) ?_ ?_
      (level_mem_pushed hκ hκ' hb hb' hG (hP.squareAt_mem_box hvs _) hvc (hnc _ (.inl rfl))
        (hnc _ (.inr (by omega))) ⟨hB, hB'⟩ ⟨by linarith, by linarith⟩)
    · refine .trans (.rel _ _ ⟨v, d + 1, undrawn _ (.inl rfl), rfl, ?_⟩) hreg
      rw [add_sub_cancel_right]
    · simp only [levelPoint, show d + 1 + 1 = d + 2 by omega, axisVector_add_two]
      congr 1; ext <;> simp <;> ring
  rcases le_or_gt A (1 / 2) with h1 | h1
  · exact convert_mem (u := v) (q := d) hreg rfl (level_mem_pushed hκ hκ' hb hb' hG
      (hP.squareAt_mem_box hvs _) hvc (fun c => hw ▸ hwc c) hnv ⟨h0, h1⟩ ⟨hB, hB'⟩)
  rcases le_or_gt A 1 with h2 | h2
  · refine convert_mem (u := v + axisVector d) (q := d + 1) (α := B) (β := 1 - A) ?_ ?_
      (level_mem_pushed hκ hκ' hb hb' hG (hP.squareAt_mem_box hws _) (fun c => hw ▸ hwc c) hnw
        (fun c => hback.symm ▸ hvc c) ⟨hB, hB'⟩ ⟨by linarith, by linarith⟩)
    · rwa [(squareAt_add v d).1]
    · simp only [levelPoint, show d + 1 + 1 = d + 2 by omega, axisVector_add_two]
      congr 1; ext <;> simp <;> ring
  · have hn := hhi h2
    have undrawn : ∀ k, (k = d ∨ k = d + 1) → ¬P.IsSide (P.routePoint x (a + 2)) k :=
      fun k hk hs => by
        rcases hP.eq_or_eq_of_isSide_route (i := a + 1) ha hs with g | g
        · rw [show a + 1 + 1 = a + 2 from rfl] at g; omega
        · rw [← hd] at g; omega
    have hnc : ∀ k, (k = d ∨ k = d + 1) → ∀ c, v + axisVector d + axisVector k ≠
        P.crossingPoint c := fun k hk c hc => undrawn k hk (by
      rw [← isSide_add, hw, hc]; exact hP.isSide_crossingPoint c _)
    refine convert_mem (u := v + axisVector d) (q := d) (α := A - 1) (β := B) ?_ ?_
      (level_mem_pushed hκ hκ' hb hb' hG (hP.squareAt_mem_box hws _) (fun c => hw ▸ hwc c)
        (hnc _ (.inl rfl)) (hnc _ (.inr rfl)) ⟨by linarith, by linarith⟩ ⟨hB, hB'⟩)
    · refine .trans (SameRegion.symm (.rel _ _ ⟨v + axisVector d, d + 1, ?_, rfl, ?_⟩)) ?_
      · rw [← hw]; exact undrawn _ (.inr rfl)
      · rw [add_sub_cancel_right]
      · rwa [(squareAt_add v d).1]
    · simp only [levelPoint]
      congr 1; ext <;> simp <;> ring

/-- The strip on a piece of a level step lies in the pushed surface to the left. -/
theorem level_piece_subset {x : Fin D.numCrossings × Fin 4} {a e o : ℕ}
    (ha : a + 2 < P.routeLength x) (he : Even e) (heo : o = e + 1 ∨ e = o + 1)
    (hle : e ≤ 2 * m x) (hlo : o ≤ 2 * m x) :
    let p := fun j : ℕ => P.stripNode (m x) x ((a + 1) * (2 * m x) + j)
    let q := fun j : ℕ => p j + P.stripSpoke κ (m x) x ((a + 1) * (2 * m x) + j)
    let T := G '' P.regionSpace (P.sectorSquare x)
    convexHull ℝ {p o, p e, q o} ⊆ T ∧ convexHull ℝ {p e, q e, q o} ⊆ T := by
  intro p q T
  obtain ⟨c, rfl⟩ := he
  set n := 2 * m x with hn
  set v := P.routePoint x (a + 1) with hv
  set d := P.routeStep x (a + 1) with hd
  set h : ℝ := 1 / (n : ℝ) with hh
  have h0 : 0 < h := (mesh_bounds hm x).1
  have h8 : h ≤ 1 / 8 := (mesh_bounds hm x).2
  have hdiv : ∀ j : ℕ, (j : ℝ) / (n : ℝ) = j * h := fun j => by rw [hh]; ring
  have hnh : (n : ℝ) * h = 1 := by
    rw [hh]; field_simp; exact div_self (by
      have := hm x; exact_mod_cast (show n ≠ 0 by omega))
  obtain ⟨α₀, β₀, l0, u0, n0, m0, hs0, hl0, -⟩ :=
    exists_vertexSpoke_eq hP (x := x) (a := a) (by omega) d (.inr rfl)
  obtain ⟨α₁, β₁, l1, u1, n1, m1, hs1, -, hu1⟩ :=
    exists_vertexSpoke_eq hP (x := x) (a := a + 1) ha d (.inl rfl)
  have hp : ∀ j ≤ n, p j = levelPoint v d (j * h) 0 := fun j hj => by
    have hspot : ∀ i, 0 < i → i < P.routeLength x →
        P.spotPoint (P.routeSpot x i) = spacePoint (toPlane (P.routePoint x i)) 0 :=
      fun i h0' h1' => by rw [routeSpot, if_neg h0'.ne', if_pos h1']; rfl
    simp only [p]
    rw [stripNode_eq (by have := hm x; omega) x (a + 1) hj, hspot _ a.succ_pos (by omega),
      hspot _ (a + 1).succ_pos ha, IsValid.routePoint_succ (show a + 1 < P.routeLength x by omega),
      hdiv]
    ext i
    fin_cases i <;> simp [levelPoint, spacePoint, toPlane, ← hv, ← hd] <;> ring
  have hq : ∀ j ≤ n, ∃ A B, q j = levelPoint v d A B ∧ 0 ≤ B ∧ B ≤ 1 / 2 ∧ -(1 / 2) ≤ A ∧
      A ≤ 3 / 2 ∧ (A < 0 → P.routeStep x a = d + 1) ∧
      (1 < A → P.routeStep x (a + 2) = d - 1) := by
    intro j hj
    obtain ⟨A, B, e, rest⟩ := exists_levelTip (mesh_bounds hm x).2 hκ hκ' (v := v) (d := d)
      hj l0 u0 n0 m0 l1 u1 n1 m1
    refine ⟨A, B, ?_, rest.1, rest.2.1, rest.2.2.1, rest.2.2.2.1,
      fun hA => hl0 rfl (rest.2.2.2.2.1 hA), fun hA => hu1 rfl (rest.2.2.2.2.2 hA)⟩
    show p j + _ = _
    rw [hp j hj, stripSpoke_eq (by have := hm x; omega) x (a + 1) hj, ← e, innerSpoke,
      if_neg (show a + 1 ≠ 0 by omega), if_neg (show a + 1 + 1 ≠ P.routeLength x by omega), ← hn,
      hdiv, hs0, hs1,
      show κ / (n : ℝ) = κ * h by rw [hh]; ring]
  have hpA : ∀ j ≤ n, (0 : ℝ) ≤ j * h ∧ (j : ℝ) * h ≤ 1 := fun j hj => by
    refine ⟨by positivity, ?_⟩
    rw [← hnh]
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hj) h0.le
  obtain ⟨Ao, Bo, eqo, oko⟩ := hq o hlo
  obtain ⟨Ae, Be, eqe, oke⟩ := hq _ hle
  let Ok : ℝ → ℝ → Prop := fun A B => 0 ≤ B ∧ B ≤ 1 / 2 ∧ -(1 / 2) ≤ A ∧ A ≤ 3 / 2 ∧
    (A < 0 → P.routeStep x a = d + 1) ∧ (1 < A → P.routeStep x (a + 2) = d - 1)
  have okp : ∀ j ≤ n, Ok (j * h) 0 := fun j hj => by
    obtain ⟨p0, p1⟩ := hpA j hj
    exact ⟨le_rfl, by norm_num, by linarith, by linarith, fun g => absurd g (by linarith),
      fun g => absurd g (by linarith)⟩
  have tri : ∀ A₁ B₁ A₂ B₂ A₃ B₃, Ok A₁ B₁ → Ok A₂ B₂ → Ok A₃ B₃ →
      convexHull ℝ {levelPoint v d A₁ B₁, levelPoint v d A₂ B₂, levelPoint v d A₃ B₃} ⊆ T := by
    intro A₁ B₁ A₂ B₂ A₃ B₃ ⟨f1, f2, f3, f4, f5, f6⟩ ⟨g1, g2, g3, g4, g5, g6⟩
      ⟨k1, k2, k3, k4, k5, k6⟩
    refine triangle_subset fun r s t hr hs ht h1 => ?_
    rw [levelPoint_combo v d h1]
    have mix : ∀ {S : Set ℝ}, Convex ℝ S → ∀ {a b c : ℝ}, a ∈ S → b ∈ S → c ∈ S →
        r * a + s * b + t * c ∈ S := fun hS a b c ha hb hc => by
      have := hS.sum_mem (t := (Finset.univ : Finset (Fin 3))) (w := ![r, s, t]) (z := ![a, b, c])
        (fun i _ => by fin_cases i <;> assumption) (by simp [Fin.sum_univ_three, h1])
        fun i _ => by fin_cases i <;> assumption
      simpa [Fin.sum_univ_three] using this
    refine level_step_mem hP hκ hκ' hm hG ha (mix (convex_Ici 0) f1 g1 k1)
      (mix (convex_Iic _) f2 g2 k2) (mix (convex_Ici _) f3 g3 k3) (mix (convex_Iic _) f4 g4 k4)
      (fun hA => ?_) fun hA => ?_
    · by_contra g
      exact hA.not_ge (mix (convex_Ici 0) (not_lt.1 (mt f5 g)) (not_lt.1 (mt g5 g))
        (not_lt.1 (mt k5 g)))
    · by_contra g
      exact hA.not_ge (mix (convex_Iic 1) (not_lt.1 (mt f6 g)) (not_lt.1 (mt g6 g))
        (not_lt.1 (mt k6 g)))
  rw [hp o hlo, hp _ hle, eqo, eqe]
  exact ⟨tri _ _ _ _ _ _ (okp o hlo) (okp _ hle) oko, tri _ _ _ _ _ _ (okp _ hle) oke oko⟩

end Pushed

/-- The nodes and tips of a first step by the coordinates of its flank. -/
theorem strip_first {κ : ℝ} {m : ℕ} (hm : 0 < m) (x : Fin D.numCrossings × Fin 4) {j : ℕ}
    (hj : j ≤ 2 * m) :
    P.stripNode m x j =
        P.flankPoint (x, true) ((j : ℝ) / (2 * m : ℕ)) 0 (1 - (j : ℝ) / (2 * m : ℕ)) ∧
      P.stripNode m x j + P.stripSpoke κ m x j = P.slantedTip (x, true) κ m j := by
  have hl := hP.two_lt_routeLength x
  obtain ⟨f0, f1⟩ := hP.spotPoint_routeSpot_first x true
  have hnode : P.stripNode m x j =
      P.flankPoint (x, true) ((j : ℝ) / (2 * m : ℕ)) 0 (1 - (j : ℝ) / (2 * m : ℕ)) := by
    have := stripNode_eq (P := P) hm x 0 hj
    rw [zero_mul, zero_add] at this
    rw [this, f0, f1]
    ext i
    fin_cases i <;> simp [flankPoint, spacePoint] <;> ring
  refine ⟨hnode, ?_⟩
  have hs := stripSpoke_eq (P := P) (κ := κ) hm x 0 hj
  rw [zero_mul, zero_add] at hs
  have v1 : P.vertexSpoke x 1 = levelVector (P.armDirection x) 0 1 := by
    rw [vertexSpoke, if_neg one_ne_zero, if_pos (show 1 < P.routeLength x by omega),
      show 1 - 1 = 0 from rfl, hP.routeStep_one, hP.routeStep_zero, smul_add, ← add_smul]
    norm_num
  have v0 : P.vertexSpoke x 0 = inwardVector x := if_pos rfl
  rw [hnode, hs, slantedTip, innerSpoke, if_pos rfl, hP.routeStep_zero, zero_add, v0, v1]
  split_ifs <;> first | omega | (ext i; fin_cases i <;>
    simp [flankPoint, flankAxis, levelVector, inwardVector, spacePoint] <;> ring)

/-- The nodes and tips of a last step by the coordinates of its flank. -/
theorem strip_last {κ : ℝ} {m : ℕ} (hm : 0 < m) (x : Fin D.numCrossings × Fin 4) {j : ℕ}
    (hj : j ≤ 2 * m) :
    let y : Flank D := (D.edge x, false)
    P.stripNode m x ((P.routeLength x - 1) * (2 * m) + j) =
        P.flankPoint y (((2 * m - j : ℕ) : ℝ) / (2 * m : ℕ)) 0
          (1 - ((2 * m - j : ℕ) : ℝ) / (2 * m : ℕ)) ∧
      P.stripNode m x ((P.routeLength x - 1) * (2 * m) + j) +
          P.stripSpoke κ m x ((P.routeLength x - 1) * (2 * m) + j) =
        P.slantedTip y κ m (2 * m - j) := by
  intro y
  have hl := hP.two_lt_routeLength x
  have h0 : ((2 * m : ℕ) : ℝ) ≠ 0 := by positivity
  obtain ⟨f0, f1⟩ := hP.spotPoint_routeSpot_first (D.edge x) false
  have g0 : P.routeSpot (D.edge x) 0 = P.routeSpot x (P.routeLength x) := by
    have := hP.routeSpot_edge (x := x) (i := P.routeLength x) le_rfl
    rwa [Nat.sub_self] at this
  have g1 : P.routeSpot (D.edge x) 1 = P.routeSpot x (P.routeLength x - 1) := by
    have := hP.routeSpot_edge (x := x) (i := P.routeLength x - 1) (Nat.sub_le _ _)
    rwa [show P.routeLength x - (P.routeLength x - 1) = 1 by omega] at this
  rw [g0] at f0
  rw [g1] at f1
  have hsub : ((2 * m - j : ℕ) : ℝ) / (2 * m : ℕ) = 1 - (j : ℝ) / (2 * m : ℕ) := by
    rw [Nat.cast_sub hj, sub_div, div_self h0]
  have hlast : P.routeLength x - 1 + 1 = P.routeLength x := by omega
  have hnode : P.stripNode m x ((P.routeLength x - 1) * (2 * m) + j) =
      P.flankPoint y (((2 * m - j : ℕ) : ℝ) / (2 * m : ℕ)) 0
        (1 - ((2 * m - j : ℕ) : ℝ) / (2 * m : ℕ)) := by
    rw [stripNode_eq hm x _ hj, hlast, f0, f1, hsub]
    ext i
    fin_cases i <;> simp [flankPoint, spacePoint, y] <;> ring
  refine ⟨hnode, ?_⟩
  have hstep : P.routeStep x (P.routeLength x - 1) + 1 = P.armDirection (D.edge x) - 1 := by
    rw [hP.routeStep_last]; omega
  have hpen : P.routeStep x (P.routeLength x - 1 - 1) = P.routeStep x (P.routeLength x - 1) := by
    rw [Nat.sub_sub]; exact hP.routeStep_sub_two x
  have vL : P.vertexSpoke x (P.routeLength x) = inwardVector (D.edge x) := by
    rw [vertexSpoke, if_neg (show P.routeLength x ≠ 0 by omega), if_neg (lt_irrefl _)]
  have vP : P.vertexSpoke x (P.routeLength x - 1) =
      levelVector (P.routeStep x (P.routeLength x - 1)) 0 1 := by
    rw [vertexSpoke, if_neg (show P.routeLength x - 1 ≠ 0 by omega),
      if_pos (show P.routeLength x - 1 < P.routeLength x by omega), hpen, smul_add, ← add_smul]
    norm_num
  rw [hnode, stripSpoke_eq hm x _ hj, slantedTip, innerSpoke, hlast,
    if_neg (show P.routeLength x - 1 ≠ 0 by omega), if_pos rfl, vL, vP, hsub]
  split_ifs <;> first | omega | (ext i; fin_cases i <;>
    simp [flankPoint, flankAxis, levelVector, inwardVector, spacePoint, y, hstep] <;> ring)

/-- **Strips in the pushed surfaces.** A piecewise affine homeomorphism of bounded support fixes
the routes and takes onto each left strip, with spokes `κ` times the pieces, part of the surface
over the region on that side. -/
theorem exists_sourceStrips {κ : ℝ} (hκ : 0 < κ) (hκ' : κ ≤ 1 / 2)
    {m : Fin D.numCrossings × Fin 4 → ℕ} (hm : ∀ x, 4 ≤ m x) (hedge : ∀ x, m (D.edge x) = m x) :
    ∃ G : EuclideanSpace ℝ (Fin 3) ≃ₜ EuclideanSpace ℝ (Fin 3),
      IsPiecewiseAffineOn G univ ∧ IsPiecewiseAffineOn G.symm univ ∧
      (∃ R : ℝ, ∀ p, R < ‖p‖ → G p = p) ∧
      (∀ x, ∀ a < P.routeLength x, ∀ p ∈ segment ℝ (P.spotPoint (P.routeSpot x a))
        (P.spotPoint (P.routeSpot x (a + 1))), G p = p) ∧
      ∀ x e o, Even e → (o = e + 1 ∨ e = o + 1) → e ≤ P.routeLength x * (2 * m x) →
        o ≤ P.routeLength x * (2 * m x) →
        convexHull ℝ {P.stripNode (m x) x o, P.stripNode (m x) x e,
            P.stripNode (m x) x o + P.stripSpoke κ (m x) x o} ∪
          convexHull ℝ {P.stripNode (m x) x e, P.stripNode (m x) x e + P.stripSpoke κ (m x) x e,
            P.stripNode (m x) x o + P.stripSpoke κ (m x) x o} ⊆
          G '' P.regionSpace (P.sectorSquare x) := by
  have hb : ∀ x, 0 < 1 / ((2 * m x : ℕ) : ℝ) := fun x => (mesh_bounds hm x).1
  have hb' : ∀ x, 1 / ((2 * m x : ℕ) : ℝ) ≤ 1 / 8 := fun x => (mesh_bounds hm x).2
  obtain ⟨G, hG, hPA, hPA', hR, hfix⟩ := hP.exists_sourcePush hκ hκ' hb hb'
  refine ⟨G, hPA, hPA', hR, fun x a ha p hp => (hfix p ?_).1, ?_⟩
  · rw [segment_eq_image] at hp
    obtain ⟨τ, ⟨τ0, τ1⟩, rfl⟩ := hp
    have flank : ∀ (y : Flank D) {A Z : ℝ}, A ∈ Icc (0 : ℝ) 1 →
        ∀ k, ∃ i, P.cellFun (fun x => 1 / ((2 * m x : ℕ) : ℝ)) k i (P.flankPoint y A 0 Z) ≤ 0 :=
      fun y _ _ hA => hP.notMem_cell_flankPoint_zero hb' y hA
    rcases a.eq_zero_or_pos with rfl | ha0
    · obtain ⟨f0, f1⟩ := hP.spotPoint_routeSpot_first x true
      convert flank (x, true) (Z := 1 - τ) ⟨τ0, τ1⟩ using 5
      rw [f0, f1]; ext i; fin_cases i <;> simp [flankPoint, spacePoint] <;> ring
    rcases (Nat.succ_le_of_lt ha).lt_or_eq with hlt | hlt
    · have h := hP.two_lt_routeLength x
      obtain ⟨b, rfl⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      have hv := (hP.routePoint_ne b.succ_pos ha).1
      have hw := (hP.routePoint_ne (b + 1).succ_pos hlt).1
      have e : P.routePoint x (b + 1 + 1) =
          P.routePoint x (b + 1) + axisVector (P.routeStep x (b + 1)) :=
        IsValid.routePoint_succ ha
      have hside : ∀ c, P.routePoint x (b + 1) + axisVector (P.routeStep x (b + 1) + 1) ≠
          P.crossingPoint c := fun c hc => by
        rcases hP.eq_of_add_eq_crossingPoint ha hc with ⟨h0, hk⟩ | ⟨-, hk⟩
        · subst h0; have := hP.routeStep_one x; simp only [zero_add] at hk; omega
        · omega
      simp only [routeSpot, if_neg b.succ_ne_zero, if_pos ha, if_neg (b + 1).succ_ne_zero,
        if_pos (show b + 1 + 1 < P.routeLength x from hlt), spotPoint]
      rcases le_total τ (1 / 2) with hτ | hτ
      · convert levelPoint_notMem_cell hb' (v := P.routePoint x (b + 1))
          (q := P.routeStep x (b + 1)) (fun c => e ▸ hw c) hside (α := τ) (β := 0) ⟨τ0, hτ⟩
          ⟨le_rfl, by norm_num⟩ using 5
        rw [e]; ext i; fin_cases i <;> simp [levelPoint, spacePoint, toPlane] <;> ring
      · have hback : P.routePoint x (b + 1 + 1) +
            axisVector (P.routeStep x (b + 1) + 1 + 1) = P.routePoint x (b + 1) := by
          rw [e, show P.routeStep x (b + 1) + 1 + 1 = P.routeStep x (b + 1) + 2 by omega,
            axisVector_add_two, add_neg_cancel_right]
        have hside' : ∀ c, P.routePoint x (b + 1 + 1) + axisVector (P.routeStep x (b + 1) + 1) ≠
            P.crossingPoint c := fun c hc => by
          rcases hP.eq_of_add_eq_crossingPoint (i := b + 1) hlt hc with ⟨h0, -⟩ | ⟨h0, hk⟩
          · omega
          · have := hP.routeStep_sub_two x
            rw [show P.routeLength x - 2 = b + 1 by omega,
              show P.routeLength x - 1 = b + 1 + 1 by omega] at this
            omega
        convert levelPoint_notMem_cell hb' (v := P.routePoint x (b + 1 + 1))
          (q := P.routeStep x (b + 1) + 1) hside' (fun c => hback.symm ▸ hv c) (α := 0)
          (β := 1 - τ) ⟨le_rfl, by norm_num⟩ ⟨by linarith, by linarith⟩ using 5
        rw [show levelPoint (P.routePoint x (b + 1 + 1)) (P.routeStep x (b + 1) + 1) 0 (1 - τ) =
          levelPoint (P.routePoint x (b + 1)) (P.routeStep x (b + 1)) τ 0 by
            simp only [levelPoint, e, show P.routeStep x (b + 1) + 1 + 1 =
              P.routeStep x (b + 1) + 2 by omega, axisVector_add_two]
            congr 1; ext <;> simp <;> ring]
        rw [e]; ext i; fin_cases i <;> simp [levelPoint, spacePoint, toPlane] <;> ring
    · obtain rfl : a = P.routeLength x - 1 := by omega
      obtain ⟨f0, f1⟩ := hP.spotPoint_routeSpot_first (D.edge x) false
      have g0 := hP.routeSpot_edge (x := x) (i := P.routeLength x) le_rfl
      have g1 := hP.routeSpot_edge (x := x) (i := P.routeLength x - 1) (Nat.sub_le _ _)
      rw [Nat.sub_self] at g0
      rw [show P.routeLength x - (P.routeLength x - 1) = 1 by omega] at g1
      rw [g0] at f0
      rw [g1] at f1
      convert flank (D.edge x, false) (A := 1 - τ) (Z := τ) ⟨by linarith, by linarith⟩ using 5
      rw [show P.routeLength x - 1 + 1 = P.routeLength x by omega, f0, f1]
      ext i; fin_cases i <;> simp [flankPoint, spacePoint] <;> ring
  intro x e o he heo hle hlo
  set n := 2 * m x with hn
  have hn8 : 8 ≤ n := by have := hm x; omega
  have hne : Even n := even_two_mul _
  obtain ⟨a, ha⟩ : ∃ a, a = min e o / n := ⟨_, rfl⟩
  have hmin : min e o < P.routeLength x * n := by
    rcases heo with h | h
    · rw [h] at hlo; omega
    · rw [h] at hle; omega
  have ha' : a < P.routeLength x := ha ▸ Nat.div_lt_of_lt_mul (by rwa [Nat.mul_comm])
  have hdm := Nat.div_add_mod (min e o) n
  have hmod := Nat.mod_lt (min e o) (show n > 0 by omega)
  rw [← ha, Nat.mul_comm] at hdm
  obtain ⟨je, rfl⟩ : ∃ j, e = a * n + j := ⟨e - a * n, by omega⟩
  obtain ⟨jo, rfl⟩ : ∃ j, o = a * n + j := ⟨o - a * n, by omega⟩
  have hje : Even je := by
    rcases he with ⟨r, hr⟩
    obtain ⟨s, hs⟩ := hne.mul_left a
    exact ⟨r - s, by omega⟩
  have heo' : jo = je + 1 ∨ je = jo + 1 := by omega
  have hjb : je ≤ n ∧ jo ≤ n := by omega
  refine union_subset ?_ ?_
  all_goals
    rcases a.eq_zero_or_pos with ha0 | ha0
    · simp only [ha0, zero_mul, zero_add]
      obtain ⟨pe, qe⟩ := hP.strip_first (κ := κ) (show 0 < m x by omega) x hjb.1
      obtain ⟨po, qo⟩ := hP.strip_first (κ := κ) (show 0 < m x by omega) x hjb.2
      rw [pe] at qe ⊢
      rw [po] at qo ⊢
      rw [qo]
      try rw [qe]
      have key := hP.slanted_piece_subset hκ hκ' hm hG (x, true) hje heo' hjb.1 hjb.2
      first | exact key.1 | exact key.2
    rcases (Nat.succ_le_of_lt ha').lt_or_eq with hlt | hlt
    · obtain ⟨b, hb⟩ : ∃ b, a = b + 1 := ⟨a - 1, by omega⟩
      rw [hb]
      have key := hP.level_piece_subset hκ hκ' hm hG (x := x) (a := b) (by omega) hje heo'
        hjb.1 hjb.2
      first | exact key.1 | exact key.2
    · obtain hla : a = P.routeLength x - 1 := by omega
      rw [hla]
      obtain ⟨pe, qe⟩ := hP.strip_last (κ := κ) (show 0 < m x by omega) x hjb.1
      obtain ⟨po, qo⟩ := hP.strip_last (κ := κ) (show 0 < m x by omega) x hjb.2
      have key := hP.slanted_piece_subset hκ hκ' hm hG (D.edge x, false) (e := n - je)
        (o := n - jo) ((Nat.even_sub hjb.1).2 (iff_of_true hne hje)) (by omega)
        (by rw [hedge]; omega)
        (by rw [hedge]; omega)
      simp only [hedge] at key
      have hreg : P.SameRegion (P.flankSquare (D.edge x, false)) (P.sectorSquare x) := by
        have h2 := hP.two_lt_routeLength x
        refine .trans ?_ (hP.sameRegion_leftSquare (x := x) (i := P.routeLength x - 1) (by omega))
        have hend := IsValid.routePoint_succ (x := x) (i := P.routeLength x - 1) (P := P) (by omega)
        rw [show P.routeLength x - 1 + 1 = P.routeLength x by omega, hP.routePoint_length,
          hP.routeStep_last] at hend
        rw [hP.routeStep_last, ← (squareAt_add _ _).1, ← hend, flankSquare, flankQuadrant]
        simp only [Bool.false_eq_true, if_false]
        rw [show P.armDirection (D.edge x) + 2 + 1 = P.armDirection (D.edge x) - 1 by omega]
        exact .refl _
      rw [regionSpace_congr hreg] at key
      rw [pe] at qe ⊢
      rw [po] at qo ⊢
      rw [qo]
      try rw [qe]
      first | exact key.1 | exact key.2

end IsValid

end Canon.UnorientedDiagram.Layout
