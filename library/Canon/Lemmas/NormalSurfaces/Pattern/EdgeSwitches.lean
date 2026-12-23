/-
The colour switches along the edges of a state.
-/
import Canon.Lemmas.NormalSurfaces.Pattern.Edges
import Canon.Lemmas.NormalSurfaces.Pattern.Flags
import Mathlib.Data.Nat.Nth

/-!
# Switches along an edge

On the edge from a corner `p` to a corner `q` of a tetrahedron the points of a state are read by
their weight at `q`.  A switch is a place after which the colour changes.  The crossings of a face
on that edge are the switches, numbered from `p` by the switches before them; reading from `q`
reverses the numbers, and gluing keeps them.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

/-- A predicate counted backwards. -/
theorem count_reverse {P P' : ℕ → Prop} [DecidablePred P] [DecidablePred P'] {M : ℕ}
    (h : ∀ j, j < M → (P' j ↔ P (M - 1 - j))) :
    ∀ m, m ≤ M → Nat.count P' m + Nat.count P (M - m) = Nat.count P M := by
  intro m
  induction m with
  | zero => simp
  | succ m ih =>
    intro hm
    have h₁ := ih (by omega)
    have h₂ : M - m = M - (m + 1) + 1 := by omega
    rw [h₂, Nat.count_succ] at h₁
    rw [Nat.count_succ]
    have h₃ := h m (by omega)
    rw [show M - 1 - m = M - (m + 1) by omega] at h₃
    by_cases hb : P' m
    · rw [if_pos (h₃.1 hb)] at h₁
      rw [if_pos hb]
      omega
    · rw [if_neg fun e => hb (h₃.2 e)] at h₁
      rw [if_neg hb]
      omega

/-- Every smaller number is the count at a place satisfying the predicate. -/
theorem exists_count_eq {P : ℕ → Prop} [DecidablePred P] (M i : ℕ) (hi : i < Nat.count P M) :
    ∃ j < M, P j ∧ Nat.count P j = i :=
  have hfin : ∀ hf : (Set.ofPred P).Finite, i < hf.toFinset.card := fun hf =>
    hi.trans_le (Nat.count_le_card hf M)
  ⟨Nat.nth P i, Nat.nth_lt_of_lt_count hi, Nat.nth_mem i hfin, Nat.count_nth hfin⟩

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

namespace Point

/-- The point lies on the edge between two corners. -/
def OnEdge (x : Point N) (p q : Fin 4) : Prop :=
  ∀ c, c ≠ p → c ≠ q → x.1 c = 0

/-- An edge has no direction. -/
theorem OnEdge.symm {x : Point N} {p q : Fin 4} (h : x.OnEdge p q) : x.OnEdge q p :=
  fun c hq hp => h c hp hq

/-- On an edge the weights at its two ends have sum `N + 1`. -/
theorem OnEdge.add_eq {x : Point N} {p q : Fin 4} (h : x.OnEdge p q) (hpq : p ≠ q) :
    x.1 p + x.1 q = N + 1 :=
  weight_add hpq h

/-- Every weight occurs on an edge. -/
theorem exists_onEdge {p q : Fin 4} (hpq : p ≠ q) {j : ℕ} (hj : j ≤ N + 1) :
    ∃ x : Point N, x.OnEdge p q ∧ x.1 q = j := by
  refine ⟨⟨Pi.single p (N + 1 - j) + Pi.single q j, ?_, p, q, fun c hp hq => ?_⟩,
    fun c hp hq => ?_, ?_⟩
  · simp only [Pi.add_apply, Finset.sum_add_distrib, Finset.sum_pi_single', Finset.mem_univ,
      if_true]
    omega
  · simp [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hq]
  · simp [Pi.single_eq_of_ne hp, Pi.single_eq_of_ne hq]
  · simp [Pi.single_eq_of_ne hpq.symm]

/-- A point of an edge lies on both faces at it. -/
theorem OnEdge.onFace {x : Point N} {p q a : Fin 4} (h : x.OnEdge p q) (hp : a ≠ p)
    (hq : a ≠ q) : x.OnFace a :=
  h a hp hq

/-- The image of a point of an edge. -/
theorem OnEdge.map {x : Point N} {p q : Fin 4} (h : x.OnEdge p q) (σ : Equiv.Perm (Fin 4)) :
    (x.map σ).OnEdge (σ p) (σ q) := fun c hp hq =>
  h _ (fun e => hp (by simp [← e])) fun e => hq (by simp [← e])

/-- A point on the image of an edge is the image of a point of the edge. -/
theorem OnEdge.comap {y : Point N} {σ : Equiv.Perm (Fin 4)} {p q : Fin 4}
    (h : y.OnEdge (σ p) (σ q)) : ∃ x : Point N, x.OnEdge p q ∧ x.map σ = y := by
  refine ⟨y.map σ⁻¹, ?_, ?_⟩
  · simpa using h.map σ⁻¹
  · conv_rhs => rw [← Point.map_inv_map σ⁻¹ y, inv_inv]

end Point

namespace State

variable (Q : State g N)

/-- The colour changes after the place `j` of the edge from `p` to `q`. -/
def IsSwitch (t : τ) (p q : Fin 4) (j : ℕ) : Prop :=
  ∃ x y : Point N, x.OnEdge p q ∧ y.OnEdge p q ∧ x.1 q = j ∧ y.1 q = j + 1 ∧
    ¬(x ∈ Q.pts t ↔ y ∈ Q.pts t)

open Classical in
/-- The number of switches before the place `j`. -/
noncomputable def switchesBefore (t : τ) (p q : Fin 4) (j : ℕ) : ℕ :=
  Nat.count (Q.IsSwitch t p q) j

/-- The number of switches on an edge. -/
noncomputable def switchCount (t : τ) (p q : Fin 4) : ℕ :=
  Q.switchesBefore t p q (N + 1)

variable {Q}

/-- A switch is an inner place. -/
theorem IsSwitch.le {t : τ} {p q : Fin 4} {j : ℕ} (h : Q.IsSwitch t p q j) : j ≤ N := by
  obtain ⟨x, y, -, -, -, hy, -⟩ := h
  have := y.le_succ q
  omega

/-- Fewer switches come before a switch than in all. -/
theorem IsSwitch.switchesBefore_lt {t : τ} {p q : Fin 4} {j : ℕ} (h : Q.IsSwitch t p q j) :
    Q.switchesBefore t p q j < Q.switchCount t p q := by
  classical
  exact Nat.count_strict_mono h (Nat.lt_succ_of_le h.le)

/-- A switch is determined by the number of switches before it. -/
theorem IsSwitch.eq_of_switchesBefore {t : τ} {p q : Fin 4} {j k : ℕ} (h : Q.IsSwitch t p q j)
    (h' : Q.IsSwitch t p q k) (e : Q.switchesBefore t p q j = Q.switchesBefore t p q k) :
    j = k := by
  classical
  exact Nat.count_injective h h' e

variable (Q)

/-- Every smaller number occurs at a switch. -/
theorem exists_isSwitch (t : τ) (p q : Fin 4) {i : ℕ} (hi : i < Q.switchCount t p q) :
    ∃ j, Q.IsSwitch t p q j ∧ Q.switchesBefore t p q j = i := by
  classical
  obtain ⟨j, -, hj, hc⟩ := exists_count_eq (P := Q.IsSwitch t p q) (N + 1) i hi
  exact ⟨j, hj, hc⟩

/-- Switches read from the other end. -/
theorem isSwitch_reverse {t : τ} {p q : Fin 4} (hpq : p ≠ q) {j : ℕ} (hj : j ≤ N) :
    Q.IsSwitch t q p j ↔ Q.IsSwitch t p q (N - j) := by
  constructor
  · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
    have h₁ := hx.symm.add_eq hpq
    have h₂ := hy.symm.add_eq hpq
    exact ⟨y, x, hy.symm, hx.symm, by omega, by omega, fun e => hne e.symm⟩
  · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
    have h₁ := hx.add_eq hpq
    have h₂ := hy.add_eq hpq
    exact ⟨y, x, hy.symm, hx.symm, by omega, by omega, fun e => hne e.symm⟩

/-- An edge has as many switches from either end. -/
theorem switchCount_comm {t : τ} {p q : Fin 4} (hpq : p ≠ q) :
    Q.switchCount t q p = Q.switchCount t p q := by
  classical
  have := count_reverse (P := Q.IsSwitch t p q) (P' := Q.IsSwitch t q p) (M := N + 1)
    (fun j hj => (Q.isSwitch_reverse hpq (by omega)).trans (by simp)) (N + 1) le_rfl
  simpa [switchCount, switchesBefore] using this

/-- The numbers from the two ends. -/
theorem switchesBefore_reverse {t : τ} {p q : Fin 4} (hpq : p ≠ q) {j : ℕ}
    (hj : Q.IsSwitch t p q j) :
    Q.switchesBefore t q p (N - j) + Q.switchesBefore t p q j + 1 = Q.switchCount t p q := by
  classical
  have hle := hj.le
  have := count_reverse (P := Q.IsSwitch t p q) (P' := Q.IsSwitch t q p) (M := N + 1)
    (fun k hk => (Q.isSwitch_reverse hpq (by omega)).trans (by simp)) (N - j) (by omega)
  rw [show N + 1 - (N - j) = j + 1 by omega, Nat.count_succ, if_pos hj] at this
  unfold switchCount switchesBefore
  omega

/-- Gluing keeps switches. -/
theorem isSwitch_map {f : τ × Fin 4} {p q : Fin 4} (hp : f.2 ≠ p) (hq : f.2 ≠ q) {j : ℕ} :
    Q.IsSwitch (g.partner f).1 (g.vertexMap f p) (g.vertexMap f q) j ↔
      Q.IsSwitch f.1 p q j := by
  constructor
  · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
    obtain ⟨x₀, hx₀, rfl⟩ := hx.comap
    obtain ⟨y₀, hy₀, rfl⟩ := hy.comap
    rw [← Q.mem_map f x₀ (hx₀.onFace hp hq), ← Q.mem_map f y₀ (hy₀.onFace hp hq)] at hne
    exact ⟨x₀, y₀, hx₀, hy₀, by simpa using hxj, by simpa using hyj, hne⟩
  · rintro ⟨x, y, hx, hy, hxj, hyj, hne⟩
    refine ⟨_, _, hx.map _, hy.map _, by simpa using hxj, by simpa using hyj, ?_⟩
    rwa [← Q.mem_map f x (hx.onFace hp hq), ← Q.mem_map f y (hy.onFace hp hq)]

/-- Gluing keeps the numbers of switches. -/
theorem switchesBefore_map {f : τ × Fin 4} {p q : Fin 4} (hp : f.2 ≠ p) (hq : f.2 ≠ q) (j : ℕ) :
    Q.switchesBefore (g.partner f).1 (g.vertexMap f p) (g.vertexMap f q) j =
      Q.switchesBefore f.1 p q j := by
  classical
  exact le_antisymm (Nat.count_mono_left fun k _ hk => (Q.isSwitch_map hp hq).1 hk)
    (Nat.count_mono_left fun k _ hk => (Q.isSwitch_map hp hq).2 hk)

namespace Crossing

variable {Q} (φ : Q.Crossing)

/-- The crossing lies on the edge between two corners. -/
def OnEdge (p q : Fin 4) : Prop :=
  p ≠ q ∧ φ.near.OnEdge p q ∧ φ.far.OnEdge p q

/-- The place of a crossing on an edge, read by the weight at the second end. -/
def position (q : Fin 4) : ℕ :=
  min (φ.near.1 q) (φ.far.1 q)

/-- The number of the crossing from the first end of its edge. -/
noncomputable def switchIndex (p q : Fin 4) : ℕ :=
  Q.switchesBefore φ.tetrahedron p q (φ.position q)

variable {φ}

/-- The edge has no direction. -/
theorem OnEdge.symm {p q : Fin 4} (h : φ.OnEdge p q) : φ.OnEdge q p :=
  ⟨h.1.symm, h.2.1.symm, h.2.2.symm⟩

/-- The two points differ by one at either end. -/
theorem OnEdge.step {p q : Fin 4} (h : φ.OnEdge p q) :
    φ.near.1 q = φ.far.1 q + 1 ∨ φ.far.1 q = φ.near.1 q + 1 := by
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := φ.adj
  have h₁ := h.2.1.add_eq h.1
  have h₂ := h.2.2.add_eq h.1
  have hxm : x = p ∨ x = q := by
    by_contra e
    push Not at e
    have := h.2.1 x e.1 e.2
    omega
  rcases hxm with rfl | rfl <;> omega

/-- The face of a crossing is none of the ends of its edge. -/
theorem OnEdge.face_ne {p q : Fin 4} (h : φ.OnEdge p q) : φ.face ≠ p ∧ φ.face ≠ q := by
  have h₁ := h.2.1.add_eq h.1
  have h₂ := h.2.2.add_eq h.1
  have h₃ := h.step
  have hn : φ.near.1 φ.face = 0 := φ.onFace_near
  have hf : φ.far.1 φ.face = 0 := φ.onFace_far
  constructor <;> rintro e <;> rw [e] at hn hf <;> omega

/-- The place of a crossing is a switch. -/
theorem OnEdge.isSwitch {p q : Fin 4} (h : φ.OnEdge p q) :
    Q.IsSwitch φ.tetrahedron p q (φ.position q) := by
  unfold position
  rcases h.step with e | e
  · exact ⟨φ.far, φ.near, h.2.2, h.2.1, by omega, by omega,
      fun e' => φ.far_notMem (e'.2 φ.near_mem)⟩
  · exact ⟨φ.near, φ.far, h.2.1, h.2.2, by omega, by omega,
      fun e' => φ.far_notMem (e'.1 φ.near_mem)⟩

/-- The number is below the number of switches. -/
theorem OnEdge.switchIndex_lt {p q : Fin 4} (h : φ.OnEdge p q) :
    φ.switchIndex p q < Q.switchCount φ.tetrahedron p q :=
  h.isSwitch.switchesBefore_lt

/-- The numbers from the two ends. -/
theorem OnEdge.switchIndex_reverse {p q : Fin 4} (h : φ.OnEdge p q) :
    φ.switchIndex q p + φ.switchIndex p q + 1 = Q.switchCount φ.tetrahedron p q := by
  have h₁ := h.2.1.add_eq h.1
  have h₂ := h.2.2.add_eq h.1
  have h₃ := h.step
  have e : φ.position p = N - φ.position q := by
    unfold position
    omega
  rw [switchIndex, e]
  exact Q.switchesBefore_reverse h.1 h.isSwitch

/-- Every crossing lies on an edge. -/
theorem exists_onEdge (φ : Q.Crossing) : ∃ p q, φ.OnEdge p q := by
  obtain ⟨x, y, hxy, h0, -, -⟩ := φ.adj
  exact ⟨x, y, hxy, fun c hx hy => (h0 c hx hy).1, fun c hx hy => (h0 c hx hy).2⟩

/-- A crossing is determined by its face and its number on its edge. -/
theorem OnEdge.eq_of_switchIndex {ψ : Q.Crossing} {p q : Fin 4} (hφ : φ.OnEdge p q)
    (hψ : ψ.OnEdge p q) (ht : φ.tetrahedron = ψ.tetrahedron) (hf : φ.face = ψ.face)
    (e : φ.switchIndex p q = ψ.switchIndex p q) : φ = ψ := by
  have hpos : φ.position q = ψ.position q := by
    have h := ht ▸ hφ.isSwitch
    unfold switchIndex at e
    rw [ht] at e
    exact h.eq_of_switchesBefore hψ.isSwitch e
  have h₁ := hφ.step
  have h₂ := hψ.step
  unfold position at hpos
  by_cases hn : φ.near.1 q = ψ.near.1 q
  · refine Crossing.ext ht hf (Point.eq_of_edge hφ.1 hφ.2.1 hψ.2.1 hn)
      (Point.eq_of_edge hφ.1 hφ.2.2 hψ.2.2 ?_)
    omega
  · have : φ.near = ψ.far := Point.eq_of_edge hφ.1 hφ.2.1 hψ.2.2 (by omega)
    exact absurd (ht ▸ φ.near_mem) (this ▸ ψ.far_notMem)

/-- The crossing in the partner tetrahedron has the same number. -/
theorem OnEdge.sheetFlip {p q : Fin 4} (h : φ.OnEdge p q) :
    φ.sheetFlip.OnEdge (g.vertexMap (φ.tetrahedron, φ.face) p)
        (g.vertexMap (φ.tetrahedron, φ.face) q) ∧
      φ.sheetFlip.switchIndex (g.vertexMap (φ.tetrahedron, φ.face) p)
          (g.vertexMap (φ.tetrahedron, φ.face) q) = φ.switchIndex p q := by
  refine ⟨⟨(g.vertexMap _).injective.ne h.1, h.2.1.map _, h.2.2.map _⟩, ?_⟩
  rw [switchIndex, switchIndex, ← Q.switchesBefore_map (f := (φ.tetrahedron, φ.face))
    h.face_ne.1 h.face_ne.2 (φ.position q)]
  simp [position, Crossing.sheetFlip]

/-- The crossing in the other face has the same number. -/
theorem OnEdge.sideFlip {p q : Fin 4} (h : φ.OnEdge p q) :
    φ.sideFlip.OnEdge p q ∧ φ.sideFlip.switchIndex p q = φ.switchIndex p q :=
  ⟨⟨h.1, h.2.1, h.2.2⟩, rfl⟩

end Crossing

/-- Every number below the count is the number of a crossing of a face at the edge. -/
theorem exists_crossing (t : τ) {a p q : Fin 4} (hpq : p ≠ q) (hp : a ≠ p) (hq : a ≠ q) {i : ℕ}
    (hi : i < Q.switchCount t p q) :
    ∃ φ : Q.Crossing, φ.tetrahedron = t ∧ φ.face = a ∧ φ.OnEdge p q ∧
      φ.switchIndex p q = i := by
  obtain ⟨j, hj, rfl⟩ := Q.exists_isSwitch t p q hi
  obtain ⟨x, y, hx, hy, hxj, hyj, hne⟩ := hj
  have h₁ := hx.add_eq hpq
  have h₂ := hy.add_eq hpq
  have hadj : x.Adj y :=
    ⟨p, q, hpq, fun c hc hc' => ⟨hx c hc hc', hy c hc hc'⟩, by omega, by omega⟩
  by_cases hxY : x ∈ Q.pts t
  · refine ⟨⟨t, a, x, y, hx.onFace hp hq, hy.onFace hp hq, hadj, hxY, fun e => hne (by tauto)⟩,
      rfl, rfl, ⟨hpq, hx, hy⟩, ?_⟩
    simp [Crossing.switchIndex, Crossing.position, hxj, hyj]
  · refine ⟨⟨t, a, y, x, hy.onFace hp hq, hx.onFace hp hq, hadj.symm,
      by_contra fun e => hne (iff_of_false hxY e), hxY⟩, rfl, rfl, ⟨hpq, hy, hx⟩, ?_⟩
    simp [Crossing.switchIndex, Crossing.position, hxj, hyj]

end State

end NormalSurfaces
