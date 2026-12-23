/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Crossing
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Deck
import Mathlib.Topology.Order.IntermediateValue

/-!
# Grids that separate the zeros on the edges

A function in general position has finitely many zeros on each edge, so some order of points on
the edges misses them all and puts at most one between neighbours.  Between neighbours of one
sign there is then no zero, and between neighbours of opposite signs exactly one.

* `NormalSurfaces.Haken.gridPlace`, `stepPlace`: the places of points and of steps between them.
* `NormalSurfaces.Haken.IsFine`: an order that separates the zeros.
* `NormalSurfaces.Haken.exists_isFine`: there is one.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ}

/-- The place of a point of order `N` in the tetrahedron. -/
noncomputable def gridPlace (p : Point N) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => (p.1 c : ℝ) / (N + 1), fun c => by positivity, by
    rw [← Finset.sum_div, ← Nat.cast_sum, p.2.1]
    push_cast
    exact div_self (by positivity)⟩

/-- The coordinates of the place of a point. -/
theorem gridPlace_apply (p : Point N) (c : Fin 4) :
    (gridPlace p : Fin 4 → ℝ) c = (p.1 c : ℝ) / (N + 1) :=
  rfl

/-- Moving a point moves its place. -/
theorem gridPlace_map (σ : Equiv.Perm (Fin 4)) (p : Point N) :
    gridPlace (p.map σ) = relabelPoint σ⁻¹ (gridPlace p) :=
  rfl

/-- The place of a point of a face, read on the rim of the face. -/
theorem gridPlace_rim {a : Fin 4} {p : Point N} (hp : p.OnFace a) (i : Fin 3) :
    (gridPlace p : Fin 4 → ℝ) (a.succAbove i) =
      (((N + 1 : ℕ) : ℝ)⁻¹ • rimWeights (N + 1) (p.key a)) i := by
  rw [Pi.smul_apply, smul_eq_mul, Point.key,
    rimWeights_rimNumber hp.weights.1 hp.weights.2, gridPlace_apply, div_eq_inv_mul]
  push_cast
  rfl

/-- The place at the parameter `u` on the step from `p` to `q`. -/
noncomputable def stepPlace (p q : Point N) (u : ℝ) : stdSimplex ℝ (Fin 4) :=
  ⟨(1 - (projIcc 0 1 zero_le_one u : ℝ)) • (gridPlace p : Fin 4 → ℝ) +
      (projIcc 0 1 zero_le_one u : ℝ) • (gridPlace q : Fin 4 → ℝ),
    convex_stdSimplex ℝ (Fin 4) (gridPlace p).2 (gridPlace q).2
      (sub_nonneg.2 (projIcc 0 1 zero_le_one u).2.2) (projIcc 0 1 zero_le_one u).2.1
      (sub_add_cancel _ _)⟩

/-- The coordinates along a step. -/
theorem stepPlace_apply (p q : Point N) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (c : Fin 4) :
    (stepPlace p q u : Fin 4 → ℝ) c = ((1 - u) * p.1 c + u * q.1 c) / (N + 1) := by
  show ((1 - (projIcc 0 1 zero_le_one u : ℝ)) • (gridPlace p : Fin 4 → ℝ) +
    (projIcc 0 1 zero_le_one u : ℝ) • (gridPlace q : Fin 4 → ℝ)) c = _
  rw [projIcc_of_mem zero_le_one hu]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, gridPlace_apply]
  ring

/-- Steps vary continuously. -/
theorem continuous_stepPlace (p q : Point N) : Continuous (stepPlace p q) :=
  Continuous.subtype_mk (by fun_prop) _

/-- A step starts at its first point. -/
theorem stepPlace_zero (p q : Point N) : stepPlace p q 0 = gridPlace p := by
  ext c
  rw [stepPlace_apply p q (left_mem_Icc.2 zero_le_one), gridPlace_apply]
  ring

/-- A step ends at its second point. -/
theorem stepPlace_one (p q : Point N) : stepPlace p q 1 = gridPlace q := by
  ext c
  rw [stepPlace_apply p q (right_mem_Icc.2 zero_le_one), gridPlace_apply]
  ring

/-- A step between points of a face runs in the face. -/
theorem stepPlace_onFace {p q : Point N} {a : Fin 4} (hp : p.OnFace a) (hq : q.OnFace a)
    (u : ℝ) : (stepPlace p q u : Fin 4 → ℝ) a = 0 := by
  show (1 - (projIcc 0 1 zero_le_one u : ℝ)) * ((p.1 a : ℝ) / (N + 1)) +
    (projIcc 0 1 zero_le_one u : ℝ) * ((q.1 a : ℝ) / (N + 1)) = 0
  rw [show p.1 a = 0 from hp, show q.1 a = 0 from hq]
  simp

/-- Moving the points moves the step. -/
theorem stepPlace_map (σ : Equiv.Perm (Fin 4)) (p q : Point N) (u : ℝ) :
    stepPlace (p.map σ) (q.map σ) u = relabelPoint σ⁻¹ (stepPlace p q u) :=
  rfl

/-- A step on an edge, by the parameter of the edge. -/
theorem stepPlace_eq_edgeParam {p q : Point N} {x y : Fin 4} (hxy : x ≠ y)
    (h0 : ∀ c, c ≠ x → c ≠ y → p.1 c = 0 ∧ q.1 c = 0) (hx : q.1 x + 1 = p.1 x)
    (hy : p.1 y + 1 = q.1 y) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    stepPlace p q u = edgeParam x y (((p.1 y : ℝ) + u) / (N + 1)) := by
  have hsum := Point.weight_add hxy (p := p) fun c hcx hcy => (h0 c hcx hcy).1
  have hp1 : (p.1 x : ℝ) + p.1 y = N + 1 := by exact_mod_cast hsum
  have hqx : (q.1 x : ℝ) + 1 = p.1 x := by exact_mod_cast hx
  have hqy : (p.1 y : ℝ) + 1 = q.1 y := by exact_mod_cast hy
  have hN : (0 : ℝ) < N + 1 := by positivity
  have hmem : ((p.1 y : ℝ) + u) / (N + 1) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨div_nonneg (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) (p.1 y)]) hN.le,
      (div_le_one hN).2 ?_⟩
    linarith [hu.2, Nat.cast_nonneg (α := ℝ) (q.1 x)]
  ext c
  rw [stepPlace_apply p q hu, edgeParam_apply x y c hmem]
  rcases eq_or_ne c x with rfl | hcx
  · rw [if_pos rfl, if_neg hxy]
    field_simp
    linear_combination (1 : ℝ) * hp1 + u * hqx
  rcases eq_or_ne c y with rfl | hcy
  · rw [if_neg hxy.symm, if_pos rfl]
    field_simp
    linear_combination (-u) * hqy
  · rw [if_neg hcx, if_neg hcy, (h0 c hcx hcy).1, (h0 c hcx hcy).2]
    simp

/-- An edge parameter at the ends gives the corners. -/
theorem edgeParam_end (x y : Fin 4) :
    edgeParam x y 0 = ⟨Pi.single x 1, single_mem_stdSimplex ℝ x⟩ ∧
      edgeParam x y 1 = ⟨Pi.single y 1, single_mem_stdSimplex ℝ y⟩ := by
  constructor <;> refine Subtype.ext ?_ <;> simp [edgeParam]

/-- The order `N` separates the zeros of the function on the edges. -/
structure IsFine (g : TetrahedralGluing τ) (f : g.space → ℝ) (N : ℕ) : Prop where
  /-- No point of order `N` is a zero. -/
  ne_zero : ∀ t (p : Point N), readTetrahedron f t (gridPlace p) ≠ 0
  /-- Two zeros between neighbours are equal. -/
  unique : ∀ t x y, x ≠ y → ∀ k : ℕ, ∀ s ∈ Icc ((k : ℝ) / (N + 1)) ((k + 1) / (N + 1)),
    ∀ s' ∈ Icc ((k : ℝ) / (N + 1)) ((k + 1) / (N + 1)), s ∈ Icc (0 : ℝ) 1 → s' ∈ Icc (0 : ℝ) 1 →
    readTetrahedron f t (edgeParam x y s) = 0 → readTetrahedron f t (edgeParam x y s') = 0 → s = s'

variable {f : g.space → ℝ} (hf : IsInGeneralPosition g f)
include hf

/-- The function read on a tetrahedron is continuous. -/
theorem IsInGeneralPosition.continuous_read (t : τ) : Continuous (readTetrahedron f t) :=
  hf.continuous.comp (continuous_quot_mk.comp continuous_sigmaMk)

/-- The function read along an edge is continuous. -/
theorem IsInGeneralPosition.continuous_edge (t : τ) (x y : Fin 4) :
    Continuous fun s => readTetrahedron f t (edgeParam x y s) :=
  (hf.continuous_read t).comp (Continuous.subtype_mk (by fun_prop) _)

/-- A zero on an edge is inner. -/
theorem IsInGeneralPosition.mem_Ioo {t : τ} {x y : Fin 4} {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1)
    (h : readTetrahedron f t (edgeParam x y s) = 0) : s ∈ Ioo (0 : ℝ) 1 := by
  refine ⟨hs.1.lt_of_ne fun e => ?_, hs.2.lt_of_ne fun e => ?_⟩
  · rw [← e, (edgeParam_end x y).1] at h
    exact hf.vertex_ne t x h
  · rw [e, (edgeParam_end x y).2] at h
    exact hf.vertex_ne t y h

/-- An edge has finitely many zeros. -/
theorem IsInGeneralPosition.finite_zeros (t : τ) {x y : Fin 4} (hxy : x ≠ y) :
    {s ∈ Icc (0 : ℝ) 1 | readTetrahedron f t (edgeParam x y s) = 0}.Finite := by
  refine (isCompact_Icc.inter_right
    (isClosed_eq (hf.continuous_edge t x y) continuous_const)).finite
      (isDiscrete_iff_nhdsNE.2 fun s hs => ?_)
  obtain ⟨hI, h0⟩ := hs
  rw [inf_principal_eq_bot]
  have h := hf.edge t x y hxy s (hf.mem_Ioo hI h0) h0
  rw [eventually_nhdsWithin_iff] at h
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.1 h
  refine mem_nhdsWithin.2 ⟨Metric.ball s ε, Metric.isOpen_ball, Metric.mem_ball_self hε, ?_⟩
  rintro s' ⟨hd, hne⟩ ⟨-, h0'⟩
  rw [Metric.mem_ball, Real.dist_eq] at hd
  have hne' : s' - s ≠ 0 := sub_ne_zero.2 hne
  have := hball (show |s' - s| ∈ Metric.ball (0 : ℝ) ε by
    rwa [Metric.mem_ball, dist_zero_right, Real.norm_eq_abs, abs_abs]) (abs_pos.2 hne')
  rcases abs_choice (s' - s) with e | e
  · rw [e, show s + (s' - s) = s' by ring, show readTetrahedron f t (edgeParam x y s') = 0 from h0',
      mul_zero] at this
    exact lt_irrefl _ this
  · rw [e, show s - -(s' - s) = s' by ring,
      show readTetrahedron f t (edgeParam x y s') = 0 from h0', zero_mul] at this
    exact lt_irrefl _ this

/-- **Some order separates the zeros.** -/
theorem exists_isFine [Finite τ] : ∃ N : ℕ, IsFine g f N := by
  classical
  let S : Set ℝ := ⋃ d : τ × {d : Fin 4 × Fin 4 // d.1 ≠ d.2},
    {s ∈ Icc (0 : ℝ) 1 | readTetrahedron f d.1 (edgeParam d.2.1.1 d.2.1.2 s) = 0}
  have hS : S.Finite := finite_iUnion fun d => hf.finite_zeros d.1 d.2.2
  have hS01 : ∀ s ∈ S, s ∈ Ioo (0 : ℝ) 1 := fun s hs => by
    obtain ⟨d, hd, hd'⟩ := mem_iUnion.1 hs
    exact hf.mem_Ioo hd hd'
  have hden : ∀ s : ℝ, ∃ d : ℕ, 0 < d ∧
      ((∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, (n : ℝ) * s = z) → ∃ z : ℤ, (d : ℝ) * s = z) := fun s => by
    by_cases e : ∃ n : ℕ, 0 < n ∧ ∃ z : ℤ, (n : ℝ) * s = z
    · obtain ⟨n, hn, hz⟩ := e
      exact ⟨n, hn, fun _ => hz⟩
    · exact ⟨1, one_pos, fun h => absurd h e⟩
  choose den hden₀ hden using hden
  set L := ∏ s ∈ hS.toFinset, den s with hL
  have hL0 : 0 < L := Finset.prod_pos fun s _ => hden₀ s
  have hev : ∀ᶠ a : ℕ in atTop, ∀ e ∈ S ×ˢ S, e.1 ≠ e.2 →
      1 / ((a * L : ℕ) + 1 : ℝ) < |e.1 - e.2| := by
    refine (hS.prod hS).eventually_all.2 fun e _ => ?_
    filter_upwards [tendsto_natCast_atTop_atTop.eventually_gt_atTop (1 / |e.1 - e.2|)] with a ha hne
    have hd : 0 < |e.1 - e.2| := abs_pos.2 (sub_ne_zero.2 hne)
    rw [div_lt_iff₀ (by positivity)]
    rw [div_lt_iff₀ hd] at ha
    have : (a : ℝ) ≤ (a * L : ℕ) := by exact_mod_cast Nat.le_mul_of_pos_right a hL0
    nlinarith
  obtain ⟨a, ha⟩ := hev.exists
  have hno : ∀ s ∈ S, ∀ k : ℕ, s ≠ (k : ℝ) / ((a * L : ℕ) + 1) := by
    intro s hs k e
    have hk : ((a * L + 1 : ℕ) : ℝ) * s = k := by
      rw [e]
      push_cast
      field_simp
    obtain ⟨z, hz⟩ := hden s ⟨a * L + 1, Nat.succ_pos _, k, by rw [hk]; norm_cast⟩
    obtain ⟨c, hc⟩ := Finset.dvd_prod_of_mem den (hS.mem_toFinset.2 hs)
    have hw : s = ((k : ℤ) - a * c * z : ℤ) := by
      push_cast
      rw [← hk, ← hz]
      push_cast [hL, hc]
      ring
    obtain ⟨h0, h1⟩ := hS01 s hs
    rw [hw] at h0 h1
    have h0' : 0 < (k : ℤ) - a * c * z := by exact_mod_cast h0
    have h1' : (k : ℤ) - a * c * z < 1 := by exact_mod_cast h1
    omega
  refine ⟨a * L, ⟨fun t p h => ?_, fun t x y hxy k s hs s' hs' hI hI' h h' => ?_⟩⟩
  · obtain ⟨b, d, hbd⟩ : ∃ b d, b ≠ d ∧ ∀ c, c ≠ b → c ≠ d → p.1 c = 0 := by
      obtain ⟨b, d, hp⟩ := p.2.2
      by_cases e : b = d
      · obtain ⟨d', hd'⟩ := exists_ne b
        exact ⟨b, d', hd'.symm, fun c hb _ => hp c hb (e ▸ hb)⟩
      · exact ⟨b, d, e, hp⟩
    have hsum := Point.weight_add hbd.1 (p := p) hbd.2
    have hsum' : (p.1 b : ℝ) + p.1 d = (a * L : ℕ) + 1 := by exact_mod_cast hsum
    have hmem : (p.1 d : ℝ) / ((a * L : ℕ) + 1) ∈ Icc (0 : ℝ) 1 :=
      ⟨by positivity, (div_le_one (by positivity)).2
        (by linarith [Nat.cast_nonneg (α := ℝ) (p.1 b)])⟩
    have heq : edgeParam b d ((p.1 d : ℝ) / ((a * L : ℕ) + 1)) = gridPlace p := by
      ext c
      rw [edgeParam_apply b d c hmem, gridPlace_apply]
      rcases eq_or_ne c b with rfl | hcb
      · rw [if_pos rfl, if_neg hbd.1]
        field_simp
        linear_combination (-1 : ℝ) * hsum'
      rcases eq_or_ne c d with rfl | hcd
      · rw [if_neg hbd.1.symm, if_pos rfl]
        ring
      · rw [if_neg hcb, if_neg hcd, hbd.2 c hcb hcd]
        simp
    rw [← heq] at h
    exact hno _ (mem_iUnion.2 ⟨(t, ⟨(b, d), hbd.1⟩), hmem, h⟩) _ rfl
  · by_contra hne
    have hlt := ha (s, s') ⟨mem_iUnion.2 ⟨(t, ⟨(x, y), hxy⟩), hI, h⟩,
      mem_iUnion.2 ⟨(t, ⟨(x, y), hxy⟩), hI', h'⟩⟩ hne
    have hle : |s - s'| ≤ 1 / ((a * L : ℕ) + 1 : ℝ) := by
      refine abs_sub_le_iff.2 ?_
      have := hs.1
      have := hs.2
      have := hs'.1
      have := hs'.2
      rw [add_div] at *
      constructor <;> linarith
    exact absurd hlt (not_lt.2 hle)

end NormalSurfaces.Haken
