/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.NormalSurfaces.Haken.Trace.Grid
import Canon.Lemmas.NormalSurfaces.Pattern.Flags

/-!
# The state of a function in general position

The points of a separating order at which the function is positive, joined on each face inside
the positive part, form a state.  Each crossing of the state has one zero on its step, every zero
on an edge is one of these, and the zero is a limit of the two sides that the crossing joins.

* `NormalSurfaces.Haken.traceState`: the state.
* `NormalSurfaces.Haken.crossingPlace`: the zero at a crossing.

This file contains lemmas and auxiliary definitions only.
-/

open Filter Set Topology TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {g : TetrahedralGluing τ} {N : ℕ} {f : g.space → ℝ}
  (hf : IsInGeneralPosition g f) (hN : IsFine g f N)

/-- The function takes glued values at glued points. -/
theorem readTetrahedron_gluedPoint (f : g.space → ℝ) {φ : τ × Fin 4}
    {z : stdSimplex ℝ (Fin 4)} (hz : (z : Fin 4 → ℝ) φ.2 = 0) :
    readTetrahedron f (gluedPoint g φ z).1 (gluedPoint g φ z).2 = readTetrahedron f φ.1 z :=
  congrArg f (mk_gluedPoint hz).symm

/-- The partner face carries the same sides. -/
theorem JoinedIn.faceSide_partner {φ : τ × Fin 4} {A : Set ℝ} {z w : stdSimplex ℝ (Fin 4)}
    (h : JoinedIn (faceSide f φ A) z w) :
    JoinedIn (faceSide f (g.partner φ) A) (relabelPoint (g.vertexMap φ)⁻¹ z)
      (relabelPoint (g.vertexMap φ)⁻¹ w) := by
  refine (h.map (continuous_relabelPoint _)).mono ?_
  rintro _ ⟨v, ⟨hv, hv'⟩, rfl⟩
  exact ⟨gluedPoint_apply_face hv, (readTetrahedron_gluedPoint f hv).symm ▸ hv'⟩

/-- Paths of a face that join the ends of crossing chords meet. -/
theorem exists_eq_of_chords {a : Fin 4} {p q r s : Point N} (hp : p.OnFace a) (hq : q.OnFace a)
    (hr : r.OnFace a) (hs : s.OnFace a)
    (hc : ¬ SameSide (p.key a) (q.key a) (r.key a) (s.key a))
    (γ : Path (gridPlace p) (gridPlace q)) (δ : Path (gridPlace r) (gridPlace s))
    (hγ : ∀ i, (γ i : Fin 4 → ℝ) a = 0) (hδ : ∀ i, (δ i : Fin 4 → ℝ) a = 0) :
    ∃ i j, γ i = δ j := by
  have hmem : ∀ w : stdSimplex ℝ (Fin 4), (w : Fin 4 → ℝ) a = 0 →
      (fun i => (w : Fin 4 → ℝ) (a.succAbove i)) ∈ stdSimplex ℝ (Fin 3) := fun w hw =>
    ⟨fun i => w.2.1 _, by
      have h2 : ∑ c, (w : Fin 4 → ℝ) c = 1 := w.2.2
      rw [Fin.sum_univ_succAbove _ a, hw, zero_add] at h2
      exact h2⟩
  have hcont : Continuous fun (w : stdSimplex ℝ (Fin 4)) (i : Fin 3) =>
      (w : Fin 4 → ℝ) (a.succAbove i) :=
    continuous_pi fun i => (continuous_apply _).comp continuous_subtype_val
  obtain ⟨i, j, e⟩ := exists_eq_of_not_sameSide (Point.key_lt hp) (Point.key_lt hq)
    (Point.key_lt hr) (Point.key_lt hs) hc (hcont.comp γ.continuous) (hcont.comp δ.continuous)
    (fun i => hmem _ (hγ i)) (fun i => hmem _ (hδ i))
    (funext fun i => (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) (a.succAbove i))
      γ.source).trans (gridPlace_rim hp i))
    (funext fun i => (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) (a.succAbove i))
      γ.target).trans (gridPlace_rim hq i))
    (funext fun i => (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) (a.succAbove i))
      δ.source).trans (gridPlace_rim hr i))
    (funext fun i => (congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) (a.succAbove i))
      δ.target).trans (gridPlace_rim hs i))
  refine ⟨i, j, stdSimplex.ext (funext fun c => ?_)⟩
  rcases eq_or_ne c a with rfl | hca
  · rw [hγ, hδ]
  · obtain ⟨l, rfl⟩ := Fin.exists_succAbove_eq hca
    exact congrFun e l

section Steps

include hf hN

omit hf in
/-- Two zeros of one step are equal. -/
theorem step_zero_unique {t : τ} {p q : Point N} (h : p.Adj q) {u v : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) (hv : v ∈ Icc (0 : ℝ) 1)
    (eu : readTetrahedron f t (stepPlace p q u) = 0)
    (ev : readTetrahedron f t (stepPlace p q v) = 0) : u = v := by
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := h
  rw [stepPlace_eq_edgeParam hxy h0 hx hy hu] at eu
  rw [stepPlace_eq_edgeParam hxy h0 hx hy hv] at ev
  have hy' : (p.1 y : ℝ) + 1 = q.1 y := by exact_mod_cast hy
  have hqy : (q.1 y : ℝ) ≤ N + 1 := by exact_mod_cast q.le_succ y
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  have key : ∀ w ∈ Icc (0 : ℝ) 1, ((p.1 y : ℝ) + w) / (N + 1) ∈
      Icc ((p.1 y : ℝ) / (N + 1)) ((p.1 y + 1) / (N + 1)) ∧
        ((p.1 y : ℝ) + w) / (N + 1) ∈ Icc (0 : ℝ) 1 := fun w hw => by
    refine ⟨⟨?_, ?_⟩, div_nonneg (by linarith [hw.1, Nat.cast_nonneg (α := ℝ) (p.1 y)]) hN1.le,
      (div_le_one hN1).2 (by linarith [hw.2])⟩ <;> gcongr <;> linarith [hw.1, hw.2]
  have := hN.unique t x y hxy (p.1 y) _ (key u hu).1 _ (key v hv).1 (key u hu).2 (key v hv).2 eu ev
  field_simp at this
  linarith

omit hN in
/-- The sign changes at a zero of a step. -/
theorem step_sign_change {t : τ} {p q : Point N} (h : p.Adj q) {u : ℝ}
    (hu : u ∈ Ioo (0 : ℝ) 1) (eu : readTetrahedron f t (stepPlace p q u) = 0) :
    ∃ d : ℝ, 0 < d ∧ d < u ∧ d < 1 - u ∧
      readTetrahedron f t (stepPlace p q (u - d)) *
        readTetrahedron f t (stepPlace p q (u + d)) < 0 := by
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := h
  have hN1 : (0 : ℝ) < N + 1 := by positivity
  rw [stepPlace_eq_edgeParam hxy h0 hx hy (Ioo_subset_Icc_self hu)] at eu
  set s := ((p.1 y : ℝ) + u) / (N + 1) with hs
  have hqy : (p.1 y : ℝ) + 1 ≤ N + 1 := by exact_mod_cast hy ▸ q.le_succ y
  have hsI : s ∈ Ioo (0 : ℝ) 1 :=
    ⟨div_pos (by linarith [hu.1, Nat.cast_nonneg (α := ℝ) (p.1 y)]) hN1,
      (div_lt_one hN1).2 (by linarith [hu.2])⟩
  have hd0 : (0 : ℝ) < min u (1 - u) / (N + 1) :=
    div_pos (lt_min hu.1 (by linarith [hu.2])) hN1
  obtain ⟨e, ⟨he, he'⟩, hneg⟩ := ((show ∀ᶠ e in 𝓝[>] (0 : ℝ),
    e ∈ Ioo 0 (min u (1 - u) / (N + 1)) from Ioo_mem_nhdsGT hd0).and
      (hf.edge t x y hxy s hsI eu)).exists
  rw [lt_div_iff₀ hN1, lt_min_iff] at he'
  refine ⟨e * (N + 1), mul_pos he hN1, he'.1, he'.2, ?_⟩
  rw [stepPlace_eq_edgeParam hxy h0 hx hy ⟨by linarith [he'.1],
      by linarith [mul_pos he hN1, hu.2]⟩, stepPlace_eq_edgeParam hxy h0 hx hy
      ⟨by linarith [mul_pos he hN1, hu.1], by linarith [he'.2]⟩,
    show ((p.1 y : ℝ) + (u - e * (N + 1))) / (N + 1) = s - e by rw [hs]; field_simp; ring,
    show ((p.1 y : ℝ) + (u + e * (N + 1))) / (N + 1) = s + e by rw [hs]; field_simp; ring]
  exact hneg

omit hN in
/-- The function along a step is continuous. -/
theorem continuous_read_step (t : τ) (p q : Point N) :
    Continuous fun u => readTetrahedron f t (stepPlace p q u) :=
  (hf.continuous_read t).comp (continuous_stepPlace p q)

/-- A step between positive points has no zero. -/
theorem step_pos {t : τ} {p q : Point N} (h : p.Adj q)
    (hp : 0 < readTetrahedron f t (gridPlace p)) (hq : 0 < readTetrahedron f t (gridPlace q))
    {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) : 0 < readTetrahedron f t (stepPlace p q u) := by
  set H := fun u => readTetrahedron f t (stepPlace p q u) with hH
  have hHc : Continuous H := continuous_read_step hf t p q
  have hp' : 0 < H 0 := by simpa [hH, stepPlace_zero] using hp
  have hq' : 0 < H 1 := by simpa [hH, stepPlace_one] using hq
  have hno : ∀ w ∈ Icc (0 : ℝ) 1, H w ≠ 0 := by
    intro w hw e
    have hw' : w ∈ Ioo (0 : ℝ) 1 :=
      ⟨hw.1.lt_of_ne fun e' => hp'.ne' (e' ▸ e), hw.2.lt_of_ne fun e' => hq'.ne' (e' ▸ e)⟩
    obtain ⟨d, hd, hdw, hdw', hneg⟩ := step_sign_change hf h hw' e
    have key : ∀ a ∈ Icc (0 : ℝ) 1, H a < 0 → (a < w → False) ∧ (w < a → False) := by
      intro a ha hna
      refine ⟨fun haw => ?_, fun haw => ?_⟩
      · obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' ha.1 hHc.continuousOn
          (show (0 : ℝ) ∈ Icc (H a) (H 0) from ⟨hna.le, hp'.le⟩)
        exact (hb.2.trans_lt haw).ne
          (step_zero_unique hN h ⟨hb.1, hb.2.trans ha.2⟩ hw hb0 e)
      · obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc ha.2 hHc.continuousOn
          (show (0 : ℝ) ∈ Icc (H a) (H 1) from ⟨hna.le, hq'.le⟩)
        exact (haw.trans_le hb.1).ne'
          (step_zero_unique hN h ⟨ha.1.trans hb.1, hb.2⟩ hw hb0 e)
    rcases mul_neg_iff.1 hneg with ⟨-, h2⟩ | ⟨h1, -⟩
    · exact (key _ ⟨by linarith [hw.1], by linarith⟩ h2).2 (by linarith)
    · exact (key _ ⟨by linarith, by linarith [hw.2]⟩ h1).1 (by linarith)
  by_contra e
  obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' hu.1 hHc.continuousOn
    (show (0 : ℝ) ∈ Icc (H u) (H 0) from ⟨not_lt.1 e, hp'.le⟩)
  exact hno b ⟨hb.1, hb.2.trans hu.2⟩ hb0

/-- A step between points of opposite signs has one zero, with the signs before and after. -/
theorem exists_step_zero {t : τ} {p q : Point N} (h : p.Adj q)
    (hp : 0 < readTetrahedron f t (gridPlace p)) (hq : readTetrahedron f t (gridPlace q) < 0) :
    ∃ u ∈ Ioo (0 : ℝ) 1, readTetrahedron f t (stepPlace p q u) = 0 ∧
      (∀ w ∈ Ico 0 u, 0 < readTetrahedron f t (stepPlace p q w)) ∧
      ∀ w ∈ Ioc u 1, readTetrahedron f t (stepPlace p q w) < 0 := by
  set H := fun u => readTetrahedron f t (stepPlace p q u) with hH
  have hHc : Continuous H := continuous_read_step hf t p q
  have hp' : 0 < H 0 := by simpa [hH, stepPlace_zero] using hp
  have hq' : H 1 < 0 := by simpa [hH, stepPlace_one] using hq
  obtain ⟨u, hu, hu0⟩ := intermediate_value_Icc' zero_le_one hHc.continuousOn
    (show (0 : ℝ) ∈ Icc (H 1) (H 0) from ⟨hq'.le, hp'.le⟩)
  have hu' : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1.lt_of_ne fun e => hp'.ne' (e ▸ hu0), hu.2.lt_of_ne fun e => hq'.ne (e ▸ hu0)⟩
  refine ⟨u, hu', hu0, fun w hw => ?_, fun w hw => ?_⟩
  · by_contra e
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' hw.1 hHc.continuousOn
      (show (0 : ℝ) ∈ Icc (H w) (H 0) from ⟨not_lt.1 e, hp'.le⟩)
    exact (hb.2.trans_lt hw.2).ne
      (step_zero_unique hN h ⟨hb.1, hb.2.trans (hw.2.le.trans hu.2)⟩ hu hb0 hu0)
  · by_contra e
    obtain ⟨b, hb, hb0⟩ := intermediate_value_Icc' hw.2 hHc.continuousOn
      (show (0 : ℝ) ∈ Icc (H 1) (H w) from ⟨hq'.le, not_lt.1 e⟩)
    exact (hw.1.trans_le hb.1).ne'
      (step_zero_unique hN h ⟨hu.1.trans (hw.1.le.trans hb.1), hb.2⟩ hu hb0 hu0)

end Steps

/-- **The state of a function in general position.** -/
def traceState : State g N where
  pts t := {p | 0 < readTetrahedron f t (gridPlace p)}
  rel φ p q := p.OnFace φ.2 ∧ q.OnFace φ.2 ∧
    JoinedIn (faceSide f φ (Ioi 0)) (gridPlace p) (gridPlace q)
  mem_map φ p hp := by
    have hz : (gridPlace p : Fin 4 → ℝ) φ.2 = 0 := by
      rw [gridPlace_apply, show p.1 φ.2 = 0 from hp]
      simp
    rw [Set.mem_ofPred_eq, Set.mem_ofPred_eq, gridPlace_map, ← readTetrahedron_gluedPoint f hz]
    rfl
  rel_map φ p q := fun ⟨hp, hq, h⟩ =>
    ⟨g.vertexMap_self φ ▸ Point.onFace_map_iff.2 hp,
      g.vertexMap_self φ ▸ Point.onFace_map_iff.2 hq, JoinedIn.faceSide_partner h⟩
  rel_mem _ _ _ h := ⟨h.1, h.2.2.source_mem.2⟩
  rel_refl _ p hp h := ⟨hp, hp, JoinedIn.refl ⟨by
    rw [gridPlace_apply, show p.1 _ = 0 from hp]
    simp, h⟩⟩
  rel_symm _ _ _ h := ⟨h.2.1, h.1, h.2.2.symm⟩
  rel_trans _ _ _ _ h h' := ⟨h.1, h'.2.1, h.2.2.trans h'.2.2⟩
  rel_adj φ p q hp hq hadj hp' hq' :=
    ⟨hp, hq,
      { toFun := fun u => stepPlace p q u
        continuous_toFun := (continuous_stepPlace p q).comp continuous_subtype_val
        source' := stepPlace_zero p q
        target' := stepPlace_one p q },
      fun u => ⟨stepPlace_onFace hp hq _, step_pos hf hN hadj hp' hq' u.2⟩⟩
  noncrossing φ p q r s := by
    rintro ⟨hp, hq, γ, hγ⟩ ⟨hr, hs, δ, hδ⟩ hc
    obtain ⟨i, j, e⟩ := exists_eq_of_chords hp hq hr hs hc γ δ (fun i => (hγ i).1)
      fun j => (hδ j).1
    have h1 : JoinedIn (faceSide f φ (Ioi 0)) (gridPlace p) (γ i) :=
      ⟨(γ.subpath 0 i).cast γ.source.symm rfl, fun k => hγ _⟩
    have h2 : JoinedIn (faceSide f φ (Ioi 0)) (gridPlace r) (δ j) :=
      ⟨(δ.subpath 0 j).cast δ.source.symm rfl, fun k => hδ _⟩
    exact ⟨hp, hr, h1.trans (e ▸ h2.symm)⟩

include hN in
/-- An uncoloured point of the state is negative. -/
theorem neg_of_notMem {t : τ} {p : Point N} (h : p ∉ (traceState hf hN).pts t) :
    readTetrahedron f t (gridPlace p) < 0 :=
  lt_of_le_of_ne (not_lt.1 h) (hN.ne_zero t p)

/-- Points joined in the negative part of a face are in one region of the other side. -/
theorem dualRel_of_joinedIn {φ : τ × Fin 4} {r s : Point N} (hr : r.OnFace φ.2)
    (hs : s.OnFace φ.2) (h : JoinedIn (faceSide f φ (Iio 0)) (gridPlace r) (gridPlace s)) :
    (traceState hf hN).dualRel φ r s := by
  refine ⟨hr, hs, (show readTetrahedron f φ.1 _ < 0 from h.source_mem.2).le.not_gt,
    (show readTetrahedron f φ.1 _ < 0 from h.target_mem.2).le.not_gt, fun p q hpq => ?_⟩
  obtain ⟨hp, hq, γ, hγ⟩ := hpq
  obtain ⟨δ, hδ⟩ := h
  by_contra hc
  obtain ⟨i, j, e⟩ := exists_eq_of_chords hp hq hr hs hc γ δ (fun i => (hγ i).1)
    fun j => (hδ j).1
  have h1 : 0 < readTetrahedron f φ.1 (γ i) := (hγ i).2
  have h2 : readTetrahedron f φ.1 (δ j) < 0 := (hδ j).2
  rw [e] at h1
  exact lt_asymm h1 h2

/-- The parameter of the zero at a crossing. -/
noncomputable def crossingParam (φ : (traceState hf hN).Crossing) : ℝ :=
  (exists_step_zero hf hN φ.adj φ.near_mem (neg_of_notMem hf hN φ.far_notMem)).choose

/-- The zero at a crossing. -/
noncomputable def crossingPlace (φ : (traceState hf hN).Crossing) : stdSimplex ℝ (Fin 4) :=
  stepPlace φ.near φ.far (crossingParam hf hN φ)

/-- The parameter is inner, the function vanishes there, with the signs before and after. -/
theorem crossingParam_spec (φ : (traceState hf hN).Crossing) :
    crossingParam hf hN φ ∈ Ioo (0 : ℝ) 1 ∧
      readTetrahedron f φ.tetrahedron (crossingPlace hf hN φ) = 0 ∧
      (∀ w ∈ Ico 0 (crossingParam hf hN φ),
        0 < readTetrahedron f φ.tetrahedron (stepPlace φ.near φ.far w)) ∧
      ∀ w ∈ Ioc (crossingParam hf hN φ) 1,
        readTetrahedron f φ.tetrahedron (stepPlace φ.near φ.far w) < 0 :=
  (exists_step_zero hf hN φ.adj φ.near_mem (neg_of_notMem hf hN φ.far_notMem)).choose_spec

/-- The zero at a crossing is on its face. -/
theorem crossingPlace_face (φ : (traceState hf hN).Crossing) :
    (crossingPlace hf hN φ : Fin 4 → ℝ) φ.face = 0 :=
  stepPlace_onFace φ.onFace_near φ.onFace_far _

/-- Changing the tetrahedron moves the zero to its mate. -/
theorem gluedPoint_crossingPlace (φ : (traceState hf hN).Crossing) :
    gluedPoint g (φ.tetrahedron, φ.face) (crossingPlace hf hN φ) =
      ⟨φ.sheetFlip.tetrahedron, crossingPlace hf hN φ.sheetFlip⟩ := by
  obtain ⟨hu, h0, -, -⟩ := crossingParam_spec hf hN φ
  obtain ⟨hu', h0', -, -⟩ := crossingParam_spec hf hN φ.sheetFlip
  have he : readTetrahedron f φ.sheetFlip.tetrahedron
      (stepPlace φ.sheetFlip.near φ.sheetFlip.far (crossingParam hf hN φ)) = 0 := by
    show readTetrahedron f _ (stepPlace (φ.near.map _) (φ.far.map _) _) = 0
    rw [stepPlace_map]
    exact (readTetrahedron_gluedPoint f (φ := (φ.tetrahedron, φ.face))
      (crossingPlace_face hf hN φ)).trans h0
  show _ = (⟨φ.sheetFlip.tetrahedron, stepPlace _ _ (crossingParam hf hN φ.sheetFlip)⟩ :
    Σ _ : τ, stdSimplex ℝ (Fin 4))
  rw [← step_zero_unique hN φ.sheetFlip.adj (Ioo_subset_Icc_self hu)
    (Ioo_subset_Icc_self hu') he h0']
  rfl

/-- The zero at a crossing is a limit of the positive side at its coloured point. -/
theorem crossingPlace_mem_closure_pos (φ : (traceState hf hN).Crossing) :
    crossingPlace hf hN φ ∈ closure {w | JoinedIn (faceSide f (φ.tetrahedron, φ.face) (Ioi 0))
      (gridPlace φ.near) w} := by
  obtain ⟨hu, -, hpos, -⟩ := crossingParam_spec hf hN φ
  refine mem_closure_of_tendsto (f := fun w => stepPlace φ.near φ.far w)
    (b := 𝓝[<] crossingParam hf hN φ)
    (((continuous_stepPlace φ.near φ.far).tendsto (crossingParam hf hN φ)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsLT hu.1] with w hw
  exact ⟨{ toFun := fun v => stepPlace φ.near φ.far (v * w)
           continuous_toFun := (continuous_stepPlace _ _).comp (by fun_prop)
           source' := by simp [stepPlace_zero]
           target' := by simp },
    fun v => ⟨stepPlace_onFace φ.onFace_near φ.onFace_far _,
      hpos _ ⟨mul_nonneg v.2.1 hw.1.le, lt_of_le_of_lt (mul_le_of_le_one_left hw.1.le v.2.2) hw.2⟩⟩⟩

/-- The zero at a crossing is a limit of the negative side at its uncoloured point. -/
theorem crossingPlace_mem_closure_neg (φ : (traceState hf hN).Crossing) :
    crossingPlace hf hN φ ∈ closure {w | JoinedIn (faceSide f (φ.tetrahedron, φ.face) (Iio 0))
      (gridPlace φ.far) w} := by
  obtain ⟨hu, -, -, hneg⟩ := crossingParam_spec hf hN φ
  refine mem_closure_of_tendsto (f := fun w => stepPlace φ.near φ.far w)
    (b := 𝓝[>] crossingParam hf hN φ)
    (((continuous_stepPlace φ.near φ.far).tendsto (crossingParam hf hN φ)).mono_left
      nhdsWithin_le_nhds) ?_
  filter_upwards [Ioo_mem_nhdsGT hu.2] with w hw
  exact ⟨{ toFun := fun v => stepPlace φ.near φ.far (1 - v * (1 - w))
           continuous_toFun := (continuous_stepPlace _ _).comp (by fun_prop)
           source' := by simp [stepPlace_one]
           target' := by simp },
    fun v => ⟨stepPlace_onFace φ.onFace_near φ.onFace_far _,
      hneg _ ⟨by nlinarith [v.2.1, v.2.2, hw.1, hw.2], by nlinarith [v.2.1, hw.2]⟩⟩⟩

/-- The zero at a crossing vanishes exactly at the corners away from its step. -/
theorem crossingPlace_eq_zero_iff (φ : (traceState hf hN).Crossing) (c : Fin 4) :
    (crossingPlace hf hN φ : Fin 4 → ℝ) c = 0 ↔ φ.near.1 c = 0 ∧ φ.far.1 c = 0 := by
  obtain ⟨hu, -, -, -⟩ := crossingParam_spec hf hN φ
  rw [crossingPlace, stepPlace_apply _ _ (Ioo_subset_Icc_self hu)]
  have h1 := mul_nonneg (sub_nonneg.2 hu.2.le) (Nat.cast_nonneg (α := ℝ) (φ.near.1 c))
  have h2 := mul_nonneg hu.1.le (Nat.cast_nonneg (α := ℝ) (φ.far.1 c))
  rw [div_eq_zero_iff, or_iff_left (by positivity), add_eq_zero_iff_of_nonneg h1 h2]
  simp [sub_ne_zero.2 hu.2.ne', hu.1.ne']

/-- Different crossings of a tetrahedron on one face have different zeros. -/
theorem near_far_eq_of_crossingPlace_eq {φ ψ : (traceState hf hN).Crossing}
    (ht : ψ.tetrahedron = φ.tetrahedron) (h : crossingPlace hf hN ψ = crossingPlace hf hN φ) :
    ψ.near = φ.near ∧ ψ.far = φ.far := by
  obtain ⟨hu, -, -, -⟩ := crossingParam_spec hf hN φ
  obtain ⟨hv, -, -, -⟩ := crossingParam_spec hf hN ψ
  obtain ⟨x, y, hxy, h0, hx, hy⟩ := φ.adj
  have hxy' : ∀ c, φ.near.1 c = 0 ∧ φ.far.1 c = 0 ↔ ψ.near.1 c = 0 ∧ ψ.far.1 c = 0 := fun c => by
    rw [← crossingPlace_eq_zero_iff hf hN φ c, ← crossingPlace_eq_zero_iff hf hN ψ c, h]
  obtain ⟨x', y', hxy'', h0', hx', hy'⟩ := ψ.adj
  have hmem : ∀ c, c = x' ∨ c = y' → c = x ∨ c = y := fun c hc => by
    by_contra e
    obtain ⟨e1, e2⟩ := (hxy' c).1 (h0 c (fun e' => e (Or.inl e')) fun e' => e (Or.inr e'))
    rcases hc with rfl | rfl <;> omega
  have hsum := Point.weight_add hxy (p := φ.near) fun c a b => (h0 c a b).1
  have hcoord : ∀ c, (1 - crossingParam hf hN ψ) * (ψ.near.1 c : ℝ) +
      crossingParam hf hN ψ * ψ.far.1 c = (1 - crossingParam hf hN φ) * (φ.near.1 c : ℝ) +
        crossingParam hf hN φ * φ.far.1 c := fun c => by
    have e := congrArg (fun w : stdSimplex ℝ (Fin 4) => (w : Fin 4 → ℝ) c) h
    simp only [crossingPlace, stepPlace_apply _ _ (Ioo_subset_Icc_self hu),
      stepPlace_apply _ _ (Ioo_subset_Icc_self hv)] at e
    field_simp at e
    linarith
  -- at a moving corner the two steps have the same lower weight
  have hlow : ∀ {l l' : ℕ} {u v : ℝ}, u ∈ Ioo (0 : ℝ) 1 → v ∈ Ioo (0 : ℝ) 1 →
      (l : ℝ) + u = l' + v → l = l' ∧ u = v := by
    intro l l' u v hu hv e
    have h1 : (l : ℝ) < l' + 1 := by linarith [hu.1, hv.2]
    have h2 : (l' : ℝ) < l + 1 := by linarith [hu.2, hv.1]
    have h1' : l < l' + 1 := by exact_mod_cast h1
    have h2' : l' < l + 1 := by exact_mod_cast h2
    obtain rfl : l = l' := by omega
    exact ⟨rfl, by linarith⟩
  have hx0 : (φ.far.1 x : ℝ) + 1 = φ.near.1 x := by exact_mod_cast hx
  have hy0 : (φ.near.1 y : ℝ) + 1 = φ.far.1 y := by exact_mod_cast hy
  have hx1 : (ψ.far.1 x' : ℝ) + 1 = ψ.near.1 x' := by exact_mod_cast hx'
  have hy1 : (ψ.near.1 y' : ℝ) + 1 = ψ.far.1 y' := by exact_mod_cast hy'
  have hu' : 1 - crossingParam hf hN φ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hu.2], by linarith [hu.1]⟩
  have hv' : 1 - crossingParam hf hN ψ ∈ Ioo (0 : ℝ) 1 := ⟨by linarith [hv.2], by linarith [hv.1]⟩
  rcases hmem x' (Or.inl rfl) with rfl | rfl <;> rcases hmem y' (Or.inr rfl) with rfl | rfl
  · exact absurd rfl hxy''
  · obtain ⟨e1, -⟩ := hlow (l := ψ.far.1 x') (l' := φ.far.1 x') hv' hu'
      (by linear_combination hcoord x' + (1 - crossingParam hf hN ψ) * hx1 -
        (1 - crossingParam hf hN φ) * hx0)
    obtain ⟨e2, -⟩ := hlow (l := ψ.near.1 y') (l' := φ.near.1 y') hv hu
      (by linear_combination hcoord y' + crossingParam hf hN ψ * hy1 -
        crossingParam hf hN φ * hy0)
    have key : ∀ (p q : Point N), p.1 x' = q.1 x' → p.1 y' = q.1 y' →
        (∀ c, c ≠ x' → c ≠ y' → p.1 c = 0 ∧ q.1 c = 0) → p = q := fun p q a b z =>
      Subtype.ext (funext fun c => by
        by_cases hc : c = x'
        · subst hc; exact a
        by_cases hc' : c = y'
        · subst hc'; exact b
        rw [(z c hc hc').1, (z c hc hc').2])
    exact ⟨key _ _ (by omega) e2 fun c a b => ⟨(h0' c a b).1, (h0 c a b).1⟩,
      key _ _ e1 (by omega) fun c a b => ⟨(h0' c a b).2, (h0 c a b).2⟩⟩
  · -- the same step the other way round joins a coloured point to the wrong side
    obtain ⟨e1, -⟩ := hlow (l := ψ.far.1 x') (l' := φ.near.1 x') hv' hu
      (by linear_combination hcoord x' + (1 - crossingParam hf hN ψ) * hx1 -
        crossingParam hf hN φ * hy0)
    obtain ⟨e2, -⟩ := hlow (l := ψ.near.1 y') (l' := φ.far.1 y') hv hu'
      (by linear_combination hcoord y' + crossingParam hf hN ψ * hy1 -
        (1 - crossingParam hf hN φ) * hx0)
    have hpq : ψ.near = φ.far := Subtype.ext (funext fun c => by
      by_cases hc : c = x'
      · subst hc; omega
      by_cases hc' : c = y'
      · subst hc'; omega
      rw [(h0' c hc hc').1, (h0 c hc' hc).2])
    exact absurd (hpq ▸ ht ▸ ψ.near_mem) φ.far_notMem
  · exact absurd rfl hxy''

/-- A step with a zero has ends of different signs. -/
theorem pts_iff_not_of_step_zero {t : τ} {p q : Point N} (hadj : p.Adj q) {u : ℝ}
    (hu : u ∈ Ico (0 : ℝ) 1) (hu0 : readTetrahedron f t (stepPlace p q u) = 0) :
    (traceState hf hN).pts t p ↔ ¬ (traceState hf hN).pts t q := by
  refine ⟨fun hp hq => (step_pos hf hN hadj hp hq (Ico_subset_Icc_self hu)).ne' hu0, fun hq => ?_⟩
  by_contra hp
  have hp' := neg_of_notMem hf hN hp
  have hq' := neg_of_notMem hf hN hq
  have hu' : u ∈ Ioo (0 : ℝ) 1 :=
    ⟨hu.1.lt_of_ne fun e => hp'.ne (by rw [← e, stepPlace_zero] at hu0; exact hu0),
      hu.2⟩
  obtain ⟨d, hd, hdu, hdu', hneg⟩ := step_sign_change hf hadj hu' hu0
  have hH := continuous_read_step hf t p q
  rcases mul_neg_iff.1 hneg with ⟨h1, -⟩ | ⟨-, h2⟩
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc
      (show (0 : ℝ) ≤ u - d by linarith) hH.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [stepPlace_zero]; exact hp'.le, h1.le⟩)
    have := step_zero_unique hN hadj ⟨hw.1, by linarith [hw.2]⟩ (Ico_subset_Icc_self hu) hw0 hu0
    linarith [hw.2]
  · obtain ⟨w, hw, hw0⟩ := intermediate_value_Icc'
      (show u + d ≤ (1 : ℝ) by linarith) hH.continuousOn
      (show (0 : ℝ) ∈ Icc _ _ from ⟨by rw [stepPlace_one]; exact hq'.le, h2.le⟩)
    have := step_zero_unique hN hadj ⟨by linarith [hw.1], hw.2⟩ (Ico_subset_Icc_self hu) hw0 hu0
    linarith [hw.1]

/-- **Every zero on an edge is the zero at a crossing in each face at the edge.** -/
theorem exists_crossingPlace_eq {t : τ} {z : stdSimplex ℝ (Fin 4)} {a b : Fin 4} (hab : a ≠ b)
    (ha : (z : Fin 4 → ℝ) a = 0) (hb : (z : Fin 4 → ℝ) b = 0)
    (hz : readTetrahedron f t z = 0) :
    ∃ φ : (traceState hf hN).Crossing,
      φ.tetrahedron = t ∧ φ.face = a ∧ crossingPlace hf hN φ = z := by
  have key : ∀ a b : Fin 4, a ≠ b → ∃ x y : Fin 4, x ≠ y ∧ x ≠ a ∧ y ≠ a ∧
      ∀ c, c ≠ x → c ≠ y → c = a ∨ c = b := by decide
  obtain ⟨x, y, hxy, hxa, hya, hc⟩ := key a b hab
  have hsum : (z : Fin 4 → ℝ) x + (z : Fin 4 → ℝ) y = 1 := by
    have h2 : ∑ c, (z : Fin 4 → ℝ) c = 1 := z.2.2
    rwa [Fintype.sum_eq_add x y hxy fun c hcxy => by
      rcases hc c hcxy.1 hcxy.2 with rfl | rfl <;> assumption] at h2
  have hnn : ∀ c, 0 ≤ (z : Fin 4 → ℝ) c := z.2.1
  have hy1' : (z : Fin 4 → ℝ) y ∈ Icc (0 : ℝ) 1 := ⟨hnn y, by linarith [hnn x]⟩
  have hze : z = edgeParam x y ((z : Fin 4 → ℝ) y) := by
    ext c
    show _ = (edgeParam x y ((z : Fin 4 → ℝ) y) : Fin 4 → ℝ) c
    rw [edgeParam_apply x y c hy1']
    rcases eq_or_ne c x with rfl | hcx
    · rw [if_pos rfl, if_neg hxy]
      linarith
    rcases eq_or_ne c y with rfl | hcy
    · rw [if_neg hxy.symm, if_pos rfl]
      ring
    · rw [if_neg hcx, if_neg hcy]
      rcases hc c hcx hcy with rfl | rfl <;> simp [ha, hb]
  set s := (z : Fin 4 → ℝ) y with hs
  rw [hze] at hz
  obtain ⟨hs0, hs1⟩ := hf.mem_Ioo hy1' hz
  set k := ⌊s * (N + 1)⌋₊ with hk
  have hk1 : (k : ℝ) ≤ s * (N + 1) := Nat.floor_le (by positivity)
  have hk2 : s * (N + 1) < k + 1 := Nat.lt_floor_add_one _
  have hkN : k < N + 1 := by
    have : (k : ℝ) < (N + 1 : ℕ) := by
      push_cast
      nlinarith
    exact_mod_cast this
  have mk : ∀ j ≤ N + 1, ∃ p : Point N, p.1 x = N + 1 - j ∧ p.1 y = j ∧
      ∀ c, c ≠ x → c ≠ y → p.1 c = 0 := fun j hj => by
    refine ⟨⟨fun c => if c = x then N + 1 - j else if c = y then j else 0, ?_,
      x, y, fun c h1 h2 => by simp [h1, h2]⟩, by simp, by simp [hxy.symm],
      fun c h1 h2 => by simp [h1, h2]⟩
    rw [Fintype.sum_eq_add x y hxy fun c h => by simp [h.1, h.2], if_pos rfl, if_neg hxy.symm,
      if_pos rfl]
    omega
  obtain ⟨p, hpx, hpy, hp0⟩ := mk k hkN.le
  obtain ⟨q, hqx, hqy, hq0⟩ := mk (k + 1) hkN
  have h0 : ∀ c, c ≠ x → c ≠ y → p.1 c = 0 ∧ q.1 c = 0 := fun c u v => ⟨hp0 c u v, hq0 c u v⟩
  have hadj : p.Adj q := ⟨x, y, hxy, h0, by omega, by omega⟩
  have hu : s * (N + 1) - k ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
  have hu0 : readTetrahedron f t (stepPlace p q (s * (N + 1) - k)) = 0 := by
    rw [stepPlace_eq_edgeParam hxy h0 (by omega) (by omega) hu, hpy,
      show ((k : ℝ) + (s * (N + 1) - k)) / (N + 1) = s by field_simp; ring]
    exact hz
  have hne := pts_iff_not_of_step_zero hf hN hadj
    (u := s * (N + 1) - k) ⟨hu.1, by linarith⟩ hu0
  have hface : p.OnFace a ∧ q.OnFace a := h0 a (Ne.symm hxa) (Ne.symm hya)
  by_cases hpp : (traceState hf hN).pts t p
  · refine ⟨⟨t, a, p, q, hface.1, hface.2, hadj, hpp, hne.1 hpp⟩, rfl, rfl, ?_⟩
    obtain ⟨hv, hv0, -, -⟩ := crossingParam_spec hf hN
      ⟨t, a, p, q, hface.1, hface.2, hadj, hpp, hne.1 hpp⟩
    show stepPlace p q _ = z
    rw [step_zero_unique hN hadj (Ioo_subset_Icc_self hv) hu hv0 hu0,
      stepPlace_eq_edgeParam hxy h0 (by omega) (by omega) hu, hpy,
      show ((k : ℝ) + (s * (N + 1) - k)) / (N + 1) = s by field_simp; ring, ← hze]
  · have hqq : (traceState hf hN).pts t q := by
      by_contra e
      exact hpp (hne.2 e)
    refine ⟨⟨t, a, q, p, hface.2, hface.1, hadj.symm, hqq, hpp⟩, rfl, rfl, ?_⟩
    obtain ⟨hv, hv0, -, -⟩ := crossingParam_spec hf hN
      ⟨t, a, q, p, hface.2, hface.1, hadj.symm, hqq, hpp⟩
    have e : ∀ w ∈ Icc (0 : ℝ) 1, stepPlace q p w = stepPlace p q (1 - w) := fun w hw => by
      ext c
      rw [stepPlace_apply q p hw, stepPlace_apply p q ⟨by linarith [hw.2], by linarith [hw.1]⟩]
      ring
    show stepPlace q p _ = z
    have hv0' : readTetrahedron f t (stepPlace q p _) = 0 := hv0
    rw [e _ (Ioo_subset_Icc_self hv)] at hv0' ⊢
    rw [step_zero_unique hN hadj ⟨by linarith [hv.2], by linarith [hv.1]⟩ hu hv0' hu0,
      stepPlace_eq_edgeParam hxy h0 (by omega) (by omega) hu, hpy,
      show ((k : ℝ) + (s * (N + 1) - k)) / (N + 1) = s by field_simp; ring, ← hze]

end NormalSurfaces.Haken
