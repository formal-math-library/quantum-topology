/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.IdealRealization.BoundaryFan
import Canon.Lemmas.QuantumTrace.CrossTransverse
import Canon.Lemmas.Skein.TriangleCut
import Canon.Lemmas.Surface.ModelTriangle

/-!
# The half-circle around a cusp on the boundary is transverse to the edges

In a glued space of ideal triangles, the half-circle of radius `ρ` around the centre of a cusp
on the boundary, read in the chart around the cusps, is made of the arcs of the circles around
the vertices of the `n` corners at the cusp (`Surface.IdealRealization.IsBoundaryFan.eq_fanArc`).
It meets the interior edges at the `n - 1` junctions of these arcs only, and crosses them
transversally there: in the chart around the edge between the corners `j - 1` and `j` the height
above the edge is `2 ρ sin (π (n t - j) / 3) / √3` along the curve.  So the vertical band over
the half-circle, with the height `t` at the time `t` and a half-width less than `1 / (2 n)`, is
vertically transverse to all the cuts of the space into its triangles at once, which is what the
state sum of the triangular decomposition asks of a stated tangle.

## Main statements

* `Surface.IdealRealization.IsBoundaryFan.exists_eq_div_of_mem_edgeSet`: the half-circle meets
  the interior edges at the junctions of the corners.
* `Surface.IdealRealization.IsBoundaryFan.isTransverseAtB_div`: it crosses them transversally.
* `Surface.IdealRealization.isJointlyVerticallyTransverse_arcTangle_fan`: the vertical band over
  the half-circle is vertically transverse to all the cuts at once.
-/

open scoped ContDiff Manifold
open Complex Function Topology Set

noncomputable section

namespace Surface

universe u v

/-- Three times the quotient of a number by `√3` is `√3` times the number. -/
theorem sqrt_three_mul_eq (x : ℝ) : √3 * x = 3 * (x / √3) := by
  have h3 := sqrt_three_pos
  have hsq : √3 * √3 = 3 := Real.mul_self_sqrt (by norm_num)
  have hx : x = x / √3 * √3 := (div_mul_cancel₀ _ h3.ne').symm
  calc √3 * x = √3 * (x / √3 * √3) := by rw [← hx]
    _ = x / √3 * (√3 * √3) := by ring
    _ = 3 * (x / √3) := by rw [hsq]; ring

/-- Near its start the arc of the circle around the vertex `i` is near the side `i`. -/
theorem nearSide_fanPoint_of_lt {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs0 : 0 ≤ s) (hs1 : s < 1 / 2) : NearSide (fanPoint ρ i s) i := by
  have hpi := Real.pi_pos
  have hmem := fanPoint_mem_idealTriangle hρ hρ' i (s := s) ⟨hs0, by linarith⟩
  have hhalf := half_lt_fanPoint_self hρ hρ' i (s := s) ⟨hs0, by linarith⟩
  have hsum := idealTriangle_sum hmem i
  have hnn := idealTriangle_nonneg hmem (i + 1)
  refine ⟨by linarith, ?_⟩
  rw [fanPoint_add_two, fanPoint_add_one, mul_div_assoc]
  have h1 : 0 < Real.sin (Real.pi / 6 - Real.pi / 3 * s) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h1
  have e := sqrt_three_mul_eq (Real.sin (Real.pi / 3 * s))
  have h2 : 0 < ρ * (Real.cos (Real.pi / 3 * s) - 3 * (Real.sin (Real.pi / 3 * s) / √3)) :=
    mul_pos hρ (by linarith)
  linarith

/-- Near its end the arc of the circle around the vertex `i` is near the side `i + 2`. -/
theorem nearSide_fanPoint_of_gt {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (i : Fin 3) {s : ℝ}
    (hs0 : 1 / 2 < s) (hs1 : s ≤ 1) : NearSide (fanPoint ρ i s) (i + 2) := by
  have hpi := Real.pi_pos
  have hmem := fanPoint_mem_idealTriangle hρ hρ' i (s := s) ⟨by linarith, hs1⟩
  have hhalf := half_lt_fanPoint_self hρ hρ' i (s := s) ⟨by linarith, hs1⟩
  have hsum := idealTriangle_sum hmem i
  have hnn := idealTriangle_nonneg hmem (i + 2)
  rw [NearSide, add_two_add_two, add_two_add_one]
  refine ⟨?_, by linarith⟩
  rw [fanPoint_add_two, fanPoint_add_one, mul_div_assoc]
  have h1 : 0 < Real.sin (Real.pi / 3 * s - Real.pi / 6) :=
    Real.sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [Real.sin_sub, Real.sin_pi_div_six, Real.cos_pi_div_six] at h1
  have e := sqrt_three_mul_eq (Real.sin (Real.pi / 3 * s))
  have h2 : 0 < ρ * (3 * (Real.sin (Real.pi / 3 * s) / √3) - Real.cos (Real.pi / 3 * s)) :=
    mul_pos hρ (by linarith)
  linarith

/-- The coordinate at the vertex `i + 1` along the arc of the circle around the vertex `i`, read
from the end of the arc. -/
theorem fanPoint_add_one_add_one (ρ : ℝ) (i : Fin 3) (s : ℝ) :
    fanPoint ρ i (s + 1) (i + 1) = -(2 * ρ * Real.sin (Real.pi / 3 * s) / √3) := by
  have h3 := sqrt_three_pos
  have e : Real.pi / 3 * (s + 1) = Real.pi / 3 * s + Real.pi / 3 := by ring
  have e1 := sqrt_three_mul_eq (Real.sin (Real.pi / 3 * s))
  have e2 : Real.cos (Real.pi / 3 * s) * (√3 / 2) / √3 = Real.cos (Real.pi / 3 * s) / 2 := by
    field_simp
  rw [fanPoint_add_one, e, Real.cos_add, Real.sin_add, Real.cos_pi_div_three,
    Real.sin_pi_div_three, add_div, e2]
  linear_combination (-ρ / 2) * e1

namespace IdealRealization

variable {F : Type u} {E : Type v} {side : F → Fin 3 → E} [Finite F] [Nonempty F]
  [hs : Fact (SideLeTwo side)]

namespace IsBoundaryFan

variable {c₀ : (F ⊕ F) × Fin 3} {n : ℕ} {a : ℕ → F} {k : ℕ → Fin 3}

omit [Nonempty F] in
/-- A corner of a fan other than the first one leaves the cusp along a glued side. -/
theorem not_isBoundarySide_of_pos (h : IsBoundaryFan hs.out c₀ n a k) {j : ℕ} (hj0 : 0 < j)
    (hjn : j < n) : ¬ IsBoundarySide side (a j) (k j) := by
  obtain ⟨h1, h2⟩ := h.side_eq (j := j - 1) (by omega)
  rw [Nat.sub_add_cancel hj0] at h1 h2
  intro hb
  exact h1 (hb _ h2.symm).symm

/-- **The half-circle around a cusp on the boundary meets the glued sides at the junctions of
the corners.**  A curve which, in the chart around the cusps, runs through the half-circle of
radius `ρ` around the centre of the cusp of a fan with `n` corners at constant speed lies on an
interior edge only at a time `j / n` with `0 < j < n`, and the edge is then the one of the side
along which the corner `j` leaves the cusp. -/
theorem exists_eq_div_of_mem_edgeSet (h : IsBoundaryFan hs.out c₀ n a k)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out c₀ + ρ * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I))
    {e : E} (he : ¬ (IdealTriangulation.ofSide side hsurj hs.out).IsBoundaryEdge e) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1)
    (hmem : γ t ∈ (IdealTriangulation.ofSide side hsurj hs.out).edgeSet e) :
    ∃ j, 0 < j ∧ j < n ∧ t = j / n ∧ side (a j) (k j) = e := by
  obtain ⟨g, y, hy⟩ := exists_rep (γ t)
  obtain ⟨j, hj, rfl, s, hs', hys, rfl⟩ := h.exists_eq_fanPoint hρ hρ' hγ ht hy
  rw [← hy] at hmem
  obtain ⟨l, hl, h0⟩ :=
    ((IdealTriangulation.ofSide side hsurj hs.out).faceMap_mem_edgeSet_iff (f := a j)).1 hmem
  rw [hys] at h0
  have hbe : ∀ {f : F} {i : Fin 3}, IsBoundarySide side f i → side f i = e → False :=
    fun {f i} hb hfe => he ⟨(f, i), hfe, fun p hp => hb p (hp.trans hfe.symm)⟩
  rcases eq_or_lt_of_le hs'.1 with h00 | h00
  · subst h00
    obtain rfl : l = k j := side_unique (fanPoint_mem_idealTriangle hρ hρ' _ hs') h0
      (fanPoint_zero_add_two ρ (k j))
    rcases Nat.eq_zero_or_pos j with rfl | hj0
    · exact (hbe h.first hl).elim
    · exact ⟨j, hj0, hj, by rw [add_zero], hl⟩
  · rcases eq_or_lt_of_le hs'.2 with h1 | h1
    · subst h1
      have e1 : fanPoint ρ (k j) 1 (k j + 2 + 2) = 0 := by
        rw [add_two_add_two]
        exact fanPoint_one_add_one ρ _
      obtain rfl : l = k j + 2 := side_unique (fanPoint_mem_idealTriangle hρ hρ' _ hs') h0 e1
      by_cases hjn : j + 1 < n
      · exact ⟨j + 1, Nat.succ_pos j, hjn, by push_cast; rfl, (h.side_eq hjn).2.trans hl⟩
      · have hj' : j = n - 1 := by omega
        subst hj'
        exact (hbe h.last hl).elim
    · exact absurd h0 (fanPoint_pos hρ hρ' _ ⟨h00, h1⟩ (l + 2)).ne'

/-- **The half-circle around a cusp on the boundary crosses the glued sides transversally.**  At
the time `j / n`, `0 < j < n`, a curve which, in the chart around the cusps, runs through the
half-circle of radius `ρ` around the centre of the cusp of a fan with `n` corners at constant
speed crosses the edge between the corners `j - 1` and `j` transversally: in the chart around
this edge the height above the edge is `2 ρ sin (π (n t - j) / 3) / √3` along the curve. -/
theorem isTransverseAtB_div (h : IsBoundaryFan hs.out c₀ n a k)
    (hsurj : ∀ e : E, ∃ f k, side f k = e) {ρ : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out c₀ + ρ * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I))
    {j : ℕ} (hj0 : 0 < j) (hjn : j < n) :
    Skein.IsTransverseAtB (𝓡∂ 2)
      ((IdealTriangulation.ofSide side hsurj hs.out).edgeSet (side (a j) (k j))) γ (j / n) := by
  have hnb := h.not_isBoundarySide_of_pos hj0 hjn
  have hn : (0 : ℝ) < n := by exact_mod_cast h.pos
  have hpi := Real.pi_pos
  have h3 := sqrt_three_pos
  have hjn' : (j : ℝ) + 1 ≤ n := by exact_mod_cast hjn
  have hj0' : (1 : ℝ) ≤ j := by exact_mod_cast hj0
  -- the chart around the edge along the curve, near the time `j / n`
  have hval : ∀ t : ℝ, |n * t - j| < 1 / 2 → γ t ∈ edgeNhd side (side (a j) (k j)) ∧
      edgeChartMap hs.out (a j) (k j) (γ t) 0 - 1 =
        2 * ρ * Real.sin (Real.pi / 3 * (n * t - j)) / √3 := by
    intro t ht
    rw [abs_lt] at ht
    rcases le_or_gt 0 (n * t - j) with h0 | h0
    · have hs' : n * t - j ∈ Icc (0 : ℝ) 1 := ⟨h0, by linarith⟩
      have e : ((j : ℝ) + (n * t - j)) / n = t := by
        field_simp
        ring
      have hcur := h.eq_fanArc hρ hρ' hγ hjn hs'
      rw [e, fanArc_apply (a j) hρ hρ' (k j) hs'] at hcur
      have hnear := nearSide_fanPoint_of_lt hρ hρ' (k j) h0 ht.2
      rw [hcur]
      refine ⟨(mk_mem_edgeNhd_iff hs.out).2 ⟨k j, hnear, rfl⟩, ?_⟩
      rw [edgeChartMap_mk, edgeChartFun_self hnear, edgeShift_of_not_boundary hnb]
      simp [fanPoint_add_two]
    · have hs' : n * t - j + 1 ∈ Icc (0 : ℝ) 1 := ⟨by linarith, by linarith⟩
      have e : (((j - 1 : ℕ) : ℝ) + (n * t - j + 1)) / n = t := by
        rw [Nat.cast_sub hj0, Nat.cast_one]
        field_simp
        ring
      have hcur := h.eq_fanArc hρ hρ' hγ (j := j - 1) (by omega) hs'
      rw [e, fanArc_apply _ hρ hρ' _ hs'] at hcur
      have hnear := nearSide_fanPoint_of_gt hρ hρ' (k (j - 1)) (by linarith) hs'.2
      obtain ⟨hne, hside⟩ := h.side_eq (j := j - 1) (by omega)
      rw [Nat.sub_add_cancel hj0] at hne hside
      rw [hcur]
      refine ⟨(mk_mem_edgeNhd_iff hs.out).2 ⟨k (j - 1) + 2, hnear, hside.symm⟩, ?_⟩
      rw [edgeChartMap_mk, edgeChartFun_of_ne hnear hside.symm hne.symm]
      simp [add_two_add_two, fanPoint_add_one_add_one]
  have h0 : |(n : ℝ) * (j / n) - j| < 1 / 2 := by
    rw [mul_div_cancel₀ _ hn.ne', sub_self, abs_zero]
    norm_num
  refine ⟨edgeNhd side (side (a j) (k j)), (isOpen_edgeNhd hs.out _).mem_nhds (hval _ h0).1,
    fun z => (edgeChart hs.out (a j) (k j) z).1 0 - 1, ?_, ?_,
    2 * ρ * (Real.pi / 3 * n) / √3, ?_, ?_⟩
  · have hc : ContMDiffOn (𝓡∂ 2) (𝓡∂ 2) ∞ (edgeChart hs.out (a j) (k j))
        (edgeChart hs.out (a j) (k j)).source :=
      contMDiffOn_of_mem_maximalAtlas (IsManifold.subset_maximalAtlas (Or.inr ⟨a j, k j, rfl⟩))
    have hm : ContMDiff (𝓡∂ 2) 𝓘(ℝ) ∞ (fun y : EuclideanHalfSpace 2 => y.1 0 - 1) :=
      (((EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.sub
        contDiff_const).contMDiff).comp (𝓡∂ 2).contMDiff
    exact hm.comp_contMDiffOn hc
  · ext z
    constructor
    · rintro ⟨hz, hU⟩
      refine ⟨hU, ?_⟩
      change (edgeChart hs.out (a j) (k j) z).1 0 - 1 = 0
      rw [edgeChart_coe hs.out (a j) (k j) hU,
        (mem_edgeSet_iff_edgeChartMap hsurj hs.out hnb hU).1 hz, sub_self]
    · rintro ⟨hU, h0⟩
      refine ⟨(mem_edgeSet_iff_edgeChartMap hsurj hs.out hnb hU).2 ?_, hU⟩
      rw [← edgeChart_coe hs.out (a j) (k j) hU]
      exact sub_eq_zero.1 h0
  · exact (div_pos (mul_pos (mul_pos two_pos hρ) (mul_pos (by positivity) hn)) h3).ne'
  · have hev : ∀ᶠ t in 𝓝 ((j : ℝ) / n),
        ((fun z => (edgeChart hs.out (a j) (k j) z).1 0 - 1) ∘ γ) t =
          2 * ρ * Real.sin (Real.pi / 3 * (n * t - j)) / √3 := by
      have hopen : IsOpen {t : ℝ | |(n : ℝ) * t - j| < 1 / 2} :=
        isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds h0] with t ht
      obtain ⟨h1, h2⟩ := hval t ht
      simp only [Function.comp_apply]
      rw [edgeChart_coe hs.out _ _ h1, h2]
    have h1 : HasDerivAt (fun t : ℝ => Real.pi / 3 * (n * t - j)) (Real.pi / 3 * n)
        ((j : ℝ) / n) := by
      have := ((((hasDerivAt_id ((j : ℝ) / n)).const_mul (n : ℝ)).sub_const (j : ℝ)).const_mul
        (Real.pi / 3))
      simpa using this
    have h2 := ((Real.hasDerivAt_sin _).comp _ h1).const_mul (2 * ρ)
    have h3' := h2.div_const √3
    rw [mul_div_cancel₀ _ hn.ne', sub_self, mul_zero, Real.cos_zero, one_mul] at h3'
    exact h3'.congr_of_eventuallyEq hev

end IsBoundaryFan

/-- **The half-circle arc around a cusp on the boundary is vertically transverse to all the
interior edges at once.**  In a glued space of ideal triangles, let `γ` run, in the chart around
the cusps, through the half-circle of radius `ρ` around the centre of a cusp on the boundary at
constant speed, and let the vertical band over `γ` with the height `t` at the time `t` and the
half-width `w` be a stated tangle, `w` being less than the inverse of the number of corners of
the double at the cusp.  Then this tangle is vertically transverse to all the cuts of the space
into its triangles at once: the curve crosses the glued sides transversally at the junctions of
the corners at the cusp, at heights which differ by more than `2 w`. -/
theorem isJointlyVerticallyTransverse_arcTangle_fan (hsurj : ∀ e : E, ∃ f k, side f k = e)
    {f : F} {i : Fin 3}
    (hm : CuspCycle.IsMixed (doublePerm hs.out) mirrorCorner (leftCorners F) (Sum.inl f, i))
    {ρ w : ℝ} (hρ : 0 < ρ) (hρ' : ρ < 1 / 4) (hw : 0 < w)
    (hw' : w * CuspCycle.per (doublePerm hs.out) (Sum.inl f, i) < 1)
    {γ : ℝ → IdealRealization side}
    (hγ : ∀ t ∈ Icc (0 : ℝ) 1, γ t ∈ cuspDomain side ∧ bCuspMapC hs.out (γ t) =
      bCuspCentre hs.out (Sum.inl f, i) + ρ * exp ((Real.pi * t - Real.pi / 2 : ℝ) * I))
    (h : Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary (IdealRealization side))
      (fun i : Fin 0 => i.elim0) (fun _ : Fin 1 => Skein.verticalBand γ (fun t => t) w))
    (ε ε' : ℤˣ) {χ : F → ModelTriangle.{u} → IdealRealization side}
    (hχ : (IdealTriangulation.ofSide side hsurj hs.out).IsFaceMapFamily
      ModelTriangle.triangulation.{u} χ) :
    (Skein.arcTangle h ε ε').IsJointlyVerticallyTransverse
      (fun e : {e : F × ModelTriangle.{u} // e.2 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
          χ e.1 e.2 ∉ (𝓡∂ 2).boundary (IdealRealization side)} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) e.1.2) := by
  obtain ⟨n, a, k, hfan⟩ := exists_isBoundaryFan hs.out hm
  have hn : (0 : ℝ) < n := by exact_mod_cast hfan.pos
  have hwn : 2 * w * n < 1 := by
    have := hfan.per_eq
    rw [this] at hw'
    push_cast at hw'
    linarith
  refine ⟨0, 1, fun i => i.elim0, fun _ => Skein.verticalBand γ (fun t => t) w,
    fun _ b => bif b then ε' else ε, h, rfl, fun e => ?_⟩
  have hmem : (fun e : {e : F × ModelTriangle.{u} // e.2 ∈ (𝓡∂ 2).boundary ModelTriangle.{u} ∧
          χ e.1 e.2 ∉ (𝓡∂ 2).boundary (IdealRealization side)} =>
        χ e.1.1 '' connectedComponentIn ((𝓡∂ 2).boundary ModelTriangle.{u}) e.1.2) e ∈
      range fun e : {e : E // ¬ (IdealTriangulation.ofSide side hsurj hs.out).IsBoundaryEdge e} =>
        (IdealTriangulation.ofSide side hsurj hs.out).edgeSet e := by
    rw [← hχ.range_cut]
    exact mem_range_self e
  obtain ⟨⟨e', he'⟩, heq⟩ := hmem
  simp only at heq
  beta_reduce
  rw [← heq]
  refine ⟨fun i => i.elim0, fun _ p hp hpc => ⟨fun s _ => rfl, fun s _ s' _ hss' => ?_, ?_⟩,
    fun p hp q hq hpc hqc hpq => ?_⟩
  · change p.1 + w * s < p.1 + w * s'
    nlinarith
  · obtain ⟨j, hj0, hjn, hpj, hside⟩ :=
      hfan.exists_eq_div_of_mem_edgeSet hsurj hρ hρ' hγ he' hp.1 hpc
    rw [hpj, ← hside]
    exact hfan.isTransverseAtB_div hsurj hρ hρ' hγ hj0 hjn
  · rw [Skein.arcTangle_bands] at hp hq
    obtain ⟨⟨t, s⟩, ⟨ht, hs'⟩, rfl⟩ := hp
    obtain ⟨⟨t', s'⟩, ⟨ht', hs''⟩, rfl⟩ := hq
    obtain ⟨j, -, -, rfl, -⟩ := hfan.exists_eq_div_of_mem_edgeSet hsurj hρ hρ' hγ he' ht hpc
    obtain ⟨j', -, -, rfl, -⟩ := hfan.exists_eq_div_of_mem_edgeSet hsurj hρ hρ' hγ he' ht' hqc
    have hpq' : (j : ℝ) / n + w * s = (j' : ℝ) / n + w * s' := hpq
    have hss : |s' - s| ≤ 2 := by
      rw [abs_le]
      constructor <;> linarith [hs'.1, hs'.2, hs''.1, hs''.2]
    have h1 : (j : ℝ) - j' = n * (w * (s' - s)) := by
      have h2 : (j : ℝ) / n - j' / n = w * (s' - s) := by linarith
      rw [← h2]
      field_simp
    have h2 : |(j : ℝ) - j'| < 1 := by
      rw [h1, abs_mul, abs_mul, abs_of_pos hn, abs_of_pos hw]
      have h3 : (n : ℝ) * (w * |s' - s|) ≤ n * (w * 2) := by gcongr
      linarith
    have hjj : j = j' := by
      by_contra hne
      rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
      · have h3 : (j : ℝ) + 1 ≤ j' := by exact_mod_cast hlt
        rw [abs_sub_comm, abs_of_nonneg (by linarith)] at h2
        linarith
      · have h3 : (j' : ℝ) + 1 ≤ j := by exact_mod_cast hlt
        rw [abs_of_nonneg (by linarith)] at h2
        linarith
    subst hjj
    have hs2 : s = s' := mul_left_cancel₀ hw.ne' (by linarith)
    rw [hs2]

end IdealRealization

end Surface
