import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Cap
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.BandSum.Splice
import Canon.Other.Proofs.Lemmas.Skein.Slide.FingerPath

/-!
# The band sum of two framed curves

Two framed curves at the sides of a band are summed along it: the long parts of the curves are
joined by two caps in the plane of the band, the second turned round, framed by the vertical
vector of the chart.

## Main definitions

* `Canon.Skein.Slide.SlideData.sumCurve`, `Canon.Skein.Slide.SlideData.sumFraming`: the band sum.

## Main results

* `Canon.Skein.Slide.SlideData.sum_cases`: its four pieces.
* `Canon.Skein.Slide.SlideData.keepsFraming_deriv_sumCurve`: it runs along the first curve forwards.
* `Canon.Skein.Slide.SlideData.sumCurve_eq_imp`: it has no double point.
-/

noncomputable section

open Set Filter Function
open scoped ContDiff Topology

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

namespace Skein.Slide.SlideData

variable {S : Set E3} (D : SlideData S) (c d : ℝ → E3)

/-- The band sum by the caps `c` and `-d`, together with its framing. -/
def sumBand : ℝ → E3 × E3 :=
  bandSplice (fun u => (D.a u, D.va u)) (fun u => (D.b u, D.vb u))
    (fun u => (D.φ (c u), chartVertical D.φ (c u)))
    fun u => (D.φ (-d u), chartVertical D.φ (-d u))

/-- The band sum of the two curves. -/
def sumCurve (t : ℝ) : E3 := (D.sumBand c d t).1

/-- The framing of the band sum. -/
def sumFraming (t : ℝ) : E3 := (D.sumBand c d t).2

variable {c d}

/-- A cap lies in the cube. -/
lemma _root_.Canon.IsBandCap.mem_cube (hc : IsBandCap c) {u : ℝ} (hu : u ∈ Ico (0 : ℝ) (1 / 16)) :
    c u ∈ bandCube ∧ -c u ∈ bandCube := by
  obtain ⟨hx, hy0, hy1, -⟩ := hc.bounds u hu
  have h : ∀ k, |c u k| ≤ 2 := fun k => by
    fin_cases k
    · exact hx
    · exact abs_le.2 ⟨by simpa using by linarith, by simpa using by linarith⟩
    · simp [hc.apply_two]
  exact ⟨h, fun k => by simpa using h k⟩

variable (hc : IsBandCap c) (hd : IsBandCap d)

include hc hd

/-- The four pieces agree near the joins. -/
lemma areSpliceable : AreSpliceable (fun u => (D.a u, D.va u)) (fun u => (D.b u, D.vb u))
    (fun u => (D.φ (c u), chartVertical D.φ (c u)))
    fun u => (D.φ (-d u), chartVertical D.φ (-d u)) where
  periodic_left u := Prod.ext (D.periodic_a u) (D.periodic_va u)
  periodic_right u := Prod.ext (D.periodic_b u) (D.periodic_vb u)
  left_cap u hu := by
    obtain ⟨h0, h1⟩ := abs_le.1 hu
    obtain ⟨e, e'⟩ := D.side_a (1 / 16 + u) ⟨by linarith, by linarith⟩
    simp only [e, e', hc.eq_of_le u (by linarith)]
    ring_nf
  cap_right u hu := by
    obtain ⟨h0, h1⟩ := abs_le.1 hu
    obtain ⟨e, e'⟩ := D.side_b (3 / 16 + u) ⟨by linarith, by linarith⟩
    simp only [e, e', hc.eq_of_ge (1 / 16 + u) (by linarith)]
    ring_nf
  right_cap u hu := by
    obtain ⟨h0, h1⟩ := abs_le.1 hu
    obtain ⟨e, e'⟩ := D.side_b (1 / 16 + u) ⟨by linarith, by linarith⟩
    simp only [e, e', hd.neg_of_le (show u ≤ 3 / 128 by linarith)]
    ring_nf
  cap_left u hu := by
    obtain ⟨h0, h1⟩ := abs_le.1 hu
    obtain ⟨e, e'⟩ := D.side_a (3 / 16 + u) ⟨by linarith, by linarith⟩
    simp only [e, e', hd.neg_of_ge (show 5 / 128 ≤ 1 / 16 + u by linarith)]
    ring_nf

omit hc hd in
lemma periodic_sumCurve : Periodic (D.sumCurve c d) 1 := fun t => by
  rw [sumCurve, sumBand, bandSplice_periodic]; rfl

omit hc hd in
lemma periodic_sumFraming : Periodic (D.sumFraming c d) 1 := fun t => by
  rw [sumFraming, sumBand, bandSplice_periodic]; rfl

lemma contDiff_sumBand : ContDiff ℝ ∞ (D.sumBand c d) := by
  have hv := contDiff_chartVertical D.smooth_chart
  exact contDiff_bandSplice (D.areSpliceable hc hd) (D.smooth_a.prodMk D.smooth_va)
    (D.smooth_b.prodMk D.smooth_vb)
    ((D.smooth_chart.comp hc.contDiff).prodMk (hv.comp hc.contDiff))
    ((D.smooth_chart.comp hd.contDiff.neg).prodMk (hv.comp hd.contDiff.neg))

lemma contDiff_sumCurve : ContDiff ℝ ∞ (D.sumCurve c d) := (D.contDiff_sumBand hc hd).fst

lemma contDiff_sumFraming : ContDiff ℝ ∞ (D.sumFraming c d) := (D.contDiff_sumBand hc hd).snd

variable (c d) in
omit hc hd in
/-- Near `t` the band sum is the piece with curve `f` and framing `w` at the parameter `u`. -/
def IsPiece (f w : ℝ → E3) (lo hi off t u : ℝ) : Prop :=
  u ∈ Ico lo hi ∧ 15 / 8 * Int.fract t = u + off ∧
    D.sumCurve c d =ᶠ[𝓝 t] (fun x => f (u + 15 / 8 * (x - t))) ∧ D.sumFraming c d t = w u

omit hc hd in
lemma IsPiece.apply_eq {D : SlideData S} {f w : ℝ → E3} {lo hi off t u : ℝ}
    (h : D.IsPiece c d f w lo hi off t u) : D.sumCurve c d t = f u := by
  simpa using h.2.2.1.eq_of_nhds

omit hc hd in
/-- On a piece the velocity of the band sum is `15 / 8` times that of the piece. -/
lemma IsPiece.deriv_eq {D : SlideData S} {f w : ℝ → E3} {lo hi off t u : ℝ}
    (h : D.IsPiece c d f w lo hi off t u) (hf : Differentiable ℝ f) :
    deriv (D.sumCurve c d) t = (15 / 8 : ℝ) • deriv f u := by
  rw [h.2.2.1.deriv_eq]
  have h1 : HasDerivAt (fun x : ℝ => u + 15 / 8 * (x - t)) (15 / 8) t := by
    simpa using (((hasDerivAt_id t).sub_const t).const_mul (15 / 8 : ℝ)).const_add u
  exact ((hf u).hasDerivAt.scomp_of_eq t h1 (by simp)).deriv

omit hc hd in
lemma isPiece_of_germ {f w : ℝ → E3} {lo hi off t u : ℝ}
    (h : IsSpliceGerm (D.sumBand c d) (fun x => (f x, w x)) lo hi off t u) :
    D.IsPiece c d f w lo hi off t u :=
  ⟨h.1, h.2.1, h.2.2.fun_comp Prod.fst, congrArg Prod.snd h.apply_eq⟩

/-- Near each parameter the band sum is the long part of one of the curves or one of the caps. -/
theorem sum_cases (t : ℝ) :
    (∃ u, D.IsPiece c d D.a D.va (3 / 16) (17 / 16) (-(3 / 16)) t u) ∨
    (∃ u, D.IsPiece c d (fun u => D.φ (c u)) (fun u => chartVertical D.φ (c u))
      0 (1 / 16) (7 / 8) t u) ∨
    (∃ u, D.IsPiece c d D.b D.vb (3 / 16) (17 / 16) (3 / 4) t u) ∨
    (∃ u, D.IsPiece c d (fun u => D.φ (-d u)) (fun u => chartVertical D.φ (-d u))
      0 (1 / 16) (29 / 16) t u) := by
  rcases bandSplice_cases (D.areSpliceable hc hd) t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩
  exacts [.inl ⟨u, D.isPiece_of_germ h⟩, .inr (.inl ⟨u, D.isPiece_of_germ h⟩),
    .inr (.inr (.inl ⟨u, D.isPiece_of_germ h⟩)), .inr (.inr (.inr ⟨u, D.isPiece_of_germ h⟩))]

omit hc hd in
/-- A point of the long part of the first curve in the cube lies on the side `x = -1` beyond the
caps. -/
lemma cube_left {q : E3} (hq : q ∈ bandCube) {u : ℝ} (hu : u ∈ Ico (3 / 16 : ℝ) (17 / 16))
    (e : D.φ q = D.a u) : q 0 = -1 ∧ q 2 = 0 ∧ (q 1 < -1 ∨ 1 ≤ q 1) := by
  obtain ⟨h0, h1, h2⟩ := D.cube_a u q hq e
  obtain ⟨y0, y1⟩ := abs_le.1 h1
  have ha : D.a ((q 1 + 2) / 16) = D.a u := by
    rw [(D.side_a _ ⟨by linarith, by linarith⟩).1, ← e]
    congr 1
    ext k
    fin_cases k <;> simp [h0, h2]
    ring
  obtain ⟨k, hk⟩ := D.injective_a _ _ ha
  obtain ⟨u0, u1⟩ := hu
  refine ⟨h0, h2, ?_⟩
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    exact .inr (by linarith)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    exact .inl (by linarith)

omit hc hd in
/-- A point of the long part of the second curve in the cube lies on the side `x = 1` beyond the
caps. -/
lemma cube_right {q : E3} (hq : q ∈ bandCube) {u : ℝ} (hu : u ∈ Ico (3 / 16 : ℝ) (17 / 16))
    (e : D.φ q = D.b u) : q 0 = 1 ∧ q 2 = 0 ∧ (q 1 ≤ -1 ∨ 1 < q 1) := by
  obtain ⟨h0, h1, h2⟩ := D.cube_b u q hq e
  obtain ⟨y0, y1⟩ := abs_le.1 h1
  have hb : D.b ((2 - q 1) / 16) = D.b u := by
    rw [(D.side_b _ ⟨by linarith, by linarith⟩).1, ← e]
    congr 1
    ext k
    fin_cases k <;> simp [h0, h2]
    ring
  obtain ⟨-, k, hk⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
    (left_mem_Icc.2 D.width_pos.le) ((2 - q 1) / 16) u (by simpa using hb)
  obtain ⟨u0, u1⟩ := hu
  refine ⟨h0, h2, ?_⟩
  rcases le_or_gt k 0 with hk0 | hk0
  · have : (k : ℝ) ≤ 0 := by exact_mod_cast hk0
    exact .inl (by linarith)
  · have : (1 : ℝ) ≤ k := by exact_mod_cast hk0
    exact .inr (by linarith)

omit hc hd in
lemma a_ne_b (s t : ℝ) : D.a s ≠ D.b t := fun e =>
  D.annulus_ne_a 0 (left_mem_Icc.2 D.width_pos.le) t s (by simpa using e.symm)

/-- The band sum has no double point. -/
theorem sumCurve_eq_imp (s t : ℝ) (e : D.sumCurve c d s = D.sumCurve c d t) :
    ∃ k : ℤ, t = s + k := by
  have fin : ∀ {x y : ℝ}, Int.fract x = Int.fract y → ∃ k : ℤ, y = x + k := fun {x y} h =>
    ⟨⌊y⌋ - ⌊x⌋, by push_cast; rw [← Int.self_sub_floor x, ← Int.self_sub_floor y] at h; linarith⟩
  have same : ∀ {u v : ℝ} {k : ℤ}, u ∈ Ico (3 / 16 : ℝ) (17 / 16) → v ∈ Ico (3 / 16 : ℝ) (17 / 16) →
      v = u + k → v = u := fun {u v k} hu hv h => by
    have h1 : (-1 : ℝ) < k := by linarith [hu.2, hv.1]
    have h2 : (k : ℝ) < 1 := by linarith [hu.1, hv.2]
    have h1' : (-1 : ℤ) < k := by exact_mod_cast h1
    have h2' : k < 1 := by exact_mod_cast h2
    rw [h, show k = 0 by omega, Int.cast_zero, add_zero]
  have ac : ∀ {u v}, u ∈ Ico (3 / 16 : ℝ) (17 / 16) → v ∈ Ico (0 : ℝ) (1 / 16) →
      D.a u ≠ D.φ (c v) ∧ D.a u ≠ D.φ (-d v) ∧
      D.b u ≠ D.φ (c v) ∧ D.b u ≠ D.φ (-d v) := fun {u v} hu hv => by
    obtain ⟨-, y0, y1, yx⟩ := hc.bounds v hv
    obtain ⟨-, z0, z1, zx⟩ := hd.bounds v hv
    refine ⟨fun h => ?_, fun h => ?_, fun h => ?_, fun h => ?_⟩
    · obtain ⟨-, -, hy | hy⟩ := D.cube_left (hc.mem_cube hv).1 hu h.symm <;> linarith
    · obtain ⟨hx, -, hy⟩ := D.cube_left (hd.mem_cube hv).2 hu h.symm
      simp only [PiLp.neg_apply] at hx hy
      rcases hy with hy | hy
      · linarith
      · have := zx (by linarith); linarith
    · obtain ⟨hx, -, hy⟩ := D.cube_right (hc.mem_cube hv).1 hu h.symm
      rcases hy with hy | hy
      · have := yx (by linarith); linarith
      · linarith
    · obtain ⟨-, -, hy | hy⟩ := D.cube_right (hd.mem_cube hv).2 hu h.symm <;>
        simp only [PiLp.neg_apply] at hy <;> linarith
  have cc : ∀ {u v}, u ∈ Ico (0 : ℝ) (1 / 16) → v ∈ Ico (0 : ℝ) (1 / 16) →
      D.φ (c u) ≠ D.φ (-d v) := fun {u v} hu hv h => by
    have h' := congrArg (fun q : E3 => q 1) (D.injective_chart h)
    simp only [PiLp.neg_apply] at h'
    obtain ⟨-, -, y1, -⟩ := hc.bounds u hu
    obtain ⟨-, -, y1', -⟩ := hd.bounds v hv
    linarith
  refine fin ?_
  rcases D.sum_cases hc hd s with ⟨u, hs⟩ | ⟨u, hs⟩ | ⟨u, hs⟩ | ⟨u, hs⟩ <;>
    rcases D.sum_cases hc hd t with ⟨v, ht⟩ | ⟨v, ht⟩ | ⟨v, ht⟩ | ⟨v, ht⟩ <;>
    rw [hs.apply_eq, ht.apply_eq] at e
  · obtain ⟨k, hk⟩ := D.injective_a u v e
    have := same hs.1 ht.1 hk
    linarith [hs.2.1, ht.2.1]
  · exact absurd e (ac hs.1 ht.1).1
  · exact absurd e (D.a_ne_b u v)
  · exact absurd e (ac hs.1 ht.1).2.1
  · exact absurd e.symm (ac ht.1 hs.1).1
  · have := hc.injOn hs.1 ht.1 (D.injective_chart e)
    linarith [hs.2.1, ht.2.1]
  · exact absurd e.symm (ac ht.1 hs.1).2.2.1
  · exact absurd e (cc hs.1 ht.1)
  · exact absurd e.symm (D.a_ne_b v u)
  · exact absurd e (ac hs.1 ht.1).2.2.1
  · obtain ⟨-, k, hk⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
      (left_mem_Icc.2 D.width_pos.le) u v (by simpa using e)
    have := same hs.1 ht.1 hk
    linarith [hs.2.1, ht.2.1]
  · exact absurd e (ac hs.1 ht.1).2.2.2
  · exact absurd e.symm (ac ht.1 hs.1).2.1
  · exact absurd e.symm (cc ht.1 hs.1)
  · exact absurd e.symm (ac ht.1 hs.1).2.2.2
  · have := hd.injOn hs.1 ht.1 (neg_injective (D.injective_chart e))
    linarith [hs.2.1, ht.2.1]

/-- The band sum is regular, with framing independent of its velocity. -/
theorem linearIndependent_sum (t : ℝ) :
    LinearIndependent ℝ ![deriv (D.sumCurve c d) t, D.sumFraming c d t] := by
  have scale : ∀ {x y : E3}, LinearIndependent ℝ ![x, y] →
      LinearIndependent ℝ ![(15 / 8 : ℝ) • x, y] := fun {x y} h =>
    LinearIndependent.pair_iff.2 fun a b e => by
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (a * (15 / 8)) b (by rwa [mul_smul])
      exact ⟨by linarith, h2⟩
  have cap : ∀ {c : ℝ → E3} {u : ℝ}, ContDiff ℝ ∞ c → (∀ x, c x 2 = 0) → deriv c u ≠ 0 →
      LinearIndependent ℝ ![deriv (fun x => D.φ (c x)) u, chartVertical D.φ (c u)] :=
    fun {c u} hc h2 hne => by
      have hd' := (hc.differentiable (by simp) u).hasDerivAt
      have e : deriv (fun x => D.φ (c x)) u = fderiv ℝ D.φ (c u) (deriv c u) :=
        ((D.smooth_chart.differentiable (by simp) _).hasFDerivAt.comp_hasDerivAt u hd').deriv
      have hz : deriv c u 2 = 0 := by
        have h := (EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).hasFDerivAt.comp_hasDerivAt u hd'
        have h' : HasDerivAt (fun _ : ℝ => (0 : ℝ)) (deriv c u 2) u := by
          simpa [Function.comp_def, h2] using h
        exact h'.unique (hasDerivAt_const u 0)
      rw [e, chartVertical]
      refine LinearIndependent.pair_iff.2 fun a b hab => ?_
      rw [← map_smul, ← map_smul, ← map_add] at hab
      have hzero := D.injective_fderiv _ (hab.trans (map_zero _).symm)
      have hb : b = 0 := by
        have h := congrArg (fun q : E3 => q 2) hzero
        simpa [hz] using h
      rw [hb, zero_smul, add_zero] at hzero
      exact ⟨(smul_eq_zero.1 hzero).resolve_right hne, hb⟩
  rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩
  · rw [h.deriv_eq (D.smooth_a.differentiable (by simp)), h.2.2.2]
    exact scale (D.independent_a u)
  · rw [h.deriv_eq ((D.smooth_chart.comp hc.contDiff).differentiable (by simp)), h.2.2.2]
    exact scale (cap hc.contDiff hc.apply_two (hc.deriv_ne_zero u))
  · rw [h.deriv_eq (D.smooth_b.differentiable (by simp)), h.2.2.2]
    exact scale (by simpa using D.independent_b 0 (left_mem_Icc.2 D.width_pos.le) u)
  · rw [h.deriv_eq ((D.smooth_chart.comp hd.contDiff.neg).differentiable (by simp)),
      h.2.2.2]
    refine scale (cap hd.contDiff.neg (fun x => by simp [hd.apply_two]) ?_)
    rw [deriv.fun_neg]
    exact neg_ne_zero.2 (hd.deriv_ne_zero u)

/-- Outside a set containing the middle square of the band, the band sum runs the same way as the
first curve. -/
lemma keepsFraming_deriv_sumCurve {T : Set E3} (hT : ∀ q ∈ bandCube, q 2 = 0 → D.φ q ∈ T) :
    SpatialFramedLink.KeepsFraming T D.a (deriv D.a) (D.sumCurve c d)
      (deriv (D.sumCurve c d)) := fun t s ht e => by
  rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
    rw [h.apply_eq] at ht e
  · obtain ⟨k, rfl⟩ := D.injective_a u s e
    refine ⟨15 / 8, by norm_num, ?_⟩
    rw [h.deriv_eq (D.smooth_a.differentiable (by simp)), ← deriv_comp_add_const D.a (k : ℝ) u,
      show (fun x => D.a (x + k)) = D.a from
        funext fun x => by simpa using (D.periodic_a.int_mul k) x]
  · exact absurd (hT _ (hc.mem_cube h.1).1 (hc.apply_two _)) ht
  · exact absurd e.symm (D.a_ne_b s u)
  · exact absurd (hT _ (hd.mem_cube h.1).2 (by simp [hd.apply_two])) ht

omit hc hd in
/-- In the cube the first curve has the vertical framing. -/
lemma framing_a_eq {t : ℝ} {q : E3} (hq : q ∈ bandCube)
    (e : D.φ q = D.a t) : D.va t = chartVertical D.φ q := by
  obtain ⟨h0, h1, h2⟩ := D.cube_a t q hq e
  obtain ⟨y0, y1⟩ := abs_le.1 h1
  obtain ⟨ea, ev⟩ := D.side_a ((q 1 + 2) / 16) ⟨by linarith, by linarith⟩
  have hq' : (!₂[-1, 16 * ((q 1 + 2) / 16) - 2, 0] : E3) = q := by
    ext k
    fin_cases k <;> simp [h0, h2]
    ring
  rw [hq'] at ea ev
  obtain ⟨k, rfl⟩ := D.injective_a _ t (ea.trans e)
  rw [← ev, ← mul_one (k : ℝ), D.periodic_va.int_mul k _]

omit hc hd in
/-- In the cube the second curve has the vertical framing. -/
lemma framing_b_eq {t : ℝ} {q : E3} (hq : q ∈ bandCube)
    (e : D.φ q = D.b t) : D.vb t = chartVertical D.φ q := by
  obtain ⟨h0, h1, h2⟩ := D.cube_b t q hq e
  obtain ⟨y0, y1⟩ := abs_le.1 h1
  obtain ⟨ea, ev⟩ := D.side_b ((2 - q 1) / 16) ⟨by linarith, by linarith⟩
  have hq' : (!₂[1, 2 - 16 * ((2 - q 1) / 16), 0] : E3) = q := by
    ext k
    fin_cases k <;> simp [h0, h2]
    ring
  rw [hq'] at ea ev
  obtain ⟨-, k, rfl⟩ := D.injective_annulus 0 (left_mem_Icc.2 D.width_pos.le) 0
    (left_mem_Icc.2 D.width_pos.le) ((2 - q 1) / 16) t (by simpa using ea.trans e)
  rw [← ev, ← mul_one (k : ℝ), D.periodic_vb.int_mul k _]

/-- Outside a set containing the middle square of the band, the band sum runs over the two
curves. -/
lemma range_sumCurve_diff {T : Set E3} (hT : ∀ q ∈ bandCube, q 2 = 0 → D.φ q ∈ T) :
    range (D.sumCurve c d) \ T = (range D.a ∪ range D.b) \ T := by
  ext x
  constructor
  · rintro ⟨⟨t, rfl⟩, hx⟩
    refine ⟨?_, hx⟩
    rcases D.sum_cases hc hd t with ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ | ⟨u, h⟩ <;>
      rw [h.apply_eq] at hx ⊢
    exacts [.inl (mem_range_self u), absurd (hT _ (hc.mem_cube h.1).1 (hc.apply_two _)) hx,
      .inr (mem_range_self u), absurd (hT _ (hd.mem_cube h.1).2 (by simp [hd.apply_two])) hx]
  · rintro ⟨hr, hx⟩
    refine ⟨?_, hx⟩
    rcases hr with ⟨u, rfl⟩ | ⟨u, rfl⟩
    · obtain ⟨v, ⟨v0, v1⟩, hv⟩ := D.periodic_a.exists_mem_Ico one_pos u (1 / 16)
      rw [hv] at hx ⊢
      rcases lt_or_ge v (3 / 16) with h | h
      · refine absurd ?_ hx
        rw [(D.side_a v ⟨by linarith, by linarith⟩).1]
        exact hT _ (fun k => by
          fin_cases k <;> simp [abs_le]
          constructor <;> linarith) (by simp)
      · exact ⟨_, congrArg Prod.fst (bandSplice_left
          (a := fun u => (D.a u, D.va u)) ⟨h, by linarith⟩)⟩
    · obtain ⟨v, ⟨v0, v1⟩, hv⟩ := D.periodic_b.exists_mem_Ico one_pos u (1 / 16)
      rw [hv] at hx ⊢
      rcases lt_or_ge v (3 / 16) with h | h
      · refine absurd ?_ hx
        rw [(D.side_b v ⟨by linarith, by linarith⟩).1]
        exact hT _ (fun k => by
          fin_cases k <;> simp [abs_le]
          constructor <;> linarith) (by simp)
      · exact ⟨_, congrArg Prod.fst ((D.areSpliceable hc hd).bandSplice_right
          ⟨h, by linarith⟩)⟩

end Skein.Slide.SlideData

end Canon

end
