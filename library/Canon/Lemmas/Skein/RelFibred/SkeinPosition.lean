/-
A relative skein triple in standard position over a square of a fibre chart.
-/
import Canon.Lemmas.Skein.Fibred.SkeinPosition
import Canon.Lemmas.Skein.RelFibred.GeneralPosition
import Canon.Lemmas.Skein.RelFibred.Span.SmoothingCores
import Canon.Lemmas.Skein.RelFibred.StandardGerm
import Canon.Lemmas.Skein.RelFibred.ZoneCompact
import Canon.Lemmas.Skein.RelFibred.ZoneFix
import Canon.Lemmas.Skein.Relative.SameSide
import Canon.Lemmas.Skein.Relative.SmoothingZone

/-!
# A relative skein triple in standard position

The three relative framed links of a skein triple of a fibred three-manifold with boundary are
moved, by one ambient isotopy, so that over a square of a fibre chart they are the standard
crossing and its two standard smoothings, seen in the chart
(`Skein.RelFibred.IsCrossingGermOn`, `Skein.RelFibred.IsSmoothingGermOn`).  The coordinate ball
of the triple is carried onto the chart
(`Skein.Fibred.exists_diffeomorph_family_ball_position_of_arcs`) by diffeomorphisms which are
the identity outside a compact set of interior points, so the ends of the rectangles do not
move.  This is the relative form of `Canon.Lemmas.Skein.Fibred.SkeinPosition`; the closed bands
and the rectangles of a parametrisation are indexed by a sum, as in the statements on the
smoothing of a crossing of a parametrised relative framed link.

## Main results

* `Skein.IsRelLinkParam.exists_strand_of_core_eq`: a point of a centre line in the image of the
  ball is a point of one of the two strands of the crossing.
* `Skein.RelFibred.isCrossingGermOn_of_position`,
  `Skein.RelFibred.isSmoothingGermOn_of_position`: the bands of a crossing and of a smoothing,
  carried onto a fibre chart, are a standard crossing and a standard smoothing.
* `Skein.RelFibred.exists_eventually_eq_of_position`: over the square the bands of a smoothing
  are flat and not vertical.
* `Skein.RelFibred.exists_isCrossingGermOn_of_smoothings`: a parametrised relative skein triple
  in standard position.
* `Skein.RelFibred.exists_isCrossingGermOn_of_crossing`: a collared relative skein triple in
  standard position: the two smoothings get collared parametrisations
  (`Skein.IsRelLinkParam.exists_isRelLinkParam_smoothing_of_zone`), and the ambient isotopy
  fixes the points over a small zone of the charts of the framed points.
-/

open scoped Manifold ContDiff Topology

open Set Filter

noncomputable section

namespace Skein.RelFibred

open KauffmanSphere Skein.Fibred Diagram
open Skein.KRel (coreDom)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {W : Type*} [TopologicalSpace W] [ChartedSpace H W]
  [IsManifold I ∞ W] {F : Type*} [TopologicalSpace F]

variable [T2Space W] {N : Set W} {k n m : ℕ} {ξ : Fin k → ℝ → W} {b : Fin n → ℝ × ℝ → W}
  {a : Fin m → ℝ × ℝ → W}

/-- Two parameter points of a relative framed link, the first on a centre line, which name the
same point: they lie on the same band, the second on the centre line too, at the same parameter
or, on a closed band, at parameters which differ by an integer. -/
theorem _root_.Skein.IsRelLinkParam.eq_of_sumElim_core_eq (h : IsRelLinkParam I N ξ b a)
    {x x' : Fin n ⊕ Fin m} {s s' u' : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    (hs' : s' ∈ coreDom (n := n) (m := m) x') (hu' : |u'| ≤ 1)
    (heq : Sum.elim b a x (s, 0) = Sum.elim b a x' (s', u')) :
    x = x' ∧ u' = 0 ∧ ∃ z : ℤ, s' = s + z ∧ (x.isRight → z = 0) := by
  obtain ⟨hb, -, -, -, hinj, hba, -, -, -⟩ := h
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hu : u' ∈ Icc (-1 : ℝ) 1 := abs_le.1 hu'
  rcases x with i | j <;> rcases x' with i' | j'
  · obtain ⟨hi, ht, z, hz⟩ := hb.2.2.2.1 i i' s 0 s' u' (by simp) hu' heq
    exact ⟨by rw [hi], ht.symm, z, hz, by simp⟩
  · exact absurd heq (hba i j' s 0 (by simp) _ ⟨hs', hu⟩)
  · exact absurd heq.symm (hba i' j s' u' hu' _ ⟨hs, h0⟩)
  · obtain ⟨hj, hp⟩ := hinj j j' (s, 0) ⟨hs, h0⟩ (s', u') ⟨hs', hu⟩ heq
    have h1 : s = s' := congrArg Prod.fst hp
    have h2 : (0 : ℝ) = u' := congrArg Prod.snd hp
    exact ⟨by rw [hj], h2.symm, 0, by simp [h1], fun _ => rfl⟩

/-- A point of a centre line of a relative framed link which lies in the image of the standard
ball, where the link is the standard crossing, is a point of one of the two strands of the
crossing. -/
theorem _root_.Skein.IsRelLinkParam.exists_strand_of_core_eq (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hinj : InjOn φ standardBall)
    {x₁ x₂ : Fin n ⊕ Fin m} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {x : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x)
    {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ standardBall) (hsq : Sum.elim b a x (s, 0) = φ q) :
    (∃ t ∈ Icc (-3 : ℝ) 3, q = overStrip (t, 0) ∧ x = x₁ ∧
        ∃ z : ℤ, t₁ + c₁ * t = s + z ∧ (x.isRight → z = 0)) ∨
      ∃ t ∈ Icc (-3 : ℝ) 3, q = underStrip (t, 0) ∧ x = x₂ ∧
        ∃ z : ℤ, t₂ + c₂ * t = s + z ∧ (x.isRight → z = 0) := by
  have hmem : φ q ∈ (bandSet b ∪ arcSet a) ∩ φ '' standardBall := by
    refine ⟨?_, ⟨q, hq, rfl⟩⟩
    rw [← hsq]
    rcases x with i | j
    · exact Or.inl ⟨i, s, 0, by simp, rfl⟩
    · exact Or.inr ⟨j, s, 0, hs.1, hs.2, by simp, rfl⟩
  rw [hinter] at hmem
  obtain ⟨q', hq', hφ⟩ := hmem
  have hqq : q' = q := hinj hq'.2 hq hφ
  subst hqq
  rw [crossingTangle_inter_standardBall] at hq'
  have hne : ∀ ε : ℝ, |ε| = 1 → ε ≠ 0 := by
    rintro ε hε rfl
    simp at hε
  rcases hq' with ⟨r, ⟨hr1, hr2⟩, rfl⟩ | ⟨r, ⟨hr1, hr2⟩, rfl⟩
  · left
    obtain ⟨hd, h1⟩ := hover r.1 hr1 r.2 hr2
    have habs : |e₁ * r.2| ≤ 1 := by
      rw [abs_mul, he₁, one_mul]
      exact abs_le.2 hr2
    obtain ⟨hx, hu, z, hz⟩ := h.eq_of_sumElim_core_eq hs hd habs (hsq.trans h1.symm)
    have hr0 : r.2 = 0 := (mul_eq_zero.1 hu).resolve_left (hne e₁ he₁)
    refine ⟨r.1, hr1, ?_, hx, z, hz⟩
    rw [← hr0]
  · right
    obtain ⟨hd, h1⟩ := hunder r.1 hr1 r.2 hr2
    have habs : |e₂ * r.2| ≤ 1 := by
      rw [abs_mul, he₂, one_mul]
      exact abs_le.2 hr2
    obtain ⟨hx, hu, z, hz⟩ := h.eq_of_sumElim_core_eq hs hd habs (hsq.trans h1.symm)
    have hr0 : r.2 = 0 := (mul_eq_zero.1 hu).resolve_left (hne e₂ he₂)
    refine ⟨r.1, hr1, ?_, hx, z, hz⟩
    rw [← hr0]

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- Near a parameter of its centre line whose point is a point of a strand of the standard
crossing strictly inside the standard ball, a band of a relative framed link which contains a
band of the crossing as a lengthwise piece is this band of the crossing, run through at
constant speed. -/
theorem eventually_eq_comp_strip_of_sumElim (hper : ∀ i s t, b i (s + 1, t) = b i (s, t))
    {φ : EuclideanSpace ℝ (Fin 3) → W} {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    {x₁ : Fin n ⊕ Fin m} {t₁ c₁ e₁ : ℝ} (hc₁ : c₁ ≠ 0) (he₁ : |e₁| = 1)
    (hstrip : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (σ (x, s)))
    {s t : ℝ} {z : ℤ} (hz : t₁ + c₁ * t = s + z) (hz0 : x₁.isRight → z = 0) {ρ : ℝ}
    (ht : |t| < ρ) (hρ : ρ ≤ 3) :
    ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), |(z - t₁) / c₁ + c₁⁻¹ * r.1| < ρ ∧ |e₁ * r.2| < 1 ∧
      Sum.elim b a x₁ r = φ (σ ((z - t₁) / c₁ + c₁⁻¹ * r.1, e₁ * r.2)) := by
  have hcont : Continuous fun r : ℝ × ℝ => ((z - t₁) / c₁ + c₁⁻¹ * r.1, e₁ * r.2) := by
    fun_prop
  have hopen : IsOpen {v : ℝ × ℝ | |v.1| < ρ ∧ |v.2| < 1} := by
    have h1 : IsOpen {v : ℝ × ℝ | |v.1| < ρ} := isOpen_lt (by fun_prop) continuous_const
    have h2 : IsOpen {v : ℝ × ℝ | |v.2| < 1} := isOpen_lt (by fun_prop) continuous_const
    exact h1.inter h2
  have hval : (z - t₁) / c₁ + c₁⁻¹ * s = t := by
    field_simp
    linarith
  have hmem : ((z - t₁) / c₁ + c₁⁻¹ * s, e₁ * 0) ∈ {v : ℝ × ℝ | |v.1| < ρ ∧ |v.2| < 1} := by
    rw [hval, mul_zero]
    exact ⟨ht, by simp⟩
  filter_upwards [hcont.continuousAt.preimage_mem_nhds (hopen.mem_nhds hmem)] with r hr
  have h1 : |(z - t₁) / c₁ + c₁⁻¹ * r.1| < ρ := hr.1
  have h2 : |e₁ * r.2| < 1 := hr.2
  refine ⟨h1, h2, ?_⟩
  have h3 := hstrip ((z - t₁) / c₁ + c₁⁻¹ * r.1)
    ⟨by linarith [(abs_lt.1 h1).1], by linarith [(abs_lt.1 h1).2]⟩ (e₁ * r.2)
    ⟨(abs_lt.1 h2).1.le, (abs_lt.1 h2).2.le⟩
  have h4 : t₁ + c₁ * ((z - t₁) / c₁ + c₁⁻¹ * r.1) = r.1 + z := by
    field_simp
    ring
  have h5 : e₁ * (e₁ * r.2) = r.2 := by
    have h6 : e₁ * e₁ = 1 := by
      rw [← abs_mul_abs_self, he₁]
      norm_num
    rw [← mul_assoc, h6, one_mul]
  rw [h4, h5] at h3
  rw [← h3]
  rcases x₁ with i | j
  · exact (apply_add_int_of_periodic (hper i) z r.1 r.2).symm
  · have hz' : z = 0 := hz0 rfl
    simp [hz']

/-- A point of a band of the standard crossing with lengthwise parameter at most `14/5` in
absolute value and transverse parameter at most `1` lies in the cube of half side `14/5`. -/
theorem strip_mem_cube_of_le {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : σ = overStrip ∨ σ = underStrip) {τ u : ℝ} (hτ : |τ| ≤ 14 / 5) (hu : |u| ≤ 1)
    (k : Fin 3) : |σ (τ, u) k| ≤ 14 / 5 := by
  have hh : |hill τ| ≤ 14 / 5 :=
    abs_le.2 ⟨by linarith [hill_nonneg τ], by linarith [hill_le_one τ]⟩
  have hu4 : |u / 4| ≤ 14 / 5 := by
    rw [abs_div]
    norm_num
    linarith
  rcases hσ with rfl | rfl
  · fin_cases k
    · simpa using hτ
    · simpa using hu4
    · simpa using hh
  · fin_cases k
    · simpa using hu4
    · simpa using hτ
    · simpa using hh

/-- **The crossing in standard position.**  Let the relative framed link parametrised by `b`,
`a` meet the image of the standard ball under `φ` in the standard crossing, and let `Ξ` be a
map of `W` which carries `φ` on the cube of half side `14/5` to the fibre chart `ψ`, such that
the points of the centre lines which `Ξ` carries over the open square of half side `27/10` come
from the cube.  Then `Ξ ∘ (b, a)` is a standard crossing over the square. -/
theorem isCrossingGermOn_of_position {o : Manifold.Orientation I W} {p : W → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsFibreChart o p e ψ) (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hinj : InjOn φ standardBall) {x₁ x₂ : Fin n ⊕ Fin m}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0) (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {Ξ : W → W}
    (hF1 : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → Ξ (φ x) = ψ x)
    (hF2 : ∀ x : Fin n ⊕ Fin m, ∀ s ∈ coreDom (n := n) (m := m) x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ (Sum.elim b a x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim b a x (s, 0) = φ y) :
    IsCrossingGermOn o p e ψ (27 / 10) (fun x q => Ξ (relGerm b a x q)) (relPer n m) := by
  have hcube : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall :=
    fun x hx k => (hx k).trans (by norm_num)
  have hover' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)) :=
    fun x hx s hs => (hover x hx s hs).2
  have hunder' : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      Sum.elim b a x₂ (t₂ + c₂ * x, e₂ * s) = φ (underStrip (x, s)) :=
    fun x hx s hs => (hunder x hx s hs).2
  have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  refine ⟨hψ, fun x s hs q hq0 hq1 hq => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hs
    simp only [relGerm_finSumFinEquiv] at hq ⊢
    obtain ⟨y, hy, hby⟩ := hF2 x s hs q hq hq0 hq1
    have hqy : q = y := hψ.injective (by rw [← hq, hby, hF1 y hy])
    subst hqy
    rcases h.exists_strand_of_core_eq hinj he₁ he₂ hover hunder hinter hs (hcube q hy) hby with
      ⟨t, ht, rfl, rfl, z, hz, hz0⟩ | ⟨t, ht, rfl, rfl, z, hz, hz0⟩
    · have ht' : |t| < 14 / 5 := by
        have h1 : |t| < 27 / 10 := by simpa using hq0
        linarith
      refine ⟨overStrip, (z - t₁) / c₁, c₁⁻¹, e₁, Or.inl rfl, inv_ne_zero hc₁, he₁, ?_⟩
      filter_upwards [eventually_eq_comp_strip_of_sumElim h.1.2.1 hc₁ he₁ hover' hz hz0 ht'
        (by norm_num)] with r hr
      rw [hr.2.2, hF1 _ (strip_mem_cube (Or.inl rfl) hr.1 hr.2.1)]
    · have ht' : |t| < 14 / 5 := by
        have h1 : |t| < 27 / 10 := by simpa using hq1
        linarith
      refine ⟨underStrip, (z - t₂) / c₂, c₂⁻¹, e₂, Or.inr rfl, inv_ne_zero hc₂, he₂, ?_⟩
      filter_upwards [eventually_eq_comp_strip_of_sumElim h.1.2.1 hc₂ he₂ hunder' hz hz0 ht'
        (by norm_num)] with r hr
      rw [hr.2.2, hF1 _ (strip_mem_cube (Or.inr rfl) hr.1 hr.2.1)]
  · have ht3 : t ∈ Icc (-3 : ℝ) 3 :=
      ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
    obtain ⟨hd, h1⟩ := hover t ht3 0 h0
    rw [mul_zero] at h1
    refine ⟨finSumFinEquiv x₁, t₁ + c₁ * t, by rwa [window_finSumFinEquiv], ?_⟩
    show Ξ (relGerm b a (finSumFinEquiv x₁) (t₁ + c₁ * t, 0)) = ψ (overStrip (t, 0))
    rw [relGerm_finSumFinEquiv, h1, hF1 _ (strip_mem_cube (Or.inl rfl) (by linarith) (by simp))]
  · have ht3 : t ∈ Icc (-3 : ℝ) 3 :=
      ⟨by linarith [(abs_lt.1 ht).1], by linarith [(abs_lt.1 ht).2]⟩
    obtain ⟨hd, h1⟩ := hunder t ht3 0 h0
    rw [mul_zero] at h1
    refine ⟨finSumFinEquiv x₂, t₂ + c₂ * t, by rwa [window_finSumFinEquiv], ?_⟩
    show Ξ (relGerm b a (finSumFinEquiv x₂) (t₂ + c₂ * t, 0)) = ψ (underStrip (t, 0))
    rw [relGerm_finSumFinEquiv, h1, hF1 _ (strip_mem_cube (Or.inr rfl) (by linarith) (by simp))]

/-- A parameter of a centre line of a relative framed link in `W` whose point is an interior
point of `W` is an interior parameter: a neighbourhood of it consists of parameters of the
centre line. -/
theorem _root_.Skein.IsRelLinkParam.coreDom_mem_nhds
    (h : IsRelLinkParam I univ ξ b a) {x : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) x) (hint : I.IsInteriorPoint (Sum.elim b a x (s, 0))) :
    coreDom (n := n) (m := m) x ∈ 𝓝 s := by
  rcases x with i | j
  · exact univ_mem
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hb := (h.2.2.2.2.2.2.1 j (s, 0) ⟨hs, h0⟩).2
    rw [regionBoundary_univ_eq_boundary] at hb
    have hnb : ¬ (s = 0 ∨ s = 1) := fun h01 =>
      (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 hint (hb.2 h01)
    rw [not_or] at hnb
    exact Icc_mem_nhds (lt_of_le_of_ne hs.1 (Ne.symm hnb.1)) (lt_of_le_of_ne hs.2 hnb.2)

/-- A point of a strand of the standard crossing which lies on the arcs of a standard smoothing
has lengthwise parameter greater than `1` in absolute value: there the strand is flat. -/
theorem one_lt_abs_of_strip_mem_arcs {σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)}
    (hσ : σ = overStrip ∨ σ = underStrip) {C : Set (EuclideanSpace ℝ (Fin 3))}
    (hC : C = zeroArcs ∨ C = inftyArcs) {τ : ℝ} (h : σ (τ, 0) ∈ C) : 1 < |τ| := by
  have key : |τ| = smoothAbs τ → 1 < |τ| := by
    intro he
    have h1 := smoothAbs_mul_self τ
    rw [← he, abs_mul_abs_self] at h1
    have h2 : ¬ 0 < 2 - τ * τ := fun hpos => by
      have h3 := Real.smoothTransition.pos_of_pos hpos
      linarith
    rw [not_lt] at h2
    by_contra hcon
    rw [not_lt] at hcon
    have h4 : |τ| * |τ| ≤ 1 := by nlinarith [abs_nonneg τ]
    rw [abs_mul_abs_self] at h4
    linarith
  rcases hσ with rfl | rfl <;> rcases hC with rfl | rfl
  · have h1 : |overStrip (τ, 0) 1 - overStrip (τ, 0) 0| =
        smoothAbs (overStrip (τ, 0) 0 + overStrip (τ, 0) 1) := h.2
    simp only [overStrip_apply_zero, overStrip_apply_one, zero_div, zero_sub, abs_neg,
      add_zero] at h1
    exact key h1
  · have h1 : |overStrip (τ, 0) 0 + overStrip (τ, 0) 1| =
        smoothAbs (overStrip (τ, 0) 1 - overStrip (τ, 0) 0) := h.2
    simp only [overStrip_apply_zero, overStrip_apply_one, zero_div, zero_sub, add_zero,
      smoothAbs_neg] at h1
    exact key h1
  · have h1 : |underStrip (τ, 0) 1 - underStrip (τ, 0) 0| =
        smoothAbs (underStrip (τ, 0) 0 + underStrip (τ, 0) 1) := h.2
    simp only [underStrip_apply_zero, underStrip_apply_one, zero_div, sub_zero,
      zero_add] at h1
    exact key h1
  · have h1 : |underStrip (τ, 0) 0 + underStrip (τ, 0) 1| =
        smoothAbs (underStrip (τ, 0) 1 - underStrip (τ, 0) 0) := h.2
    simp only [underStrip_apply_zero, underStrip_apply_one, zero_div, sub_zero,
      zero_add] at h1
    exact key h1

/-- **The bands of a smoothing over the square.**  In the situation of
`Skein.RelFibred.isCrossingGermOn_of_position`, let `b'`, `a'` parametrise a smoothing of the
crossing of `(b, a)` with arcs `C`, and let the points of its centre lines which `Ξ` carries
over the open square of half side `27/10` come from the cube.  Then a point of a centre line of
`Ξ ∘ (b', a')` over the square is a point of the arcs `C` read in the chart, and near its
parameter `Ξ ∘ (b', a')` is, in the chart, a band `σ` which is flat and not vertical, run
through by a change `θ` of the lengthwise parameter and a sign `ε` of the transverse one. -/
theorem exists_eventually_eq_of_position {o : Manifold.Orientation I W} {p : W → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsFibreChart o p e ψ) {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hinj : InjOn φ standardBall) (hint : ∀ q ∈ standardBall, I.IsInteriorPoint (φ q))
    {Ξ : W → W}
    (hF1 : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → Ξ (φ x) = ψ x)
    (hcross : IsCrossingGermOn o p e ψ (27 / 10) (fun x q => Ξ (relGerm b a x q)) (relPer n m))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C = zeroArcs ∨ C = inftyArcs) {n' m' : ℕ}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (h' : IsRelLinkParam I univ ξ b' a')
    (hcore : ∀ x, ((∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x) ↔
      (((∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x) ∧
        x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hloc : ∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
      (∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' a' x' q = Sum.elim b a x₀ (θ q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          Sum.elim b' a' x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hF2 : ∀ x : Fin n' ⊕ Fin m', ∀ s ∈ coreDom (n := n') (m := m') x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ (Sum.elim b' a' x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim b' a' x (s, 0) = φ y)
    {x : Fin n' ⊕ Fin m'} {s : ℝ} (hs : s ∈ coreDom (n := n') (m := m') x)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : |q 0| < 27 / 10) (hq1 : |q 1| < 27 / 10)
    (hq : Ξ (Sum.elim b' a' x (s, 0)) = ψ q) :
    q ∈ C ∧ ∃ (σ : ℝ × ℝ → EuclideanSpace ℝ (Fin 3)) (θ : ℝ → ℝ) (ε : ℝ),
      DifferentiableAt ℝ σ (θ s, 0) ∧ DifferentiableAt ℝ θ s ∧
      deriv θ s * ε * planeDet (Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (1, 0)))
        (Reidemeister.shadowL (fderiv ℝ σ (θ s, 0) (0, 1))) ≠ 0 ∧
      (∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), σ (θ r.1, ε * r.2) 2 = 0) ∧
      ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), Ξ (Sum.elim b' a' x r) = ψ (σ (θ r.1, ε * r.2)) := by
  have hcube : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall :=
    fun x hx k => (hx k).trans (by norm_num)
  have hsign : ∀ ε : ℝ, |ε| = 1 → ε ≠ 0 := by
    rintro ε hε rfl
    simp at hε
  -- the point comes from the cube and lies on the arcs
  obtain ⟨y, hy, hby⟩ := hF2 x s hs q hq hq0 hq1
  have hqy : q = y := hψ.injective (by rw [← hq, hby, hF1 y hy])
  subst hqy
  have hqC : q ∈ C := by
    have h1 : (∃ i s', b' i (s', 0) = Sum.elim b' a' x (s, 0)) ∨
        ∃ j s', 0 ≤ s' ∧ s' ≤ 1 ∧ a' j (s', 0) = Sum.elim b' a' x (s, 0) := by
      rcases x with i | j
      · exact Or.inl ⟨i, s, rfl⟩
      · exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩
    rw [hby] at h1
    rcases (hcore (φ q)).1 h1 with ⟨-, hnot⟩ | ⟨x', hx', hφ⟩
    · exact absurd ⟨q, hcube q hy, rfl⟩ hnot
    · rw [← hinj hx'.2 (hcube q hy) hφ]
      exact hx'.1
  refine ⟨hqC, ?_⟩
  have hdom : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), r.1 ∈ coreDom (n := n') (m := m') x := by
    have h1 : coreDom (n := n') (m := m') x ∈ 𝓝 s :=
      h'.coreDom_mem_nhds hs (by rw [hby]; exact hint q (hcube q hy))
    exact (continuous_fst.tendsto ((s, 0) : ℝ × ℝ)).eventually h1
  rcases hloc x s hs with ⟨x₀, θ, ε, hε, hθ, hθ', hev⟩ | ⟨d, d', θ, ε, hdd, hε, hθ, hθ', hbx, hev⟩
  · -- an old germ: a band of the crossing, where it is flat
    have hev' : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), θ r.1 ∈ coreDom (n := n) (m := m) x₀ ∧
        Sum.elim b' a' x r = Sum.elim b a x₀ (θ r.1, ε * r.2) := by
      filter_upwards [hev, hdom] with r h1 h2 using h1 h2
    have hpt : Sum.elim b a x₀ (θ s, 0) = φ q := by
      have h1 := hev'.self_of_nhds.2
      simp only [mul_zero] at h1
      rw [← h1, hby]
    have hpt' : Ξ (relGerm b a (finSumFinEquiv x₀) (θ s, 0)) = ψ q := by
      rw [relGerm_finSumFinEquiv, hpt, hF1 q hy]
    obtain ⟨σ, a₁, w₁, ε₁, hσ, hw₁, hε₁, hev₁⟩ := hcross.strip (finSumFinEquiv x₀) (θ s)
      (by rw [window_finSumFinEquiv]; exact hev'.self_of_nhds.1) q hq0 hq1 hpt'
    have hqσ : σ (a₁ + w₁ * θ s, 0) = q := by
      have h1 : Ξ (relGerm b a (finSumFinEquiv x₀) (θ s, 0)) =
          ψ (σ (a₁ + w₁ * θ s, ε₁ * 0)) := hev₁.self_of_nhds
      rw [mul_zero, hpt'] at h1
      exact (hψ.injective h1).symm
    have hθc : ContinuousAt (fun r : ℝ × ℝ => θ r.1) (s, 0) :=
      ContinuousAt.comp (f := Prod.fst) (x := ((s, 0) : ℝ × ℝ)) hθ.continuousAt
        continuousAt_fst
    have htend : Tendsto (fun r : ℝ × ℝ => (θ r.1, ε * r.2)) (𝓝 (s, 0)) (𝓝 (θ s, 0)) := by
      have hcont : ContinuousAt (fun r : ℝ × ℝ => (θ r.1, ε * r.2)) (s, 0) :=
        hθc.prodMk (by fun_prop)
      have h2 := hcont.tendsto
      simpa using h2
    have hθd : DifferentiableAt ℝ θ s := hθ.differentiableAt (by simp)
    refine ⟨σ, fun r : ℝ => a₁ + w₁ * θ r, ε₁ * ε, ?_, (hθd.const_mul w₁).const_add a₁, ?_,
      ?_, ?_⟩
    · rcases hσ with rfl | rfl
      · exact (contDiff_overStrip.differentiable (by simp)) _
      · exact (contDiff_underStrip.differentiable (by simp)) _
    · have hd : deriv (fun r : ℝ => a₁ + w₁ * θ r) s = w₁ * deriv θ s :=
        ((hθd.hasDerivAt.const_mul w₁).const_add a₁).deriv
      rw [hd]
      refine mul_ne_zero (mul_ne_zero (mul_ne_zero hw₁ hθ')
        (mul_ne_zero (hsign ε₁ hε₁) (hsign ε hε))) ?_
      rcases hσ with rfl | rfl
      · rw [planeDet_fderiv_overStrip]
        norm_num
      · rw [planeDet_fderiv_underStrip]
        norm_num
    · -- the strand is flat near a point of the arcs
      have h1 : 1 < |a₁ + w₁ * θ s| := one_lt_abs_of_strip_mem_arcs hσ hC (by rw [hqσ]; exact hqC)
      have hc1 : ContinuousAt (fun r : ℝ × ℝ => |a₁ + w₁ * θ r.1|) (s, 0) :=
        ((hθc.const_mul w₁).const_add a₁).abs
      filter_upwards [hc1.eventually (lt_mem_nhds h1)] with r hr
      rcases hσ with rfl | rfl
      · simp [hill_of_one_le hr.le]
      · simp [hill_of_one_le hr.le]
    · filter_upwards [hev', htend.eventually hev₁] with r h1 h2
      have e2 : ε₁ * (ε * r.2) = ε₁ * ε * r.2 := by ring
      have h3 : Ξ (relGerm b a (finSumFinEquiv x₀) (θ r.1, ε * r.2)) =
          ψ (σ (a₁ + w₁ * θ r.1, ε₁ * (ε * r.2))) := h2
      rw [relGerm_finSumFinEquiv] at h3
      rw [h1.2, h3, e2]
  · -- a band of the smoothing
    have hpt : smoothingStrip (axis d) (axis d') (θ s, 0) = q := by
      have h1 := hev.self_of_nhds
      simp only [mul_zero] at h1
      exact hinj (crossBox_subset_standardBall hbx) (hcube q hy) (by rw [← h1, hby])
    have hcont : ContinuousAt
        (fun r : ℝ × ℝ => smoothingStrip (axis d) (axis d') (θ r.1, ε * r.2)) (s, 0) := by
      have h1 : ContinuousAt (fun r : ℝ × ℝ => (θ r.1, ε * r.2)) (s, 0) :=
        (ContinuousAt.comp (f := Prod.fst) (x := ((s, 0) : ℝ × ℝ)) hθ.continuousAt
          continuousAt_fst).prodMk (by fun_prop)
      exact ((contDiff_smoothingStrip _ _).continuous.continuousAt).comp h1
    have hopen : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 14 / 5 ∧ |x 1| < 14 / 5} := by
      have h1 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 14 / 5} :=
        isOpen_lt (by fun_prop) continuous_const
      have h2 : IsOpen {x : EuclideanSpace ℝ (Fin 3) | |x 1| < 14 / 5} :=
        isOpen_lt (by fun_prop) continuous_const
      exact h1.inter h2
    have hmem' : smoothingStrip (axis d) (axis d') (θ s, ε * 0) ∈
        {x : EuclideanSpace ℝ (Fin 3) | |x 0| < 14 / 5 ∧ |x 1| < 14 / 5} := by
      rw [mul_zero, hpt]
      exact ⟨by linarith, by linarith⟩
    refine ⟨smoothingStrip (axis d) (axis d'), θ, ε,
      (contDiff_smoothingStrip _ _).differentiable (by simp) _, hθ.differentiableAt (by simp),
      mul_ne_zero (mul_ne_zero hθ' (hsign ε hε)) (planeDet_fderiv_smoothingStrip_ne_zero hdd _),
      Eventually.of_forall fun r => smoothingStrip_apply_two _ _ _, ?_⟩
    filter_upwards [hev, hcont.preimage_mem_nhds (hopen.mem_nhds hmem')] with r h1 h2
    rw [h1]
    refine hF1 _ fun k => ?_
    fin_cases k
    · exact h2.1.le
    · exact h2.2.le
    · change |smoothingStrip (axis d) (axis d') (θ r.1, ε * r.2) 2| ≤ 14 / 5
      rw [smoothingStrip_apply_two]
      norm_num

/-- **A smoothing in standard position.**  In the situation of
`Skein.RelFibred.isCrossingGermOn_of_position`, let `b'`, `a'` parametrise a smoothing of the
crossing of `(b, a)`: its centre lines are those of `(b, a)` outside the image of the ball and
the arcs `C` of the smoothing inside; near every parameter of a centre line `(b', a')` is
`(b, a)` run through with another parameter or, at a point of the box, a band of the smoothing;
and away from the box the two parametrisations have the same germs.  If also the points of the
centre lines of `(b', a')` which `Ξ` carries over the square come from the cube, then
`Ξ ∘ (b', a')` is a standard smoothing of `Ξ ∘ (b, a)` over the square. -/
theorem isSmoothingGermOn_of_position {o : Manifold.Orientation I W} {p : W → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsFibreChart o p e ψ) {φ : EuclideanSpace ℝ (Fin 3) → W}
    (hinj : InjOn φ standardBall) (hint : ∀ q ∈ standardBall, I.IsInteriorPoint (φ q))
    {Ξ : W → W}
    (hF1 : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → Ξ (φ x) = ψ x)
    (hcross : IsCrossingGermOn o p e ψ (27 / 10) (fun x q => Ξ (relGerm b a x q)) (relPer n m))
    {C : Set (EuclideanSpace ℝ (Fin 3))} (hC : C = zeroArcs ∨ C = inftyArcs) {n' m' : ℕ}
    {b' : Fin n' → ℝ × ℝ → W} {a' : Fin m' → ℝ × ℝ → W} (h' : IsRelLinkParam I univ ξ b' a')
    (hcore : ∀ x, ((∃ i s, b' i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a' j (s, 0) = x) ↔
      (((∃ i s, b i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a j (s, 0) = x) ∧
        x ∉ φ '' standardBall) ∨ x ∈ φ '' (C ∩ standardBall))
    (hloc : ∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
      (∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' a' x' q = Sum.elim b a x₀ (θ q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          Sum.elim b' a' x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hout : ∀ (x' : Fin n' ⊕ Fin m'), ∀ s ∈ coreDom (n := n') (m := m') x',
      Sum.elim b' a' x' (s, 0) ∉ φ '' crossBox →
      ∃ (x₀ : Fin n ⊕ Fin m) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n') (m := m') x' →
          θ q.1 ∈ coreDom (n := n) (m := m) x₀ ∧
            Sum.elim b' a' x' q = Sum.elim b a x₀ (θ q.1, e * q.2))
    (hout' : ∀ (x₀ : Fin n ⊕ Fin m), ∀ σ ∈ coreDom (n := n) (m := m) x₀,
      Sum.elim b a x₀ (σ, 0) ∉ φ '' crossBox →
      ∃ (x' : Fin n' ⊕ Fin m') (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ σ ∧
        deriv θ σ ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n) (m := m) x₀ →
          θ q.1 ∈ coreDom (n := n') (m := m') x' ∧
            Sum.elim b a x₀ q = Sum.elim b' a' x' (θ q.1, e * q.2))
    (hF2 : ∀ x : Fin n' ⊕ Fin m', ∀ s ∈ coreDom (n := n') (m := m') x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ (Sum.elim b' a' x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim b' a' x (s, 0) = φ y) :
    IsSmoothingGermOn p e ψ (27 / 10) C (fun x q => Ξ (relGerm b a x q)) (relPer n m)
      (fun x q => Ξ (relGerm b' a' x q)) (relPer n' m') := by
  have hcube : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall :=
    fun x hx k => (hx k).trans (by norm_num)
  have hC2 : ∀ q ∈ C, q 2 = 0 := by
    rcases hC with rfl | rfl <;> exact fun q hq => hq.1
  have hsign : ∀ ε : ℝ, |ε| = 1 → ε ≠ 0 := by
    rintro ε hε rfl
    simp at hε
  have hmul : ∀ ε : ℝ, ContDiffAt ℝ ∞ (fun t : ℝ => ε * t) 0 ∧ deriv (fun t : ℝ => ε * t) 0 = ε ∧
      (fun t : ℝ => ε * t) 0 = 0 := by
    intro ε
    refine ⟨contDiffAt_const.mul contDiffAt_id, ?_, mul_zero ε⟩
    simp
  -- a point which `Ξ` does not carry over the closed square of half side `5/2` is off the box
  have hbox : ∀ y : W, p (Ξ y) ∉ e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} →
      y ∉ φ '' crossBox := by
    rintro y hy ⟨x, hx, rfl⟩
    apply hy
    have hxc : ∀ k, |x k| ≤ 14 / 5 := fun k => (hx k).trans (by norm_num)
    rw [hF1 x hxc, hψ.proj]
    exact ⟨_, ⟨by simpa using hx 0, by simpa using hx 1⟩, rfl⟩
  refine ⟨fun x s hs q hq0 hq1 hq => ?_, fun q hqC hq0 hq1 => ?_,
    fun x s hs q hq0 hq1 hq => ?_, ⟨fun x s hs hx => ?_, fun x s hs hx => ?_⟩⟩
  · -- the points over the square lie on the arcs
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hs
    simp only [relGerm_finSumFinEquiv] at hq
    exact (exists_eventually_eq_of_position hψ hinj hint hF1 hcross hC h' hcore hloc hF2 hs
      hq0 hq1 hq).1
  · -- the arcs are centre lines
    have hq : ∀ k, |q k| ≤ 14 / 5 := by
      intro k
      fin_cases k
      · exact hq0.le.trans (by norm_num)
      · exact hq1.le.trans (by norm_num)
      · change |q 2| ≤ 14 / 5
        rw [hC2 q hqC]
        norm_num
    have h1 : φ q ∈ relCoreSet b' a' :=
      (hcore (φ q)).2 (Or.inr ⟨q, ⟨hqC, hcube q hq⟩, rfl⟩)
    obtain ⟨x, s, hs, hxs⟩ := mem_relCoreSet_iff.1 h1
    refine ⟨x, s, hs, ?_⟩
    show Ξ (relGerm b' a' x (s, 0)) = ψ q
    rw [hxs, hF1 q hq]
  · -- not vertical
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hs
    simp only [relGerm_finSumFinEquiv] at hq
    obtain ⟨-, σ, θ, ε, hσd, hθd, hne, -, hcomp⟩ := exists_eventually_eq_of_position hψ hinj
      hint hF1 hcross hC h' hcore hloc hF2 hs hq0 hq1 hq
    have hcomp' : ∀ᶠ r in 𝓝 ((s, 0) : ℝ × ℝ), Ξ (relGerm b' a' (finSumFinEquiv x) r) =
        ψ (σ (θ r.1, ε * r.2)) := by
      filter_upwards [hcomp] with r hr
      rw [relGerm_finSumFinEquiv, hr]
    rw [hψ.twistDet_eq_of_eventually_eq (g := fun x q => Ξ (relGerm b' a' x q))
      (i := finSumFinEquiv x) hσd hθd hcomp']
    exact hne
  · -- away from the square the new germs are old germs
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hs
    have hx' : p (Ξ (Sum.elim b' a' x (s, 0))) ∉
        e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := by
      rw [← relGerm_finSumFinEquiv]
      exact hx
    obtain ⟨x₀, θ, ε, hε, hθ, hθ', hev⟩ := hout x s hs (hbox _ hx')
    obtain ⟨hm1, hm2, hm3⟩ := hmul ε
    refine ⟨finSumFinEquiv x₀, θ s, ?_, IsGermOf.of_eventually hθ hθ' rfl hm1
      (by rw [hm2]; exact hsign ε hε) hm3 ?_⟩
    · rw [window_finSumFinEquiv]
      exact (hev.self_of_nhds hs).1
    · rw [window_finSumFinEquiv, eventually_nhdsWithin_iff]
      filter_upwards [hev] with r hr hr'
      show Ξ (relGerm b' a' (finSumFinEquiv x) r) =
        Ξ (relGerm b a (finSumFinEquiv x₀) (θ r.1, ε * r.2))
      rw [relGerm_finSumFinEquiv, relGerm_finSumFinEquiv, (hr hr'.1).2]
  · -- away from the square the old germs are new germs
    obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hs
    have hx' : p (Ξ (Sum.elim b a x (s, 0))) ∉
        e.symm '' {v | |v 0| ≤ 5 / 2 ∧ |v 1| ≤ 5 / 2} := by
      rw [← relGerm_finSumFinEquiv]
      exact hx
    obtain ⟨x₀, θ, ε, hε, hθ, hθ', hev⟩ := hout' x s hs (hbox _ hx')
    obtain ⟨hm1, hm2, hm3⟩ := hmul ε
    refine ⟨finSumFinEquiv x₀, θ s, ?_, IsGermOf.of_eventually hθ hθ' rfl hm1
      (by rw [hm2]; exact hsign ε hε) hm3 ?_⟩
    · rw [window_finSumFinEquiv]
      exact (hev.self_of_nhds hs).1
    · rw [window_finSumFinEquiv, eventually_nhdsWithin_iff]
      filter_upwards [hev] with r hr hr'
      show Ξ (relGerm b a (finSumFinEquiv x) r) =
        Ξ (relGerm b' a' (finSumFinEquiv x₀) (θ r.1, ε * r.2))
      rw [relGerm_finSumFinEquiv, relGerm_finSumFinEquiv, (hr hr'.1).2]

/-! ### The centre lines as arcs -/

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- The parameters in `[0, 1]` are parameters of every centre line. -/
theorem mem_coreDom_of_mem_Icc (x : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    s ∈ coreDom (n := n) (m := m) x := by
  rcases x with i | j
  · exact mem_univ _
  · exact hs

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W] in
/-- A point of a centre line, at a parameter of the centre line, is a point of the set of the
centre lines. -/
theorem sumElim_mem_relCoreSet {x : Fin n ⊕ Fin m} {s : ℝ}
    (hs : s ∈ coreDom (n := n) (m := m) x) : Sum.elim b a x (s, 0) ∈ relCoreSet b a := by
  rcases x with i | j
  · exact Or.inl ⟨i, s, rfl⟩
  · exact Or.inr ⟨j, s, hs.1, hs.2, rfl⟩

/-- Every point of a centre line of a relative framed link is its point at a parameter in
`[0, 1]`. -/
theorem _root_.Skein.IsRelLinkParam.exists_mem_Icc_core_eq (h : IsRelLinkParam I N ξ b a)
    {x : Fin n ⊕ Fin m} {s : ℝ} (hs : s ∈ coreDom (n := n) (m := m) x) :
    ∃ s' ∈ Icc (0 : ℝ) 1, Sum.elim b a x (s', 0) = Sum.elim b a x (s, 0) := by
  rcases x with i | j
  · refine ⟨Int.fract s, ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩, ?_⟩
    have h1 := apply_add_int_of_periodic (h.1.2.1 i) ⌊s⌋ (Int.fract s) 0
    rw [Int.fract_add_floor] at h1
    exact h1.symm
  · exact ⟨s, hs, rfl⟩

/-- The centre lines of a relative framed link are smooth on `[0, 1]`. -/
theorem _root_.Skein.IsRelLinkParam.contMDiffOn_core (h : IsRelLinkParam I N ξ b a)
    (x : Fin n ⊕ Fin m) :
    ContMDiffOn 𝓘(ℝ, ℝ) I ∞ (fun s => Sum.elim b a x (s, 0)) (Icc 0 1) := by
  have hline : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  rcases x with i | j
  · exact ((h.1.1 i).comp hline).contMDiffOn
  · exact (h.2.2.1 j).comp hline.contMDiffOn
      fun s hs => ⟨hs, ⟨by norm_num, by norm_num⟩⟩

/-- The points of the centre lines of a relative framed link in `W` at the parameters in
`(0, 1)` are interior points of `W`. -/
theorem _root_.Skein.IsRelLinkParam.isInteriorPoint_core (h : IsRelLinkParam I univ ξ b a)
    (x : Fin n ⊕ Fin m) {s : ℝ} (hs : s ∈ Ioo (0 : ℝ) 1) :
    I.IsInteriorPoint (Sum.elim b a x (s, 0)) := by
  rcases x with i | j
  · exact h.1.2.2.2.2 i s 0 (by simp)
  · have h0 : (0 : ℝ) ∈ Icc (-1 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
    have hnot : a j (s, 0) ∉ regionBoundary I (univ : Set W) := fun hcon =>
      ((h.2.2.2.2.2.2.1 j (s, 0) ⟨⟨hs.1.le, hs.2.le⟩, h0⟩).2.1 hcon).elim
        (fun e => hs.1.ne' e) fun e => hs.2.ne e
    rw [regionBoundary_univ_eq_boundary] at hnot
    exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).2 hnot

/-- **The centre lines of a crossing in standard position.**  In the situation of
`Skein.RelFibred.isCrossingGermOn_of_position`, a point of a centre line which `Ξ` carries
over the open square of half side `27/10` is a point of one of the two strands of the
crossing, at the parameter of the strand. -/
theorem exists_sameParam_of_position {o : Manifold.Orientation I W} {p : W → F}
    {e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2))} {ψ : EuclideanSpace ℝ (Fin 3) → W}
    (hψ : IsFibreChart o p e ψ) (h : IsRelLinkParam I N ξ b a)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hinj : InjOn φ standardBall) {x₁ x₂ : Fin n ⊕ Fin m}
    {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := n) (m := m) x₁ ∧
        Sum.elim b a x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := n) (m := m) x₂ ∧
        Sum.elim b a x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet b ∪ arcSet a) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    {Ξ : W → W}
    (hF1 : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → Ξ (φ x) = ψ x)
    (hF2 : ∀ x : Fin n ⊕ Fin m, ∀ s ∈ coreDom (n := n) (m := m) x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ (Sum.elim b a x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim b a x (s, 0) = φ y)
    {x : Fin (n + m)} {σ : ℝ} (hσ : σ ∈ window (relPer n m) x)
    {q : EuclideanSpace ℝ (Fin 3)} (hq0 : |q 0| < 27 / 10) (hq1 : |q 1| < 27 / 10)
    (hq : Ξ (relGerm b a x (σ, 0)) = ψ q) :
    (∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer n m) x (finSumFinEquiv x₁) σ (t₁ + c₁ * t) ∧
        q = overStrip (t, 0)) ∨
      ∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer n m) x (finSumFinEquiv x₂) σ (t₂ + c₂ * t) ∧
        q = underStrip (t, 0) := by
  have hcube : ∀ x : EuclideanSpace ℝ (Fin 3), (∀ k, |x k| ≤ 14 / 5) → x ∈ standardBall :=
    fun x hx k => (hx k).trans (by norm_num)
  obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
  rw [window_finSumFinEquiv] at hσ
  rw [relGerm_finSumFinEquiv] at hq
  obtain ⟨y, hy, hby⟩ := hF2 x σ hσ q hq hq0 hq1
  have hqy : q = y := hψ.injective (by rw [← hq, hby, hF1 y hy])
  subst hqy
  have hsp : ∀ {x' : Fin n ⊕ Fin m} {τ : ℝ} {z : ℤ}, τ = σ + z → (x'.isRight → z = 0) →
      SameParam (relPer n m) (finSumFinEquiv x') (finSumFinEquiv x') σ τ := by
    intro x' τ z hz hz0
    refine ⟨rfl, ?_⟩
    rcases x' with i | j
    · exact Or.inr ⟨by rw [finSumFinEquiv_apply_left]; exact relPer_castAdd i, z, hz⟩
    · left
      rw [hz, hz0 rfl]
      simp
  rcases h.exists_strand_of_core_eq hinj he₁ he₂ hover hunder hinter hσ (hcube q hy) hby with
    ⟨t, ht, rfl, rfl, z, hz, hz0⟩ | ⟨t, ht, rfl, rfl, z, hz, hz0⟩
  · refine Or.inl ⟨t, ?_, hsp hz hz0, rfl⟩
    have h1 : |t| < 27 / 10 := by simpa using hq0
    linarith
  · refine Or.inr ⟨t, ?_, hsp hz hz0, rfl⟩
    have h1 : |t| < 27 / 10 := by simpa using hq1
    linarith

/-! ### A relative skein triple in standard position -/

/-- **A parametrised relative skein triple in standard position.**  Let `(bp, ap)` parametrise
a relative framed link which meets the image of the standard ball under the oriented
coordinate ball `φ` in the standard crossing, and let `(b0, a0)` and `(bi, ai)` parametrise its
two smoothings, with the properties of the smoothing of a standard crossing of a parametrised
relative framed link.  Then one smooth family of diffeomorphisms of `W`, starting at the
identity and equal to the identity outside a compact set of interior points, carries the three
parametrisations to a standard crossing and its two standard smoothings over the open square of
half side `27/10` of a fibre chart; the two strands of the moved crossing are the bands of the
standard crossing at full width, the centre lines of the moved crossing over the square are
the two strands, and over the square the bands of the moved smoothings are flat in the
chart. -/
theorem exists_isCrossingGermOn_of_smoothings [T2Space F] {o : Manifold.Orientation I W}
    {p : W → F} (hp : IsFibred o p) (hpc : Continuous p)
    {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ) {np mp : ℕ}
    {bp : Fin np → ℝ × ℝ → W} {ap : Fin mp → ℝ × ℝ → W} (hbp : IsRelLinkParam I univ ξ bp ap)
    {x₁ x₂ : Fin np ⊕ Fin mp} {t₁ c₁ e₁ t₂ c₂ e₂ : ℝ} (hc₁ : c₁ ≠ 0) (hc₂ : c₂ ≠ 0)
    (he₁ : |e₁| = 1) (he₂ : |e₂| = 1)
    (hover : ∀ x ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₁ + c₁ * x ∈ coreDom (n := np) (m := mp) x₁ ∧
        Sum.elim bp ap x₁ (t₁ + c₁ * x, e₁ * s) = φ (overStrip (x, s)))
    (hunder : ∀ y ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      t₂ + c₂ * y ∈ coreDom (n := np) (m := mp) x₂ ∧
        Sum.elim bp ap x₂ (t₂ + c₂ * y, e₂ * s) = φ (underStrip (y, s)))
    (hinter : (bandSet bp ∪ arcSet ap) ∩ φ '' standardBall =
      φ '' (crossingTangle ∩ standardBall))
    {n0 m0 : ℕ} {b0 : Fin n0 → ℝ × ℝ → W} {a0 : Fin m0 → ℝ × ℝ → W}
    (hb0 : IsRelLinkParam I univ ξ b0 a0)
    (hcore0 : ∀ x, ((∃ i s, b0 i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ a0 j (s, 0) = x) ↔
      (((∃ i s, bp i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ ap j (s, 0) = x) ∧
        x ∉ φ '' standardBall) ∨ x ∈ φ '' (zeroArcs ∩ standardBall))
    (hloc0 : ∀ (x' : Fin n0 ⊕ Fin m0), ∀ s ∈ coreDom (n := n0) (m := m0) x',
      (∃ (x₀ : Fin np ⊕ Fin mp) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n0) (m := m0) x' →
          θ q.1 ∈ coreDom (n := np) (m := mp) x₀ ∧
            Sum.elim b0 a0 x' q = Sum.elim bp ap x₀ (θ q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          Sum.elim b0 a0 x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (hout0 : ∀ (x' : Fin n0 ⊕ Fin m0), ∀ s ∈ coreDom (n := n0) (m := m0) x',
      Sum.elim b0 a0 x' (s, 0) ∉ φ '' crossBox →
      ∃ (x₀ : Fin np ⊕ Fin mp) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := n0) (m := m0) x' →
          θ q.1 ∈ coreDom (n := np) (m := mp) x₀ ∧
            Sum.elim b0 a0 x' q = Sum.elim bp ap x₀ (θ q.1, e * q.2))
    (hout0' : ∀ (x₀ : Fin np ⊕ Fin mp), ∀ σ ∈ coreDom (n := np) (m := mp) x₀,
      Sum.elim bp ap x₀ (σ, 0) ∉ φ '' crossBox →
      ∃ (x' : Fin n0 ⊕ Fin m0) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ σ ∧
        deriv θ σ ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := np) (m := mp) x₀ →
          θ q.1 ∈ coreDom (n := n0) (m := m0) x' ∧
            Sum.elim bp ap x₀ q = Sum.elim b0 a0 x' (θ q.1, e * q.2))
    {ni mi : ℕ} {bi : Fin ni → ℝ × ℝ → W} {ai : Fin mi → ℝ × ℝ → W}
    (hbi : IsRelLinkParam I univ ξ bi ai)
    (hcorei : ∀ x, ((∃ i s, bi i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ ai j (s, 0) = x) ↔
      (((∃ i s, bp i (s, 0) = x) ∨ ∃ j s, 0 ≤ s ∧ s ≤ 1 ∧ ap j (s, 0) = x) ∧
        x ∉ φ '' standardBall) ∨ x ∈ φ '' (inftyArcs ∩ standardBall))
    (hloci : ∀ (x' : Fin ni ⊕ Fin mi), ∀ s ∈ coreDom (n := ni) (m := mi) x',
      (∃ (x₀ : Fin np ⊕ Fin mp) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := ni) (m := mi) x' →
          θ q.1 ∈ coreDom (n := np) (m := mp) x₀ ∧
            Sum.elim bi ai x' q = Sum.elim bp ap x₀ (θ q.1, e * q.2)) ∨
      ∃ (d d' : Fin 4) (θ : ℝ → ℝ) (e : ℝ), (d' = d + 1 ∨ d' = d + 3) ∧ |e| = 1 ∧
        ContDiffAt ℝ ∞ θ s ∧ deriv θ s ≠ 0 ∧
        smoothingStrip (axis d) (axis d') (θ s, 0) ∈ crossBox ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ),
          Sum.elim bi ai x' q = φ (smoothingStrip (axis d) (axis d') (θ q.1, e * q.2)))
    (houti : ∀ (x' : Fin ni ⊕ Fin mi), ∀ s ∈ coreDom (n := ni) (m := mi) x',
      Sum.elim bi ai x' (s, 0) ∉ φ '' crossBox →
      ∃ (x₀ : Fin np ⊕ Fin mp) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ s ∧
        deriv θ s ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((s, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := ni) (m := mi) x' →
          θ q.1 ∈ coreDom (n := np) (m := mp) x₀ ∧
            Sum.elim bi ai x' q = Sum.elim bp ap x₀ (θ q.1, e * q.2))
    (houti' : ∀ (x₀ : Fin np ⊕ Fin mp), ∀ σ ∈ coreDom (n := np) (m := mp) x₀,
      Sum.elim bp ap x₀ (σ, 0) ∉ φ '' crossBox →
      ∃ (x' : Fin ni ⊕ Fin mi) (θ : ℝ → ℝ) (e : ℝ), |e| = 1 ∧ ContDiffAt ℝ ∞ θ σ ∧
        deriv θ σ ≠ 0 ∧
        ∀ᶠ q in 𝓝 ((σ, 0) : ℝ × ℝ), q.1 ∈ coreDom (n := np) (m := mp) x₀ →
          θ q.1 ∈ coreDom (n := ni) (m := mi) x' ∧
            Sum.elim bp ap x₀ q = Sum.elim bi ai x' (θ q.1, e * q.2)) :
    ∃ (Ξ : ℝ → W ≃ₘ⟮I, I⟯ W) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → W) (K : Set W),
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
      IsCompact K ∧ (∀ x ∈ K, I.IsInteriorPoint x) ∧ (∀ u x, x ∉ K → Ξ u x = x) ∧
      IsCrossingGermOn o p e ψ (27 / 10)
        (relGerm (fun i q => Ξ 1 (bp i q)) fun j q => Ξ 1 (ap j q)) (relPer np mp) ∧
      IsSmoothingGermOn p e ψ (27 / 10) zeroArcs
        (relGerm (fun i q => Ξ 1 (bp i q)) fun j q => Ξ 1 (ap j q)) (relPer np mp)
        (relGerm (fun i q => Ξ 1 (b0 i q)) fun j q => Ξ 1 (a0 j q)) (relPer n0 m0) ∧
      IsSmoothingGermOn p e ψ (27 / 10) inftyArcs
        (relGerm (fun i q => Ξ 1 (bp i q)) fun j q => Ξ 1 (ap j q)) (relPer np mp)
        (relGerm (fun i q => Ξ 1 (bi i q)) fun j q => Ξ 1 (ai j q)) (relPer ni mi) ∧
      (∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
        t₁ + c₁ * x ∈ window (relPer np mp) (finSumFinEquiv x₁) ∧
          relGerm (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) (finSumFinEquiv x₁)
            (t₁ + c₁ * x, e₁ * r) = ψ (overStrip (x, r))) ∧
      (∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
        t₂ + c₂ * x ∈ window (relPer np mp) (finSumFinEquiv x₂) ∧
          relGerm (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) (finSumFinEquiv x₂)
            (t₂ + c₂ * x, e₂ * r) = ψ (underStrip (x, r))) ∧
      (∀ x, ∀ σ ∈ window (relPer np mp) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
        |q 1| < 27 / 10 →
        relGerm (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) x (σ, 0) = ψ q →
        (∃ t : ℝ, |t| ≤ 14 / 5 ∧
            SameParam (relPer np mp) x (finSumFinEquiv x₁) σ (t₁ + c₁ * t) ∧
            q = overStrip (t, 0)) ∨
          ∃ t : ℝ, |t| ≤ 14 / 5 ∧
            SameParam (relPer np mp) x (finSumFinEquiv x₂) σ (t₂ + c₂ * t) ∧
            q = underStrip (t, 0)) ∧
      (∀ x, ∀ σ ∈ window (relPer n0 m0) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
        |q 1| < 27 / 10 →
        relGerm (fun i q => Ξ 1 (b0 i q)) (fun j q => Ξ 1 (a0 j q)) x (σ, 0) = ψ q →
        ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧
          relGerm (fun i q => Ξ 1 (b0 i q)) (fun j q => Ξ 1 (a0 j q)) x r = ψ q') ∧
      ∀ x, ∀ σ ∈ window (relPer ni mi) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
        |q 1| < 27 / 10 →
        relGerm (fun i q => Ξ 1 (bi i q)) (fun j q => Ξ 1 (ai j q)) x (σ, 0) = ψ q →
        ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧
          relGerm (fun i q => Ξ 1 (bi i q)) (fun j q => Ξ 1 (ai j q)) x r = ψ q' := by
  obtain ⟨hφsm, hφpres, hφinj⟩ := hφ
  have hbij : ∀ x, Function.Bijective
      (mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) := by
    intro x
    obtain ⟨B, hB, -⟩ := hφpres x
    have hfun : ⇑(mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I φ x) = ⇑B :=
      funext fun v => (hB v).symm
    rw [hfun]
    exact B.bijective
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφpres 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  have hint : ∀ x, I.IsInteriorPoint (φ x) := fun x =>
    (hφsm.mdifferentiableAt (by simp)).isInteriorPoint_of_surjective_mfderiv (hbij x).2
      BoundarylessManifold.isInteriorPoint
  -- the position of the ball
  obtain ⟨Ξ, e, ψ, K, hΞ, hΞ0, hψ, hF1, hF2, hKc, hKi, hKout⟩ :=
    exists_diffeomorph_family_ball_position_of_arcs hp ⟨hφsm, hφpres, hφinj⟩
      (ι := (Fin np ⊕ Fin mp) ⊕ ((Fin n0 ⊕ Fin m0) ⊕ (Fin ni ⊕ Fin mi)))
      (c := Sum.elim (fun x s => Sum.elim bp ap x (s, 0))
        (Sum.elim (fun x s => Sum.elim b0 a0 x (s, 0)) fun x s => Sum.elim bi ai x (s, 0)))
      (by
        rintro (x | x | x)
        · exact hbp.contMDiffOn_core x
        · exact hb0.contMDiffOn_core x
        · exact hbi.contMDiffOn_core x)
      (by
        rintro (x | x | x)
        · exact hpc.comp_continuousOn (hbp.contMDiffOn_core x).continuousOn
        · exact hpc.comp_continuousOn (hb0.contMDiffOn_core x).continuousOn
        · exact hpc.comp_continuousOn (hbi.contMDiffOn_core x).continuousOn)
      (by
        rintro (x | x | x) s hs
        · exact hbp.isInteriorPoint_core x hs
        · exact hb0.isInteriorPoint_core x hs
        · exact hbi.isInteriorPoint_core x hs)
      (by
        rintro (x | x | x) s hs q hq hcq
        · rcases hbp.exists_strand_of_core_eq hφinj he₁ he₂ hover hunder hinter
            (mem_coreDom_of_mem_Icc x hs) hq hcq with ⟨t, -, rfl, -⟩ | ⟨t, -, rfl, -⟩
          · exact strip_flat_or_small (Or.inl rfl) t
          · exact strip_flat_or_small (Or.inr rfl) t
        · have h1 : φ q ∈ relCoreSet b0 a0 := by
            rw [← hcq]
            exact sumElim_mem_relCoreSet (mem_coreDom_of_mem_Icc x hs)
          rcases (hcore0 (φ q)).1 h1 with ⟨-, hnot⟩ | ⟨x', hx', hφx⟩
          · exact absurd ⟨q, hq, rfl⟩ hnot
          · left
            rw [← hφinj hx'.2 hq hφx]
            exact hx'.1.1
        · have h1 : φ q ∈ relCoreSet bi ai := by
            rw [← hcq]
            exact sumElim_mem_relCoreSet (mem_coreDom_of_mem_Icc x hs)
          rcases (hcorei (φ q)).1 h1 with ⟨-, hnot⟩ | ⟨x', hx', hφx⟩
          · exact absurd ⟨q, hq, rfl⟩ hnot
          · left
            rw [← hφinj hx'.2 hq hφx]
            exact hx'.1.1)
  -- the points of the centre lines over the square come from the cube
  have hF2p : ∀ x : Fin np ⊕ Fin mp, ∀ s ∈ coreDom (n := np) (m := mp) x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ 1 (Sum.elim bp ap x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim bp ap x (s, 0) = φ y := by
    intro x s hs q hq hq0 hq1
    obtain ⟨s', hs', heq⟩ := hbp.exists_mem_Icc_core_eq hs
    rw [← heq] at hq ⊢
    exact hF2 (Sum.inl x) s' hs' q hq hq0 hq1
  have hF20 : ∀ x : Fin n0 ⊕ Fin m0, ∀ s ∈ coreDom (n := n0) (m := m0) x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ 1 (Sum.elim b0 a0 x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim b0 a0 x (s, 0) = φ y := by
    intro x s hs q hq hq0 hq1
    obtain ⟨s', hs', heq⟩ := hb0.exists_mem_Icc_core_eq hs
    rw [← heq] at hq ⊢
    exact hF2 (Sum.inr (Sum.inl x)) s' hs' q hq hq0 hq1
  have hF2i : ∀ x : Fin ni ⊕ Fin mi, ∀ s ∈ coreDom (n := ni) (m := mi) x,
      ∀ q : EuclideanSpace ℝ (Fin 3), Ξ 1 (Sum.elim bi ai x (s, 0)) = ψ q → |q 0| < 27 / 10 →
        |q 1| < 27 / 10 → ∃ y : EuclideanSpace ℝ (Fin 3), (∀ k, |y k| ≤ 14 / 5) ∧
          Sum.elim bi ai x (s, 0) = φ y := by
    intro x s hs q hq hq0 hq1
    obtain ⟨s', hs', heq⟩ := hbi.exists_mem_Icc_core_eq hs
    rw [← heq] at hq ⊢
    exact hF2 (Sum.inr (Sum.inr x)) s' hs' q hq hq0 hq1
  have hcross : IsCrossingGermOn o p e ψ (27 / 10) (fun x q => Ξ 1 (relGerm bp ap x q))
      (relPer np mp) :=
    isCrossingGermOn_of_position hψ hbp hφinj hc₁ hc₂ he₁ he₂ hover hunder hinter (Ξ := Ξ 1)
      hF1 hF2p
  have hrel : ∀ {n m : ℕ} (b : Fin n → ℝ × ℝ → W) (a : Fin m → ℝ × ℝ → W),
      relGerm (fun i q => Ξ 1 (b i q)) (fun j q => Ξ 1 (a j q)) =
        fun x q => Ξ 1 (relGerm b a x q) :=
    fun b a => funext fun x => funext fun q => relGerm_comp_left (Ξ 1) b a x q
  refine ⟨Ξ, e, ψ, K, ?_⟩
  simp only [hrel]
  refine ⟨hΞ, hΞ0, hKc, hKi, hKout, hcross,
    isSmoothingGermOn_of_position hψ hφinj (fun q _ => hint q) hF1 hcross (Or.inl rfl) hb0
      hcore0 hloc0 hout0 hout0' hF20,
    isSmoothingGermOn_of_position hψ hφinj (fun q _ => hint q) hF1 hcross (Or.inr rfl) hbi
      hcorei hloci houti houti' hF2i,
    fun x hx r hr => ?_, fun x hx r hr => ?_, fun x σ hσ q hq0 hq1 hq =>
      exists_sameParam_of_position hψ hbp hφinj he₁ he₂ hover hunder hinter hF1 hF2p hσ hq0
        hq1 hq,
    fun x σ hσ q hq0 hq1 hq => ?_, fun x σ hσ q hq0 hq1 hq => ?_⟩
  · obtain ⟨hd, h1⟩ := hover x ⟨by linarith [hx.1], by linarith [hx.2]⟩ r hr
    refine ⟨by rwa [window_finSumFinEquiv], ?_⟩
    rw [relGerm_finSumFinEquiv, h1]
    exact hF1 _ (strip_mem_cube_of_le (Or.inl rfl) (abs_le.2 hx) (abs_le.2 hr))
  · obtain ⟨hd, h1⟩ := hunder x ⟨by linarith [hx.1], by linarith [hx.2]⟩ r hr
    refine ⟨by rwa [window_finSumFinEquiv], ?_⟩
    rw [relGerm_finSumFinEquiv, h1]
    exact hF1 _ (strip_mem_cube_of_le (Or.inr rfl) (abs_le.2 hx) (abs_le.2 hr))
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hσ
    rw [relGerm_finSumFinEquiv] at hq
    obtain ⟨-, σ', θ, ε, -, -, -, hflat, hcomp⟩ := exists_eventually_eq_of_position hψ hφinj
      (fun q _ => hint q) hF1 hcross (Or.inl rfl) hb0 hcore0 hloc0 hF20 hσ hq0 hq1 hq
    filter_upwards [hflat, hcomp] with r h1 h2
    exact ⟨_, h1, by rw [relGerm_finSumFinEquiv, h2]⟩
  · obtain ⟨x, rfl⟩ := finSumFinEquiv.surjective x
    rw [window_finSumFinEquiv] at hσ
    rw [relGerm_finSumFinEquiv] at hq
    obtain ⟨-, σ', θ, ε, -, -, -, hflat, hcomp⟩ := exists_eventually_eq_of_position hψ hφinj
      (fun q _ => hint q) hF1 hcross (Or.inr rfl) hbi hcorei hloci hF2i hσ hq0 hq1 hq
    filter_upwards [hflat, hcomp] with r h1 h2
    exact ⟨_, h1, by rw [relGerm_finSumFinEquiv, h2]⟩

/-! ### A collared relative skein triple in standard position -/

section Collared

variable [ChartedSpace (EuclideanHalfSpace 2) F] {o : Manifold.Orientation I W} {p : W → F}
  {s : F → W} {χ : Fin k → OpenPartialHomeomorph F (EuclideanHalfSpace 2)}

omit [TopologicalSpace W] [ChartedSpace H W] [IsManifold I ∞ W] [T2Space W]
  [ChartedSpace (EuclideanHalfSpace 2) F] in
/-- Rectangles each of whose two end zones is an end zone of a collared rectangle, run through
in the same direction or turned around, are collared of the same size. -/
theorem IsCollared.of_forall_ends {δ : ℝ} {m' : ℕ} {a' : Fin m' → ℝ × ℝ → W}
    (hcol : IsCollared s χ δ a)
    (hends : ∀ j' : Fin m',
      ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ, t) = a j (σ, t)) ∨
        ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (σ, t) = a j (1 - σ, -t)) ∧
      ((∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ, t) = a j (1 - σ, t)) ∨
        ∃ j, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1, a' j' (1 - σ, t) = a j (σ, -t))) :
    IsCollared s χ δ a' := by
  have hneg : ∀ {t : ℝ}, t ∈ Icc (-1 : ℝ) 1 → -t ∈ Icc (-1 : ℝ) 1 := fun ht =>
    ⟨by linarith [ht.2], by linarith [ht.1]⟩
  refine ⟨hcol.1, hcol.2.1, fun j' => ?_⟩
  obtain ⟨h0, h1⟩ := hends j'
  -- the end `σ = 0`
  have hzero : ∃ i, ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j' (σ, t) = collarBand s (χ i) (σ, -t) := by
    rcases h0 with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨i, _, hii⟩ := hcol.2.2 j
      exact ⟨i, fun σ hσ t ht => (hj σ hσ t ht).trans (hii σ hσ t ht).1⟩
    · obtain ⟨_, i', hii⟩ := hcol.2.2 j
      exact ⟨i', fun σ hσ t ht => (hj σ hσ t ht).trans (hii σ hσ (-t) (hneg ht)).2⟩
  -- the end `σ = 1`
  have hone : ∃ i', ∀ σ ∈ Icc 0 δ, ∀ t ∈ Icc (-1 : ℝ) 1,
      a' j' (1 - σ, t) = collarBand s (χ i') (σ, t) := by
    rcases h1 with ⟨j, hj⟩ | ⟨j, hj⟩
    · obtain ⟨_, i', hii⟩ := hcol.2.2 j
      exact ⟨i', fun σ hσ t ht => (hj σ hσ t ht).trans (hii σ hσ t ht).2⟩
    · obtain ⟨i, _, hii⟩ := hcol.2.2 j
      refine ⟨i, fun σ hσ t ht => (hj σ hσ t ht).trans ?_⟩
      have e := (hii σ hσ (-t) (hneg ht)).1
      rwa [neg_neg] at e
  obtain ⟨i, hi⟩ := hzero
  obtain ⟨i', hi'⟩ := hone
  exact ⟨i, i', fun σ hσ t ht => ⟨hi σ hσ t ht, hi' σ hσ t ht⟩⟩

/-- (L3) **A collared relative skein triple in standard position.**  Let `(bp, ap)` be a
collared parametrisation of a relative framed link which crosses in the oriented coordinate
ball `φ`, and let `L0`, `Li` be relative framed links which are its two smoothings there.  Then
`L0` and `Li` have collared parametrisations, and one smooth family of diffeomorphisms of `W`,
starting at the identity and fixing the points over a small zone of the charts of the framed
points, carries the three parametrisations to a standard crossing and its two standard
smoothings over the open square of half side `27/10` of a fibre chart whose closed square of
half side `14/5` lies off the zone.  The two strands of the moved crossing are the bands of the
standard crossing at full width, the centre lines of the moved crossing over the square are
the two strands, and over the square the bands of the moved smoothings are flat in the
chart. -/
theorem exists_isCrossingGermOn_of_crossing [T2Space F] (hp : IsSmoothlyFibred o p)
    (hps : IsSectioned I (𝓡∂ 2) p s) (hst : IsStandardEnds s ξ χ)
    (hξ : IsFramedPoints I univ ξ) {φ : EuclideanSpace ℝ (Fin 3) → W} (hφ : IsOrientedBall o φ)
    {np mp : ℕ} {bp : Fin np → ℝ × ℝ → W} {ap : Fin mp → ℝ × ℝ → W} {δ : ℝ}
    (hbp : IsRelLinkParam I univ ξ bp ap) (hcol : IsCollared s χ δ ap)
    (hover : IsCrossStrip bp φ overStrip ∨ IsArcCrossStrip ap φ overStrip)
    (hunder : IsCrossStrip bp φ underStrip ∨ IsArcCrossStrip ap φ underStrip)
    {L0 Li : Set W} (h0 : Directed.IsRelLink I univ ξ L0) (hi : Directed.IsRelLink I univ ξ Li)
    (hP : (bandSet bp ∪ arcSet ap) ∩ φ '' standardBall = φ '' (crossingTangle ∩ standardBall))
    (hP0 : L0 ∩ φ '' standardBall = φ '' (zeroSmoothing ∩ standardBall))
    (hPi : Li ∩ φ '' standardBall = φ '' (inftySmoothing ∩ standardBall))
    (hout0 : (bandSet bp ∪ arcSet ap) \ φ '' standardBall = L0 \ φ '' standardBall)
    (houti : (bandSet bp ∪ arcSet ap) \ φ '' standardBall = Li \ φ '' standardBall) :
    ∃ (Ξ : ℝ → W ≃ₘ⟮I, I⟯ W) (e : OpenPartialHomeomorph F (EuclideanSpace ℝ (Fin 2)))
      (ψ : EuclideanSpace ℝ (Fin 3) → W) (δ' : ℝ) (n0 m0 : ℕ) (b0 : Fin n0 → ℝ × ℝ → W)
      (a0 : Fin m0 → ℝ × ℝ → W) (ni mi : ℕ) (bi : Fin ni → ℝ × ℝ → W)
      (ai : Fin mi → ℝ × ℝ → W) (x₁ x₂ : Fin (np + mp)) (t₁ c₁ e₁ t₂ c₂ e₂ : ℝ),
      -- the family: from the identity, fixing the points over a zone
      ContMDiff (𝓘(ℝ, ℝ).prod I) I ∞ (fun z : ℝ × W => Ξ z.1 z.2) ∧ (∀ x, Ξ 0 x = x) ∧
      0 < δ' ∧ δ' ≤ δ ∧ (∀ u x, p x ∈ zone χ δ' → Ξ u x = x) ∧
      Disjoint (zone χ δ') (e.symm '' {v | |v 0| ≤ 14 / 5 ∧ |v 1| ≤ 14 / 5}) ∧
      -- the two smoothings, parametrised and collared
      IsRelLinkParam I univ ξ b0 a0 ∧ L0 = bandSet b0 ∪ arcSet a0 ∧ IsCollared s χ δ' a0 ∧
      IsRelLinkParam I univ ξ bi ai ∧ Li = bandSet bi ∪ arcSet ai ∧ IsCollared s χ δ' ai ∧
      -- the moved links are parametrised relative links
      IsRelLinkParam I univ ξ (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) ∧
      IsRelLinkParam I univ ξ (fun i q => Ξ 1 (b0 i q)) (fun j q => Ξ 1 (a0 j q)) ∧
      IsRelLinkParam I univ ξ (fun i q => Ξ 1 (bi i q)) (fun j q => Ξ 1 (ai j q)) ∧
      -- standard position over the open square of half side `27/10`
      IsCrossingGermOn o p e ψ (27 / 10)
        (relGerm (fun i q => Ξ 1 (bp i q)) fun j q => Ξ 1 (ap j q)) (relPer np mp) ∧
      IsSmoothingGermOn p e ψ (27 / 10) zeroArcs
        (relGerm (fun i q => Ξ 1 (bp i q)) fun j q => Ξ 1 (ap j q)) (relPer np mp)
        (relGerm (fun i q => Ξ 1 (b0 i q)) fun j q => Ξ 1 (a0 j q)) (relPer n0 m0) ∧
      IsSmoothingGermOn p e ψ (27 / 10) inftyArcs
        (relGerm (fun i q => Ξ 1 (bp i q)) fun j q => Ξ 1 (ap j q)) (relPer np mp)
        (relGerm (fun i q => Ξ 1 (bi i q)) fun j q => Ξ 1 (ai j q)) (relPer ni mi) ∧
      -- (E1) the two strands of the crossing, at full width
      c₁ ≠ 0 ∧ c₂ ≠ 0 ∧ |e₁| = 1 ∧ |e₂| = 1 ∧
      (∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
        t₁ + c₁ * x ∈ window (relPer np mp) x₁ ∧
          relGerm (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) x₁ (t₁ + c₁ * x, e₁ * r) =
            ψ (overStrip (x, r))) ∧
      (∀ x ∈ Icc (-(14 / 5) : ℝ) (14 / 5), ∀ r ∈ Icc (-1 : ℝ) 1,
        t₂ + c₂ * x ∈ window (relPer np mp) x₂ ∧
          relGerm (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) x₂ (t₂ + c₂ * x, e₂ * r) =
            ψ (underStrip (x, r))) ∧
      -- (E2) the centre lines of the crossing over the square are the two strands
      (∀ x, ∀ σ ∈ window (relPer np mp) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
        |q 1| < 27 / 10 →
        relGerm (fun i q => Ξ 1 (bp i q)) (fun j q => Ξ 1 (ap j q)) x (σ, 0) = ψ q →
        (∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer np mp) x x₁ σ (t₁ + c₁ * t) ∧
            q = overStrip (t, 0)) ∨
          ∃ t : ℝ, |t| ≤ 14 / 5 ∧ SameParam (relPer np mp) x x₂ σ (t₂ + c₂ * t) ∧
            q = underStrip (t, 0)) ∧
      -- (E3) over the square the bands of the smoothings are flat in the chart
      (∀ x, ∀ σ ∈ window (relPer n0 m0) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
        |q 1| < 27 / 10 →
        relGerm (fun i q => Ξ 1 (b0 i q)) (fun j q => Ξ 1 (a0 j q)) x (σ, 0) = ψ q →
        ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧
          relGerm (fun i q => Ξ 1 (b0 i q)) (fun j q => Ξ 1 (a0 j q)) x r = ψ q') ∧
      ∀ x, ∀ σ ∈ window (relPer ni mi) x, ∀ q : EuclideanSpace ℝ (Fin 3), |q 0| < 27 / 10 →
        |q 1| < 27 / 10 →
        relGerm (fun i q => Ξ 1 (bi i q)) (fun j q => Ξ 1 (ai j q)) x (σ, 0) = ψ q →
        ∀ᶠ r in 𝓝 ((σ, 0) : ℝ × ℝ), ∃ q' : EuclideanSpace ℝ (Fin 3), q' 2 = 0 ∧
          relGerm (fun i q => Ξ 1 (bi i q)) (fun j q => Ξ 1 (ai j q)) x r = ψ q' := by
  -- the strips, indexed by the sum
  obtain ⟨x₁, t₁, c₁, e₁, hc₁, he₁, hov⟩ := exists_sumElim_of_isCrossStrip hover
  obtain ⟨x₂, t₂, c₂, e₂, hc₂, he₂, hun⟩ := exists_sumElim_of_isCrossStrip hunder
  -- the ball lies in the interior
  have hfin : FiniteDimensional ℝ E := by
    obtain ⟨B, -, -⟩ := hφ.2.1 0
    have B' : EuclideanSpace ℝ (Fin 3) ≃ₗ[ℝ] E := B
    exact B'.finiteDimensional
  have hint : ∀ q, I.IsInteriorPoint (φ q) := fun q =>
    isInteriorPoint_of_preserves hφ.1 hφ.2.1 BoundarylessManifold.isInteriorPoint
  -- the same side is up on both strands
  have hside : (x₁ = x₂ ∨ (x₁.isRight ∧ x₂.isRight)) → c₁ * e₁ * (c₂ * e₂) < 0 :=
    hbp.mul_mul_mul_neg_of_crossing hξ hφ.1 hφ.2.2
      (fun q _ => by
        rw [regionBoundary_univ_eq_boundary]
        exact (I.isInteriorPoint_iff_not_isBoundaryPoint _).1 (hint q))
      hc₁ hc₂ he₁ he₂ hov hun hP h0 hi hP0 hPi hout0 houti
  -- a size of the collars for which they miss the ball
  have hball : IsCompact standardBall := isCompact_centredCube (r := 3) (by norm_num)
  obtain ⟨δB, hδB, hδBδ, hdisB⟩ := hst.exists_pos_disjoint_zone
    ((hball.image hφ.1.continuous).image hps.contMDiff_proj.continuous)
    (by
      rintro _ ⟨_, ⟨q, -, rfl⟩, rfl⟩
      exact hps.isInteriorPoint_proj (hint q)) hcol.1
  have hδB2 : δB < 1 / 2 := lt_of_le_of_lt hδBδ hcol.2.1
  have hends : ∀ j, ∀ σ ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (-1 : ℝ) 1, (σ ≤ δB ∨ 1 - δB ≤ σ) →
      ap j (σ, t) ∉ φ '' standardBall := by
    intro j σ hσ t ht hσδ hmem
    obtain ⟨i, i', hii⟩ := hcol.2.2 j
    have hz : p (ap j (σ, t)) ∈ zone χ δB := by
      rcases hσδ with h1 | h1
      · rw [(hii σ ⟨hσ.1, h1.trans hδBδ⟩ t ht).1]
        exact proj_collarBand_mem_zone hps.proj_section i hσ.1 h1
          (by rw [abs_neg]; exact abs_le.2 ht)
      · have e := (hii (1 - σ) ⟨by linarith [hσ.2], by linarith⟩ t ht).2
        rw [sub_sub_cancel] at e
        rw [e]
        exact proj_collarBand_mem_zone hps.proj_section i' (by linarith [hσ.2]) (by linarith)
          (abs_le.2 ht)
    exact Set.disjoint_left.1 hdisB hz (mem_image_of_mem p hmem)
  -- the two smoothings
  obtain ⟨n0, m0, b0, a0, hb0, hset0, hcore0, hloc0, hgerm0, hgerm0', hends0⟩ :=
    hbp.exists_isRelLinkParam_smoothing_of_zone hφ.1 hφ.2.2
      (fun q _ => injective_mfderiv_of_preserves hφ.2.1 q) (fun q _ => hint q) hc₁ hc₂ he₁ he₂
      hov hun hP hside hδB hδB2 hends (T := zeroSmoothing) (C := zeroArcs) (Or.inl ⟨rfl, rfl⟩)
  obtain ⟨ni, mi, bi, ai, hbi, hseti, hcorei, hloci, hgermi, hgermi', hendsi⟩ :=
    hbp.exists_isRelLinkParam_smoothing_of_zone hφ.1 hφ.2.2
      (fun q _ => injective_mfderiv_of_preserves hφ.2.1 q) (fun q _ => hint q) hc₁ hc₂ he₁ he₂
      hov hun hP hside hδB hδB2 hends (T := inftySmoothing) (C := inftyArcs)
      (Or.inr ⟨rfl, rfl⟩)
  have hL0 : L0 = bandSet b0 ∪ arcSet a0 := by
    rw [hset0, hout0, ← hP0]
    exact (Set.sdiff_union_inter _ _).symm
  have hLi : Li = bandSet bi ∪ arcSet ai := by
    rw [hseti, houti, ← hPi]
    exact (Set.sdiff_union_inter _ _).symm
  -- the position of the ball
  obtain ⟨Ξ, e, ψ, K, hΞ, hΞ0, hKc, hKi, hKout, hcross, hsm0, hsmi, hE1, hE1', hE2, hE30,
    hE3i⟩ := exists_isCrossingGermOn_of_smoothings hp.1 hps.contMDiff_proj.continuous hφ hbp hc₁
      hc₂ he₁ he₂ hov hun hP hb0 hcore0 hloc0 hgerm0 hgerm0' hbi hcorei hloci hgermi hgermi'
  -- a zone which the family fixes and which misses the square
  obtain ⟨δ₁, hδ₁, hδ₁B, hdis₁⟩ := hst.exists_pos_disjoint_zone
    (hKc.image hps.contMDiff_proj.continuous)
    (by
      rintro _ ⟨x, hx, rfl⟩
      exact hps.isInteriorPoint_proj (hKi x hx)) hδB
  obtain ⟨δ', hδ', hδ'₁, hdis'⟩ := hst.exists_pos_disjoint_zone_symm_image hps hcross.chart
    (isCompact_plane_closedBox (14 / 5)) hδ₁
  have hδ'B : δ' ≤ δB := hδ'₁.trans hδ₁B
  have hfix : ∀ u x, p x ∈ zone χ δ' → Ξ u x = x := fun u x hx =>
    hKout u x fun hxK =>
      Set.disjoint_left.1 hdis₁ (zone_mono χ hδ'₁ hx) (mem_image_of_mem p hxK)
  -- the collars of the smoothings
  have hcolB : IsCollared s χ δB ap := hcol.mono hδB hδBδ
  -- the diffeomorphisms fix the boundary
  have hfixK : ∀ x ∈ Kᶜ, Ξ 1 x = x := fun x hx => hKout 1 x hx
  have hbd : I.boundary W ⊆ Kᶜ := fun x hx hxK =>
    (I.isInteriorPoint_iff_not_isBoundaryPoint x).1 (hKi x hxK) hx
  exact ⟨Ξ, e, ψ, δ', n0, m0, b0, a0, ni, mi, bi, ai, finSumFinEquiv x₁, finSumFinEquiv x₂,
    t₁, c₁, e₁, t₂, c₂, e₂, hΞ, hΞ0, hδ', hδ'B.trans hδBδ, hfix, hdis', hb0, hL0,
    (hcolB.of_forall_ends hends0).mono hδ' hδ'B, hbi, hLi,
    (hcolB.of_forall_ends hendsi).mono hδ' hδ'B,
    hbp.comp_of_fixing (Ξ 1) hfixK (by simp) hbd, hb0.comp_of_fixing (Ξ 1) hfixK (by simp) hbd,
    hbi.comp_of_fixing (Ξ 1) hfixK (by simp) hbd, hcross, hsm0, hsmi, hc₁, hc₂, he₁, he₂, hE1,
    hE1', hE2, hE30, hE3i⟩

end Collared

end Skein.RelFibred
