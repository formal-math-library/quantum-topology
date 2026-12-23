/-
The cone metric of a developed space that is closed up by a tube.
-/
import Canon.Lemmas.RefinedNotions.DeformedVolume.ConeCore

/-!
# The cone metric of a deformed structure

Let the complement of a closed set `K` of a compact space be developed in hyperbolic space, so that
a deleted tube about `K` is developed as the deleted tube about the core of a deformed cusp.  The
charts of the development and of the model cone form an atlas of local isometries, so the space is a
cone manifold with singular locus `K`.

## Main result

* `RefinedNotions.exists_isConeManifold`
-/

open Set Metric Topology Filter Real ComplexConjugate
open Hyperbolic Hyperbolic.ConeModel

noncomputable section

namespace RefinedNotions

/-- Two charts of a space by local inverses of maps from developed spaces are locally isometric to
one another if the developed spaces are. -/
theorem exists_nhds_dist_chart_eq {E E' M C C' : Type*} [TopologicalSpace E] [TopologicalSpace E']
    [TopologicalSpace M] [MetricSpace C] [MetricSpace C'] {e : OpenPartialHomeomorph E M}
    {d : OpenPartialHomeomorph E C} {e' : OpenPartialHomeomorph E' M}
    {d' : OpenPartialHomeomorph E' C'} {x : M} (hx : x ∈ (e.symm.trans d).source)
    (hx' : x ∈ (e'.symm.trans d').source) {φ : E → E'} (hφ : ContinuousAt φ (e.symm x))
    (h0 : φ (e.symm x) = e'.symm x) {V : Set E} (hV : V ∈ 𝓝 (e.symm x))
    (h : ∀ v ∈ V, e' (φ v) = e v ∧ ∀ w ∈ V, dist (d' (φ v)) (d' (φ w)) = dist (d v) (d w)) :
    ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist (e.symm.trans d y) (e.symm.trans d z) =
      dist (e'.symm.trans d' y) (e'.symm.trans d' z) := by
  have h1 : φ ⁻¹' e'.source ∈ 𝓝 (e.symm x) :=
    hφ.preimage_mem_nhds (by rw [h0]; exact e'.open_source.mem_nhds (e'.map_target hx'.1))
  refine ⟨e.target ∩ e.symm ⁻¹' (V ∩ φ ⁻¹' e'.source), inter_mem (e.open_target.mem_nhds hx.1)
    ((e.continuousAt_symm hx.1).preimage_mem_nhds (inter_mem hV h1)), fun y hy z hz => ?_⟩
  have h2 : ∀ y ∈ e.target ∩ e.symm ⁻¹' (V ∩ φ ⁻¹' e'.source), e'.symm y = φ (e.symm y) :=
    fun y hy => by
      rw [← e'.left_inv hy.2.2, (h _ hy.2.1).1, e.right_inv hy.1]
  show _ = dist (d' (e'.symm y)) (d' (e'.symm z))
  rw [h2 y hy, h2 z hz]
  exact ((h _ hy.2.1).2 _ hz.2.1).symm

/-- The metric of an atlas of local isometries to two models. -/
theorem exists_metricSpace_of_two_models {M : Type*} [t : TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {ι₁ ι₂ : Type*} {C₁ C₂ : Type} [i₁ : MetricSpace C₁]
    [i₂ : MetricSpace C₂] (e₁ : ι₁ → OpenPartialHomeomorph M C₁)
    (e₂ : ι₂ → OpenPartialHomeomorph M C₂)
    (hcover : ∀ x, (∃ i, x ∈ (e₁ i).source) ∨ ∃ i, x ∈ (e₂ i).source)
    (h₁₁ : ∀ i j, ∀ x ∈ (e₁ i).source, x ∈ (e₁ j).source → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (e₁ i y) (e₁ i z) = dist (e₁ j y) (e₁ j z))
    (h₂₁ : ∀ i j, ∀ x ∈ (e₂ i).source, x ∈ (e₁ j).source → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (e₂ i y) (e₂ i z) = dist (e₁ j y) (e₁ j z))
    (h₂₂ : ∀ i j, ∀ x ∈ (e₂ i).source, x ∈ (e₂ j).source → ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U,
      dist (e₂ i y) (e₂ i z) = dist (e₂ j y) (e₂ j z))
    (hs₁ : ∀ c : C₁, ∃ r > 0, IsCompact (closedBall c r) ∧ HasSegments c r)
    (hs₂ : ∀ c : C₂, ∃ r > 0, IsCompact (closedBall c r) ∧ HasSegments c r) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = t ∧
      (∀ i, ∀ x ∈ (e₁ i).source, ∃ r > 0,
        (∀ y ∈ @ball M m.toPseudoMetricSpace x r, ∀ z ∈ @ball M m.toPseudoMetricSpace x r,
          dist (e₁ i y) (e₁ i z) = m.dist y z) ∧
        e₁ i '' @ball M m.toPseudoMetricSpace x r = ball (e₁ i x) r) ∧
      ∀ i, ∀ x ∈ (e₂ i).source, ∃ r > 0,
        (∀ y ∈ @ball M m.toPseudoMetricSpace x r, ∀ z ∈ @ball M m.toPseudoMetricSpace x r,
          dist (e₂ i y) (e₂ i z) = m.dist y z) ∧
        e₂ i '' @ball M m.toPseudoMetricSpace x r = ball (e₂ i x) r := by
  obtain ⟨m, h, h'⟩ := @exists_metricSpace_of_charts M _ _ _ _ (ι₁ ⊕ ι₂)
    (Sum.elim (fun _ => C₁) fun _ => C₂) (fun i => by cases i; exacts [i₁, i₂])
    (fun i => by cases i with | inl i => exact e₁ i | inr i => exact e₂ i)
    (fun x => (hcover x).elim (fun ⟨i, h⟩ => ⟨.inl i, h⟩) fun ⟨i, h⟩ => ⟨.inr i, h⟩)
    (by
      rintro (i | i) (j | j) x hi hj
      · exact h₁₁ i j x hi hj
      · obtain ⟨U, hU, h⟩ := h₂₁ j i x hj hi
        exact ⟨U, hU, fun y hy z hz => (h y hy z hz).symm⟩
      · exact h₂₁ i j x hi hj
      · exact h₂₂ i j x hi hj)
    (by
      rintro (i | i) c -
      exacts [hs₁ c, hs₂ c])
  exact ⟨m, h, fun i => h' (.inl i), fun i => h' (.inr i)⟩

/-- Polar coordinates near a point off the axis. -/
def polarLift (w₀ : ℂ) (v : ℂ × ℝ) : ℝ × ℝ × ℝ :=
  ((Complex.arg w₀ + Complex.arg (v.1 / w₀)) / (2 * π), v.2, 1 / ‖v.1‖)

/-- Polar coordinates are continuous near the point. -/
theorem continuousAt_polarLift {v : ℂ × ℝ} (hv : v.1 ≠ 0) : ContinuousAt (polarLift v.1) v := by
  have h1 : ContinuousAt (fun w : ℂ × ℝ => Complex.arg (w.1 / v.1)) v :=
    ContinuousAt.comp (g := Complex.arg) (Complex.continuousAt_arg (by simp [div_self hv]))
      (by fun_prop)
  have h2 : ContinuousAt (fun w : ℂ × ℝ => 1 / ‖w.1‖) v :=
    continuousAt_const.div (by fun_prop) (norm_ne_zero_iff.2 hv)
  unfold polarLift
  fun_prop

/-- Polar coordinates give back the point. -/
theorem exp_polarLift {w₀ : ℂ} (h₀ : w₀ ≠ 0) {v : ℂ × ℝ} (hv : v.1 ≠ 0) :
    Complex.exp ((2 * π * (polarLift w₀ v).1 : ℝ) * Complex.I) / (polarLift w₀ v).2.2 = v.1 := by
  have h1 := Complex.norm_mul_exp_arg_mul_I w₀
  have h2 := Complex.norm_mul_exp_arg_mul_I (v.1 / w₀)
  have h3 : (‖w₀‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h₀)
  have h4 : (‖v.1‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  have h5 : 2 * π * (polarLift w₀ v).1 = Complex.arg w₀ + Complex.arg (v.1 / w₀) :=
    mul_div_cancel₀ _ (by positivity)
  have h6 : v.1 = w₀ * (v.1 / w₀) := (mul_div_cancel₀ _ h₀).symm
  rw [norm_div, Complex.ofReal_div] at h2
  rw [h5, Complex.ofReal_add, add_mul, Complex.exp_add]
  generalize Complex.exp (Complex.arg w₀ * Complex.I) = E at h1 ⊢
  generalize Complex.exp (Complex.arg (v.1 / w₀) * Complex.I) = E' at h2 ⊢
  have h7 : v.1 = ‖w₀‖ * E * (‖v.1‖ / ‖w₀‖ * E') := by rw [h1, h2, ← h6]
  refine Eq.trans ?_ h7.symm
  show E * E' / ((1 / ‖v.1‖ : ℝ) : ℂ) = _
  push_cast
  field_simp

variable {α : ℝ} [hα : Fact (0 < α)]

/-- Going along the tube is an isometry of the model cone. -/
theorem dist_core_add {T : ℂ} (hT : T.im ≠ 0) (n : ℝ) (v v' : ℂ × ℝ) :
    dist (core α hT (v.1, v.2 + n)) (core α hT (v'.1, v'.2 + n)) =
      dist (core α hT v) (core α hT v') := by
  obtain ⟨u, hu⟩ : ∃ u, u = Complex.exp ((2 * π * (n * T.re) : ℝ) * Complex.I) := ⟨_, rfl⟩
  have hn : ‖u‖ = 1 := by rw [hu, Complex.norm_exp_ofReal_mul_I]
  have h1 : ∀ v : ℂ × ℝ, (core α hT (v.1, v.2 + n)).coords =
      ((core α hT v).coords.1 * u, (core α hT v).coords.2 + -α * n * T.im) := fun v => by
    refine Prod.ext ?_ (by show -α * (v.2 + n) * T.im = -α * v.2 * T.im + -α * n * T.im; ring)
    have h3 : Complex.exp ((2 * π * ((v.2 + n) * T.re) : ℝ) * Complex.I) =
        Complex.exp ((2 * π * (v.2 * T.re) : ℝ) * Complex.I) * u := by
      rw [hu, ← Complex.exp_add, ← add_mul, ← Complex.ofReal_add]
      ring_nf
    exact (congrArg (radial _ v.1 * ·) h3).trans (mul_assoc _ _ _).symm
  have h2 : u * conj u = 1 := by simp [Complex.mul_conj, Complex.normSq_eq_norm_sq, hn]
  rw [ConeSpace.dist_eq, ConeSpace.dist_eq, h1, h1]
  simp only [rawDist, coshDist, angle, norm_mul, hn, mul_one, map_mul, add_sub_add_right_eq_sub,
    mul_mul_mul_comm _ u, h2]

/-- **The cone metric of a deformed structure.**  The complement of `K` is developed by `D` on a
cover `q`, about `K` there is a tube `f`, and near `K` the development is that of the model cone. -/
theorem exists_isConeManifold {M : Type*} [t : TopologicalSpace M] [CompactSpace M]
    [ConnectedSpace M] [T2Space M] {K : Set M} (hα' : α < 2 * π) {E : Type*} [TopologicalSpace E]
    {q : E → M} (hq : IsLocalHomeomorph q) (hqK : range q = Kᶜ)
    {D : E → Hyperbolic.UpperHalfSpace} (hD : IsLocalHomeomorph D)
    (hdeck : ∀ p p', q p = q p' → ∃ φ : E → E, Continuous φ ∧ φ p = p' ∧ ∀ a, q (φ a) = q a ∧
      ∀ b, dist (D (φ a)) (D (φ b)) = dist (D a) (D b))
    {f : Circle × ℂ → M} (hf : IsOpenEmbedding f) (hfK : ∀ v, f v ∈ K ↔ v.2 = 0)
    (hK : K ⊆ range f) {T : ℂ} (hT : T.im ≠ 0) {t₀ : ℝ} (ht₀ : 0 < t₀) {P : ℝ × ℝ × ℝ → E}
    (hP : ∀ v, t₀ < v.2.2 → ContinuousAt P v ∧ q (P v) = f (Circle.exp (2 * π * v.2.1),
      Complex.exp ((2 * π * v.1 : ℝ) * Complex.I) / v.2.2))
    (hcore : ∀ v, t₀ < v.2.2 → ∃ U ∈ 𝓝 v, ∀ a ∈ U, ∀ b ∈ U,
      dist (core α hT (Complex.exp ((2 * π * a.1 : ℝ) * Complex.I) / a.2.2, a.2.1))
          (core α hT (Complex.exp ((2 * π * b.1 : ℝ) * Complex.I) / b.2.2, b.2.1)) =
        dist (D (P a)) (D (P b))) :
    ∃ m : MetricSpace M, m.toUniformSpace.toTopologicalSpace = t ∧
      @IsConeManifold M m K fun _ => α := by
  -- the universal cover of the tube
  let G : ℂ × ℝ → M := fun v => f (Circle.exp (2 * π * v.2), v.1)
  have hG : IsLocalHomeomorph G := by
    have h1 : IsLocalHomeomorph (Prod.map Circle.exp (id : ℂ → ℂ)) := fun v => by
      obtain ⟨e, he, h⟩ := isLocalHomeomorph_circleExp v.1
      exact ⟨e.prod (OpenPartialHomeomorph.refl ℂ), ⟨he, mem_univ _⟩, by rw [h]; rfl⟩
    exact hf.isLocalHomeomorph.comp (h1.comp ((Homeomorph.prodComm ℂ ℝ).trans
      ((Homeomorph.mulLeft₀ (2 * π) (by positivity)).prodCongr
        (Homeomorph.refl ℂ))).isLocalHomeomorph)
  choose e he heq using hq
  choose d hd hdD using hD
  choose g hg hgG using hG
  let B : Set (ℂ × ℝ) := {v | ‖v.1‖ < 1 / t₀}
  have hB : IsOpen B := isOpen_lt (by fun_prop) continuous_const
  let c : OpenPartialHomeomorph (ℂ × ℝ) (ConeSpace α) :=
    (core α hT).toOpenPartialHomeomorph.restrOpen B hB
  -- points in the charts
  have he' : ∀ {p x}, x ∈ ((e p).symm.trans (d p)).source → q ((e p).symm x) = x := fun {p x} hx =>
    (congrFun (heq p) _).trans ((e p).right_inv hx.1)
  have hg' : ∀ {v x}, x ∈ ((g v).symm.trans c).source →
      G ((g v).symm x) = x ∧ (g v).symm x ∈ B := fun {v x} hx =>
    ⟨(congrFun (hgG v) _).trans ((g v).right_inv hx.1), hx.2.2⟩
  have hep : ∀ p, q p ∈ ((e p).symm.trans (d p)).source := fun p => by
    rw [congrFun (heq p) p]
    exact ⟨(e p).map_source (he p), by
      show (e p).symm (e p p) ∈ (d p).source
      rw [(e p).left_inv (he p)]
      exact hd p⟩
  have hgv : ∀ v ∈ B, G v ∈ ((g v).symm.trans c).source := fun v hv => by
    rw [congrFun (hgG v) v]
    exact ⟨(g v).map_source (hg v), by
      show (g v).symm (g v v) ∈ c.source
      rw [(g v).left_inv (hg v)]
      exact ⟨trivial, hv⟩⟩
  have hKv : ∀ x ∈ K, ∃ v ∈ B, G v = x := fun x hx => by
    obtain ⟨⟨z, w⟩, rfl⟩ := hK hx
    obtain rfl : w = 0 := (hfK _).1 hx
    obtain ⟨θ, rfl⟩ := Circle.exp_surjective z
    exact ⟨(0, θ / (2 * π)), by simp [B, ht₀], by
      simp only [G]
      rw [mul_div_cancel₀ _ (by positivity)]⟩
  have h11 : ∀ p p', ∀ x ∈ ((e p).symm.trans (d p)).source, x ∈ ((e p').symm.trans (d p')).source →
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist ((e p).symm.trans (d p) y) ((e p).symm.trans (d p) z) =
        dist ((e p').symm.trans (d p') y) ((e p').symm.trans (d p') z) := fun p p' x hx hx' => by
    obtain ⟨φ, hφ, h0, h⟩ := hdeck _ _ ((he' hx).trans (he' hx').symm)
    refine exists_nhds_dist_chart_eq hx hx' hφ.continuousAt h0 univ_mem fun v _ =>
      ⟨?_, fun w _ => ?_⟩
    · rw [← heq, ← heq, (h v).1]
    · rw [← hdD, ← hdD, (h v).2]
  have h22 : ∀ v v', ∀ x ∈ ((g v).symm.trans c).source, x ∈ ((g v').symm.trans c).source →
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist ((g v).symm.trans c y) ((g v).symm.trans c z) =
        dist ((g v').symm.trans c y) ((g v').symm.trans c z) := fun v v' x hx hx' => by
    have h := hf.injective ((hg' hx).1.trans (hg' hx').1.symm)
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h).symm
    have h0 : ((g v).symm x).2 + n = ((g v').symm x).2 := by
      have : 2 * π ≠ 0 := by positivity
      refine mul_left_cancel₀ this ?_
      rw [hn]
      ring
    refine exists_nhds_dist_chart_eq (φ := fun w => (w.1, w.2 + n)) hx hx' (by fun_prop)
      (Prod.ext (congrArg Prod.snd h) h0) univ_mem fun w _ =>
        ⟨?_, fun w' _ => dist_core_add hT n w w'⟩
    rw [← hgG, ← hgG]
    exact congrArg (fun z => f (z, w.1)) (Circle.exp_eq_exp.2 ⟨n, by ring⟩)
  have h21 : ∀ v p, ∀ x ∈ ((g v).symm.trans c).source, x ∈ ((e p).symm.trans (d p)).source →
      ∃ U ∈ 𝓝 x, ∀ y ∈ U, ∀ z ∈ U, dist ((g v).symm.trans c y) ((g v).symm.trans c z) =
        dist ((e p).symm.trans (d p) y) ((e p).symm.trans (d p) z) := fun v p x hx hx' => by
    obtain ⟨ha, haB⟩ := hg' hx
    set a := (g v).symm x
    have ha0 : a.1 ≠ 0 := fun h0 => by
      have h1 : x ∈ K := ha ▸ (hfK _).2 h0
      exact hqK.le ⟨_, he' hx'⟩ h1
    have hlift : ∀ w ∈ B, w.1 ≠ 0 → t₀ < (polarLift a.1 w).2.2 := fun w hw hw0 =>
      (lt_one_div (norm_pos_iff.2 hw0) ht₀).1 hw
    have hqP : ∀ w ∈ B, w.1 ≠ 0 → q (P (polarLift a.1 w)) = G w := fun w hw hw0 => by
      rw [(hP _ (hlift w hw hw0)).2, exp_polarLift ha0 hw0]
      rfl
    obtain ⟨ψ, hψ, h0, h⟩ := hdeck _ _ ((hqP a haB ha0).trans (ha.trans (he' hx').symm))
    obtain ⟨U, hU, hUd⟩ := hcore _ (hlift a haB ha0)
    have hc := continuousAt_polarLift ha0
    refine exists_nhds_dist_chart_eq (φ := fun w => ψ (P (polarLift a.1 w))) hx hx'
      (hψ.continuousAt.comp ((hP _ (hlift a haB ha0)).1.comp hc)) h0
      (inter_mem (inter_mem (hB.mem_nhds haB) (hc.preimage_mem_nhds hU))
        ((isOpen_ne_fun continuous_fst continuous_const).mem_nhds ha0)) fun w hw =>
        ⟨?_, fun w' hw' => ?_⟩
    · rw [← heq, ← hgG, (h _).1, hqP w hw.1.1 hw.2]
    · rw [← hdD, (h _).2, ← hUd _ hw.1.2 _ hw'.1.2, exp_polarLift ha0 hw.2, exp_polarLift ha0 hw'.2]
      rfl
  obtain ⟨m, rfl, h1, h2⟩ := exists_metricSpace_of_two_models (fun p => (e p).symm.trans (d p))
    (fun v => (g v).symm.trans c) (fun x => by
      by_cases hx : x ∈ K
      · obtain ⟨v, hv, rfl⟩ := hKv x hx
        exact .inr ⟨v, hgv v hv⟩
      · obtain ⟨p, rfl⟩ := hqK.ge hx
        exact .inl ⟨p, hep p⟩) h11 h21 h22
    (fun c => ⟨1, one_pos, isCompact_closedBall _ _, hasSegments_upperHalfSpace c 1⟩)
    fun c => ⟨1, one_pos, isCompact_closedBall _ _, hasSegments_cone hα' c 1⟩
  refine ⟨m, rfl, fun y hy => ?_, fun y hy => ⟨hα.out, ?_⟩⟩
  · obtain ⟨p, rfl⟩ := hqK.ge hy
    obtain ⟨r, hr, h, h'⟩ := h1 p _ (hep p)
    exact ⟨r, hr, _, h, h'⟩
  · obtain ⟨v, hv, rfl⟩ := hKv y hy
    obtain ⟨r, hr, h, h'⟩ := h2 v _ (hgv v hv)
    obtain ⟨ρ, hρ, hsrc⟩ := Metric.mem_nhds_iff.1
      (((g v).symm.trans c).open_source.mem_nhds (hgv v hv))
    refine ⟨min r ρ, lt_min hr hρ, fun x => ((g v).symm.trans c x).coords, fun x hx => ?_,
      fun x hx x' hx' => h x (ball_subset_ball (min_le_left _ _) hx) x'
        (ball_subset_ball (min_le_left _ _) hx'), ?_⟩
    · exact (core_mem_axis_iff hT _).trans ((hfK _).symm.trans (Iff.of_eq (congrArg (· ∈ K)
        (hg' (hsrc (ball_subset_ball (min_le_right _ _) hx))).1)))
    · have hy' := mem_ball_self (x := G v) hr
      refine Subset.antisymm ?_ fun b hb => ?_
      · rintro _ ⟨x, hx, rfl⟩
        exact (h _ hy' x (ball_subset_ball (min_le_left _ _) hx)).trans_lt (mem_ball'.1 hx)
      · obtain ⟨x, hx, hxb⟩ := h'.ge (show ConeSpace.ofCoords α b ∈ ball _ r from
          mem_ball'.2 (lt_of_lt_of_le hb (min_le_left _ _)))
        refine ⟨x, mem_ball'.2 ((h _ hy' x hx).symm.trans_lt ?_), congrArg ConeSpace.coords hxb⟩
        rw [hxb]
        exact hb

end RefinedNotions
