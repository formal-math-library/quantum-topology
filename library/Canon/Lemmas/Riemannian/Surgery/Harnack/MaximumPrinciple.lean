/-
The Harnack tensor of a Ricci flow stays nonnegative.
-/
import Canon.Lemmas.Riemannian.Coordinate.Frame
import Canon.Lemmas.Riemannian.Coordinate.OperatorRules
import Canon.Lemmas.Riemannian.Surgery.Harnack.Positivity

/-!
# The maximum principle for the Harnack tensor

* `Riemannian.Global.HarnackBounds`: a time, a function tending to infinity with upper supports of
  bounded derivatives, and bounds on the Harnack tensor.
* `Riemannian.Global.isNonnegOperator_harnack`: if the curvature operator is nonnegative at the
  first time, the Harnack tensor is nonnegative at all times.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter TensorCalc
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

namespace Riemannian

namespace Global

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  {g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}

/-- What the maximum principle needs of a flow on `[0, T]`: continuous functions `φ t ≥ 1` tending
to infinity, changing at most exponentially in time, that have at each point of positive time upper
supports `ψ` with `Δψ ≤ K φ` and `|dψ| ≤ K φ`, and the bound `K` on the Harnack tensor and on
`t² |Ric|² + t R + n / 4`. -/
structure HarnackBounds (g : ℝ → Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞
    (EuclideanSpace ℝ (Fin n)) (fun x : M => TangentSpace (𝓡 n) x)) (T : ℝ) (φ : ℝ → M → ℝ)
    (K : ℝ) : Prop where
  flow : IsRicciFlowOn g (Icc 0 T)
  nonneg_bound : 0 ≤ K
  one_le : ∀ t ∈ Icc 0 T, ∀ x, 1 ≤ φ t x
  continuous : ∀ t ∈ Icc 0 T, Continuous (φ t)
  le_exp_mul : ∀ s ∈ Icc 0 T, ∀ t ∈ Icc 0 T, ∀ x, φ s x ≤ Real.exp (K * |t - s|) * φ t x
  isCompact_sublevel : ∀ C, IsCompact {x | φ 0 x ≤ C}
  support : ∀ t ∈ Ioc 0 T, ∀ x, ∃ (V : Set (EuclideanSpace ℝ (Fin n)))
    (ψ : EuclideanSpace ℝ (Fin n) → ℝ), IsOpen V ∧ chartPt x ∈ V ∧
      V ⊆ (chartAt (EuclideanSpace ℝ (Fin n)) x).target ∧ ContDiffOn ℝ ∞ ψ V ∧
      ψ (chartPt x) = φ t x ∧
      (∀ z ∈ V, φ t ((chartAt (EuclideanSpace ℝ (Fin n)) x).symm z) ≤ ψ z) ∧
      Coord.lap (chartG (g t) x) ψ (chartPt x) ≤ K * φ t x ∧
      Coord.gradInner (chartG (g t) x) ψ ψ (chartPt x) ≤ (K * φ t x) ^ 2
  shear_le : ∀ t ∈ Ioc 0 T, ∀ x, Coord.shearNormSq (chartG (g t) x) t (chartPt x) ≤ K
  lower : ∀ t ∈ Ioc 0 T, ∀ x, IsNonnegOperator (harnackAdd g (Icc 0 T) K t x)
  upper : ∀ t ∈ Ioc 0 T, ∀ x, IsNonnegOperator fun b c p q =>
    -harnackAdd g (Icc 0 T) (-K) t x b c p q

theorem harnackAdd_add (I : Set ℝ) (r r' t : ℝ) (x : M) (b c p q : Option (Fin n)) :
    harnackAdd g I (r + r') t x b c p q = harnackAdd g I r t x b c p q + r' *
      wedge (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
        (Coord.spaceTimeForm (chartG (g t) x) (chartPt x)) b c p q := by
  simp only [harnackAdd, Coord.harnackAdd]
  ring

/-- A larger multiple of `k ∧ k` makes a nonnegative tensor positive. -/
theorem isPosOperator_harnackAdd_of_lt {I : Set ℝ} {r r' t : ℝ} {x : M} (h : r < r')
    (hr : IsNonnegOperator (harnackAdd g I r t x)) : IsPosOperator (harnackAdd g I r' t x) := by
  have hw := Coord.isPosOperator_wedge_spaceTimeForm
    (isMetricOn_chartG (g t) x) (chartPt_mem x)
  have e : harnackAdd g I r' t x = fun b c p q => harnackAdd g I r t x b c p q + (r' - r) *
      wedge (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
        (Coord.spaceTimeForm (chartG (g t) x) (chartPt x)) b c p q := by
    funext b c p q
    rw [← harnackAdd_add, add_sub_cancel]
  rw [e]
  refine ⟨hr.toIsOperator.add (hw.toIsOperator.smul _), fun U hU hne => ?_⟩
  rw [quadForm_add, quadForm_smul]
  linarith [hr.nonneg U hU, mul_pos (sub_pos.2 h) (hw.pos U hU hne)]

variable {T K : ℝ} {φ : ℝ → M → ℝ}

/-- The functions are continuous in time and point together. -/
theorem HarnackBounds.continuousOn (h : HarnackBounds g T φ K) :
    ContinuousOn (fun z : ℝ × M => φ z.1 z.2) (Icc 0 T ×ˢ univ) := by
  rintro ⟨t, x⟩ ⟨ht, -⟩
  have hz : Tendsto (fun z : ℝ × M => Real.exp (K * |t - z.1|)) (𝓝[Icc 0 T ×ˢ univ] (t, x))
      (𝓝 1) := by
    have h1 : Tendsto (fun z : ℝ × M => Real.exp (K * |t - z.1|)) (𝓝 (t, x))
        (𝓝 (Real.exp (K * |t - t|))) :=
      (((continuous_abs.comp (continuous_const.sub continuous_fst)).const_mul K).rexp).tendsto _
    simpa using h1.mono_left nhdsWithin_le_nhds
  have hφ : Tendsto (fun z : ℝ × M => φ t z.2) (𝓝[Icc 0 T ×ˢ univ] (t, x)) (𝓝 (φ t x)) :=
    ((h.continuous t ht).comp continuous_snd).continuousAt.mono_left nhdsWithin_le_nhds
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le'
    (g := fun z : ℝ × M => φ t z.2 / Real.exp (K * |t - z.1|))
    (h := fun z : ℝ × M => Real.exp (K * |t - z.1|) * φ t z.2)
    (by simpa [Pi.div_def] using hφ.div hz one_ne_zero) (by simpa using hz.mul hφ) ?_ ?_
  · filter_upwards [self_mem_nhdsWithin] with z hz
    rw [div_le_iff₀ (Real.exp_pos _), abs_sub_comm, mul_comm]
    exact h.le_exp_mul t ht z.1 hz.1 z.2
  · filter_upwards [self_mem_nhdsWithin] with z hz
    exact h.le_exp_mul z.1 hz.1 t ht z.2

/-- At a time when the tensor `S + μ (k ∧ k)` is nonnegative and degenerate `μ` is at most `K`. -/
theorem HarnackBounds.le_of_not_pos (h : HarnackBounds g T φ K) {t : ℝ} (ht : t ∈ Ioc 0 T) {x : M}
    {r : ℝ} (hr : ¬IsPosOperator (harnackAdd g (Icc 0 T) r t x)) : r ≤ K :=
  le_of_not_gt fun hlt => hr (isPosOperator_harnackAdd_of_lt hlt (h.lower t ht x))

/-- **The maximum principle for the Harnack tensor.** -/
theorem isNonnegOperator_harnack (h : HarnackBounds g T φ K)
    (h0 : ∀ x, IsNonnegOperator (harnackAdd g (Icc 0 T) 0 0 x)) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    IsNonnegOperator (harnackAdd g (Icc 0 T) 0 t x) := by
  set I := Icc (0 : ℝ) T
  set B : ℝ := 2 * K + 8 * n * K + 4 * K + 4 * (K * √K) + 1
  have hK := h.nonneg_bound
  have hB : 0 ≤ B := by positivity
  -- it is enough to show that the perturbed tensor is positive
  suffices main : ∀ ε > 0, ∀ s ∈ I, ∀ y : M,
      IsPosOperator (harnackAdd g I (ε * (Real.exp (B * s) * φ s y)) s y) by
    refine ⟨?_, fun U hU => ?_⟩
    · exact Coord.isOperator_harnackAdd (h.flow.isFlowOn_chart (chart_mem_atlas _ x))
        h.flow.ordConnected h.flow.nontrivial ht (chartPt_mem x) 0
    · refine le_of_forall_pos_le_add fun δ hδ => ?_
      set W := quadForm (wedge (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
        (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))) U
      set c := Real.exp (B * t) * φ t x
      have hε : 0 < δ / (|c * W| + 1) := by positivity
      have h1 := (main _ hε t ht x).isNonnegOperator.nonneg U hU
      have e : harnackAdd g I (δ / (|c * W| + 1) * c) t x = fun b c' p q =>
          harnackAdd g I 0 t x b c' p q + δ / (|c * W| + 1) * c *
            wedge (Coord.spaceTimeForm (chartG (g t) x) (chartPt x))
              (Coord.spaceTimeForm (chartG (g t) x) (chartPt x)) b c' p q := by
        funext b c' p q
        rw [← harnackAdd_add, zero_add]
      rw [e, quadForm_add, quadForm_smul] at h1
      have h2 : δ / (|c * W| + 1) * c * W ≤ δ := by
        rw [mul_assoc, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
        nlinarith [le_abs_self (c * W)]
      linarith
  intro ε hε
  set μ : ℝ → M → ℝ := fun s y => ε * (Real.exp (B * s) * φ s y)
  have hμpos : ∀ s ∈ I, ∀ y, 0 < μ s y := fun s hs y =>
    mul_pos hε (mul_pos (Real.exp_pos _) (zero_lt_one.trans_le (h.one_le s hs y)))
  let Bad : Set (ℝ × M) := {z | z.1 ∈ I ∧ ¬IsPosOperator (harnackAdd g I (μ z.1 z.2) z.1 z.2)}
  by_contra hcon
  push Not at hcon
  obtain ⟨s₁, hs₁, y₁, hy₁⟩ := hcon
  have hzero : ∀ y, IsPosOperator (harnackAdd g I (μ 0 y) 0 y) := fun y =>
    isPosOperator_harnackAdd_of_lt (hμpos 0 (left_mem_Icc.2 (hs₁.1.trans hs₁.2)) y) (h0 y)
  -- the chart expression
  have hchart : ∀ y : M, ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M, ∀ s ∈ I, y ∈ e.source →
      ((IsPosOperator (harnackAdd g I (μ s y) s y) ↔ IsPosOperator
          (Coord.harnackAdd (fun s => chartMetric (g s).inner e) I (μ s y) s (e y))) ∧
        (IsNonnegOperator (harnackAdd g I (μ s y) s y) ↔ IsNonnegOperator
          (Coord.harnackAdd (fun s => chartMetric (g s).inner e) I (μ s y) s (e y)))) :=
    fun y e he s hs hy => isPosOperator_harnackAdd_iff h.flow he hy hs
  have hμs : ∀ e ∈ atlas (EuclideanSpace ℝ (Fin n)) M,
      ContinuousOn (fun z : ℝ × EuclideanSpace ℝ (Fin n) => μ z.1 (e.symm z.2))
        (I ×ˢ e.target) := fun e _ => by
    refine continuousOn_const.mul ((by fun_prop :
      Continuous fun z : ℝ × EuclideanSpace ℝ (Fin n) => Real.exp (B * z.1)).continuousOn.mul ?_)
    exact h.continuousOn.comp (f := fun z : ℝ × EuclideanSpace ℝ (Fin n) => (z.1, e.symm z.2))
      (continuousOn_fst.prodMk (e.continuousOn_symm.comp continuousOn_snd fun z hz => hz.2))
      fun z hz => ⟨hz.1, mem_univ _⟩
  have hclosed : IsClosed Bad := by
    refine isClosed_iff_frequently.2 fun z hz => ?_
    have hzI : z.1 ∈ I := isClosed_Icc.mem_of_frequently_of_tendsto
      (hz.mono fun w hw => hw.1) continuousAt_fst
    refine ⟨hzI, fun hp => hz ?_⟩
    obtain ⟨s, y⟩ := z
    set e := chartAt (EuclideanSpace ℝ (Fin n)) y
    have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ y
    have hye : y ∈ e.source := mem_chart_source _ y
    have hG := h.flow.isFlowOn_chart he
    let F : ℝ × EuclideanSpace ℝ (Fin n) → _ := fun w =>
      Coord.harnackAdd (fun s => chartMetric (g s).inner e) I (μ w.1 (e.symm w.2)) w.1 w.2
    have hFy : IsPosOperator (F (s, e y)) := by
      simp only [F, e.left_inv hye]
      exact (hchart y e he s hzI hye).1.1 hp
    have hev := eventually_isPosOperator (S := I ×ˢ e.target) (F := F)
      (Coord.continuousOn_harnackAdd hG h.flow.ordConnected h.flow.nontrivial
        (μ := fun u z => μ u (e.symm z))
        (hμs e he))
      (fun w hw => Coord.isOperator_harnackAdd hG h.flow.ordConnected h.flow.nontrivial hw.1 hw.2 _)
      ⟨hzI, e.map_source hye⟩ hFy
    rw [eventually_nhdsWithin_iff] at hev
    have hmap : Tendsto (fun w : ℝ × M => (w.1, e w.2)) (𝓝 (s, y)) (𝓝 (s, e y)) :=
      continuousAt_fst.prodMk_nhds ((e.continuousAt hye).comp continuousAt_snd)
    filter_upwards [hmap.eventually hev,
      continuousAt_snd.preimage_mem_nhds (x := ((s, y) : ℝ × M)) (e.open_source.mem_nhds hye)]
      with w hw hwe hbad
    have h1 := hw ⟨hbad.1, e.map_source hwe⟩
    simp only [F, e.left_inv hwe] at h1
    exact hbad.2 ((hchart w.2 e he w.1 hbad.1 hwe).1.2 h1)
  have hsub : Bad ⊆ I ×ˢ {y | φ 0 y ≤ Real.exp (K * T) * (K / ε)} := fun z hz => by
    refine ⟨hz.1, ?_⟩
    have hz0 : 0 < z.1 := lt_of_le_of_ne hz.1.1 fun he => hz.2 (he ▸ hzero z.2)
    have h1 := h.le_of_not_pos ⟨hz0, hz.1.2⟩ hz.2
    have hφ0 : 0 ≤ φ z.1 z.2 := zero_le_one.trans (h.one_le _ hz.1 _)
    have h2 : ε * φ z.1 z.2 ≤ μ z.1 z.2 := mul_le_mul_of_nonneg_left (le_mul_of_one_le_left
      hφ0 (Real.one_le_exp (mul_nonneg hB hz.1.1))) hε.le
    refine (h.le_exp_mul 0 ⟨le_rfl, hz.1.1.trans hz.1.2⟩ z.1 hz.1 z.2).trans
      (mul_le_mul (Real.exp_le_exp.2 ?_) ?_ hφ0 (Real.exp_pos _).le)
    · rw [sub_zero, abs_of_nonneg hz.1.1]
      exact mul_le_mul_of_nonneg_left hz.1.2 hK
    · rw [le_div_iff₀ hε]
      linarith
  have hcompact : IsCompact Bad :=
    (isCompact_Icc.prod (h.isCompact_sublevel _)).of_isClosed_subset hclosed hsub
  obtain ⟨⟨t₀, x₀⟩, ⟨ht₀, hbad⟩, hmin⟩ :=
    hcompact.exists_isMinOn ⟨(s₁, y₁), hs₁, hy₁⟩ continuous_fst.continuousOn
  have ht0 : 0 < t₀ := lt_of_le_of_ne ht₀.1 fun he => hbad (he ▸ hzero x₀)
  have htT : t₀ ∈ Ioc 0 T := ⟨ht0, ht₀.2⟩
  have hbefore : ∀ s ∈ Ioo 0 t₀, ∀ y, IsPosOperator (harnackAdd g I (μ s y) s y) := fun s hs y => by
    by_contra hp
    exact hs.2.not_ge (hmin (show (s, y) ∈ Bad from ⟨⟨hs.1.le, hs.2.le.trans ht₀.2⟩, hp⟩))
  have hsI : Ioo 0 t₀ ⊆ I := fun s hs => ⟨hs.1.le, hs.2.le.trans ht₀.2⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x₀
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x₀
  have hxe : x₀ ∈ e.source := mem_chart_source _ x₀
  have hG := h.flow.isFlowOn_chart he
  set G := fun s => chartMetric (g s).inner e
  have hbefore' : ∀ s ∈ Ioo 0 t₀, ∀ z ∈ e.target,
      IsNonnegOperator (Coord.harnackAdd G I (μ s (e.symm z)) s z) := fun s hs z hz => by
    have h1 := ((hchart (e.symm z) e he s (hsI hs) (e.map_target hz)).2.1
      (hbefore s hs _).isNonnegOperator)
    rwa [e.right_inv hz] at h1
  have hnow : ∀ z ∈ e.target, IsNonnegOperator (Coord.harnackAdd G I (μ t₀ (e.symm z)) t₀ z) :=
    fun z hz => by
    have : NeBot (𝓝[Ioo 0 t₀] t₀) := by
      rw [nhdsWithin_Ioo_eq_nhdsLT ht0]
      infer_instance
    refine isNonnegOperator_of_tendsto (l := 𝓝[Ioo 0 t₀] t₀)
      (F := fun s => Coord.harnackAdd G I (μ s (e.symm z)) s z) (fun b c p q => ?_)
      (Coord.isOperator_harnackAdd hG h.flow.ordConnected h.flow.nontrivial ht₀ hz _)
      (eventually_of_mem self_mem_nhdsWithin fun s hs => hbefore' s hs z hz)
    have hc := (Coord.continuousOn_harnackAdd hG h.flow.ordConnected h.flow.nontrivial
      (μ := fun u w => μ u (e.symm w)) (hμs e he) b c p q).comp
      (f := fun s : ℝ => (s, z)) (continuousOn_id.prodMk continuousOn_const)
      (fun s hs => (⟨hs, hz⟩ : (s, z) ∈ I ×ˢ e.target)) t₀ ht₀
    exact hc.mono_left (nhdsWithin_mono _ hsI)
  -- the touching point
  set y₀ := e x₀
  have hy₀ : y₀ ∈ e.target := e.map_source hxe
  obtain ⟨U, hU, hne, hnull⟩ := (hnow y₀ hy₀).exists_null (by
    rw [show e.symm y₀ = x₀ from e.left_inv hxe]
    exact fun hp => hbad ((hchart x₀ e he t₀ ht₀ hxe).1.2 hp))
  obtain ⟨V, ψ, hVo, hyV, hV, hψ, hψ0, hψle, hψlap, hψgrad⟩ := h.support t₀ htT x₀
  let α : Coord.FlowData n :=
    { G := G, I := Ioc 0 T, U := V, ordConnected := ordConnected_Ioc,
      nontrivial := ⟨t₀, htT, t₀ / 2, ⟨by linarith, by linarith [ht₀.2]⟩, by linarith⟩,
      isFlowOn := ⟨fun s => ⟨hVo, (hG.isMetricOn s).contDiffOn.mono hV, (hG.isMetricOn s).symm,
          fun z hz => (hG.isMetricOn s).pos z (hV hz)⟩,
        hG.contDiffOn.mono (prod_mono Ioc_subset_Icc_self hV),
        fun s hs y hy i j => (hG.hasDerivWithinAt s (Ioc_subset_Icc_self hs) y (hV hy) i j).mono
          Ioc_subset_Icc_self⟩ }
  set c := ε * Real.exp (B * t₀)
  have hμ0 : μ t₀ x₀ = c * φ t₀ x₀ := by simp only [μ, c]; ring
  let ν : ℝ → EuclideanSpace ℝ (Fin n) → ℝ := fun s z =>
    ε * (Real.exp (B * s) * (Real.exp (K * (t₀ - s)) * ψ z))
  have hν0 : ∀ z, ν t₀ z = c * ψ z := fun z => by simp [ν, c, mul_assoc]
  have hνy : ν t₀ y₀ = μ t₀ x₀ := by rw [hν0, hμ0, ← hψ0]; rfl
  have hνd : ContDiffOn ℝ ∞ (fun z : ℝ × EuclideanSpace ℝ (Fin n) => ν z.1 z.2) (Ioc 0 T ×ˢ V) :=
    contDiffOn_const.mul ((((contDiff_const.mul contDiff_fst).exp).contDiffOn).mul
      (((contDiff_const.mul (contDiff_const.sub contDiff_fst)).exp.contDiffOn).mul
        (hψ.comp contDiff_snd.contDiffOn fun z hz => hz.2)))
  have hμν : ∀ s ∈ I, s ≤ t₀ → μ s x₀ ≤ ν s y₀ := fun s hs hst => by
    refine mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left ?_ (Real.exp_pos _).le) hε.le
    have h1 := h.le_exp_mul s hs t₀ ht₀ x₀
    rwa [abs_of_nonneg (sub_nonneg.2 hst), ← hψ0] at h1
  have hmono : ∀ s, ∀ z ∈ V, ∀ r r', r ≤ r' →
      IsNonnegOperator (Coord.harnackAdd G I r s z) →
      IsNonnegOperator (Coord.harnackAdd G I r' s z) := fun s z hz r r' hr hn => by
    have hw := (Coord.isPosOperator_wedge_spaceTimeForm (hG.isMetricOn s) (hV hz)).isNonnegOperator
    have e1 : Coord.harnackAdd G I r' s z = fun b c p q => Coord.harnackAdd G I r s z b c p q +
        (r' - r) * wedge (Coord.spaceTimeForm (G s) z) (Coord.spaceTimeForm (G s) z) b c p q := by
      funext b c p q
      simp only [Coord.harnackAdd]
      ring
    rw [e1]
    refine ⟨hn.toIsOperator.add (hw.toIsOperator.smul _), fun U hU => ?_⟩
    rw [quadForm_add, quadForm_smul]
    exact add_nonneg (hn.nonneg U hU) (mul_nonneg (sub_nonneg.2 hr) (hw.nonneg U hU))
  have hset : ∀ s : ℝ, 0 < s → (Ioc 0 T : Set ℝ) =ᶠ[𝓝 s] I := fun s hs => by
    filter_upwards [lt_mem_nhds hs] with u hu
    exact propext ⟨fun h => ⟨h.1.le, h.2⟩, fun h => ⟨hu, h.2⟩⟩
  have hLK : μ t₀ x₀ ≤ K := h.le_of_not_pos htT hbad
  have hupper : IsNonnegOperator fun b c p q => 2 * K * wedge (Coord.spaceTimeForm (G t₀) y₀)
      (Coord.spaceTimeForm (G t₀) y₀) b c p q -
        Coord.harnackAdd G (Ioc 0 T) (ν t₀ y₀) t₀ y₀ b c p q := by
    rw [Coord.harnackAdd_congr_set (hset t₀ ht0), hνy]
    have hw := Coord.isPosOperator_wedge_spaceTimeForm (hG.isMetricOn t₀) hy₀
    have h1 : IsNonnegOperator fun b c p q => -Coord.harnackAdd G I (-K) t₀ y₀ b c p q :=
      h.upper t₀ htT x₀
    have e1 : (fun b c p q => 2 * K * wedge (Coord.spaceTimeForm (G t₀) y₀)
        (Coord.spaceTimeForm (G t₀) y₀) b c p q - Coord.harnackAdd G I (μ t₀ x₀) t₀ y₀ b c p q) =
        fun b c p q => -Coord.harnackAdd G I (-K) t₀ y₀ b c p q + (K - μ t₀ x₀) *
          wedge (Coord.spaceTimeForm (G t₀) y₀) (Coord.spaceTimeForm (G t₀) y₀) b c p q := by
      funext b c p q
      simp only [Coord.harnackAdd]
      ring
    rw [e1]
    refine ⟨h1.toIsOperator.add (hw.toIsOperator.smul _), fun V hV => ?_⟩
    rw [quadForm_add, quadForm_smul]
    exact add_nonneg (h1.nonneg V hV) (mul_nonneg (sub_nonneg.2 hLK) (hw.isNonnegOperator.nonneg V hV))
  have key := Coord.FlowData.heat_le_of_touching (α := α) (p := ⟨(t₀, y₀), htT, hyV⟩)
    (μ := ν) (fun s hs => hs.1) (a := 0) ht0
    (fun s hs => ⟨hs.1, hs.2.trans ht₀.2⟩) hνd (hνy ▸ (hμpos _ ht₀ _).le)
    (by
      filter_upwards [hVo.mem_nhds hyV] with z hz
      have h1 := hmono t₀ z hz _ (ν t₀ z) ?_ (hnow z (hV hz))
      · rwa [← Coord.harnackAdd_congr_set (hset t₀ ht0)] at h1
      rw [hν0]
      simp only [μ, c, mul_assoc]
      gcongr
      exact hψle z hz)
    (fun s hs => by
      have h1 := hmono s y₀ hyV _ (ν s y₀) ?_ (hbefore' s hs y₀ hy₀)
      · rwa [← Coord.harnackAdd_congr_set (hset s hs.1)] at h1
      rw [e.left_inv hxe]
      exact hμν s (hsI hs) hs.2.le)
    (L := 2 * K) (by linarith) hupper hU hne (by
      have h1 := hnull
      rw [e.left_inv hxe, ← hνy] at h1
      rwa [← Coord.harnackAdd_congr_set (hset t₀ ht0)] at h1)
  simp only [α] at key
  -- the values
  have hder : derivWithin (fun s => ν s y₀) (Ioc 0 T) t₀ = (B - K) * μ t₀ x₀ := by
    have hd : HasDerivAt (fun s => ν s y₀) ((B - K) * μ t₀ x₀) t₀ :=
      (((((hasDerivAt_id t₀).const_mul B).exp).mul
        (((((hasDerivAt_id t₀).const_sub t₀).const_mul K).exp).mul_const (ψ y₀))).const_mul
          ε).congr_deriv (by rw [← hνy]; simp only [ν, id]; ring)
    exact hd.hasDerivWithinAt.derivWithin (uniqueDiffOn_Ioc 0 T t₀ htT)
  have hνc : ν t₀ = fun z => c * ψ z := funext hν0
  have hlap : Coord.lap (G t₀) (ν t₀) y₀ = c * Coord.lap (G t₀) ψ y₀ := by
    rw [hνc]
    exact Coord.lap_const_smul hVo hψ hyV c
  have hgrad : Coord.gradInner (G t₀) (ν t₀) (ν t₀) y₀ =
      c ^ 2 * Coord.gradInner (G t₀) ψ ψ y₀ := by
    rw [hνc]
    have hpd : ∀ i, Coord.pd i (fun z => c * ψ z) y₀ = c * Coord.pd i ψ y₀ := fun i =>
      Coord.pd_const_mul (Coord.differentiableAt_of_contDiffOn hVo hψ hyV) c i
    simp only [Coord.gradInner, hpd, Finset.mul_sum]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  rw [hder, hlap, hgrad, hνy] at key
  have hc : 0 < c := mul_pos hε (Real.exp_pos _)
  have hq : Coord.shearNormSq (G t₀) t₀ y₀ ≤ K := h.shear_le t₀ htT x₀
  have h1 : Coord.lap (G t₀) ψ y₀ ≤ K * φ t₀ x₀ := hψlap
  have h2 : Coord.gradInner (G t₀) ψ ψ y₀ ≤ (K * φ t₀ x₀) ^ 2 := hψgrad
  have hsq : √(c ^ 2 * Coord.gradInner (G t₀) ψ ψ y₀ *
      Coord.shearNormSq (G t₀) t₀ y₀) ≤ K * μ t₀ x₀ * √K := by
    have hg0 : 0 ≤ Coord.gradInner (G t₀) ψ ψ y₀ :=
      Coord.gradInner_self_nonneg (hG.isMetricOn t₀) hy₀ _
    rw [show K * μ t₀ x₀ * √K = √((K * μ t₀ x₀) ^ 2 * K) by
      rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (mul_nonneg hK (hμpos _ ht₀ _).le)]]
    refine Real.sqrt_le_sqrt ?_
    refine (mul_le_mul_of_nonneg_left hq (mul_nonneg (sq_nonneg c) hg0)).trans ?_
    refine mul_le_mul_of_nonneg_right ?_ hK
    rw [hμ0, show (K * (c * φ t₀ x₀)) ^ 2 = c ^ 2 * (K * φ t₀ x₀) ^ 2 by ring]
    exact mul_le_mul_of_nonneg_left h2 (sq_nonneg c)
  have h3 := mul_le_mul_of_nonneg_left h1 hc.le
  have h4 := mul_le_mul_of_nonneg_right hq (hμpos t₀ ht₀ x₀).le
  nlinarith [hμpos t₀ ht₀ x₀]

end Global

end Riemannian
