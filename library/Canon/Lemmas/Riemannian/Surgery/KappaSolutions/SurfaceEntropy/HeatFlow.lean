/-
The heat flow of a fixed metric of positive curvature on a closed surface.
-/
import Canon.Lemmas.Parabolic.Manifold.Solution
import Canon.Lemmas.Riemannian.Global.ConjugateOperator
import Canon.Lemmas.Riemannian.Global.Oscillation
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SliceGeometry
import Canon.Lemmas.Riemannian.Surgery.KappaSolutions.SurfaceIdentities
import Canon.Lemmas.Riemannian.PositiveRicci.GlobalScalars

/-!
# The heat flow on a positively curved surface

On a closed surface with `R ≥ k` Bochner's formula gives `Δ|df|² ≥ (Δf)² + 2⟨df, dΔf⟩ + R|df|²`,
so along the heat flow `∂h = Δh` the maximum of `|dh|²` decays like `exp (-k t)`.

* `Riemannian.Global.le_lap_gradInner_self_of_two`: the inequality.
* `Riemannian.Global.exists_heatSolution`: the heat flow of a fixed metric.
* `Riemannian.Global.gradInner_le_mul_exp_of_heat`: the decay of the gradient.
* `Riemannian.Global.exists_lap_add_near_const`: on a connected surface with `R > 0` every smooth
  function is, up to a constant and a uniformly small error, a Laplacian.
-/

open scoped Manifold ContDiff Topology
open Bundle Set Filter
open Riemannian.AdmitsCompleteMetricWithCurvatureIn (chartMetric)

set_option maxSynthPendingDepth 3

namespace Riemannian

namespace Coord

variable {g : Space 2 → Space 2 →L[ℝ] Space 2 →L[ℝ] ℝ} {U : Set (Space 2)} {y : Space 2}
  {f : Space 2 → ℝ}

/-- **Bochner's inequality on a surface**: `Δ|df|² ≥ (Δf)² + 2⟨df, dΔf⟩ + R|df|²`. -/
theorem le_lap_gradInner_self_of_two (hg : IsMetricOn g U) (hf : ContDiffOn ℝ ∞ f U) (hy : y ∈ U) :
    lap g f y ^ 2 + 2 * gradInner g f (lap g f) y + scal g y * gradInner g f f y ≤
      lap g (gradInner g f f) y := by
  have hsq : lap g f y ^ 2 ≤ 2 * tensorInner g (hess g f) (hess g f) y := by
    exact_mod_cast sq_trace_le hg hy (hess g f)
  have hric : tensorInner g (ric g) (fun a b z => pd a f z * pd b f z) y =
      scal g y / 2 * gradInner g f f y :=
    tensorInner_eq_mul_trace hg hy (ric_eq_of_two hg hy)
  rw [bochner hg hf hy, hric]
  linarith

/-- The derivative in time of `|dF|²` for a fixed metric. -/
theorem hasDerivWithinAt_gradInner_self_static {n : ℕ}
    {g : Space n → Space n →L[ℝ] Space n →L[ℝ] ℝ} {U : Set (Space n)} {y : Space n}
    (hg : IsMetricOn g U) {F : ℝ → Space n → ℝ} {F' : Space n → ℝ} {I : Set ℝ} {t : ℝ}
    (hI : I.OrdConnected) (hI' : I.Nontrivial)
    (hF : ContDiffOn ℝ ∞ (fun p : ℝ × Space n => F p.1 p.2) (I ×ˢ U)) (ht : t ∈ I) (hy : y ∈ U)
    (hF' : ∀ z ∈ U, HasDerivWithinAt (fun s => F s z) (F' z) I t) :
    HasDerivWithinAt (fun s => gradInner g (F s) (F s) y) (2 * gradInner g (F t) F' y) I t := by
  have hd := fun i => hasDerivWithinAt_pd hI hI' hg.isOpen hF ht hy hF' i
  have h : HasDerivWithinAt (fun s => gradInner g (F s) (F s) y)
      (∑ i, ∑ j, ginv g i j y * (pd i F' y * pd j (F t) y + pd i (F t) y * pd j F' y)) I t :=
    HasDerivWithinAt.fun_sum fun i _ => HasDerivWithinAt.fun_sum fun j _ =>
      ((hd i).fun_mul (hd j)).const_mul _
  refine h.congr_deriv ?_
  simp only [gradInner, mul_add, Finset.sum_add_distrib]
  rw [Finset.sum_comm (f := fun i j => ginv g i j y * (pd i F' y * pd j (F t) y))]
  simp only [two_mul]
  congr 1
  exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by
    rw [ginv_symm hg y j i]; ring

end Coord

namespace Global

section General

variable {n : ℕ} {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin n)) M]
  [IsManifold (𝓡 n) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x))

/-- The squared differential of a smooth function, read in a chart near a point. -/
theorem gradInner_comp_symm_eventuallyEq {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) :
    gradInner g f f ∘ e.symm =ᶠ[𝓝 y]
      Coord.gradInner (chartMetric g.inner e) (f ∘ e.symm) (f ∘ e.symm) :=
  (e.open_target.eventually_mem hy).mono fun z hz => by
    have h := gradInner_eq g he (e.map_target hz) ((hf _).of_le (WithTop.coe_le_coe.2 le_top))
      ((hf _).of_le (WithTop.coe_le_coe.2 le_top))
    rwa [e.right_inv hz] at h

/-- The Laplacian of a smooth function, read in a chart near a point. -/
theorem lap_comp_symm_eventuallyEq {e : OpenPartialHomeomorph M (EuclideanSpace ℝ (Fin n))}
    (he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M) {f : M → ℝ} (hf : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ f)
    {y : EuclideanSpace ℝ (Fin n)} (hy : y ∈ e.target) :
    lap g f ∘ e.symm =ᶠ[𝓝 y] Coord.lap (chartMetric g.inner e) (f ∘ e.symm) :=
  (e.open_target.eventually_mem hy).mono fun z hz => by
    have h := lap_eq g he (e.map_target hz) ((hf _).of_le (WithTop.coe_le_coe.2 le_top))
    rwa [e.right_inv hz] at h

/-- The Laplacians of a fixed metric form an elliptic family. -/
theorem isEllipticFamily_lap_static (τ : ℝ) :
    Parabolic.IsEllipticFamily n τ (fun _ => lap g) := by
  refine ⟨fun x => ?_⟩
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hm := isMetricOn_chartMetric g he
  have hlift : ∀ {F : EuclideanSpace ℝ (Fin n) → ℝ}, ContDiffOn ℝ ∞ F e.target →
      ContDiffOn ℝ ∞ (fun p : ℝ × EuclideanSpace ℝ (Fin n) => F p.2) (Icc 0 τ ×ˢ e.target) :=
    fun hF => hF.comp contDiffOn_snd fun p hp => hp.2
  refine ⟨fun i j p => Coord.ginv (chartMetric g.inner e) i j p.2,
    fun k p => -∑ i, ∑ j, Coord.ginv (chartMetric g.inner e) i j p.2 *
      Coord.gamma (chartMetric g.inner e) k i j p.2,
    fun _ => 0, fun i j => hlift (Coord.contDiffOn_ginv hm i j),
    fun k => (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ =>
      (hlift (Coord.contDiffOn_ginv hm i j)).mul (hlift (Coord.contDiffOn_gamma hm k i j))).neg,
    contDiffOn_const, fun s _ y hy => ?_⟩
  refine ⟨fun i j => Coord.ginv_symm hm y i j, fun ξ hξ => ?_, fun u hu => ?_⟩
  · have hp := (Matrix.posDef_iff_dotProduct_mulVec.1 (Coord.posDef_gram hm hy).inv).2 hξ
    simp only [star_trivial, dotProduct, Matrix.mulVec, Finset.mul_sum] at hp
    refine lt_of_lt_of_eq hp (Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_)
    simp only [Coord.ginv]
    ring
  · rw [← Coord.lap_eq_coordOp e.open_target (contDiffOn_comp_symm he hu) hy,
      lap_eq g he (e.map_target hy) ((hu _).of_le (WithTop.coe_le_coe.2 le_top)), e.right_inv hy,
      zero_mul, add_zero]

/-- The Laplacian of a constant multiple of a finite sum. -/
theorem lap_const_mul_finsetSum {ι : Type*} (s : Finset ι) {F : ι → M → ℝ}
    (hF : ∀ i ∈ s, ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ (F i)) (c : ℝ) (x : M) :
    lap g (fun z => c * ∑ i ∈ s, F i z) x = c * ∑ i ∈ s, lap g (F i) x := by
  set e := chartAt (EuclideanSpace ℝ (Fin n)) x
  have he : e ∈ atlas (EuclideanSpace ℝ (Fin n)) M := chart_mem_atlas _ x
  have hy := chartPt_mem (n := n) x
  classical
  induction s using Finset.induction_on with
  | empty => simpa using lap_const g 0 x
  | @insert a s ha ih =>
    simp only [Finset.forall_mem_insert] at hF
    have h1 := contDiffOn_comp_symm he hF.1
    have h2 : ContDiffOn ℝ ∞ ((fun z => c * ∑ i ∈ s, F i z) ∘ e.symm) e.target :=
      contDiffOn_comp_symm he (contMDiff_const.mul (contMDiff_finsetSum fun i hi => hF.2 i hi))
    simp only [Finset.sum_insert ha, mul_add, ← ih hF.2]
    rw [lap, lap, lap, ← Coord.lap_const_smul e.open_target h1 hy c]
    exact Coord.lap_add e.open_target (h1.const_smul c) h2 hy

/-- On a closed connected manifold the distances are bounded. -/
theorem exists_riemannianEDist_le [CompactSpace M] [T2Space M] [PreconnectedSpace M] :
    letI : RiemannianBundle (fun x : M => TangentSpace (𝓡 n) x) := ⟨g.toRiemannianMetric⟩
    ∃ D, 0 ≤ D ∧ ∀ x y : M, Manifold.riemannianEDist (𝓡 n) x y ≤ ENNReal.ofReal D := by
  obtain ⟨m, hm, hd⟩ := Riemannian.exists_metricSpace g
  let _ : MetricSpace M := m.replaceTopology hm.symm
  obtain ⟨D, hD⟩ := Metric.isBounded_iff.1 (isCompact_univ (X := M)).isBounded
  exact ⟨max D 0, le_max_right _ _, fun x y => (hd x y).trans_le (ENNReal.ofReal_le_ofReal
    ((hD (mem_univ x) (mem_univ y)).trans (le_max_left _ _)))⟩

variable [CompactSpace M] [T2Space M]

/-- **The heat flow of a fixed metric** on a closed manifold, on any time interval. -/
theorem exists_heatSolution {T : ℝ} (hT : 0 < T) {w : M → ℝ}
    (hw : ContMDiff (𝓡 n) 𝓘(ℝ, ℝ) ∞ w) :
    ∃ h : ℝ → M → ℝ, Parabolic.IsSolutionOnManifold n (fun _ => lap g) 0 T h ∧ h 0 = w :=
  (isEllipticFamily_lap_static g T).exists_solution hT hw

end General

section Surface

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) M]
  [IsManifold (𝓡 2) ∞ M]
  (g : ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : M => TangentSpace (𝓡 2) x))

/-- **Bochner's inequality on a surface**: `Δ|df|² ≥ (Δf)² + 2⟨df, dΔf⟩ + R|df|²`. -/
theorem le_lap_gradInner_self_of_two {f : M → ℝ} (hf : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ f) (x : M) :
    lap g f x ^ 2 + 2 * gradInner g f (lap g f) x + scal g x * gradInner g f f x ≤
      lap g (gradInner g f f) x := by
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x
  have hy := chartPt_mem (n := 2) x
  have h := Coord.le_lap_gradInner_self_of_two (isMetricOn_chartG g x)
    (contDiffOn_comp_symm he hf) hy
  have e1 : lap g (gradInner g f f) x = Coord.lap (chartG g x) (Coord.gradInner (chartG g x)
      (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)
      (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)) (chartPt x) :=
    Entropy.lap_congr (gradInner_comp_symm_eventuallyEq g he hf hy)
  have e2 : gradInner g f (lap g f) x = Coord.gradInner (chartG g x)
      (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm) (Coord.lap (chartG g x)
        (f ∘ (chartAt (EuclideanSpace ℝ (Fin 2)) x).symm)) (chartPt x) := by
    simp only [gradInner, Coord.gradInner]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => congrArg₂ (· * ·) rfl
      (congrArg₂ (· * ·) rfl (Coord.pd_congr (lap_comp_symm_eventuallyEq g he hf hy) j))
  rw [e1, e2]
  exact h

variable [CompactSpace M] [T2Space M] {k T B : ℝ} {h : ℝ → M → ℝ}

omit [T2Space M] in
/-- **Decay of the gradient along the heat flow** on a closed surface with `R ≥ k`. -/
theorem gradInner_le_mul_exp_of_heat (hk : ∀ x, k ≤ scal g x) (hT : 0 < T)
    (hh : Parabolic.IsSolutionOnManifold 2 (fun _ => lap g) 0 T h)
    (hB : ∀ x, gradInner g (h 0) (h 0) x ≤ B) {t : ℝ} (ht : t ∈ Icc 0 T) (x : M) :
    gradInner g (h t) (h t) x ≤ B * Real.exp (-(k * t)) := by
  suffices hδ : ∀ δ > 0, Real.exp (k * t) * gradInner g (h t) (h t) x ≤ B + δ * t by
    have h1 : Real.exp (k * t) * gradInner g (h t) (h t) x ≤ B := by
      refine le_of_forall_pos_le_add fun δ hδ' => ?_
      have h2 := hδ (δ / (T + 1)) (div_pos hδ' (by linarith))
      have h3 : δ / (T + 1) * t ≤ δ := by
        rw [div_mul_eq_mul_div, div_le_iff₀ (by linarith)]
        nlinarith [ht.2]
      linarith
    rw [Real.exp_neg, ← div_eq_mul_inv, le_div_iff₀ (Real.exp_pos _), mul_comm]
    exact h1
  intro δ hδ
  have hI' : (Icc (0 : ℝ) T).Nontrivial :=
    ⟨0, left_mem_Icc.2 hT.le, T, right_mem_Icc.2 hT.le, hT.ne⟩
  set u : ℝ → M → ℝ := fun s z => gradInner g (h s) (h s) z
  have hsm := fun s (hs : s ∈ Icc 0 T) => hh.contMDiff hs
  have hcont : ContinuousOn (Function.uncurry u) (Icc 0 T ×ˢ univ) := by
    refine continuousOn_of_chart (F := fun e s y =>
      Coord.gradInner (chartMetric g.inner e) (h s ∘ e.symm) (h s ∘ e.symm) y)
      (fun e he => ?_) fun e he s hs z hz => ?_
    · refine (ContDiffOn.sum fun i _ => ContDiffOn.sum fun j _ => ?_ :
        ContDiffOn ℝ ∞ _ _).continuousOn
      have hpd := fun i => Coord.contDiffOn_pd_time ordConnected_Icc hI'
        e.open_target (F := fun s y => h s (e.symm y)) (hh.contDiffOn e he) i
      exact ((Coord.contDiffOn_ginv (isMetricOn_chartMetric g he) i j).comp contDiffOn_snd
        fun p hp => hp.2).mul ((hpd i).mul (hpd j))
    · exact gradInner_eq g he hz ((hsm s hs z).of_le (WithTop.coe_le_coe.2 le_top))
        ((hsm s hs z).of_le (WithTop.coe_le_coe.2 le_top))
  set P : ℝ × M → ℝ := fun p => Real.exp (k * p.1) * u p.1 p.2 - δ * p.1
  have hP : ContinuousOn P (Icc 0 T ×ˢ univ) :=
    ((Continuous.continuousOn (by fun_prop)).mul hcont).sub (Continuous.continuousOn (by fun_prop))
  obtain ⟨⟨t₀, x₀⟩, hp₀, hmax⟩ :=
    (isCompact_Icc.prod isCompact_univ).exists_isMaxOn ⟨(t, x), ht, mem_univ x⟩ hP
  suffices h0 : t₀ = 0 by
    have h1 : P (t, x) ≤ P (t₀, x₀) := hmax (a := (t, x)) ⟨ht, mem_univ x⟩
    simp only [P, u, h0, mul_zero, Real.exp_zero, one_mul, sub_zero] at h1
    linarith [hB x₀]
  by_contra hne
  have ht₀ : 0 < t₀ := lt_of_le_of_ne hp₀.1.1 (Ne.symm hne)
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) x₀
  have he := chart_mem_atlas (EuclideanSpace ℝ (Fin 2)) x₀
  have hy := chartPt_mem (n := 2) x₀
  have hsm₀ := hsm t₀ hp₀.1
  have heq : ∀ z ∈ e.target, HasDerivWithinAt (fun s => h s (e.symm z))
      ((lap g (h t₀) ∘ e.symm) z) (Icc 0 T) t₀ := fun z _ => hh.equation t₀ hp₀.1 _
  have hd : HasDerivWithinAt (fun s => u s x₀) (2 * gradInner g (h t₀) (lap g (h t₀)) x₀)
      (Icc 0 T) t₀ :=
    Coord.hasDerivWithinAt_gradInner_self_static (F := fun s z => h s (e.symm z))
      (isMetricOn_chartG g x₀) ordConnected_Icc hI' (hh.contDiffOn e he)
      hp₀.1 hy heq
  have hdP : HasDerivWithinAt (fun s => P (s, x₀))
      (k * Real.exp (k * t₀) * u t₀ x₀ +
        Real.exp (k * t₀) * (2 * gradInner g (h t₀) (lap g (h t₀)) x₀) - δ) (Icc 0 T) t₀ :=
    ((((hasDerivWithinAt_id t₀ _).const_mul k).exp.fun_mul hd).fun_sub
      ((hasDerivWithinAt_id t₀ _).const_mul δ)).congr_deriv (by simp only [id, mul_one]; ring)
  have hmaxt : IsMaxOn (fun s => P (s, x₀)) (Icc 0 t₀) t₀ := fun s hs =>
    hmax (a := (s, x₀)) ⟨⟨hs.1, hs.2.trans hp₀.1.2⟩, mem_univ _⟩
  have hsign : 0 ≤ k * Real.exp (k * t₀) * u t₀ x₀ +
      Real.exp (k * t₀) * (2 * gradInner g (h t₀) (lap g (h t₀)) x₀) - δ := by
    have hcone : (0 : ℝ) - t₀ ∈ posTangentConeAt (Icc 0 t₀) t₀ :=
      sub_mem_posTangentConeAt_of_segment_subset
        ((convex_Icc 0 t₀).segment_subset (right_mem_Icc.2 ht₀.le) (left_mem_Icc.2 ht₀.le))
    have := (hmaxt.localize).hasFDerivWithinAt_nonpos
      (hdP.mono (Icc_subset_Icc_right hp₀.1.2)).hasFDerivWithinAt hcone
    simp at this
    nlinarith
  have hlap : lap g (gradInner g (h t₀) (h t₀)) x₀ ≤ 0 :=
    (pd_eq_zero_and_lap_nonpos_of_isMax g he (mem_chart_source _ x₀)
      (v := gradInner g (h t₀) (h t₀))
      ((contDiffOn_comp_symm he (contMDiff_gradInner g hsm₀ hsm₀)).of_le
        (WithTop.coe_le_coe.2 le_top))
      (fun z hz => congrArg (gradInner g (h t₀) (h t₀)) (e.left_inv hz).symm) fun z => by
        have h1 : P (t₀, z) ≤ P (t₀, x₀) := hmax (a := (t₀, z)) ⟨hp₀.1, mem_univ z⟩
        simp only [P, u, sub_le_sub_iff_right] at h1
        exact le_of_mul_le_mul_left h1 (Real.exp_pos _)).2
  have hb := le_lap_gradInner_self_of_two g hsm₀ x₀
  have hu : 0 ≤ u t₀ x₀ := gradInner_self_nonneg g _ _
  have hpos : 0 ≤ Real.exp (k * t₀) *
      (lap g (gradInner g (h t₀) (h t₀)) x₀ - 2 * gradInner g (h t₀) (lap g (h t₀)) x₀ -
        k * u t₀ x₀) :=
    mul_nonneg (Real.exp_pos _).le (by
      nlinarith [sq_nonneg (lap g (h t₀) x₀), mul_le_mul_of_nonneg_right (hk x₀) hu])
  nlinarith [mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos (k * t₀)).le hlap]

variable [PreconnectedSpace M]

/-- **Laplacians are dense among functions modulo constants.** On a closed connected surface with
`R > 0` there are for each smooth `w` smooth functions `φ` with `Δφ + w` uniformly close to a
constant. -/
theorem exists_lap_add_near_const (hR : ∀ x, 0 < scal g x) {w : M → ℝ}
    (hw : ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ w) {ε : ℝ} (hε : 0 < ε) :
    ∃ (φ : M → ℝ) (κ : ℝ), ContMDiff (𝓡 2) 𝓘(ℝ, ℝ) ∞ φ ∧ ∀ x, |lap g φ x + w x - κ| ≤ ε := by
  rcases isEmpty_or_nonempty M with hM | hM
  · exact ⟨fun _ => 0, 0, contMDiff_const, fun x => isEmptyElim x⟩
  obtain ⟨x₁, -, hx₁⟩ := isCompact_univ.exists_isMinOn (univ_nonempty (α := M))
    (contMDiff_scal g).continuous.continuousOn
  set k := scal g x₁ with hkdef
  have hk : ∀ x, k ≤ scal g x := fun x => hx₁ (mem_univ x)
  obtain ⟨B, hB⟩ := (isCompact_univ (X := M)).bddAbove_image
    (contMDiff_gradInner g hw hw).continuous.continuousOn
  have hB' : ∀ x, gradInner g w w x ≤ max B 1 := fun x =>
    (hB ⟨x, mem_univ x, rfl⟩).trans (le_max_left _ _)
  obtain ⟨D, hD, hdist⟩ := exists_riemannianEDist_le g
  have hlim : Tendsto (fun T => √(max B 1 * Real.exp (-(k * T))) * D) atTop (𝓝 0) := by
    have h1 : Tendsto (fun T => k * T) atTop atTop := tendsto_id.const_mul_atTop (hR x₁)
    have h2 := (((Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (max B 1)).sqrt).mul_const D
    simpa [Function.comp_def] using h2
  obtain ⟨T, hT, hTsmall⟩ := ((eventually_gt_atTop (0 : ℝ)).and
    (hlim.eventually (Iio_mem_nhds (half_pos hε)))).exists
  obtain ⟨h, hh, h0⟩ := exists_heatSolution g hT hw
  have hsm := fun s (hs : s ∈ Icc 0 T) => hh.contMDiff hs
  have hI' : (Icc (0 : ℝ) T).Nontrivial :=
    ⟨0, left_mem_Icc.2 hT.le, T, right_mem_Icc.2 hT.le, hT.ne⟩
  -- uniform continuity of the time derivative
  have hcont : ContinuousOn (Function.uncurry fun s => lap g (h s)) (Icc 0 T ×ˢ univ) := by
    refine continuousOn_of_chart (n := 2) (F := fun e s y =>
      derivWithin (fun r => h r (e.symm y)) (Icc 0 T) s) (fun e he => ?_) fun e he s hs z hz => ?_
    · have hud := Coord.uniqueDiffOn_interval_prod (U := e.target) ordConnected_Icc
        hI' e.open_target
      refine (((hh.contDiffOn e he).fderivWithin (m := ∞) hud (by simp)).clm_apply
        (contDiffOn_const (c := ((1 : ℝ), (0 : EuclideanSpace ℝ (Fin 2)))))).continuousOn.congr
        fun p hp => ?_
      refine HasDerivWithinAt.derivWithin ?_ (uniqueDiffOn_Icc hT p.1 hp.1)
      exact ((((hh.contDiffOn e he).differentiableOn (by simp))
        p hp).hasFDerivWithinAt).comp_hasDerivWithinAt (f := fun r : ℝ => (r, p.2)) p.1
        ((hasDerivWithinAt_id p.1 _).prodMk (hasDerivWithinAt_const p.1 _ p.2))
        fun r hr => ⟨hr, hp.2⟩
    · simp only [e.left_inv hz]
      exact ((hh.equation s hs z).derivWithin (uniqueDiffOn_Icc hT s hs)).symm
  let F : C(Icc (0 : ℝ) T × M, ℝ) := ⟨fun p => lap g (h p.1) p.2,
    hcont.comp_continuous (f := fun p : Icc (0 : ℝ) T × M => ((p.1 : ℝ), p.2)) (by fun_prop)
      fun p => ⟨p.1.2, mem_univ _⟩⟩
  obtain ⟨δ, hδ, hmod⟩ := Metric.uniformContinuous_iff.1
    (CompactSpace.uniformContinuous_of_continuous F.curry.continuous) (ε / (2 * T)) (by positivity)
  obtain ⟨N, hN⟩ := exists_nat_gt (T / δ)
  have hN0 : (0 : ℝ) < N := (div_pos hT hδ).trans hN
  set d := T / N with hd
  have hd0 : 0 < d := div_pos hT hN0
  have hdδ : d < δ := by
    rw [hd, div_lt_iff₀ hN0]
    rwa [div_lt_iff₀ hδ, mul_comm] at hN
  have hNd : (N : ℝ) * d = T := mul_div_cancel₀ T hN0.ne'
  have hmem : ∀ {i : ℕ}, i ≤ N → (i : ℝ) * d ∈ Icc 0 T := fun {i} hi =>
    ⟨by positivity, by rw [← hNd]; gcongr⟩
  refine ⟨fun x => d * ∑ i ∈ Finset.range N, h (i * d) x, h T (Classical.arbitrary M),
    contMDiff_const.mul (contMDiff_finsetSum fun i hi => hsm _ (hmem (Finset.mem_range.1 hi).le)),
    fun x => ?_⟩
  rw [lap_const_mul_finsetSum g _ (fun i hi => hsm _ (hmem (Finset.mem_range.1 hi).le))]
  have hstep : ∀ i ∈ Finset.range N, |d * lap g (h (i * d)) x -
      (h ((i + 1 : ℕ) * d) x - h (i * d) x)| ≤ ε / (2 * T) * d := by
    intro i hi
    have hi' : i + 1 ≤ N := Finset.mem_range.1 hi
    have hab : (i : ℝ) * d ≤ (i + 1 : ℕ) * d := by gcongr; simp
    have hsub : Icc ((i : ℝ) * d) ((i + 1 : ℕ) * d) ⊆ Icc 0 T :=
      Icc_subset_Icc (hmem (Nat.le_of_succ_le hi')).1 (hmem hi').2
    have hder : ∀ s ∈ Icc ((i : ℝ) * d) ((i + 1 : ℕ) * d),
        HasDerivWithinAt (fun s => h s x - s * lap g (h (i * d)) x)
          (lap g (h s) x - lap g (h (i * d)) x) (Icc ((i : ℝ) * d) ((i + 1 : ℕ) * d)) s :=
      fun s hs => (((hh.equation s (hsub hs) x).mono hsub).fun_sub
        ((hasDerivWithinAt_id s _).mul_const (lap g (h (i * d)) x))).congr_deriv (by simp)
    have hbound : ∀ s ∈ Icc ((i : ℝ) * d) ((i + 1 : ℕ) * d),
        ‖lap g (h s) x - lap g (h (i * d)) x‖ ≤ ε / (2 * T) := fun s hs => by
      have hdist' : dist (⟨s, hsub hs⟩ : Icc (0 : ℝ) T) ⟨_, hmem (Nat.le_of_succ_le hi')⟩ < δ := by
        rw [Subtype.dist_eq, Real.dist_eq, abs_of_nonneg (by linarith [hs.1])]
        have := hs.2
        push_cast at this
        linarith
      exact ((ContinuousMap.dist_apply_le_dist (f := F.curry ⟨s, hsub hs⟩) x).trans
        (hmod hdist').le)
    have := (convex_Icc _ _).norm_image_sub_le_of_norm_hasDerivWithin_le hder hbound
      (left_mem_Icc.2 hab) (right_mem_Icc.2 hab)
    rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_sub_comm] at this
    refine le_trans (le_of_eq ?_) (this.trans_eq ?_)
    · congr 1
      push_cast
      ring
    · push_cast
      rw [show ((i : ℝ) + 1) * d - i * d = d by ring, abs_of_pos hd0]
  have htel : ∑ i ∈ Finset.range N, (h ((i + 1 : ℕ) * d) x - h (i * d) x) = h T x - w x := by
    rw [Finset.sum_range_sub (fun i : ℕ => h (i * d) x), hNd]
    simp [h0]
  have hsum : |d * ∑ i ∈ Finset.range N, lap g (h (i * d)) x - (h T x - w x)| ≤ ε / 2 := by
    rw [← htel, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum hstep).trans_eq ?_)
    rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, mul_left_comm, hNd]
    field_simp
  have hosc : |h T x - h T (Classical.arbitrary M)| ≤ ε / 2 := by
    refine le_trans ?_ hTsmall.le
    have hsq : 0 < max B 1 * Real.exp (-(k * T)) := by positivity
    refine abs_sub_le_mul_of_gradInner_le g ((hsm T (right_mem_Icc.2 hT.le)).of_le (by simp))
      (Real.sqrt_pos.2 hsq) hD (fun z => ?_) (hdist _ _)
    rw [Real.sq_sqrt hsq.le]
    exact gradInner_le_mul_exp_of_heat g hk hT hh (fun y => by rw [h0]; exact hB' y)
      (right_mem_Icc.2 hT.le) z
  calc _ = |(d * ∑ i ∈ Finset.range N, lap g (h (i * d)) x - (h T x - w x)) +
        (h T x - h T (Classical.arbitrary M))| := by congr 1; ring
    _ ≤ ε / 2 + ε / 2 := (abs_add_le _ _).trans (add_le_add hsum hosc)
    _ = ε := add_halves ε

end Surface

end Global

end Riemannian
