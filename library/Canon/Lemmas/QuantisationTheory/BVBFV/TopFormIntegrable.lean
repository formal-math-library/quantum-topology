/-
Forms of top degree with logarithmic corners are absolutely integrable over configurations.
-/
import Canon.Lemmas.FieldTheory.BVBFV.TopForm
import Canon.Lemmas.QuantisationTheory.BVBFV.LogForms
import Canon.Lemmas.QuantisationTheory.BVBFV.PullbackBound
import Canon.Lemmas.FieldTheory.BVBFV.Convergence.TameDomination
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Mathlib.Geometry.Manifold.WhitneyEmbedding

/-!
# Integrability of forms with logarithmic corners

On a closed manifold a form of top degree on configurations of points which is smooth at distinct
points and extends to the compactified configurations up to logarithms is absolutely integrable.
Near each configuration the points are read in charts centred at them; there the form is bounded
by an integrable function times the Jacobian of the change of coordinates.

## Main definitions

* `QuantisationTheory.BVBFV.chartPoints`: the points with given coordinates in given charts.

## Main results

* `QuantisationTheory.BVBFV.isConfigurationIntegrable_of_isLogForm`: the integrability.
-/

open MeasureTheory Module Set Function Filter
open FieldTheoryResults.BVBFV BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n m D : ℕ} {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]

/-- The points with coordinates `z` in the charts at `e`. -/
def chartPoints (e : Fin m → N) (z : Fin m → EuclideanSpace ℝ (Fin n)) : Fin m → N :=
  fun r => (extChartAt (𝓡 n) (e r)).symm (z r)

/-- The standard basis of the coordinates of `m` points, numbered point by point. -/
def pointsBasis (n m : ℕ) :
    Basis (Fin (0 * (n + 1) + m * n)) ℝ (Fin m → EuclideanSpace ℝ (Fin n)) :=
  (configurationBasis n 0 m).map
    { toFun := Prod.snd
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl
      invFun := fun z => (0, z)
      left_inv := fun _ => Prod.ext (Subsingleton.elim _ _) rfl
      right_inv := fun _ => rfl }

/-- The coordinate frame of `N^m` is the image of the standard basis. -/
theorem configurationFrame_snd (c x : Fin 0 → Empty) (e y : Fin m → N)
    (i : Fin (0 * (n + 1) + m * n)) (r : Fin m) :
    letI := emptyChartedSpace n
    (configurationFrame (n := n) c x e y i).2 r =
      tangentCoordChange (𝓡 n) (e r) (y r) (y r) (pointsBasis n m i r) := by
  let := emptyChartedSpace n
  have := emptyIsManifold n
  change (configurationFrame (n := n) c x e y i).2 r =
    tangentCoordChange (𝓡 n) (e r) (y r) (y r) ((configurationBasis n 0 m i).2 r)
  rw [configurationBasis_apply, configurationFrame]
  rcases coordinateIndex n 0 m i with ⟨v, a⟩ | ⟨v, a⟩
  · exact v.elim0
  · rcases eq_or_ne r v with rfl | hr
    · simp
    · simp [hr]

/-- The derivative of a map read in a chart. -/
theorem fderiv_comp_extChartAt_symm {ε : N → EuclideanSpace ℝ (Fin D)}
    (hε : ContMDiff (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ∞ ε) (c : N)
    {a : EuclideanSpace ℝ (Fin n)} (ha : a ∈ (extChartAt (𝓡 n) c).target)
    (v : EuclideanSpace ℝ (Fin n)) :
    fderiv ℝ (ε ∘ (extChartAt (𝓡 n) c).symm) a v =
      (show EuclideanSpace ℝ (Fin D) from
        mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε ((extChartAt (𝓡 n) c).symm a)
          (tangentCoordChange (𝓡 n) c ((extChartAt (𝓡 n) c).symm a)
            ((extChartAt (𝓡 n) c).symm a) v)) := by
  set p := (extChartAt (𝓡 n) c).symm a with hp
  have hps : p ∈ (chartAt (EuclideanSpace ℝ (Fin n)) c).source := by
    rw [← extChartAt_source (𝓡 n)]
    exact (extChartAt (𝓡 n) c).map_target ha
  have hsymm : MDifferentiableAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n)
      (extChartAt (𝓡 n) c).symm a := by
    have h := mdifferentiableWithinAt_extChartAt_symm (I := 𝓡 n) ha
    rwa [ModelWithCorners.range_eq_univ, mdifferentiableWithinAt_univ] at h
  have hd := Manifold.mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 n) hps
  rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ,
    (extChartAt (𝓡 n) c).right_inv ha] at hd
  have h1 := mfderiv_comp a ((hε p).mdifferentiableAt (by simp)) hsymm
  exact (congrArg (fun T => T v) (mfderiv_eq_fderiv.symm.trans h1)).trans
    (congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε p) (congrArg (fun T => T v) hd))

/-- The change to other charts is differentiable. -/
theorem hasFDerivAt_chartChange (e c : Fin m → N) {z : Fin m → EuclideanSpace ℝ (Fin n)}
    (hz : ∀ r, z r ∈ (extChartAt (𝓡 n) (e r)).target)
    (hc : ∀ r, chartPoints e z r ∈ (extChartAt (𝓡 n) (c r)).source) :
    HasFDerivAt (fun z r => extChartAt (𝓡 n) (c r) (chartPoints e z r))
      (ContinuousLinearMap.pi fun r =>
        (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
          tangentCoordChange (𝓡 n) (e r) (c r) (chartPoints e z r)).comp
            (ContinuousLinearMap.proj r)) z := by
  refine hasFDerivAt_pi.2 fun r => ?_
  have h := hasFDerivWithinAt_tangentCoordChange (I := 𝓡 n) (x := e r) (y := c r)
    (z := chartPoints e z r) ⟨(extChartAt (𝓡 n) (e r)).map_target (hz r), hc r⟩
  rw [show extChartAt (𝓡 n) (e r) (chartPoints e z r) = z r from
    (extChartAt (𝓡 n) (e r)).right_inv (hz r), ModelWithCorners.range_eq_univ,
    hasFDerivWithinAt_univ] at h
  exact h.comp z ((ContinuousLinearMap.proj (R := ℝ)
    (φ := fun _ : Fin m => EuclideanSpace ℝ (Fin n)) r).hasFDerivAt (x := z))

variable [T2Space N] [CompactSpace N]

/-- **Local domination.** Near each configuration the coefficient in the charts at `e` of a top
form with logarithmic corners is dominated by an integrable function. -/
theorem exists_local_bound (e : Fin m → N)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) {z₀ : Fin m → EuclideanSpace ℝ (Fin n)}
    (hz₀ : ∀ r, z₀ r ∈ (extChartAt (𝓡 n) (e r)).target) :
    ∃ s ∈ 𝓝 z₀, MeasurableSet s ∧ (∀ z ∈ s, ∀ r, z r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
      ∃ B : (Fin m → EuclideanSpace ℝ (Fin n)) → ℝ, IntegrableOn B s ∧
        ∀ z ∈ s, Injective (chartPoints e z) →
          |γ (chartPoints e z) fun i r => tangentCoordChange (𝓡 n) (e r) (chartPoints e z r)
            (chartPoints e z r) (pointsBasis n m i r)| ≤ B z := by
  classical
  obtain ⟨D, ε, hε, hεc, hεi⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 n) (M := N)
  obtain ⟨J, p, Θ, hΘ, hval⟩ := hγ.2 D ε hε hεc.isEmbedding hεi
  let c : Fin m → N := chartPoints e z₀
  let h : N → EuclideanSpace ℝ (Fin n) → EuclideanSpace ℝ (Fin D) :=
    fun x => ε ∘ (extChartAt (𝓡 n) x).symm
  -- classes of coinciding points are kept apart
  obtain ⟨τ, hτ, hgap⟩ : ∃ τ : ℝ, 0 < τ ∧ ∀ a b : Fin m, c a ≠ c b →
      4 * τ ≤ ‖ε (c a) - ε (c b)‖ := by
    by_cases hne : (Finset.univ.filter fun ab : Fin m × Fin m => c ab.1 ≠ c ab.2).Nonempty
    · obtain ⟨ab, hab, hmin⟩ := Finset.exists_min_image _
        (fun ab : Fin m × Fin m => ‖ε (c ab.1) - ε (c ab.2)‖) hne
      refine ⟨‖ε (c ab.1) - ε (c ab.2)‖ / 4, div_pos (norm_pos_iff.2 (sub_ne_zero.2
        fun he => (Finset.mem_filter.1 hab).2 (hεc.injective he))) (by norm_num), fun a b h => ?_⟩
      have := hmin (a, b) (Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩)
      linarith
    · refine ⟨1, one_pos, fun a b h => absurd ?_ hne⟩
      exact ⟨(a, b), Finset.mem_filter.2 ⟨Finset.mem_univ _, h⟩⟩
  have hchart : ∀ x : N, ∃ η M : ℝ, 0 < η ∧ 1 ≤ M ∧
      Metric.closedBall (extChartAt (𝓡 n) x x) η ⊆ (extChartAt (𝓡 n) x).target ∧
      ∀ a ∈ Metric.closedBall (extChartAt (𝓡 n) x x) η,
        ‖h x a - h x (extChartAt (𝓡 n) x x)‖ ≤ τ ∧ ‖fderiv ℝ (h x) a‖ ≤ M ∧
        ∀ b ∈ Metric.closedBall (extChartAt (𝓡 n) x x) η,
          ‖fderiv ℝ (h x) a - fderiv ℝ (h x) b‖ ≤ M * ‖a - b‖ ∧
          ‖h x a - h x b - fderiv ℝ (h x) b (a - b)‖ ≤ M * ‖a - b‖ ^ 2 ∧
          ‖a - b‖ ≤ M * ‖h x a - h x b‖ := by
    intro x
    refine exists_placing_chart (isOpen_extChartAt_target x) ?_ (mem_extChartAt_target x) ?_ hτ
    · exact contMDiffOn_iff_contDiffOn.1 (hε.comp_contMDiffOn (contMDiffOn_extChartAt_symm x))
    · intro v w hvw
      rw [fderiv_comp_extChartAt_symm hε x (mem_extChartAt_target x),
        fderiv_comp_extChartAt_symm hε x (mem_extChartAt_target x), extChartAt_to_inv,
        tangentCoordChange_self (mem_extChartAt_source x),
        tangentCoordChange_self (mem_extChartAt_source x)] at hvw
      exact hεi x hvw
  choose η M₀ hη hM₀ hball hplace using hchart
  let B : Fin m → Set (EuclideanSpace ℝ (Fin n)) := fun r =>
    Metric.closedBall (extChartAt (𝓡 n) (c r) (c r)) (η (c r))
  let M : ℝ := max (∑ r, M₀ (c r)) (max 1 (1 / (2 * τ)))
  have hM₀M : ∀ r, M₀ (c r) ≤ M := fun r =>
    (Finset.single_le_sum (fun i _ => zero_le_one.trans (hM₀ (c i))) (Finset.mem_univ r)).trans
      (le_max_left _ _)
  have hM1 : 1 ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hcentre : ∀ r, h (c r) (extChartAt (𝓡 n) (c r) (c r)) = ε (c r) := fun r => by
    simp [h]
  have hplacing : IsPlacing c B (fun r => h (c r)) (fun r a => fderiv ℝ (h (c r)) a) M := by
    refine ⟨hM1, fun a b hab => ?_, fun r a ha => ?_, fun r a ha b hb => ?_, fun r a ha b hb => ?_,
      fun r a ha b hb => ?_, fun a b hab u hu v hv => ?_⟩
    · simp only [B, hab, and_self]
    · exact (hplace _ a ha).2.1.trans (hM₀M r)
    · exact ((hplace _ a ha).2.2 b hb).1.trans (by gcongr; exact hM₀M r)
    · exact ((hplace _ a ha).2.2 b hb).2.1.trans (by gcongr; exact hM₀M r)
    · exact ((hplace _ a ha).2.2 b hb).2.2.trans (by gcongr; exact hM₀M r)
    · have h1 := (hplace _ u hu).1
      have h2 := (hplace _ v hv).1
      rw [hcentre] at h1 h2
      have h3 : 2 * τ ≤ ‖h (c a) u - h (c b) v‖ := by
        have h4 := norm_sub_le_norm_sub_add_norm_sub (ε (c a)) (h (c a) u) (ε (c b))
        have h5 := norm_sub_le_norm_sub_add_norm_sub (h (c a) u) (h (c b) v) (ε (c b))
        rw [norm_sub_rev (ε (c a)) (h (c a) u)] at h4
        linarith [hgap a b hab]
      calc (1 : ℝ) = 1 / (2 * τ) * (2 * τ) := by field_simp
        _ ≤ M * ‖h (c a) u - h (c b) v‖ := mul_le_mul ((le_max_right _ _).trans (le_max_right _ _))
            h3 (by positivity) (zero_le_one.trans hM1)
  obtain ⟨R, hR⟩ := (isCompact_range hε.continuous).isBounded.exists_norm_le
  obtain ⟨G, hGint, hG⟩ := exists_pullbackBound hplacing
    (fun r a _ => hR _ (mem_range_self _)) p Θ (fun j => (hΘ j).continuous) (pointsBasis n m)
  let Φ : (Fin m → EuclideanSpace ℝ (Fin n)) → Fin m → EuclideanSpace ℝ (Fin n) :=
    fun z r => extChartAt (𝓡 n) (c r) (chartPoints e z r)
  have hcp : ∀ r, Tendsto (fun z => chartPoints e z r) (𝓝 z₀) (𝓝 (c r)) := fun r =>
    (continuousAt_extChartAt_symm'' (hz₀ r)).tendsto.comp (continuous_apply r).continuousAt
  have hev : ∀ᶠ z in 𝓝 z₀, ∀ r, z r ∈ (extChartAt (𝓡 n) (e r)).target ∧
      chartPoints e z r ∈ (extChartAt (𝓡 n) (c r)).source ∧ Φ z r ∈ B r := by
    refine eventually_all.2 fun r => ((continuous_apply r).continuousAt.eventually_mem
      ((isOpen_extChartAt_target (e r)).mem_nhds (hz₀ r))).and (((hcp r).eventually_mem
        ((isOpen_extChartAt_source (c r)).mem_nhds (mem_extChartAt_source _))).and ?_)
    exact ((continuousAt_extChartAt (c r)).tendsto.comp (hcp r)).eventually_mem
      (Metric.closedBall_mem_nhds _ (hη (c r)))
  obtain ⟨ρ, hρ, hρev⟩ := Metric.nhds_basis_closedBall.eventually_iff.1 hev
  set s := Metric.closedBall z₀ ρ
  refine ⟨s, Metric.closedBall_mem_nhds _ hρ, measurableSet_closedBall,
    fun z hz r => (hρev hz r).1, ?_⟩
  let L : (Fin m → EuclideanSpace ℝ (Fin n)) →
      (Fin m → EuclideanSpace ℝ (Fin n)) →L[ℝ] Fin m → EuclideanSpace ℝ (Fin n) := fun z =>
    ContinuousLinearMap.pi fun r =>
      (show EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) from
        tangentCoordChange (𝓡 n) (e r) (c r) (chartPoints e z r)).comp
          (ContinuousLinearMap.proj r)
  refine ⟨fun z => |(L z).det| * G (Φ z), ?_, fun z hz hinj => ?_⟩
  · have hinjOn : InjOn Φ s := fun z hz w hw he => funext fun r => by
      have h1 := (extChartAt (𝓡 n) (c r)).injOn (hρev hz r).2.1 (hρev hw r).2.1 (congrFun he r)
      exact (extChartAt (𝓡 n) (e r)).symm.injOn (hρev hz r).1 (hρev hw r).1 h1
    have hbdd : Bornology.IsBounded (Φ '' s) := by
      refine (Bornology.IsBounded.pi fun r => (Metric.isBounded_closedBall
        (x := extChartAt (𝓡 n) (c r) (c r)) (r := η (c r)))).subset ?_
      rintro _ ⟨z, hz, rfl⟩ r _
      exact (hρev hz r).2.2
    simpa only [smul_eq_mul] using (integrableOn_image_iff_integrableOn_abs_det_fderiv_smul
      volume measurableSet_closedBall (fun z hz => (hasFDerivAt_chartChange e c
        (fun r => (hρev hz r).1) fun r => (hρev hz r).2.1).hasFDerivWithinAt) hinjOn G).1
          (hGint _ hbdd)
  set y := chartPoints e z
  set ζ := Φ z
  have hζt : ∀ r, ζ r ∈ (extChartAt (𝓡 n) (c r)).target := fun r =>
    (extChartAt (𝓡 n) (c r)).map_source (hρev hz r).2.1
  have hζy : ∀ r, (extChartAt (𝓡 n) (c r)).symm (ζ r) = y r := fun r =>
    (extChartAt (𝓡 n) (c r)).left_inv (hρev hz r).2.1
  have hx : (fun r => h (c r) (ζ r)) = ε ∘ y := funext fun r => congrArg ε (hζy r)
  have hsep : ∀ a b, c a = c b → a ≠ b → ζ a ≠ ζ b := fun a b hab hne he =>
    hne (hinj (show y a = y b by rw [← hζy a, ← hζy b, hab, he]))
  have hbound := hG ζ (fun r => (hρev hz r).2.2) hsep
  rw [hx] at hbound
  let A : (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→ₗ[ℝ] ℝ :=
    ∑ j, logarithmicMonomial (ε ∘ y) (p j) •
      ((Θ j (blowupMap (ε ∘ y))).compContinuousLinearMap ((fderiv ℝ blowupMap (ε ∘ y)).comp
        (ContinuousLinearMap.pi fun r =>
          (fderiv ℝ (h (c r)) (ζ r)).comp (ContinuousLinearMap.proj r)))).toAlternatingMap
  have hA : ∀ v, A v = ∑ j, logarithmicMonomial (ε ∘ y) (p j) *
      Θ j (blowupMap (ε ∘ y)) fun i => fderiv ℝ blowupMap (ε ∘ y)
        fun r => fderiv ℝ (h (c r)) (ζ r) (v i r) := fun v => by
    exact (map_sum (⟨⟨fun g => g v, rfl⟩, fun _ _ => rfl⟩ :
      ((Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→ₗ[ℝ] ℝ) →+ ℝ) _ _).trans
        rfl
  rw [← hA] at hbound
  have hframe : (γ y fun i r => tangentCoordChange (𝓡 n) (e r) (y r) (y r)
      (pointsBasis n m i r)) = A (L z ∘ pointsBasis n m) := by
    rw [hval y hinj, hA]
    refine Finset.sum_congr rfl fun j _ => congrArg (_ * ·) ?_
    rw [blowupPullback]
    refine congrArg (Θ j _) (funext fun i => congrArg (fderiv ℝ blowupMap _) (funext fun r => ?_))
    rw [fderiv_comp_extChartAt_symm hε (c r) (hζt r), hζy]
    exact congrArg (mfderiv (𝓡 n) 𝓘(ℝ, EuclideanSpace ℝ (Fin D)) ε (y r))
      (tangentCoordChange_comp ⟨⟨(extChartAt (𝓡 n) (e r)).map_target (hρev hz r).1,
        (hρev hz r).2.1⟩, mem_extChartAt_source _⟩).symm
  rw [hframe, A.eq_smul_basis_det (pointsBasis n m), AlternatingMap.smul_apply,
    ← ContinuousLinearMap.coe_coe, Basis.det_comp, Basis.det_self, smul_eq_mul, mul_one, abs_mul,
    mul_comm]
  exact mul_le_mul_of_nonneg_left hbound (abs_nonneg _)

omit [T2Space N] [CompactSpace N] in
/-- The coefficient of a top form is continuous at distinct points. -/
theorem continuousOn_coefficient (e : Fin m → N)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) :
    ContinuousOn (fun z => γ (chartPoints e z) fun i r => tangentCoordChange (𝓡 n) (e r)
        (chartPoints e z r) (chartPoints e z r) (pointsBasis n m i r))
      {z | (∀ r, z r ∈ (extChartAt (𝓡 n) (e r)).target) ∧ Injective (chartPoints e z)} :=
  ((ContinuousAlternatingMap.apply ℝ (Fin m → EuclideanSpace ℝ (Fin n)) ℝ
    (pointsBasis n m)).continuous.comp_continuousOn (hγ.1 e).continuousOn)

/-- **A form of top degree with logarithmic corners is absolutely integrable over
configurations.** -/
theorem isConfigurationIntegrable_of_isLogForm (oN : Manifold.Orientation (𝓡 n) N)
    {γ : (Fin m → N) → (Fin m → EuclideanSpace ℝ (Fin n)) [⋀^Fin (0 * (n + 1) + m * n)]→L[ℝ] ℝ}
    (hγ : IsLogForm γ) :
    letI := emptyChartedSpace n
    haveI := emptyIsManifold n
    IsConfigurationIntegrable (emptyOrientation n) oN
      (fun (_ : Fin 0 → Empty) y (w : Fin (0 * (n + 1) + m * n) → ConfigurationVector n 0 m) =>
        (γ y fun i => (w i).2 : ℂ)) := by
  let := emptyChartedSpace n
  have := emptyIsManifold n
  refine ⟨(Supplements.isTopForm_snd (F := fun _ y w => (γ y w : ℂ)) fun _ y =>
    ⟨(Complex.ofRealCLM.compContinuousAlternatingMap (γ y)).toAlternatingMap, fun _ =>
      rfl⟩).isConfigurationForm, fun c e => ?_⟩
  classical
  let V := Fin m → EuclideanSpace ℝ (Fin n)
  let ρ := fun r => ((Manifold.chartPartition (𝓡 n) N).1 (e r))
  let W : V → ℝ := fun z => (∏ r, ρ r (chartPoints e z r)) *
    ∏ r, Manifold.frameSign (oN.toFun (chartPoints e z r)) fun a =>
      tangentCoordChange (𝓡 n) (e r) (chartPoints e z r) (chartPoints e z r)
        (EuclideanSpace.single (Fin.cast finrank_euclideanSpace_fin a) 1)
  let K : V → ℝ := fun z => γ (chartPoints e z) fun i r =>
    tangentCoordChange (𝓡 n) (e r) (chartPoints e z r) (chartPoints e z r) (pointsBasis n m i r)
  let T : Set V := {z | (∀ r, z r ∈ (extChartAt (𝓡 n) (e r)).target) ∧
    Injective (chartPoints e z)}
  have hTm : MeasurableSet T := by
    refine (measurableSet_injective (t := univ.pi fun r => (extChartAt (𝓡 n) (e r)).target)
      (MeasurableSet.univ_pi fun r => (isOpen_extChartAt_target (e r)).measurableSet)
      (chartPoints e) fun r => ?_).congr (by
        ext z
        exact ⟨fun h => ⟨fun r => h.1 r (mem_univ r), h.2⟩, fun h => ⟨fun r _ => h.1 r, h.2⟩⟩)
    exact (continuousOn_extChartAt_symm (e r)).comp (continuous_apply r).continuousOn
      fun z hz => hz r (mem_univ r)
  have hρsrc : ∀ r, tsupport (ρ r) ⊆ (extChartAt (𝓡 n) (e r)).source := fun r => by
    rw [extChartAt_source]
    exact (Manifold.chartPartition (𝓡 n) N).2 (e r)
  have hW1 : ∀ z, |W z| ≤ 1 := fun z => by
    simp only [W, abs_mul, Finset.abs_prod]
    refine mul_le_one₀ (Finset.prod_le_one (fun r _ => abs_nonneg _) fun r _ => ?_)
      (Finset.prod_nonneg fun r _ => abs_nonneg _) (le_of_eq (Finset.prod_eq_one fun r _ =>
        abs_frameSign _ _))
    rw [abs_of_nonneg ((Manifold.chartPartition (𝓡 n) N).1.nonneg _ _)]
    exact (Manifold.chartPartition (𝓡 n) N).1.le_one _ _
  have hcont : ContinuousOn (fun z => (W z * K z : ℂ)) T := by
    have hp : ∀ r, ContinuousOn (fun z => chartPoints e z r) T := fun r =>
      (continuousOn_extChartAt_symm (e r)).comp (continuous_apply r).continuousOn
        fun z (hz : z ∈ T) => hz.1 r
    refine (Complex.continuous_ofReal.comp_continuousOn
      ((continuousOn_finsetProd _ fun r _ => (ρ r).contMDiff.continuous.comp_continuousOn
        (hp r)).mul (continuousOn_finsetProd _ fun r _ => ?_))).mul
          (Complex.continuous_ofReal.comp_continuousOn (continuousOn_coefficient e hγ))
    have h := (continuousOn_frameSign_tangentCoordChange (𝓡 n) oN (e r)
      ((EuclideanSpace.basisFun (Fin n) ℝ).toBasis.reindex
        (finCongr finrank_euclideanSpace_fin.symm))).comp (hp r)
      fun z (hz : z ∈ T) => (extChartAt (𝓡 n) (e r)).map_target (hz.1 r)
    simpa [Function.comp_def] using h
  let Q : Set V := univ.pi fun r => extChartAt (𝓡 n) (e r) '' tsupport (ρ r)
  have hQ : IsCompact Q := isCompact_univ_pi fun r =>
    (isClosed_tsupport _).isCompact.image_of_continuousOn
      ((continuousOn_extChartAt (e r)).mono (hρsrc r))
  have hzero : ∀ z ∈ T \ (T ∩ Q), (W z * K z : ℂ) = 0 := by
    rintro z ⟨hz, hnQ⟩
    have : ∏ r, ρ r (chartPoints e z r) = 0 := by
      by_contra hne
      refine hnQ ⟨hz, fun r _ => ⟨_, subset_tsupport _
        (Finset.prod_ne_zero_iff.1 hne r (Finset.mem_univ r)),
        (extChartAt (𝓡 n) (e r)).right_inv (hz.1 r)⟩⟩
    simp [W, this]
  have hall : IntegrableOn (fun z => (W z * K z : ℂ)) (T ∩ Q) := by
    refine hQ.induction_on (p := fun t => IntegrableOn _ (T ∩ t) volume) (by simp)
      (fun t t' htt' h => h.mono_set (inter_subset_inter_right _ htt'))
      (fun t t' h h' => by rw [inter_union_distrib_left]; exact h.union h') fun z₀ hz₀ => ?_
    obtain ⟨s, hs, hsm, -, B, hB, hbd⟩ := exists_local_bound e hγ (z₀ := z₀) fun r => by
      obtain ⟨x, hx, hxe⟩ := hz₀ r (mem_univ r)
      exact hxe ▸ (extChartAt (𝓡 n) (e r)).map_source (hρsrc r hx)
    refine ⟨s, mem_nhdsWithin_of_mem_nhds hs, Integrable.mono'
      (hB.mono_set inter_subset_right)
      ((hcont.mono inter_subset_left).aestronglyMeasurable (hTm.inter hsm)) ?_⟩
    filter_upwards [ae_restrict_mem (hTm.inter hsm)] with z hz
    rw [norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs, Real.norm_eq_abs]
    exact (mul_le_of_le_one_left (abs_nonneg _) (hW1 z)).trans (hbd z hz.2 hz.1.2)
  have hT : IntegrableOn (fun z => (W z * K z : ℂ)) T := hall.of_forall_sdiff_eq_zero hTm hzero
  have : IsFiniteMeasure (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1)))) :=
    ⟨by simp [volume_pi]⟩
  refine ((Integrable.comp_snd hT
    (volume : Measure (Fin 0 → EuclideanSpace ℝ (Fin (n + 1))))).mono_measure
      (le_of_eq ?_)).congr (Eventually.of_forall fun u => ?_)
  · have hset : configurationTarget (n := n) c e = univ ×ˢ T := by
      ext u
      exact ⟨fun h => ⟨mem_univ _, h.2.1, h.2.2.2⟩,
        fun h => ⟨fun v => v.elim0, h.2.1, injective_of_subsingleton _, h.2.2⟩⟩
    rw [hset, Measure.volume_eq_prod, ← Measure.prod_restrict, Measure.restrict_univ]
  · simp only [configurationIntegrand, configurationSign, W, K, Finset.univ_eq_empty,
      Finset.prod_empty, one_mul, Complex.ofReal_mul]
    congr 2
    exact congrArg (γ _) (funext fun i => funext fun r =>
      (configurationFrame_snd _ _ _ _ i r).symm)

end QuantisationTheory.BVBFV

end
