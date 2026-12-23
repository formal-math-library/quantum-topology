/-
The two-forms of the zeros tend to graphs.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.BoxChart
import Canon.Lemmas.Manifold.SmallSupports
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceCurves
import Canon.Lemmas.SeibergWitten.MovingPath.WedgeGraph

/-!
# Weak convergence to graphs

Let the zeros of a sequence of solutions tend to a holomorphic curve that consists of single sheets.
Then the integrals of a two-form against those of the zeros tend to the sum of its integrals over
the sheets.

## Main result

* `SeibergWitten.HeegaardPlug.PathSequence.tendsto_wedge`
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

open MovingPath

/-- Near a simple zero there is at most one zero on each line. -/
private theorem eventually_eq_of_eq_zero {f : ℂ × ℂ → ℂ} {p : ℂ × ℂ} (hf : AnalyticAt ℂ f p)
    (h : analyticOrderAt (fun w => f (p.1, w)) p.2 = 1) :
    ∀ᶠ x in 𝓝 (p, p), x.1.1 = x.2.1 → f x.1 = 0 → f x.2 = 0 → x.1 = x.2 := by
  have h1 : AnalyticAt ℂ (fun w => f (p.1, w)) p.2 :=
    hf.fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have h2 : fderiv ℂ f p (0, 1) ≠ 0 := by
    have h3 : HasDerivAt (fun w => f (p.1, w)) (fderiv ℂ f p (0, 1)) p.2 :=
      hf.differentiableAt.hasFDerivAt.comp_hasDerivAt p.2
        ((hasDerivAt_const p.2 p.1).prodMk (hasDerivAt_id p.2))
    rw [← h3.deriv]
    have h4 := analyticOrderAt_deriv_of_pos (n := 0) h1 (by simpa using h)
    exact (h1.deriv.analyticOrderAt_eq_zero).1 h4
  have h3 := norm_pos_iff.2 h2
  filter_upwards [hf.hasStrictFDerivAt.isLittleO.def (half_pos h3)] with x h4 h5 h6 h7
  have h8 : x.1 - x.2 = (x.1.2 - x.2.2) • (0, 1) := by ext <;> simp [h5]
  have h9 : ‖((0, 1) : ℂ × ℂ)‖ = 1 := by simp
  rw [h6, h7, h8, map_smul, sub_zero, zero_sub, norm_neg, norm_smul, norm_smul, h9, mul_one] at h4
  have h10 : ‖x.1.2 - x.2.2‖ = 0 := by nlinarith [norm_nonneg (x.1.2 - x.2.2)]
  exact Prod.ext h5 (sub_eq_zero.1 (norm_eq_zero.1 h10))

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]

/-- The derivative of a sheet in coordinates. -/
private theorem mfderiv_sheet [IsManifold (𝓡 3) ∞ M] {Ψ : ℂ × ℂ → ℝ × M} {V : Set (ℂ × ℂ)}
    (hV : IsOpen V) {X : M → ℝ × EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ × EuclideanSpace ℝ (Fin 3)}
    {J : ℂ × ℂ → ℂ × ℂ →L[ℝ] ℂ × ℂ} (hΨ : IsBox X V Ψ J) {y : ℂ → ℂ} {ζ : ℂ} (hζ : (ζ, y ζ) ∈ V)
    (hy : DifferentiableAt ℂ y ζ) {γ : ℂ → ℝ × M} (hγ : γ =ᶠ[𝓝 ζ] fun x => Ψ (x, y x)) (u : ℂ) :
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) γ ζ u = boxDeriv Ψ (ζ, y ζ) (u, deriv y ζ * u) := by
  have h1 : HasFDerivAt (fun x => (x, y x)) _ ζ :=
    (hasFDerivAt_id (𝕜 := ℝ) ζ).prodMk (hy.hasDerivAt.hasFDerivAt.restrictScalars ℝ)
  have h2 : HasMFDerivAt 𝓘(ℝ, ℂ × ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) Ψ (ζ, y ζ) (boxDeriv Ψ (ζ, y ζ)) :=
    hΨ.mfderiv_eq hV hζ ▸ ((hΨ.contMDiffOn.contMDiffAt (hV.mem_nhds hζ)).mdifferentiableAt
      (by simp)).hasMFDerivAt
  rw [((h2.comp ζ h1.hasMFDerivAt).congr_of_eventuallyEq hγ).mfderiv, mul_comm]
  rfl

variable [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {k : Type*}

/-- The value of the two-form `θ` on the derivative of the sheet `y`. -/
private def sheetValue (Φ : ℂ × S → ℝ × M) (E : ExactField o) (y : ℂ → S) (θ : PathForm M)
    (ζ : ℂ) : ℝ :=
  let A : ℂ → ℝ × EuclideanSpace ℝ (Fin 3) :=
    mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => Φ (ζ, y ζ)) ζ
  θ.apply E.isFrame (Φ (ζ, y ζ)) (A 1) (A I)

variable [MeasurableSpace M] [BorelSpace M] [Fintype k]

/-- The integrals of the two-form `θ` against those of the zeros tend to the sum of its integrals
over the sheets `y`. -/
private structure TendstoSheets (P : PathSequence o) (Φ : ℂ × S → ℝ × M) (Ω : Set (ℂ × S))
    (E : ExactField o) (y : k → ℂ → S) (θ : PathForm M) : Prop where
  eventually_integrable : ∀ᶠ n in atTop, Integrable
    (fun p : ℝ × M => θ.wedge (.ofForm E.frame (P.form n)) p.1 p.2)
      (volume.prod (frameVolume E.frame))
  integrableOn (j : k) : IntegrableOn (sheetValue Φ E (y j) θ) {ζ | (ζ, y j ζ) ∈ Ω}
  tendsto_integral : Tendsto (fun n => ∫ p : ℝ × M, θ.wedge (.ofForm E.frame (P.form n)) p.1 p.2
    ∂(volume.prod (frameVolume E.frame))) atTop
      (𝓝 (∑ j, ∫ ζ in {ζ | (ζ, y j ζ) ∈ Ω}, sheetValue Φ E (y j) θ ζ))

variable {P : PathSequence o} {Φ : ℂ × S → ℝ × M} {N : ℂ → S → ℕ∞} {Ω : Set (ℂ × S)}
  {E : ExactField o} {y : k → ℂ → S} {D : ℝ}

private theorem TendstoSheets.zero : TendstoSheets P Φ Ω E y 0 := by
  have h1 (j : k) : sheetValue Φ E (y j) 0 = 0 := funext fun ζ => by
    simp [sheetValue, PathForm.apply]
  constructor <;> simp [h1, PathForm.wedge, IntegrableOn]

private theorem TendstoSheets.add {θ θ' : PathForm M} (h : TendstoSheets P Φ Ω E y θ)
    (h' : TendstoSheets P Φ Ω E y θ') : TendstoSheets P Φ Ω E y (θ + θ') := by
  have h1 (j : k) : sheetValue Φ E (y j) (θ + θ') =
      fun ζ => sheetValue Φ E (y j) θ ζ + sheetValue Φ E (y j) θ' ζ := funext fun ζ => by
    simp only [sheetValue, PathForm.apply, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]
    ring
  have h2 (τ : PathForm M) (t : ℝ) (x : M) :
      (θ + θ').wedge τ t x = θ.wedge τ t x + θ'.wedge τ t x := by
    simp only [PathForm.wedge, Prod.fst_add, Prod.snd_add, Pi.add_apply, add_dotProduct]
    ring
  refine ⟨?_, fun j => ?_, ?_⟩
  · filter_upwards [h.eventually_integrable, h'.eventually_integrable] with n h3 h4
    simp only [h2]
    exact h3.add h4
  · rw [h1]
    exact (h.integrableOn j).add (h'.integrableOn j)
  · simp only [h1, integral_add (h.integrableOn _) (h'.integrableOn _), Finset.sum_add_distrib]
    refine (h.tendsto_integral.add h'.tendsto_integral).congr' ?_
    filter_upwards [h.eventually_integrable, h'.eventually_integrable] with n h3 h4
    simp only [h2]
    exact (integral_add h3 h4).symm

variable [T2Space M] [CompactSpace M] [TopologicalSpace S] [ChartedSpace ℂ S]
  [IsManifold 𝓘(ℂ) ω S] {q : ℂ × S}

/-- The convergence for two-forms with small supports. -/
private theorem exists_mem_nhds_forall_tendstoSheets (hΩ : IsOpen Ω) (hinj : InjOn Φ Ω)
    (hq : q ∈ Ω) (hB : P.IsBoxAt Φ q) (hst : P.IsSteadyAt D (Φ q).2) (hb : P.IsBoundedAt (Φ q).2)
    (hL : P.TendstoAt Φ N q)
    (hy : ∀ j ζ, (ζ, y j ζ) ∈ Ω → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (y j) ζ)
    (hyd : ∀ i j ζ, (ζ, y i ζ) ∈ Ω → y i ζ = y j ζ → i = j)
    (hyN : ∀ x ∈ Ω, ((∃ j, y j x.1 = x.2) → N x.1 x.2 = 1) ∧ ((∀ j, y j x.1 ≠ x.2) → N x.1 x.2 = 0))
    (hE : ∀ n, P.field n = E) :
    ∃ U ∈ 𝓝 (Φ q), ∀ θ : PathForm M, θ.IsTest → θ.closedSupport ⊆ U →
      TendstoSheets P Φ Ω E y θ := by
  set κ := chartAt ℂ q.2
  have hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S := IsManifold.chart_mem_maximalAtlas q.2
  have hqκ : q.2 ∈ κ.source := mem_chart_source ℂ q.2
  obtain ⟨V₁, hV₁, hq1, -, hbox⟩ := hB.exists_isBox hκ hqκ
  obtain ⟨V₂, f, hV₂, hq2, hV₂κ, hf, hfN⟩ := hL.exists_tendstoZeros hκ hqκ
  obtain ⟨ρ, hρ, C, hC⟩ := exists_isThickCurve_ball hB hst hb hκ hqκ
  set Φκ : ℂ × ℂ → ℝ × M := fun x => Φ (x.1, κ.symm x.2)
  have hb₁ : IsBox (leftMul E.isFrame E.field) V₁ Φκ
      fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
    obtain ⟨n, hn⟩ := hbox.exists
    exact hE n ▸ hn
  have hD (j : k) : IsOpen {ζ | (ζ, y j ζ) ∈ Ω} := isOpen_iff_mem_nhds.2 fun ζ hζ =>
    (continuousAt_id.prodMk (hy j ζ hζ).continuousAt).preimage_mem_nhds (hΩ.mem_nhds hζ)
  -- near `q` the zeros are a graph
  obtain ⟨D', y₀, hD', hy₀, hfy⟩ : ∃ (D' : Set ℂ) (y₀ : ℂ → ℂ), IsOpen D' ∧
      DifferentiableOn ℂ y₀ D' ∧ ∀ᶠ p in 𝓝 (q.1, κ q.2), p.1 ∈ D' ∧ (p.2 ≠ y₀ p.1 → f p ≠ 0) ∧
        (p.2 = y₀ p.1 → analyticOrderAt (fun w => f (p.1, w)) p.2 = 1) := by
    have hl (p : ℂ × ℂ) (hp : p ∈ V₂) : AnalyticAt ℂ (fun w => f (p.1, w)) p.2 :=
      (hf.analyticOnNhd p hp).fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
    have hN := hfN _ hq2
    simp only [κ.left_inv hqκ] at hN
    by_cases h : ∃ j, y j q.1 = q.2
    · obtain ⟨j, hj⟩ := id h
      have hqD : q.1 ∈ {ζ | (ζ, y j ζ) ∈ Ω} ∩ y j ⁻¹' κ.source :=
        ⟨by simpa only [mem_ofPred_eq, hj] using hq, by simpa only [mem_preimage, hj] using hqκ⟩
      have hjc : ContinuousOn (y j) {ζ | (ζ, y j ζ) ∈ Ω} := fun ζ hζ =>
        (hy j ζ hζ).continuousAt.continuousWithinAt
      have hjD : IsOpen ({ζ | (ζ, y j ζ) ∈ Ω} ∩ y j ⁻¹' κ.source) :=
        hjc.isOpen_inter_preimage (hD j) κ.open_source
      have hjy : DifferentiableOn ℂ (fun ζ => κ (y j ζ))
          ({ζ | (ζ, y j ζ) ∈ Ω} ∩ y j ⁻¹' κ.source) := fun ζ hζ =>
        (((contMDiffAt_of_mem_maximalAtlas hκ hζ.2).mdifferentiableAt (by simp)).comp ζ
          (hy j ζ hζ.1)).differentiableAt.differentiableWithinAt
      have ht : Tendsto (fun p : ℂ × ℂ => (p.1, κ (y j p.1))) (𝓝 (q.1, κ q.2))
          (𝓝 (q.1, κ q.2)) := by
        have h1 : ContinuousAt (fun ζ => (ζ, κ (y j ζ))) q.1 := continuousAt_id.prodMk
          (hjy.differentiableAt (hjD.mem_nhds hqD)).continuousAt
        have h2 : ContinuousAt (fun p : ℂ × ℂ => (p.1, κ (y j p.1))) (q.1, κ q.2) :=
          ContinuousAt.comp (f := Prod.fst) (x := (q.1, κ q.2)) h1 continuousAt_fst
        simpa only [ContinuousAt, hj] using h2
      refine ⟨_, _, hjD, hjy, ?_⟩
      filter_upwards [(tendsto_id.prodMk_nhds ht).eventually (eventually_eq_of_eq_zero
        (hf.analyticOnNhd _ hq2) (hN ▸ (hyN q hq).1 h)), ht.eventually (hV₂.mem_nhds hq2),
        continuousAt_fst.eventually (hjD.mem_nhds hqD)] with p h1 h2 h3
      have h4 : analyticOrderAt (fun w => f (p.1, w)) (κ (y j p.1)) = 1 := by
        rw [← hfN _ h2]
        simp only [κ.left_inv h3.2]
        exact (hyN _ h3.1).1 ⟨j, rfl⟩
      have h5 : f (p.1, κ (y j p.1)) = 0 :=
        apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun w => f (p.1, w)) (by simp [h4])
      exact ⟨h3, fun h6 h7 => h6 (congrArg Prod.snd (h1 rfl h7 h5)), fun h6 => by rwa [h6]⟩
    · have h1 : f (q.1, κ q.2) ≠ 0 := (hl _ hq2).analyticOrderAt_eq_zero.1
        (hN ▸ (hyN q hq).2 (not_exists.1 h))
      refine ⟨univ, fun _ => κ q.2 + 1, isOpen_univ, differentiableOn_const _, ?_⟩
      filter_upwards [(hf.analyticOnNhd _ hq2).continuousAt.eventually_ne h1,
        continuousAt_snd.eventually_ne (by simp : (q.1, κ q.2).2 ≠ κ q.2 + 1)] with p h2 h3
      exact ⟨mem_univ _, fun _ => h2, fun h4 => absurd h4 h3⟩
  have hV₃ : IsOpen {x : ℂ × ℂ | x.2 ∈ κ.target ∧ (x.1, κ.symm x.2) ∈ Ω} :=
    (continuousOn_fst.prodMk (κ.continuousOn_symm.comp continuousOn_snd
      fun x hx => hx)).isOpen_inter_preimage (κ.open_target.preimage continuous_snd) hΩ
  obtain ⟨V, hVs, hV, hqV⟩ := _root_.mem_nhds_iff.1 (inter_mem hfy (inter_mem (hV₁.mem_nhds hq1)
    (inter_mem (hV₂.mem_nhds hq2) (inter_mem (ball_mem_nhds _ hρ)
      (hV₃.mem_nhds ⟨κ.map_source hqκ, by rwa [κ.left_inv hqκ]⟩)))))
  have hb₀ := hb₁.mono (V := V) fun x hx => (hVs hx).2.1
  have hVW : V ⊆ ball (q.1, κ q.2) ρ := fun x hx => (hVs hx).2.2.2.1
  have hC' : ∀ᶠ n in atTop, ContinuousOn (boxForm Φκ (P.form n)) V :=
    hC.mono fun n hn => hn.1.contDiffOn.continuousOn.mono hVW
  refine ⟨Φκ '' V, (hb₀.chart hV).open_source.mem_nhds ⟨_, hqV, ?_⟩, fun θ hθ hs => ?_⟩
  · change Φ (q.1, κ.symm (κ q.2)) = Φ q
    rw [κ.left_inv hqκ]
  obtain ⟨hi, hlim⟩ := PathForm.tendsto_integral_wedge E.isFrame hV hb₀ hVW isOpen_ball
    isBounded_ball (hf.mono fun x hx => (hVs hx).2.2.1) (hC.mono fun n hn => ⟨hn.1, hn.2.1⟩) hD' hy₀
    (fun p hp => (hVs hp).1) hθ hs
  set F : ℂ → ℝ := fun x => θ.apply E.isFrame (Φκ (x, y₀ x)) (boxDeriv Φκ (x, y₀ x) (1, deriv y₀ x))
    (boxDeriv Φκ (x, y₀ x) (I, deriv y₀ x * I))
  -- the parts of the graph on the sheets
  let G (i : k) : Set ℂ := {ζ | (ζ, y₀ ζ) ∈ V ∧ y i ζ = κ.symm (y₀ ζ)}
  have h1 (i : k) (p : ℂ × ℂ) (hp : p ∈ V) (hip : y i p.1 = κ.symm p.2) : p.2 = y₀ p.1 := by
    by_contra h
    have h2 := (hyN (p.1, κ.symm p.2) (hVs hp).2.2.2.2.2).1 ⟨i, hip⟩
    rw [hfN p (hVs hp).2.2.1] at h2
    exact (hVs hp).1.2.1 h (apply_eq_zero_of_analyticOrderAt_ne_zero (f := fun w => f (p.1, w))
      (h2.trans_ne one_ne_zero))
  have h2 (ζ : ℂ) (hζ : (ζ, y₀ ζ) ∈ V) : ∃ i, ζ ∈ G i := by
    by_contra! h
    have h3 := (hyN (ζ, κ.symm (y₀ ζ)) (hVs hζ).2.2.2.2.2).2 fun i hi => h i ⟨hζ, hi⟩
    rw [hfN _ (hVs hζ).2.2.1, (hVs hζ).1.2.2 rfl] at h3
    exact one_ne_zero h3
  have hGD (i : k) : G i ⊆ {ζ | (ζ, y i ζ) ∈ Ω} := fun ζ hζ => by
    rw [mem_ofPred_eq, hζ.2]
    exact (hVs hζ.1).2.2.2.2.2
  have h3 (i : k) (ζ : ℂ) (hζ : ζ ∈ G i) : ∀ᶠ x in 𝓝 ζ, x ∈ G i := by
    have h3 : y i ζ ∈ κ.source := by
      rw [hζ.2]
      exact κ.map_target (hVs hζ.1).2.2.2.2.1
    have h4 := (hy i ζ (hGD i hζ)).continuousAt
    have h5 : ContinuousAt (fun x => (x, κ (y i x))) ζ :=
      continuousAt_id.prodMk ((κ.continuousAt h3).comp h4)
    have h6 : (ζ, κ (y i ζ)) ∈ V := by
      rw [hζ.2, κ.right_inv (hVs hζ.1).2.2.2.2.1]
      exact hζ.1
    filter_upwards [h5.eventually (hV.mem_nhds h6), h4.eventually (κ.open_source.mem_nhds h3)] with
      x h7 h8
    have h9 : κ (y i x) = y₀ x := h1 i _ h7 (κ.left_inv h8).symm
    exact ⟨h9 ▸ h7, by rw [← h9, κ.left_inv h8]⟩
  have hG (i : k) : IsOpen (G i) := isOpen_iff_mem_nhds.2 (h3 i)
  have h4 (i : k) : EqOn (sheetValue Φ E (y i) θ) F (G i) := fun ζ hζ => by
    have h5 := mfderiv_sheet hV hb₀ hζ.1 (hy₀.differentiableAt (hD'.mem_nhds (hVs hζ.1).1.1))
      (γ := fun ζ => Φ (ζ, y i ζ)) ((h3 i ζ hζ).mono fun x hx => congrArg (fun p => Φ (x, p)) hx.2)
    have h6 : Φ (ζ, y i ζ) = Φκ (ζ, y₀ ζ) := congrArg (fun p => Φ (ζ, p)) hζ.2
    rw [sheetValue, h5, h5, h6, mul_one]
  have h5 (i : k) (ζ : ℂ) (hζ : ζ ∈ {ζ | (ζ, y i ζ) ∈ Ω} \ G i) : sheetValue Φ E (y i) θ ζ = 0 := by
    refine PathForm.apply_eq_zero E.isFrame (fun h => hζ.2 ?_) _ _
    obtain ⟨p, hp, h6⟩ := hs h
    obtain ⟨rfl, h7⟩ := Prod.ext_iff.1 (hinj (hVs hp).2.2.2.2.2 hζ.1 h6)
    have h8 := h1 i p hp h7.symm
    exact ⟨h8 ▸ hp, h8 ▸ h7.symm⟩
  refine ⟨?_, fun i => ?_, ?_⟩
  · exact hC'.mono fun n hn => PathForm.integrable_wedge E.isFrame hV hb₀ hθ hs hn
  · exact ((hi.mono_set fun ζ hζ => hζ.1).congr_fun (h4 i).symm (hG i).measurableSet)
      |>.of_forall_sdiff_eq_zero (hD i).measurableSet (h5 i)
  · have h6 : {x | (x, y₀ x) ∈ V} = ⋃ i, G i :=
      subset_antisymm (fun ζ hζ => mem_iUnion.2 (h2 ζ hζ)) (iUnion_subset fun i ζ hζ => hζ.1)
    rw [h6, integral_iUnion_fintype (fun i => (hG i).measurableSet) (fun i j hij => ?_)
      fun i => hi.mono_set fun ζ hζ => hζ.1] at hlim
    · convert! hlim using 3 with i
      rw [setIntegral_eq_of_subset_of_forall_sdiff_eq_zero (hD i).measurableSet (hGD i) (h5 i)]
      exact setIntegral_congr_fun (hG i).measurableSet (h4 i)
    · exact disjoint_left.2 fun ζ h7 h8 => hij (hyd i j ζ (hGD i h7) (h7.2.trans h8.2.symm))

/-- **The two-forms of the zeros tend to graphs** if the limit consists of single sheets. -/
theorem tendsto_wedge (hΩ : IsOpen Ω) (hinj : InjOn Φ Ω) (hB : ∀ x ∈ Ω, P.IsBoxAt Φ x)
    (hst : ∀ x ∈ Ω, P.IsSteadyAt D (Φ x).2) (hb : ∀ x ∈ Ω, P.IsBoundedAt (Φ x).2)
    (hL : ∀ x ∈ Ω, P.TendstoAt Φ N x)
    (hy : ∀ j ζ, (ζ, y j ζ) ∈ Ω → MDifferentiableAt 𝓘(ℂ) 𝓘(ℂ) (y j) ζ)
    (hyd : ∀ i j ζ, (ζ, y i ζ) ∈ Ω → y i ζ = y j ζ → i = j)
    (hyN : ∀ x ∈ Ω, ((∃ j, y j x.1 = x.2) → N x.1 x.2 = 1) ∧ ((∀ j, y j x.1 ≠ x.2) → N x.1 x.2 = 0))
    (hE : ∀ n, P.field n = E) {θ : PathForm M} (hθ : θ.IsTest) (hs : θ.closedSupport ⊆ Φ '' Ω) :
    Tendsto (fun n => ∫ p : ℝ × M, θ.wedge (.ofForm E.frame (P.form n)) p.1 p.2
      ∂(volume.prod (frameVolume E.frame))) atTop (𝓝 (∑ j, ∫ ζ in {ζ | (ζ, y j ζ) ∈ Ω},
        let A : ℂ → ℝ × EuclideanSpace ℝ (Fin 3) :=
          mfderiv 𝓘(ℝ, ℂ) (𝓘(ℝ, ℝ).prod (𝓡 3)) (fun ζ => Φ (ζ, y j ζ)) ζ
        θ.apply E.isFrame (Φ (ζ, y j ζ)) (A 1) (A I))) := by
  obtain ⟨R, hR⟩ := hθ.isCompact_closedSupport.exists_bound_of_continuousOn continuousOn_fst
  refine (induction_on_tsupport (I := 𝓘(ℝ, ℝ).prod (𝓡 3))
    (p := fun g => TendstoSheets P Φ Ω E y (fun t x => (g (t, x)).1, fun t x => (g (t, x)).2))
    (hθ.smooth_fst.prodMk_space hθ.smooth_snd) hθ.isCompact_closedSupport .zero (fun _ _ => .add)
    fun x hx => ?_).tendsto_integral
  obtain ⟨q, hq, rfl⟩ := hs hx
  obtain ⟨U, hU, h1⟩ := exists_mem_nhds_forall_tendstoSheets hΩ hinj hq (hB q hq) (hst q hq)
    (hb q hq) (hL q hq) hy hyd hyN hE
  refine ⟨U, hU, fun g hg hgU => h1 _ ⟨?_, ?_, R + 1, fun t ht => ?_⟩ (hgU.trans inter_subset_left)⟩
  · exact (ContinuousLinearMap.fst ℝ _ _).contMDiff.comp hg
  · exact (ContinuousLinearMap.snd ℝ _ _).contMDiff.comp hg
  · have h2 (x : M) : g (t, x) = 0 := image_eq_zero_of_notMem_tsupport fun h => by
      have := hR _ (hgU h).2
      rw [Real.norm_eq_abs] at this
      linarith
    exact ⟨funext fun x => congrArg Prod.fst (h2 x), funext fun x => congrArg Prod.snd (h2 x)⟩

end SeibergWitten.HeegaardPlug.PathSequence
