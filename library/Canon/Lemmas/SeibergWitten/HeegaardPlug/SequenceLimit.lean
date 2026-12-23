/-
Limits of the zeros of a sequence of solutions.
-/
import Canon.Lemmas.EmbeddedContact.Nearby.BoxCongr
import Canon.Lemmas.EmbeddedContact.ThickCurve.UniqueZeros
import Canon.Lemmas.EmbeddedContact.WeightedCurve.Diagonal
import Canon.Lemmas.EmbeddedContact.WeightedCurve.RaisedForm
import Canon.Lemmas.FloerAnalysis.IND.Chart
import Canon.Lemmas.SeibergWitten.HeegaardPlug.PathSequence

/-!
# Limits of the zeros

Near the points where the fields of a sequence of solutions become steady, the zeros of the spinors
tend to holomorphic curves, for a subsequence. The curve does not depend on the chart of the
surface, and it is unique.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsBoxAt.exists_isBox`: coordinates for a given chart.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.exists_tendstoZeros`: limits for a given chart.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.eventually_eq`: the curve is unique.
* `SeibergWitten.HeegaardPlug.PathSequence.TendstoAt.comp`: subsequences tend to the same curve.
-/

open Complex EmbeddedContact Filter Manifold MeasureTheory Metric Set Topology
open FloerAnalysis SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug

variable {M S : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M}

namespace PathSequence

variable {P : PathSequence o} [TopologicalSpace S] [ChartedSpace ℂ S] {Φ : ℂ × S → ℝ × M}
  {N N' : ℂ → S → ℕ∞} {q : ℂ × S} {κ κ' : OpenPartialHomeomorph S ℂ}

/-- A change of charts in the second variable. -/
theorem exists_chart_change (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source)
    (hκ' : κ' ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq' : q.2 ∈ κ'.source) {W : Set (ℂ × ℂ)}
    (hW : IsOpen W) (hqW : (q.1, κ' q.2) ∈ W) : ∃ V, IsOpen V ∧ (q.1, κ q.2) ∈ V ∧
      V ⊆ univ ×ˢ (κ.symm ≫ₕ κ').source ∧ MapsTo (fun x => (x.1, κ' (κ.symm x.2))) V W ∧
      ∀ x ∈ V, AnalyticAt ℂ (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2))) x ∧
        Function.Injective (fderiv ℂ (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2))) x) := by
  have hT := ChartChange.contDiffOn hκ hκ'
  have hΘ (x : ℂ × ℂ) (hx : x ∈ univ ×ˢ (κ.symm ≫ₕ κ').source) :
      AnalyticAt ℂ (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2))) x :=
    analyticAt_fst.prod ((hT.contDiffAt ((κ.symm ≫ₕ κ').open_source.mem_nhds
      hx.2)).analyticAt.fun_comp analyticAt_snd)
  refine ⟨univ ×ˢ (κ.symm ≫ₕ κ').source ∩ (fun x => (x.1, κ' (κ.symm x.2))) ⁻¹' W,
    ContinuousOn.isOpen_inter_preimage (fun x hx => (hΘ x hx).continuousAt.continuousWithinAt)
      (isOpen_univ.prod (κ.symm ≫ₕ κ').open_source) hW,
    ⟨⟨mem_univ _, ChartChange.apply_mem_source hq hq'⟩, ?_⟩, inter_subset_left,
    fun x hx => hx.2, fun x hx => ⟨hΘ x hx.1, ?_⟩⟩
  · simpa [κ.left_inv hq]
  · have h1 := (hT.contDiffAt ((κ.symm ≫ₕ κ').open_source.mem_nhds hx.1.2)).differentiableAt
      (by simp)
    have h2 : HasFDerivAt (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2)))
        ((ContinuousLinearMap.fst ℂ ℂ ℂ).prod
          (deriv (κ' ∘ κ.symm) x.2 • ContinuousLinearMap.snd ℂ ℂ ℂ)) x :=
      hasFDerivAt_fst.prodMk (h1.hasDerivAt.comp_hasFDerivAt x hasFDerivAt_snd)
    have h3 := ChartChange.deriv_ne_zero hκ hκ' (κ.map_target hx.1.2.1) hx.1.2.2
    rw [κ.right_inv hx.1.2.1] at h3
    rw [h2.fderiv, injective_iff_map_eq_zero]
    rintro ⟨v, w⟩ hv
    simpa [h3] using hv

/-- **Coordinates** for a given chart of the surface. -/
theorem IsBoxAt.exists_isBox (h : P.IsBoxAt Φ q)
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source) :
    ∃ V, IsOpen V ∧ (q.1, κ q.2) ∈ V ∧ V ⊆ univ ×ˢ κ.target ∧
      ∀ᶠ n in atTop, IsBox (leftMul (P.field n).isFrame (P.field n).field) V
        (fun x => Φ (x.1, κ.symm x.2)) fun _ => I • ContinuousLinearMap.id ℝ (ℂ × ℂ) := by
  obtain ⟨κ', hκ', hq', W, hW, hqW, hb⟩ := h
  obtain ⟨V, hV, hqV, hVs, hVW, hΘ⟩ := exists_chart_change hκ hq hκ' hq' hW hqW
  refine ⟨V, hV, hqV, fun x hx => ⟨mem_univ _, (hVs hx).2.1⟩, hb.mono fun n hn => ?_⟩
  have hd (x) (hx : x ∈ V) : fderiv ℝ (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2))) x =
      (fderiv ℂ (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2))) x).restrictScalars ℝ :=
    ((hΘ x hx).1.differentiableAt.hasFDerivAt.restrictScalars ℝ).fderiv
  refine (hn.comp (Ψ := fun x => (x.1, κ' (κ.symm x.2))) hW hV (fun x hx => ?_)
    (fun x hx y hy h => ?_) hVW (fun x hx => ?_) contDiffOn_const fun x hx u => ?_).congr hV
      fun x hx => ?_
  · exact ((hΘ x hx).1.contDiffAt.restrict_scalars ℝ).contDiffWithinAt
  · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 h
    exact Prod.ext h1 ((κ.symm ≫ₕ κ').injOn (hVs hx).2 (hVs hy).2 h2)
  · rw [hd x hx]
    exact (hΘ x hx).2
  · rw [hd x hx]
    exact map_smul (fderiv ℂ (fun x : ℂ × ℂ => (x.1, κ' (κ.symm x.2))) x) I u
  · exact congrArg (fun p => Φ (x.1, p)) (κ'.left_inv (hVs hx).2.2).symm

/-- **Limits** for a given chart of the surface. -/
theorem TendstoAt.exists_tendstoZeros (h : P.TendstoAt Φ N q)
    (hκ : κ ∈ IsManifold.maximalAtlas 𝓘(ℂ) ω S) (hq : q.2 ∈ κ.source) :
    ∃ W f, IsOpen W ∧ (q.1, κ q.2) ∈ W ∧ W ⊆ univ ×ˢ κ.target ∧
      TendstoZeros W (fun n => (fun x => Φ (x.1, κ.symm x.2)) ⁻¹' P.smallSet n)
        (fun n => boxForm (fun x => Φ (x.1, κ.symm x.2)) (P.form n)) f ∧
      ∀ x ∈ W, N x.1 (κ.symm x.2) = analyticOrderAt (fun w => f (x.1, w)) x.2 := by
  obtain ⟨κ', hκ', hq', W, f, hW, hqW, -, hf, hN⟩ := h
  obtain ⟨V, hV, hqV, hVs, hVW, hΘ⟩ := exists_chart_change hκ hq hκ' hq' hW hqW
  have h1 (x) (hx : x ∈ V) : κ'.symm (κ' (κ.symm x.2)) = κ.symm x.2 := κ'.left_inv (hVs hx).2.2
  refine ⟨V, _, hV, hqV, fun x hx => ⟨mem_univ _, (hVs hx).2.1⟩, hf.comp hV
    (fun x hx => (hΘ x hx).1) hVW (fun x hx => (hΘ x hx).2) (fun n x hx h2 => ?_)
    (fun n x hx v w => ?_), fun x hx => ?_⟩
  · simpa [h1 x hx] using h2
  · have h3 : (fun x => Φ (x.1, κ.symm x.2)) =ᶠ[𝓝 x]
        (fun x => Φ (x.1, κ'.symm x.2)) ∘ fun x => (x.1, κ' (κ.symm x.2)) := by
      filter_upwards [hV.mem_nhds hx] with y hy
      simp only [Function.comp_apply, h1 y hy]
    rw [boxForm_apply, boxForm_apply, boxDeriv_congr h3,
      boxDeriv_comp_of_injective _ (hΘ x hx).1 (hΘ x hx).2, h1 x hx]
    rfl
  · have h2 := hN _ (hVW hx)
    have h3 := ((ChartChange.contDiffOn hκ hκ').contDiffAt
      ((κ.symm ≫ₕ κ').open_source.mem_nhds (hVs hx).2)).analyticAt
    have h4 := ChartChange.deriv_ne_zero hκ hκ' (κ.map_target (hVs hx).2.1) (hVs hx).2.2
    rw [κ.right_inv (hVs hx).2.1] at h4
    rw [← h1 x hx, h2]
    exact (analyticOrderAt_comp_of_deriv_ne_zero (f := fun w => f (x.1, w)) h3 h4).symm

/-- **The curve is unique.** -/
theorem TendstoAt.eventually_eq (h : P.TendstoAt Φ N q) (h' : P.TendstoAt Φ N' q) :
    ∀ᶠ x in 𝓝 q, N x.1 x.2 = N' x.1 x.2 := by
  obtain ⟨κ, hκ, hq, W, f, hW, hqW, -, hf, hN⟩ := h
  obtain ⟨W', f', hW', hqW', -, hf', hN'⟩ := h'.exists_tendstoZeros hκ hq
  obtain ⟨u, hu, hu0, he⟩ := (hf.mono (V := W ∩ W') inter_subset_left).exists_eventuallyEq_mul
    (hW.inter hW') (hf'.mono inter_subset_right) ⟨hqW, hqW'⟩
  have h2 : Tendsto (fun x : ℂ × S => (x.1, κ x.2)) (𝓝 q) (𝓝 (q.1, κ q.2)) :=
    continuousAt_fst.prodMk ((κ.continuousAt hq).comp continuousAt_snd)
  filter_upwards [h2.eventually (hu.eventually_analyticAt.and ((hu.continuousAt.eventually_ne
    hu0).and (he.eventually_nhds.and ((hW.inter hW').mem_nhds ⟨hqW, hqW'⟩)))),
    continuousAt_snd.eventually_mem (κ.open_source.mem_nhds hq)] with x ⟨h3, h4, h5, h6⟩ h7
  have hl {g : ℂ × ℂ → ℂ} (hg : AnalyticAt ℂ g (x.1, κ x.2)) :
      AnalyticAt ℂ (fun w => g (x.1, w)) (κ x.2) :=
    hg.fun_comp_of_eq (analyticAt_const.prod analyticAt_id) rfl
  have h8 : (fun w => f' (x.1, w)) =ᶠ[𝓝 (κ x.2)] (fun w => u (x.1, w)) * fun w => f (x.1, w) :=
    (Continuous.tendsto' (by fun_prop) _ _ rfl :
      Tendsto (fun w => (x.1, w)) (𝓝 (κ x.2)) (𝓝 (x.1, κ x.2))).eventually h5
  have h9 := hN _ h6.1
  have h10 := hN' _ h6.2
  rw [analyticOrderAt_congr h8, analyticOrderAt_mul (hl h3) (hl (hf.analyticOnNhd _ h6.1)),
    (hl h3).analyticOrderAt_eq_zero.2 h4, zero_add, κ.left_inv h7] at h10
  rw [κ.left_inv h7] at h9
  exact h9.trans h10.symm

/-- The orders matter near the point alone. -/
theorem TendstoAt.congr (h : P.TendstoAt Φ N q) (hN : ∀ᶠ x in 𝓝 q, N x.1 x.2 = N' x.1 x.2) :
    P.TendstoAt Φ N' q := by
  obtain ⟨κ, hκ, hqκ, W, f, hW, hqW, hWκ, hf, hf'⟩ := h
  have h1 : ∀ᶠ x in 𝓝 (q.1, κ q.2), N x.1 (κ.symm x.2) = N' x.1 (κ.symm x.2) := by
    have h2 : Tendsto (fun x : ℂ × ℂ => (x.1, κ.symm x.2)) (𝓝 (q.1, κ q.2)) (𝓝 q) := by
      have h3 := (κ.continuousAt_symm (κ.map_source hqκ)).tendsto
      rw [κ.left_inv hqκ] at h3
      exact (continuousAt_fst.tendsto).prodMk_nhds (h3.comp continuousAt_snd.tendsto)
    exact h2.eventually hN
  obtain ⟨V, hV, hVo, hqV⟩ := _root_.eventually_nhds_iff.1 h1
  exact ⟨κ, hκ, hqκ, W ∩ V, f, hW.inter hVo, ⟨hqW, hqV⟩, inter_subset_left.trans hWκ,
    hf.mono inter_subset_left, fun x hx => (hV x hx.2).symm.trans (hf' x hx.1)⟩

/-- Convergence at a point is convergence near it. -/
theorem TendstoAt.eventually (h : P.TendstoAt Φ N q) : ∀ᶠ x in 𝓝 q, P.TendstoAt Φ N x := by
  obtain ⟨κ, hκ, hqκ, W, f, hW, hqW, h⟩ := h
  have h2 : Tendsto (fun x : ℂ × S => (x.1, κ x.2)) (𝓝 q) (𝓝 (q.1, κ q.2)) :=
    (continuousAt_fst.prodMk ((κ.continuousAt hqκ).comp continuousAt_snd))
  filter_upwards [h2.eventually (hW.mem_nhds hqW),
    continuousAt_snd.eventually_mem (κ.open_source.mem_nhds hqκ)] with x hx hx'
  exact ⟨κ, hκ, hx', W, f, hW, hx, h⟩

/-- A subsequence tends to the same curve, also if finitely many terms are changed. -/
theorem TendstoAt.comp {φ ψ χ : ℕ → ℕ} {hφ : StrictMono φ} (h : (P.comp hφ).TendstoAt Φ N q)
    (hψ : StrictMono ψ) (hχ : StrictMono χ) (he : ψ =ᶠ[atTop] φ ∘ χ) :
    (P.comp hψ).TendstoAt Φ N q := by
  obtain ⟨κ, hκ, hqκ, W, f, hW, hqW, hWκ, hf, hN⟩ := h
  refine ⟨κ, hκ, hqκ, W, f, hW, hqW, hWκ, ?_, hN⟩
  exact {
    analyticOnNhd := hf.analyticOnNhd
    frequently_ne := hf.frequently_ne
    eventually_notMem := fun K hK hKW hf0 => by
      filter_upwards [hχ.tendsto_atTop.eventually (hf.eventually_notMem K hK hKW hf0), he]
        with n hn hn'
      have h1 : (P.comp hψ).smallSet n = (P.comp hφ).smallSet (χ n) := congrArg P.smallSet hn'
      rwa [h1]
    eventually_eq := fun D m hD hDW hm => by
      filter_upwards [hχ.tendsto_atTop.eventually (hf.eventually_eq D m hD hDW hm), he]
        with n hn hn'
      have h1 : (P.comp hψ).form n = (P.comp hφ).form (χ n) := congrArg P.form hn'
      rwa [h1] }

/-- Coordinates for subsequences. -/
theorem IsBoxAt.comp {φ : ℕ → ℕ} (h : P.IsBoxAt Φ q) (hφ : StrictMono φ) :
    (P.comp hφ).IsBoxAt Φ q := by
  obtain ⟨κ, hκ, hqκ, V, hV, hqV, h1⟩ := h
  exact ⟨κ, hκ, hqκ, V, hV, hqV, hφ.tendsto_atTop.eventually h1⟩

variable [MeasurableSpace M] [BorelSpace M] {D : ℝ} {x : M} {φ : ℕ → ℕ}

/-- Subsequences are steady. -/
theorem IsSteadyAt.comp (h : P.IsSteadyAt D x) (hφ : StrictMono φ) :
    (P.comp hφ).IsSteadyAt D x where
  exists_eq := by
    obtain ⟨N, hN⟩ := h.exists_eq
    refine ⟨N, hN.mono fun y hy n hn => ?_⟩
    obtain ⟨h1, h2, h3⟩ := hy (φ n) (hn.trans hφ.le_apply)
    obtain ⟨h4, h5, -⟩ := hy (φ N) hφ.le_apply
    exact ⟨fun k => (h1 k).trans (h4 k).symm, h2.trans h5.symm, h3⟩
  exists_isPathOn := by
    obtain ⟨U, hU, h1⟩ := h.exists_isPathOn
    exact ⟨U, hU, fun S => hφ.tendsto_atTop.eventually (h1 S)⟩

/-- Subsequences have bounded masses. -/
theorem IsBoundedAt.comp (h : P.IsBoundedAt x) (hφ : StrictMono φ) : (P.comp hφ).IsBoundedAt x :=
  fun S => by
    obtain ⟨U, hU, C, hC⟩ := h S
    exact ⟨U, hU, C, hφ.tendsto_atTop.eventually hC⟩

end PathSequence

end SeibergWitten.HeegaardPlug
