import Canon.Other.Proofs.Lemmas.Manifold.BandMotion
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveDual
import Canon.Other.Proofs.Lemmas.Analysis.RegularLevelCount
import Canon.Other.Proofs.Lemmas.Analysis.InverseFunctionChart
import Canon.Other.Proofs.Lemmas.Knot.SurfaceReidemeister.EventCoordinates
import Canon.Other.Proofs.Skein.Curves

/-!
# Curves in the coordinates of a band

Near a parameter whose point lies in an annular band a smooth curve of the surface is a smooth
curve of the plane seen through the band. It crosses the core of the band transversally exactly
where the second coordinate of that plane curve moves, and a curve that does so is near that
parameter the graph of a smooth function of the second coordinate.

## Main results

* `Canon.IsAnnularBand.exists_lift`
* `Canon.IsAnnularBand.linearIndependent_velocity_iff`
* `Canon.IsAnnularBand.exists_graph`
* `Canon.IsAnnularBand.exists_regular_level`
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon.IsAnnularBand

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {b : ℝ × ℝ → M} {f : ℝ → M} {t : ℝ}
  {w : ℝ → ℝ × ℝ}

/-- The velocity of a curve seen through a band. -/
lemma curveVelocity_of_lift (hb : IsAnnularBand I b) (hw : DifferentiableAt ℝ w t)
    (he : b ∘ w =ᶠ[𝓝 t] f) :
    (curveVelocity I f t : E) = mfderiv 𝓘(ℝ, ℝ × ℝ) I b (w t) (deriv w t) := by
  show (mfderiv 𝓘(ℝ) I f t (1 : ℝ) : E) = _
  rw [← he.mfderiv_eq, mfderiv_comp t (hb.contMDiff.mdifferentiableAt (by simp))
    hw.hasFDerivAt.hasMFDerivAt.mdifferentiableAt, mfderiv_eq_fderiv]
  rfl

/-- A curve crosses the core transversally at a point exactly if the second coordinate of its lift
moves there. -/
theorem linearIndependent_velocity_iff (hb : IsAnnularBand I b) {γ : SimpleClosedCurve I M}
    (hcore : ∀ x, b (x, 0) = γ x) {u : ℝ} (hw : DifferentiableAt ℝ w t) (hwt : w t = (u, 0))
    (he : b ∘ w =ᶠ[𝓝 t] f) :
    LinearIndependent ℝ ![(curveVelocity I f t : E), γ.velocity u] ↔ (deriv w t).2 ≠ 0 := by
  have hγ : γ.velocity u = mfderiv 𝓘(ℝ, ℝ × ℝ) I b ((u, (0 : ℝ))) ((1, 0) : ℝ × ℝ) := by
    have hl : HasDerivAt (fun x : ℝ => (x, (0 : ℝ))) ((1, 0) : ℝ × ℝ) u :=
      (hasDerivAt_id' u).prodMk (hasDerivAt_const u (0 : ℝ))
    have h := hb.curveVelocity_of_lift (f := γ.toFun) (w := fun x : ℝ => (x, (0 : ℝ)))
      hl.differentiableAt (.of_forall hcore)
    have hd : deriv (fun x : ℝ => (x, (0 : ℝ))) u = ((1, 0) : ℝ × ℝ) := hl.deriv
    exact h.trans (congrArg _ hd)
  rw [hb.curveVelocity_of_lift hw he, hγ, hwt]
  let T : ℝ × ℝ →L[ℝ] E := mfderiv 𝓘(ℝ, ℝ × ℝ) I b (u, 0)
  have hT : Injective T := (hb.bijective_mfderiv (u, 0)).1
  set v := deriv w t
  show LinearIndependent ℝ ![T v, T (1, 0)] ↔ v.2 ≠ 0
  rw [LinearIndependent.pair_iff]
  refine ⟨fun h hv => ?_, fun hv s r hsr => ?_⟩
  · refine one_ne_zero (α := ℝ) (h 1 (-v.1) ?_).1
    rw [← map_smul, ← map_smul, ← map_add]
    exact (congrArg T (show (1 : ℝ) • v + (-v.1) • ((1, 0) : ℝ × ℝ) = 0 by
      ext <;> simp [hv])).trans (map_zero T)
  · rw [← map_smul, ← map_smul, ← map_add, ← map_zero T] at hsr
    have h' := hT hsr
    have hs : s = 0 := by
      have := congrArg Prod.snd h'
      simpa [hv] using this
    exact ⟨hs, by simpa [hs] using congrArg Prod.fst h'⟩

variable [I.Boundaryless]

/-- A smooth curve lifts to the plane near a parameter whose point is in the band. -/
theorem exists_lift (hb : IsAnnularBand I b) (hf : ContMDiff 𝓘(ℝ) I ∞ f) {q : ℝ × ℝ}
    (hq : b q = f t) :
    ∃ (w : ℝ → ℝ × ℝ) (V : Set ℝ), IsOpen V ∧ t ∈ V ∧ ContDiffOn ℝ ∞ w V ∧ w t = q ∧
      EqOn (b ∘ w) f V := by
  have hl := hb.isLocalDiffeomorph q
  refine ⟨hl.localInverse ∘ f, f ⁻¹' hl.localInverse.source,
    hl.localInverse_open_source.preimage hf.continuous, ?_, ?_, ?_, fun x hx => ?_⟩
  · rw [mem_preimage, ← hq]
    exact hl.localInverse_mem_source
  · exact (hl.localInverse_contMDiffOn.comp hf.contMDiffOn fun x hx => hx).contDiffOn
  · show hl.localInverse (f t) = q
    rw [← hq]
    exact hl.localInverse_left_inv hl.localInverse_mem_target
  · exact hl.localInverse_right_inv hx

/-- Near a parameter of a transversal crossing of the core a curve is the graph of a smooth
function of the second coordinate, all whose nearby points are taken. -/
theorem exists_graph (hb : IsAnnularBand I b) (hf : ContMDiff 𝓘(ℝ) I ∞ f)
    {γ : SimpleClosedCurve I M}
    (hcore : ∀ x, b (x, 0) = γ x) {u : ℝ} (hu : f t = γ u)
    (h : LinearIndependent ℝ ![(curveVelocity I f t : E), γ.velocity u]) :
    ∃ g : ℝ → ℝ, ContDiff ℝ ∞ g ∧ g 0 = u ∧
      (∀ᶠ x in 𝓝 t, ∃ s, f x = b (g s, s)) ∧ ∀ᶠ s in 𝓝 0, b (g s, s) ∈ range f := by
  obtain ⟨w, V, hV, htV, hw, hwt, he⟩ := hb.exists_lift hf (q := (u, 0))
    (by rw [hcore, hu])
  have hwd : DifferentiableAt ℝ w t := (hw.contDiffAt (hV.mem_nhds htV)).differentiableAt (by simp)
  have hne := (hb.linearIndependent_velocity_iff hcore hwd hwt
    (Filter.eventuallyEq_of_mem (hV.mem_nhds htV) he)).1 h
  have hw2 : ContDiffOn ℝ ∞ (fun x => (w x).2) V := contDiff_snd.comp_contDiffOn hw
  have hd : HasDerivAt (fun x => (w x).2) (deriv w t).2 t :=
    (hasFDerivAt_snd (p := w t)).comp_hasDerivAt t hwd.hasDerivAt
  obtain ⟨ψ, htψ, hψV, hψe, -, hψs⟩ := exists_smoothChart hV hw2 htV
    (show Bijective (fderiv ℝ (fun x => (w x).2) t) from by
      have hlin : ∀ y, fderiv ℝ (fun x => (w x).2) t y = y * (deriv w t).2 := fun y => by
        rw [hd.hasFDerivAt.fderiv]
        simp
      exact ⟨fun a c hac => by rw [hlin, hlin] at hac; exact mul_right_cancel₀ hne hac,
        fun z => ⟨z / (deriv w t).2, by rw [hlin, div_mul_cancel₀ _ hne]⟩⟩)
  have h0 : ψ t = 0 := by rw [hψe htψ]; show (w t).2 = 0; rw [hwt]
  have htgt : ψ.target ∈ 𝓝 (0 : ℝ) := ψ.open_target.mem_nhds (h0 ▸ ψ.map_source htψ)
  obtain ⟨g, hg, hge⟩ := exists_contDiff_eventuallyEq (f := fun s => (w (ψ.symm s)).1) (x := 0)
    (eventually_of_mem htgt fun s hs =>
      contDiffAt_fst.comp s (((hw.contDiffAt (hV.mem_nhds (hψV (ψ.map_target hs)))).comp s
        (hψs.contDiffAt (ψ.open_target.mem_nhds hs)))))
  refine ⟨g, hg, ?_, ?_, ?_⟩
  · rw [hge.self_of_nhds]
    show (w (ψ.symm 0)).1 = u
    rw [← h0, ψ.left_inv htψ, hwt]
  · have hc : Tendsto ψ (𝓝 t) (𝓝 0) := h0 ▸ ψ.continuousAt htψ
    filter_upwards [hc.eventually hge, ψ.open_source.mem_nhds htψ] with x hx hxs
    refine ⟨ψ x, ?_⟩
    rw [hx, ψ.left_inv hxs, hψe hxs, Prod.mk.eta]
    exact (he (hψV hxs)).symm
  · filter_upwards [hge, htgt] with s hs hst
    have hmem := ψ.map_target hst
    refine ⟨ψ.symm s, ?_⟩
    have h2 : (w (ψ.symm s)).2 = s := (hψe hmem).symm.trans (ψ.right_inv hst)
    rw [hs, ← he (hψV hmem)]
    exact congrArg b (Prod.ext rfl h2)

variable [FiniteDimensional ℝ E] [IsManifold I ∞ M] [T2Space M]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- Finitely many curves cross some positive level of a band below one, each time with moving
second coordinate. -/
theorem exists_regular_level (hb : IsAnnularBand I b) {ι : Type*} [Countable ι] {f : ι → ℝ → M}
    (hf : ∀ i, ContMDiff 𝓘(ℝ) I ∞ (f i)) :
    ∃ s₀ ∈ Ioo (0 : ℝ) 1, ∀ i (w : ℝ → ℝ × ℝ) t, DifferentiableAt ℝ w t → (w t).2 = s₀ →
      b ∘ w =ᶠ[𝓝 t] f i → (deriv w t).2 ≠ 0 := by
  -- the imaginary part of the dual map measures the level
  let φ : ℝ → ℝ := fun s => (Band.phase s : ℂ).im
  have hφ : ContDiff ℝ ∞ φ := Complex.imCLM.contDiff.comp Band.contDiff_phase
  let g : ι → ℝ → ℝ := fun i t => (dualMap b (f i t) : ℂ).im
  have hg : ∀ i, ContDiff ℝ ∞ (g i) := fun i =>
    Complex.imCLM.contDiff.comp ((hb.contMDiff_dualMap.comp (hf i)).contDiff)
  have hnull := volume_iUnion_critical_eq_zero (f := g) (s := fun _ => univ)
    fun i x _ => (hg i).differentiable (by simp) x
  set N := ⋃ i, g i '' {x ∈ univ | deriv (g i) x = 0}
  obtain ⟨s₀, hs₀, hN⟩ : ∃ s₀ ∈ Ioo (0 : ℝ) 1, φ s₀ ∉ N := by
    by_contra hcon
    push Not at hcon
    have hd0 : HasDerivAt φ
        ((Band.phase 0 : ℂ) * ((4 * Real.pi : ℝ) * Complex.I)).im 0 :=
      Complex.imCLM.hasFDerivAt.comp_hasDerivAt 0 Band.hasDerivAt_phase_zero
    have hne : ((Band.phase 0 : ℂ) * ((4 * Real.pi : ℝ) * Complex.I)).im ≠ 0 := by
      have h0 : Band.phase 0 = Circle.exp Real.pi := Band.phase_eq_exp_pi_iff.2 rfl
      rw [h0, Circle.coe_exp, Complex.exp_pi_mul_I]
      simp [Real.pi_ne_zero]
    obtain ⟨s₁, hs₁, hφ₁⟩ : ∃ s₁ ∈ Ioo (0 : ℝ) 1, φ s₁ ≠ φ 0 := by
      have h1 : ∀ᶠ s in 𝓝[≠] (0 : ℝ), φ s ≠ φ 0 := hd0.eventually_ne hne
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), φ s ≠ φ 0 :=
        h1.filter_mono (nhdsWithin_mono _ fun x hx => ne_of_gt (mem_Ioi.1 hx))
      exact ((eventually_mem_set.2 (Ioo_mem_nhdsGT one_pos)).and h2).exists
    have hsub : uIcc (φ 0) (φ s₁) ⊆ N ∪ {φ 0, φ s₁} := fun y hy => by
      obtain ⟨s, hs, rfl⟩ := intermediate_value_uIcc hφ.continuous.continuousOn hy
      rw [uIcc_of_le hs₁.1.le] at hs
      rcases hs.1.eq_or_lt with rfl | h0
      · exact .inr (.inl rfl)
      · exact .inl (hcon s ⟨h0, hs.2.trans_lt hs₁.2⟩)
    have hz := MeasureTheory.measure_mono_null hsub
      (MeasureTheory.measure_union_null hnull ((Set.toFinite _).measure_zero _))
    rw [Real.volume_interval, ENNReal.ofReal_eq_zero, abs_nonpos_iff, sub_eq_zero] at hz
    exact hφ₁ hz
  refine ⟨s₀, hs₀, fun i w t hw hwt he hz => hN (mem_iUnion.2 ⟨i, t, ⟨trivial, ?_⟩, ?_⟩)⟩
  · have hev : g i =ᶠ[𝓝 t] fun x => φ (w x).2 := he.mono fun x hx => by
      show (dualMap b (f i x) : ℂ).im = _
      rw [← hx, comp_apply, hb.dualMap_apply]
    rw [hev.deriv_eq]
    have hd : HasDerivAt (fun x => (w x).2) (deriv w t).2 t :=
      (hasFDerivAt_snd (p := w t)).comp_hasDerivAt t hw.hasDerivAt
    show deriv (φ ∘ fun x => (w x).2) t = 0
    rw [((hφ.differentiable (by simp) _).hasDerivAt.comp t hd).deriv, hz, mul_zero]
  · show (dualMap b (f i t) : ℂ).im = φ s₀
    rw [← he.self_of_nhds, comp_apply, hb.dualMap_apply, hwt]

end Canon.IsAnnularBand

end
