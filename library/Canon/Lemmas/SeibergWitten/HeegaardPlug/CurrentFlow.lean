/-
The transport of currents along an exact field.
-/
import Canon.Lemmas.FurtherProofs.Exterior.FlowAverage
import Canon.Lemmas.SeibergWitten.HeegaardPlug.LineCurrent

/-!
# Currents are carried along by the flow

A functional on one-forms that sees only their values on a field, and vanishes on differentials, is
invariant under the flow of the field: the values of a form on the field and their transport differ
by the derivative of a function along the field. So the functional vanishes near all points of a
trajectory if it vanishes near one.

## Main result

* `SeibergWitten.HeegaardPlug.ExactField.IsInvariant.vanishesAt`
-/

open Filter Manifold MeasureTheory Set Topology
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.ExactField

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {G : ExactField o}
  {Λ : (M → Fin 3 → ℝ) → ℝ} {γ : ℝ → M}

/-- **Transport along trajectories.** -/
theorem IsInvariant.vanishesAt [T2Space M] [CompactSpace M] (h : G.IsInvariant Λ)
    (hγ : G.IsTrajectory γ) (h1 : G.VanishesAt Λ (γ 0)) (t : ℝ) : G.VanishesAt Λ (γ t) := by
  obtain ⟨Θ, hΘ, hΘ0, hΘX, hΘg, -, -, hΘu⟩ := exists_contMDiff_flow G.contMDiff_vector
    isCompact_univ (fun _ _ => BoundarylessManifold.isInteriorPoint)
    fun x hx => (hx (mem_univ x)).elim
  have hΘt (s : ℝ) : ContMDiff (𝓡 3) (𝓡 3) ∞ (Θ s) := hΘ.comp (contMDiff_const.prodMk contMDiff_id)
  have hu {c : ℝ → M} (hc : G.IsTrajectory c) (s : ℝ) : c s = Θ s (c 0) :=
    hΘu c (-(|s| + 1)) (|s| + 1) ⟨by linarith [abs_nonneg s], by positivity⟩
      (hc.isMIntegralCurveOn _) s ⟨by linarith [neg_abs_le s], by linarith [le_abs_self s]⟩
  have hz {x : M} (hx : G.field x = 0) (s : ℝ) : Θ s x = x :=
    (hu (c := fun _ => x) (isMIntegralCurve_const (by simp [vector, hx])) s).symm
  have hi (x : M) : Θ (-t) (Θ t x) = x := by rw [← hΘg, neg_add_cancel, hΘ0]
  obtain ⟨U, hU, hUΛ⟩ := h1
  refine ⟨Θ (-t) ⁻¹' U, (hΘt _).continuous.continuousAt.preimage_mem_nhds (by
    rwa [hu hγ, hi]), fun η hη hηU => ?_⟩
  let k (x : M) : ℝ := η x ⬝ᵥ G.field x
  have hk : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ k := contMDiff_finsetSum fun i _ =>
    (contMDiff_pi_space.1 hη.contMDiff i).mul (contMDiff_pi_space.1 G.contMDiff i)
  have hk0 {x : M} (hx : G.field x = 0) : ∀ᶠ y in 𝓝 x, ∀ s ∈ uIcc 0 t, k (Θ s y) = 0 :=
    isCompact_uIcc.eventually_forall_of_forall_eventually fun s _ => by
      have h2 : Tendsto (fun p : M × ℝ => Θ p.2 p.1) (𝓝 (x, s)) (𝓝 x) :=
        (hΘ.continuous.comp continuous_swap).tendsto' _ _ (hz hx s)
      filter_upwards [h2.eventually (hη.eventuallyEq x hx)] with p hp
      simp only [k, hp, Pi.zero_apply, zero_dotProduct]
  -- the integral along the trajectories
  let g (x : M) : ℝ := ∫ s in 0..t, k (Θ s x)
  have hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ g := HQFTExterior.contMDiff_flowIntegral hΘ isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) (fun _ x hx => (hx (mem_univ x)).elim) hk 0 t
  have hg0 (x : M) (hx : G.field x = 0) : g =ᶠ[𝓝 x] 0 := by
    filter_upwards [hk0 hx] with y hy
    exact (intervalIntegral.integral_congr hy).trans intervalIntegral.integral_zero
  have hgX (x : M) : G.gradient g x ⬝ᵥ G.field x = k (Θ t x) - k x := by
    have h2 := IsTrajectory.hasDerivAt_gradient (hΘX x) hg 0
    have h3 := HQFTExterior.hasDerivAt_flowIntegral hΘ.continuous hΘg hk.continuous 0 t x 0
    simpa only [add_zero, hΘ0] using h2.unique h3
  -- the form carried along the flow
  let ζ (x : M) : Fin 3 → ℝ := (k (Θ t x) / (G.field x ⬝ᵥ G.field x)) • G.field x
  have hζ : G.IsTestForm ζ := by
    have h2 {x : M} (hx : G.field x = 0) : ζ =ᶠ[𝓝 x] 0 := by
      filter_upwards [hk0 hx] with y hy
      simp [ζ, hy t right_mem_uIcc]
    refine ⟨fun x => ?_, fun x => h2⟩
    by_cases hx : G.field x = 0
    · exact contMDiffAt_const.congr_of_eventuallyEq (h2 hx)
    · have h3 : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ fun x => G.field x ⬝ᵥ G.field x :=
        contMDiff_finsetSum fun i _ =>
          (contMDiff_pi_space.1 G.contMDiff i).mul (contMDiff_pi_space.1 G.contMDiff i)
      exact (((hk.comp (hΘt t)) x).div₀ (h3 x) (by simpa using hx)).smul (G.contMDiff x)
  have hζk (x : M) : ζ x ⬝ᵥ G.field x = k (Θ t x) := by
    by_cases hx : G.field x = 0
    · simp [ζ, hx, (hk0 hx).self_of_nhds t right_mem_uIcc]
    · simp [ζ, smul_dotProduct, hx]
  have hζ0 : Λ ζ = 0 := by
    refine hUΛ ζ hζ ((closure_minimal (fun x hx => ?_)
      ((isClosed_tsupport η).preimage (hΘt t).continuous)).trans fun x hx => ?_)
    · refine subset_tsupport η fun h2 => hx ?_
      simp [ζ, k, h2]
    · have := hηU hx
      rwa [mem_preimage, hi] at this
  -- the two forms differ by a differential, on the field
  have hη' := isTestForm_gradient hg fun x hx =>
    (hg0 x hx).mono fun y hy => hy.trans (hg0 x hx).self_of_nhds.symm
  have h2 : G.IsTestForm (η + G.gradient g) := ⟨hη.contMDiff.add hη'.contMDiff, fun x hx => by
    filter_upwards [hη.eventuallyEq x hx, hη'.eventuallyEq x hx] with y hy hy'
    simp [hy, hy']⟩
  have h3 : G.IsTestForm (ζ - (η + G.gradient g)) :=
    ⟨hζ.contMDiff.sub h2.contMDiff, fun x hx => by
      filter_upwards [hζ.eventuallyEq x hx, h2.eventuallyEq x hx] with y hy hy'
      rw [Pi.sub_apply, hy, hy', sub_self]
      rfl⟩
  have h4 := h.map_add h3 h2
  rw [sub_add_cancel, hζ0, h.map_add hη hη', h.map_gradient hg hg0,
    h.eq_zero_of_dotProduct h3 fun x => by
      rw [Pi.sub_apply, sub_dotProduct, Pi.add_apply, add_dotProduct, hζk, hgX]
      ring] at h4
  linarith

end SeibergWitten.HeegaardPlug.ExactField
