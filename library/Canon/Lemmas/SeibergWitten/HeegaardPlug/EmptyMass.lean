/-
The mass of a sequence of solutions where no spinor is small.
-/
import Canon.Lemmas.EmbeddedContact.WeightedCurve.FormCount
import Canon.Lemmas.Manifold.FlowBox
import Canon.Lemmas.SeibergWitten.HeegaardPlug.Coordinates
import Canon.Lemmas.SeibergWitten.HeegaardPlug.MovedMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SequenceMass
import Canon.Lemmas.SeibergWitten.HeegaardPlug.SteadyForm

/-!
# The mass where no spinor is small

Near a steady point the mass of a sequence of solutions is bounded if no spinor is small there near
some time: the number of zeros in a flow box is zero. Then it is bounded along the line of the field
through this point.

## Main results

* `SeibergWitten.HeegaardPlug.PathSequence.IsSteadyAt.isBoundedAt_of_notMem`: no small spinors.
* `SeibergWitten.HeegaardPlug.PathSequence.IsBoundedAt.of_chart`: lines in a product chart.
-/

open EmbeddedContact Filter Manifold Metric Set Topology
open SeibergWitten.VortexSurface
open scoped ContDiff Manifold Matrix

noncomputable section

namespace SeibergWitten.HeegaardPlug.PathSequence

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] {o : Manifold.Orientation (𝓡 3) M} {P : PathSequence o} {D : ℝ} {x : M}
  [MeasurableSpace M] [BorelSpace M]

/-- Points of an open set over which the fields do not change are steady. -/
theorem IsSteadyOn.isSteadyAt {N : ℕ} {O : Set M} (h : P.IsSteadyOn D N O) (hx : x ∈ O) :
    P.IsSteadyAt D x where
  exists_eq := ⟨N, eventually_of_mem (h.isOpen.mem_nhds hx) fun y hy n hn =>
    ⟨h.frame_eq n hn y hy, h.field_eq n hn y hy, h.field_eq n hn y hy ▸ h.dotProduct_self y hy⟩⟩
  exists_isPathOn := ⟨O, h.isOpen.mem_nhds hx, h.isPathOn⟩

variable [CompactSpace M] [T2Space M]

/-- **Where no spinor is small** near one time the mass is bounded. -/
theorem IsSteadyAt.isBoundedAt_of_notMem (h : P.IsSteadyAt D x) {s : ℝ} {U : Set (ℝ × M)}
    (hU : U ∈ 𝓝 (s, x)) (h0 : ∀ᶠ n in atTop, ∀ p ∈ U, p ∉ P.smallSet n) : P.IsBoundedAt x := by
  wlog hs : s = 0 generalizing P s U
  · have h1 : Continuous (raise s : ℝ × M → ℝ × M) := by unfold raise; fun_prop
    refine (this (P := P.shift fun _ => s) (h.shift s) (s := 0) (U := raise s ⁻¹' U)
      (h1.continuousAt (by simpa [raise] using hU)) (h0.mono fun n hn p hp =>
        mem_smallSet_shift.not.2 (hn _ hp)) rfl).of_shift h
  subst hs
  obtain ⟨I, hI, V, hV, hIV⟩ := mem_nhds_prod_iff.1 hU
  obtain ⟨ρ, hρ, hρI⟩ := nhds_basis_closedBall.mem_iff.1 hI
  obtain ⟨N, O, v, hO, hx, hOU, hv, hv1, hvN⟩ := h.exists_unit_field hV
  have hX : ContMDiff (𝓡 3) (𝓡 3).tangent ∞
      fun x => (⟨x, (P.field N).vector (v x) x⟩ : TangentBundle (𝓡 3) M) :=
    .sum_section fun k _ => (contMDiff_pi_space.1 hv k).smul_section
      (contMDiff_totalSpace_of_isLocalFrameOn (P.field N).isFrame k)
  have hX0 : (P.field N).vector (v x) x ≠ 0 := fun h2 => by
    have h3 := (P.field N).coord_vector x (v x)
    rw [h2, map_zero] at h3
    simpa [← h3] using hv1 x
  obtain ⟨f, hf, hf', ⟨r, hr, hfr⟩, rfl, hfO, hfX⟩ := exists_flowBox (F := ℂ) hX hX0
    (by simp [Complex.finrank_real_complex]) (hO.isOpen.mem_nhds hx)
  have h0f : 0 ∈ f.source := hfr ▸ mem_ball_self hr
  -- the weight
  obtain ⟨b, hbs, hbc, hb, hb0, hb1⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (f.open_source.mem_nhds h0f)
  let χ : ContDiffBump (0 : ℝ) := ⟨ρ / 2, ρ, half_pos hρ, half_lt_self hρ⟩
  let g (p : ℝ × ℂ × ℝ) : ℝ := χ p.1 * b p.2
  have hg0 (p : ℝ × ℂ × ℝ) (hp : g p ≠ 0) : p ∈ closedBall 0 ρ ×ˢ tsupport b :=
    ⟨χ.tsupport_eq ▸ subset_tsupport _ (left_ne_zero_of_mul hp),
      subset_tsupport _ (right_ne_zero_of_mul hp)⟩
  have hgs : tsupport g ⊆ closedBall 0 ρ ×ˢ tsupport b :=
    closure_minimal hg0 (isClosed_closedBall.prod (isClosed_tsupport b))
  refine isBoundedAt_of_integral (g := g) (C := 0) ⟨hf, hf'⟩
    (hfr ▸ (convex_ball 0 r).starConvex (mem_ball_self hr)) ?_
    (fun y hy => hO.isSteadyAt (hfO hy)) ((χ.contDiff.comp contDiff_fst).mul (hb.comp contDiff_snd))
    (fun p => mul_nonneg χ.nonneg (hb0 (mem_range_self _)).1)
    (((isCompact_closedBall _ _).prod hbc).of_isClosed_subset (isClosed_tsupport g) hgs)
    (hgs.trans (prod_mono (subset_univ _) hbs)) ?_ h0f ?_
  · filter_upwards [eventually_ge_atTop N] with n hn p hp
    have hy := hfO (f.map_source hp)
    refine (hfX p hp).trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [hO.frame_eq n hn _ hy, hO.field_eq n hn _ hy, hvN _ hy]
  · filter_upwards [h0, hO.eventually_form_eq_zero] with n h2 h3
    have h4 (p : ℝ × ℂ × ℝ) :
        g p ^ 2 * discDensity (P.form n) (fun w => (p.1, f (w, p.2.2))) p.2.1 = 0 := by
      by_cases hp : g p = 0
      · simp [hp]
      · have hy := hfO (f.map_source (hbs (hg0 p hp).2))
        rw [discDensity, h3.1 (p.1, f p.2) hy (h2 _ (hIV ⟨hρI (hg0 p hp).1, hOU hy⟩))]
        simp
    simp [h4]
  · have h2 : χ 0 = 1 := χ.one_of_mem_closedBall (mem_closedBall_self χ.rIn_pos.le)
    simp [g, h2, hb1]

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- **The mass along a line** of a product chart. -/
theorem IsBoundedAt.of_chart {f : OpenPartialHomeomorph (S × ℝ) M}
    (hf : IsSmoothChart (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f) {p : S} {s t : ℝ}
    (h : ∀ u ∈ uIcc s t, (p, u) ∈ f.source ∧ P.IsSteadyAt D (f (p, u)) ∧
      ∀ᶠ n in atTop, ∀ᶠ x in 𝓝 (p, u), mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f x (0, 1) =
        (P.field n).vector ((P.field n).field (f x)) (f x)) (hb : P.IsBoundedAt (f (p, s))) :
    P.IsBoundedAt (f (p, t)) := by
  have h1 : ∀ᶠ n in atTop, ∀ u ∈ uIcc s t, mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, u) (0, 1) =
      (P.field n).vector ((P.field n).field (f (p, u))) (f (p, u)) := by
    refine isCompact_uIcc.induction_on (p := fun s => ∀ᶠ n in atTop, ∀ u ∈ s,
      mfderiv (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (𝓡 3) f (p, u) (0, 1) =
        (P.field n).vector ((P.field n).field (f (p, u))) (f (p, u))) (by simp)
      (fun s t hst ht => ht.mono fun n hn v hv => hn v (hst hv))
      (fun s t hs ht => (hs.and ht).mono fun n hn v hv => hv.elim (hn.1 v) (hn.2 v)) fun u hu => ?_
    obtain ⟨hu, h2, h3⟩ := h u hu
    obtain ⟨N, hN⟩ := h2.exists_eq
    obtain ⟨m, hm, hNm⟩ := (h3.and (eventually_ge_atTop N)).exists
    refine ⟨_, mem_nhdsWithin_of_mem_nhds (((Continuous.prodMk_right p).tendsto u).eventually
      (hm.and ((f.continuousAt hu).eventually hN))), ?_⟩
    filter_upwards [eventually_ge_atTop N] with n hn v ⟨hv, hv'⟩
    refine hv.trans (Finset.sum_congr rfl fun k _ => ?_)
    rw [(hv' n hn).1, (hv' m hNm).1, (hv' n hn).2.1, (hv' m hNm).2.1]
  have h2 (u : ℝ) (hu : u ∈ uIcc 0 (t - s)) : s + u ∈ uIcc s t := by
    rwa [← mem_preimage (f := fun u => s + u), preimage_const_add_uIcc, sub_self]
  have h3 := IsBoundedAt.of_isMIntegralCurveOn (P := P) (D := D) (γ := fun u => f (p, s + u))
    (L := t - s) (by simpa using hb) ?_ fun u hu => (h _ (h2 u hu)).2.1
  · simpa using h3
  · filter_upwards [h1] with n hn u hu
    have h3 := (hf.contMDiffOn.contMDiffAt (f.open_source.mem_nhds
      (h _ (h2 u hu)).1)).mdifferentiableAt (by simp)
    have h4 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓘(ℝ, ℂ).prod 𝓘(ℝ, ℝ)) (fun u => (p, s + u)) u
        ((0 : ℝ →L[ℝ] ℂ).prod (.id ℝ ℝ)) :=
      (hasMFDerivAt_const p u).prodMk ((hasFDerivAt_id u).const_add s).hasMFDerivAt
    exact (h3.hasMFDerivAt.comp u h4).hasMFDerivWithinAt.congr_mfderiv
      (ContinuousLinearMap.ext_ring ((hn _ (h2 u hu)).trans (one_smul ℝ _).symm))

end SeibergWitten.HeegaardPlug.PathSequence
