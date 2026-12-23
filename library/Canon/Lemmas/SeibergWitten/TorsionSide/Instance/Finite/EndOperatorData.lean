/-
The coefficients of the linearised equations on the ends of a datum.
-/
import Canon.Lemmas.SeibergWitten.Cylinder.EndFredholm
import Canon.Lemmas.SeibergWitten.Cylinder.EndSolutions
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedParallel
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Level
import Canon.Lemmas.SeibergWitten.TorsionSide.Instance.Nearby.EndBounds

/-!
# The linearised equations at a monopole with an end

Let a field have the direction of the field of the ends beyond a depth and let a configuration
tend to the constant solution along the ends.  Beyond the depth the ends are flat up to rotation
for the field, so the part of order zero of the linearised operator at the configuration is
bounded, as are the derivatives of the direction.  A manifold with such ends has infinite volume,
the reference is the constant solution there, and two monopoles differ by a triple of class
`L²_1`.

## Main results

* `SeibergWitten.Cylinder.IsVolumeEnd.measure_univ_eq_top`: infinite volume.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.isCylindricalEnd`: the cylindrical end of the
  field beyond the depth.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.memLp_top_linearizationField_of_tendsto`: the
  coefficients.
* `SeibergWitten.TorsionSide.TorusManifold.PreData.exists_bound_frameDeriv_direction_of_eq`: the
  direction.
* `SeibergWitten.Cylinder.exists_jet_of_memLp_sub`: jets of differences.
* `SeibergWitten.Cylinder.IsEndMonopole.exists_jet_sub`: differences of monopoles.
-/

open scoped Manifold ContDiff Quaternion Topology ENNReal
open Set Filter Quaternion Manifold MeasureTheory Module

noncomputable section

namespace SeibergWitten.Cylinder

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {U V : Set M} {τ : M → ℝ}

/-- A region flat up to rotation is one for every field with the same direction there. -/
theorem IsRotatedFlatRegion.congr_direction (h : IsRotatedFlatRegion he u U) (hV : IsOpen V)
    (hVU : V ⊆ U) (hd : ∀ x ∈ V, direction he v x = direction he u x) :
    IsRotatedFlatRegion he v V := by
  have hev : ∀ x ∈ V, direction he v =ᶠ[𝓝 x] direction he u := fun x hx =>
    eventually_of_mem (hV.mem_nhds hx) hd
  refine ⟨hV, (h.contMDiffOn_direction.mono hVU).congr hd, fun x hx => ?_, fun x hx => ?_,
    fun x hx => ?_, fun x hx i j => ?_⟩
  · rw [hd x hx]
    exact h.direction_two x (hVU hx)
  · simp only [hd x hx]
    exact h.sum_direction_sq x (hVU hx)
  · rw [← h.frameDeriv_direction x (hVU hx)]
    unfold frameDeriv
    rw [(hev x hx).mfderiv_eq]
    rfl
  · have hf : ∀ k, flatField he v k =ᶠ[𝓝 x] flatField he u k := fun k => by
      filter_upwards [hev x hx] with y hy
      simp only [flatField, hy]
      rfl
    rw [(hf i).mlieBracket_vectorField_eq (hf j)]
    exact h.mlieBracket_flatField x (hVU hx) i j

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [SigmaCompactSpace M]

/-- **A manifold with a volume end has infinite volume**: by translation invariance a bump has
one positive integral wherever it lies on the end. -/
theorem IsVolumeEnd.measure_univ_eq_top (h : IsVolumeEnd he τ) {x₀ : M} (hx₀ : 1 < τ x₀) :
    frameVolume e univ = ⊤ := by
  have := isLocallyFiniteMeasure_frameVolume he
  have := isOpenPosMeasure_frameVolume he
  by_contra htop
  have : IsFiniteMeasure (frameVolume e) := ⟨lt_top_iff_ne_top.2 htop⟩
  set f : ℝ → ℝ := fun t => max 0 (1 - |t|) with hf
  have hfc : Continuous f := by fun_prop
  have hf0 : ∀ t ∉ Icc (-1 : ℝ) 1, f t = 0 := fun t ht => by
    rw [mem_Icc, ← abs_le, not_le] at ht
    exact max_eq_left (by linarith)
  have hnn : ∀ t, 0 ≤ f t := fun t => le_max_left _ _
  have hle : ∀ t, ‖f t‖ ≤ 1 := fun t => by
    rw [Real.norm_eq_abs, abs_of_nonneg (hnn t)]
    exact max_le zero_le_one (by linarith [abs_nonneg t])
  have hm : ∀ a, Continuous fun x => f (τ x - a) := fun a =>
    hfc.comp (h.contMDiff.continuous.sub continuous_const)
  have hlim : Tendsto (fun n : ℕ => ∫ x, f (τ x - n) ∂frameVolume e) atTop
      (𝓝 (∫ _, (0 : ℝ) ∂frameVolume e)) := by
    refine tendsto_integral_of_dominated_convergence (fun _ => 1)
      (fun n => (hm n).aestronglyMeasurable) (integrable_const 1)
      (fun n => ae_of_all _ fun x => hle _) (ae_of_all _ fun x => ?_)
    refine tendsto_const_nhds.congr' ?_
    obtain ⟨N, hN⟩ := exists_nat_gt (τ x + 1)
    filter_upwards [eventually_ge_atTop N] with n hn
    refine (hf0 _ fun hx => ?_).symm
    linarith [hx.1, (Nat.cast_le (α := ℝ)).2 hn]
  rw [integral_zero] at hlim
  have hconst : (fun n : ℕ => ∫ x, f (τ x - n) ∂frameVolume e) =ᶠ[atTop]
      fun _ => ∫ x, f (τ x - τ x₀) ∂frameVolume e := by
    filter_upwards [eventually_ge_atTop 2] with n hn
    exact h.integral_comp_sub_eq hfc hf0
      (by linarith [show (2 : ℝ) ≤ n from mod_cast hn]) (by linarith)
  have h0 := tendsto_nhds_unique ((tendsto_congr' hconst).1 hlim) tendsto_const_nhds
  refine absurd h0.symm (ne_of_gt ((hm (τ x₀)).integral_pos_of_hasCompactSupport_nonneg_nonzero
    (HasCompactSupport.intro (h.isCompact_le (τ x₀ + 1)) fun x hx => hf0 _ fun hx' => ?_)
    (fun x => hnn _) (x := x₀) ?_))
  · simp only [mem_ofPred_eq, not_le] at hx
    linarith [hx'.2]
  · simp [hf]

/-- **Configurations with square integrable differences differ by a jet of class `L²_1`.** -/
theorem exists_jet_of_memLp_sub {f g : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ f)
    (hg : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ)) ∞ g)
    (h0 : MemLp (fun x => f x - g x) 2 (frameVolume e))
    (h1 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i g x) 2 (frameVolume e)) :
    ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he), ∀ᵐ x ∂frameVolume e,
      J.1 x = (pairToTriple (f x - g x),
        fun i => pairToTriple (frameDeriv e i f x - frameDeriv e i g x)) := by
  have hD : ContMDiff I 𝓘(ℝ, ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) ∞ fun x => pairToTriple (f x - g x) :=
    pairToTriple.contMDiff.comp (hf.sub hg)
  set F : M → (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) × (Fin 3 → ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) := fun x =>
    (pairToTriple (f x - g x), fun i => pairToTriple (frameDeriv e i f x - frameDeriv e i g x))
  have hA := pairToTriple.comp_memLp' h0
  have hB := memLp_pi_iff.2 fun i => pairToTriple.comp_memLp' (h1 i)
  have hF : MemLp F 2 (frameVolume e) :=
    (hA.norm.add hB.norm).mono' (hA.1.prodMk hB.1) (ae_of_all _ fun x => max_le
      (le_add_of_nonneg_right (norm_nonneg _)) (le_add_of_nonneg_left (norm_nonneg _)))
  have hd : ∀ i, frameDeriv e i (fun y => pairToTriple (f y - g y)) =
      fun x => pairToTriple (frameDeriv e i f x - frameDeriv e i g x) := fun i => funext fun x => by
    rw [frameDeriv_clm_apply e i pairToTriple
      ((hf.sub hg).mdifferentiableAt (by simp)),
      eq_sub_iff_add_eq.2 ((frameDeriv_fun_add e i (f := fun y => f y - g y) (g := g)
        ((hf.sub hg).mdifferentiableAt (by simp))
        (hg.mdifferentiableAt (by simp))).symm.trans
          (congrArg (fun F => frameDeriv e i F x) (funext fun y => sub_add_cancel (f y) (g y))))]
  refine ⟨sobolevJetOf he F hF fun i => ?_, hF.coeFn_toLp⟩
  have h := isWeakFrameDeriv_frameDeriv he i (hD.of_le (by simp))
  rw [hd i] at h
  exact h

/-- **Two monopoles of one field differ by a jet of class `L²_1`.** -/
theorem IsEndMonopole.exists_jet_sub {η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ}
    {R f g : M → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : IsEndMonopole he v η R f) (hg : IsEndMonopole he v η R g) :
    MemLp (fun x => f x - g x) 2 (frameVolume e) ∧
      (∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i g x) 2 (frameVolume e)) ∧
      ∃ J : ↥(frameSobolevJets (ℍ[ℝ] × (Fin 3 → ℝ) × ℝ) he), ∀ᵐ x ∂frameVolume e,
        J.1 x = (pairToTriple (f x - g x),
          fun i => pairToTriple (frameDeriv e i f x - frameDeriv e i g x)) := by
  have h0 : MemLp (fun x => f x - g x) 2 (frameVolume e) :=
    (hf.memLp_sub.sub hg.memLp_sub).ae_eq (ae_of_all _ fun x => by simp)
  have h1 : ∀ i, MemLp (fun x => frameDeriv e i f x - frameDeriv e i g x) 2 (frameVolume e) :=
    fun i => ((hf.memLp_frameDeriv_sub i).sub (hg.memLp_frameDeriv_sub i)).ae_eq
      (ae_of_all _ fun x => by simp)
  exact ⟨h0, h1, exists_jet_of_memLp_sub hf.contMDiff hg.contMDiff h0 h1⟩

end SeibergWitten.Cylinder

namespace SeibergWitten.TorsionSide.TorusManifold.PreData

/-- A constant does not change the derivatives of a function. -/
private theorem frameDeriv_fun_sub_const {P : TorusManifold} (e : Fin 3 → P.Field) (i : Fin 3)
    {f : P.carrier → ℝ} {x : P.carrier} (hf : MDifferentiableAt (𝓡 3) 𝓘(ℝ) f x) (a : ℝ) :
    frameDeriv e i (fun y => f y - a) x = frameDeriv e i f x := by
  rw [show (fun y => f y - a) = fun y => f y + -a from funext fun y => sub_eq_add_neg _ _,
    frameDeriv_fun_add e i (f := f) (g := fun _ => -a) hf mdifferentiableAt_const,
    frameDeriv_fun_const, add_zero]

open Cylinder

variable {P : TorusManifold} {n : ℕ} {b : Basis (Fin n) ℤ P.H} (d : P.PreData b)

/-- With ends there are points at every depth. -/
theorem exists_exhaustion_eq (hE : P.numEnds ≠ 0) {a : ℝ} (ha : 0 < a) :
    ∃ x, d.exhaustion x = a :=
  ⟨P.endMap ⟨0, Nat.pos_of_ne_zero hE⟩ (d.endCoord _) (Pi.single 2 a),
    (d.exhaustion_endMap _ (by simpa using ha)).trans (by simp)⟩

/-- The ends are volume ends. -/
theorem isVolumeEnd : IsVolumeEnd d.isFrame d.exhaustion :=
  (d.isRotatedFlatRegion.isTurningRegion d.contMDiff_direction_endField).isVolumeEnd
    d.contMDiff_exhaustion d.isCompact_le d.abs_frameDeriv_eq

/-- **With ends the volume is infinite.** -/
theorem frameVolume_univ (hE : P.numEnds ≠ 0) : frameVolume d.frame univ = ⊤ := by
  obtain ⟨x, hx⟩ := d.exists_exhaustion_eq hE (two_pos (α := ℝ))
  exact d.isVolumeEnd.measure_univ_eq_top (x₀ := x) (by rw [hx]; exact one_lt_two)

/-- **A configuration near the reference along the ends tends to the constant solution.** -/
theorem tendsto_of_rate {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)} {T : ℝ} {t : ℕ → ℝ}
    (ht : Tendsto t atTop (𝓝 0))
    (hrate : ∀ (m : ℕ) x, T + m < d.exhaustion x → ‖f x - d.reference x‖ ≤ t m) :
    Tendsto f (comap d.exhaustion atTop) (𝓝 (((2 * Real.sqrt d.strength : ℝ) : ℍ[ℝ]), 0)) := by
  refine Metric.tendsto_nhds.2 fun ε hε => ?_
  obtain ⟨m, hm⟩ := (ht.eventually (gt_mem_nhds hε)).exists
  filter_upwards [preimage_mem_comap (Ioi_mem_atTop (max (T + m) 0))] with x hx
  rw [dist_eq_norm, ← d.reference_eq ((le_max_right _ _).trans_lt hx)]
  exact (hrate m x ((le_max_left _ _).trans_lt hx)).trans_lt hm

/-- A continuous function with a limit along the ends is bounded. -/
theorem exists_bound_of_tendsto {W : Type*} [NormedAddCommGroup W] {f : P.carrier → W}
    (hf : Continuous f) {w : W} (hlim : Tendsto f (comap d.exhaustion atTop) (𝓝 w)) :
    ∃ B : ℝ, ∀ x, ‖f x‖ ≤ B := by
  obtain ⟨R, hR⟩ := eventually_atTop.1
    (eventually_comap.1 (hlim.norm.eventually (gt_mem_nhds (lt_add_one ‖w‖))))
  obtain ⟨B, hB⟩ := ((d.isCompact_le R).image hf.norm).bddAbove
  refine ⟨max B (‖w‖ + 1), fun x => ?_⟩
  rcases le_total (d.exhaustion x) R with hx | hx
  · exact (hB (mem_image_of_mem _ hx)).trans (le_max_left _ _)
  · exact (hR _ hx x rfl).le.trans (le_max_right _ _)

variable {v : P.Field} {T : ℝ}
  (hd : ∀ x, T < d.exhaustion x → direction d.isFrame v x = direction d.isFrame d.endField x)

include hd

/-- Beyond the depth the ends are flat up to rotation for the field. -/
theorem isRotatedFlatRegion_of_direction_eq :
    IsRotatedFlatRegion d.isFrame v {x | max T 0 < d.exhaustion x} :=
  d.isRotatedFlatRegion.congr_direction
    (isOpen_lt continuous_const d.contMDiff_exhaustion.continuous)
    (fun _ hx => (le_max_right T 0).trans_lt hx) fun x hx => hd x ((le_max_left T 0).trans_lt hx)

/-- **Beyond the depth the manifold has a cylindrical end for the field.** -/
theorem isCylindricalEnd :
    IsCylindricalEnd d.isFrame v fun x => d.exhaustion x - max T 0 := by
  have hpos : ∀ {x}, 0 < d.exhaustion x - max T 0 → 0 < d.exhaustion x := fun {x} hx => by
    linarith [le_max_right T 0]
  obtain ⟨N, hN⟩ := d.exists_bound_structureFunction
  refine ⟨d.contMDiff_exhaustion.sub contMDiff_const, fun R => ?_, ?_, ⟨N, fun x _ => hN x⟩,
    fun x hx i => ?_⟩
  · simpa only [sub_le_iff_le_add] using d.isCompact_le (R + max T 0)
  · simpa only [sub_pos] using d.isRotatedFlatRegion_of_direction_eq hd
  · rw [← d.abs_frameDeriv_eq x (hpos hx) i,
      frameDeriv_fun_sub_const d.frame i
        (d.contMDiff_exhaustion.mdifferentiableAt (by simp)) (max T 0)]

omit hd in
/-- A shift of the exhaustion has the same points far along the ends. -/
theorem comap_exhaustion_sub (a : ℝ) :
    comap (fun x => d.exhaustion x - a) atTop = comap d.exhaustion atTop := by
  refine (comap_comap (n := fun t : ℝ => t - a) (m := d.exhaustion)).symm.trans ?_
  congr 1
  simp only [sub_eq_add_neg]
  exact (OrderIso.addRight (-a)).comap_atTop

variable (hv : IsEndField d.isFrame d.endField v)

include hv

/-- **The derivatives of the direction are bounded.** -/
theorem exists_bound_frameDeriv_direction_of_eq :
    ∃ B : ℝ, ∀ x k, ‖frameDeriv d.frame k (direction d.isFrame v) x‖ ≤ B := by
  obtain ⟨B, hB⟩ := d.exists_bound_direction_frameDeriv
  have hdir := contMDiff_direction d.isFrame v hv.contMDiff hv.ne_zero
  have hc : Continuous fun x => ∑ k, ‖frameDeriv d.frame k (direction d.isFrame v) x‖ :=
    continuous_finsetSum _ fun k _ => (continuous_frameDeriv
      (contMDiff_totalSpace_of_isLocalFrameOn d.isFrame k).continuous hdir (by simp)).norm
  obtain ⟨C, hC⟩ := ((d.isCompact_le T).image hc).bddAbove
  refine ⟨max B C, fun x k => ?_⟩
  rcases le_or_gt (d.exhaustion x) T with hx | hx
  · exact ((Finset.single_le_sum (f := fun k => ‖frameDeriv d.frame k (direction d.isFrame v) x‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ k)).trans (hC (mem_image_of_mem _ hx))).trans
      (le_max_right _ _)
  · refine le_trans (le_of_eq ?_) ((hB x k).trans (le_max_left _ _))
    unfold frameDeriv
    rw [(show direction d.isFrame v =ᶠ[𝓝 x] direction d.isFrame d.endField from
      eventually_of_mem ((isOpen_lt continuous_const d.contMDiff_exhaustion.continuous).mem_nhds hx)
        hd).mfderiv_eq]
    rfl

/-- **The part of order zero of the linearised operator is bounded.** -/
theorem memLp_top_linearizationField_of_tendsto {f : P.carrier → ℍ[ℝ] × (Fin 3 → ℝ)}
    (hf : Continuous f) {s : ℝ} (hlim : Tendsto f (comap d.exhaustion atTop) (𝓝 ((s : ℍ[ℝ]), 0))) :
    MemLp (linearizationField d.isFrame v f) ∞ (frameVolume d.frame) := by
  refine memLp_top_linearizationField (s := s) (d.isCylindricalEnd hd) ⟨hv.contMDiff, hv.ne_zero⟩
    hf ?_
  rwa [d.comap_exhaustion_sub]

end SeibergWitten.TorsionSide.TorusManifold.PreData
