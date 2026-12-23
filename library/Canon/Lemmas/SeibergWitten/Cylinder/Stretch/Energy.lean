/-
The energy of the monopoles of a stretched manifold, per level.
-/
import Canon.Lemmas.SeibergWitten.Compactness.BaseRemainder
import Canon.Lemmas.SeibergWitten.Cylinder.EndDegree.Level
import Canon.Lemmas.SeibergWitten.Cylinder.NeckEnergy
import Canon.Lemmas.SeibergWitten.Cylinder.RotatedParallel
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.UniformBound
import Canon.Lemmas.SeibergWitten.Cylinder.Stretch.Volume

/-!
# The energy of the monopoles of a stretched manifold

Let a closed one-form `θ` be the direction `n` of a field on a collar.  As `n` is horizontal and
constant along the collar, `θ` has the same components in every stretched frame and stays closed,
and so does the level `∫ ∑ area_k θ_k` of every unit field with direction `n` on the collar: its
integrand vanishes there.  The remainder of the Weitzenböck formula is neither changed by the
stretching nor by the field, and outside the collar the stretched frame is the frame.  So the
energy of the monopoles is at most `2 r` times the level up to a constant which depends neither
on the profile nor on the field.

## Main results

* `SeibergWitten.Cylinder.IsCollar.integral_areaComponent_mul_stretchFrame`: the level.
* `SeibergWitten.Cylinder.IsCollar.exists_stretch_energy_le`: the bound.
* `SeibergWitten.Cylinder.IsCollar.exists_stretch_energy_le_degree`: the bound by the degrees.
-/

open scoped Manifold ContDiff Topology RealInnerProductSpace
open Set Filter Manifold MeasureTheory Module Quaternion

noncomputable section

namespace SeibergWitten.Cylinder.IsCollar

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : Fin 3 → (x : M) → TangentSpace I x} {he : IsLocalFrameOn I E ∞ e univ}
  {u v : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ} {θ : M → Fin 3 → ℝ}
  {ρ : ℝ → ℝ} (hU : IsCollar he u U τ)
include hU

/-- Off the collar the stretched frame is the frame. -/
theorem stretchFrame_eq_of_notMem (hρ : IsNeckProfile ρ) {x : M} (hx : x ∉ U) (i : Fin 3) :
    stretchFrame U τ ρ e i x = e i x := by
  rw [stretchFrame, (hU.eventually_stretchFactor_eq_one hx hρ i).self_of_nhds, one_smul]

/-- A field horizontal on the collar has the same direction in the stretched frames. -/
theorem direction_stretchFrame_of_horizontal (hρ : IsNeckProfile ρ)
    (hv : ∀ x ∈ U, direction he v x 2 = 0) :
    direction (hU.isLocalFrameOn_stretchFrame hρ) v = direction he v := by
  funext x
  have hc : ∀ k, (hU.isLocalFrameOn_stretchFrame hρ).coeff k x (v x) = he.coeff k x (v x) := by
    intro k
    rw [hU.coeff_stretchFrame hρ]
    by_cases hx : x ∈ U
    · by_cases hk : k = 2
      · subst hk
        have h := hv x hx
        simp only [direction, Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero,
          Real.sqrt_eq_zero (Finset.sum_nonneg fun j _ => sq_nonneg (he.coeff j x (v x)))] at h
        have h2 : he.coeff 2 x (v x) = 0 := h.elim (fun h0 => pow_eq_zero_iff two_ne_zero |>.1
          ((Finset.sum_eq_zero_iff_of_nonneg fun j _ => sq_nonneg _).1 h0 2 (Finset.mem_univ _))) id
        rw [h2, mul_zero]
      · simp [stretchFactor, hk]
    · rw [(hU.eventually_stretchFactor_eq_one hx hρ k).self_of_nhds, inv_one, one_mul]
  simp only [direction, hc]

/-- A map which is the direction of the collar on it is constant along it. -/
theorem frameDeriv_two_eq_zero {N : M → Fin 3 → ℝ} (hN : ∀ x ∈ U, N x = direction he u x) :
    ∀ x ∈ U, frameDeriv e 2 N x = 0 := fun x hx => by
  unfold frameDeriv
  rw [(show N =ᶠ[𝓝 x] direction he u from
    eventually_of_mem (hU.isOpen.mem_nhds hx) hN).mfderiv_eq]
  exact hU.toIsRotatedFlatRegion.frameDeriv_direction x hx

/-- A one-form which is the direction on the collar stays closed. -/
theorem frameCurl_stretchFrame_eq_zero [FiniteDimensional ℝ E] (hρ : IsNeckProfile ρ)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hθU : ∀ x ∈ U, θ x = direction he u x) (k : Fin 3) (x : M) :
    frameCurl (hU.isLocalFrameOn_stretchFrame hρ) (fun i y => θ y i) k x = 0 := by
  have hd : ∀ i l, frameDeriv (stretchFrame U τ ρ e) i (fun y => θ y l) x =
      frameDeriv e i (fun y => θ y l) x := fun i l =>
    congrFun (hU.frameDeriv_stretchFrame_eq (fun y hy => by
      refine (frameDeriv_clm_apply e 2 (ContinuousLinearMap.proj (φ := fun _ : Fin 3 => ℝ) l)
        (hθ.mdifferentiableAt (by simp))).trans ?_
      simp [hU.frameDeriv_two_eq_zero hθU y hy]) hρ i) x
  have h := hθc k x
  simp only [frameCurl, hd, hU.structureFunction_stretchFrame hρ] at h ⊢
  exact h

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M] in
/-- The area swept by a field with the direction of the collar on it vanishes there and is not
changed by the stretching. -/
theorem areaComponent_direction_stretchFrame (hρ : IsNeckProfile ρ)
    (hv : ∀ x ∈ U, direction he v x = direction he u x) (i j : Fin 3) (x : M) :
    areaComponent (stretchFrame U τ ρ e) (direction he v) i j x =
        areaComponent e (direction he v) i j x ∧
      (x ∈ U → areaComponent e (direction he v) i j x = 0) := by
  refine ⟨?_, fun hx => ?_⟩
  · simp only [areaComponent,
      fun l => hU.frameDeriv_stretchFrame_eq (hU.frameDeriv_two_eq_zero hv) hρ l]
  · rw [(areaComponent_congr (show direction he v =ᶠ[𝓝 x] direction he u from
      eventually_of_mem (hU.isOpen.mem_nhds hx) hv) i j).self_of_nhds]
    exact hU.toIsRotatedFlatRegion.areaComponent_direction hx i j

omit [T2Space M] in
/-- **The level does not change.** -/
theorem integral_areaComponent_mul_stretchFrame (hρ : IsNeckProfile ρ)
    (hv : ∀ x ∈ U, direction he v x = direction he u x) :
    ∫ x, ∑ k : Fin 3, areaComponent (stretchFrame U τ ρ e) (direction he v) (k + 1) (k + 2) x *
        θ x k ∂frameVolume (stretchFrame U τ ρ e) =
      ∫ x, ∑ k : Fin 3, areaComponent e (direction he v) (k + 1) (k + 2) x * θ x k
        ∂frameVolume e := by
  rw [integral_frameVolume_eq_integral_frameRatio_smul he (hU.isLocalFrameOn_stretchFrame hρ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  simp only [frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ,
    fun i j => (hU.areaComponent_direction_stretchFrame hρ hv i j x).1, smul_eq_mul]
  by_cases hx : x ∈ U
  · simp [fun i j => (hU.areaComponent_direction_stretchFrame hρ hv i j x).2 hx]
  · simp [neckScale, indicator_of_notMem hx]

omit [T2Space M] in
/-- Integrals off the collar are those of the frame. -/
theorem setIntegral_compl_stretchFrame (hρ : IsNeckProfile ρ) (g : M → ℝ) :
    ∫ x in Uᶜ, g x ∂frameVolume (stretchFrame U τ ρ e) = ∫ x in Uᶜ, g x ∂frameVolume e := by
  rw [← integral_indicator hU.isOpen.measurableSet.compl,
    ← integral_indicator hU.isOpen.measurableSet.compl,
    integral_frameVolume_eq_integral_frameRatio_smul he (hU.isLocalFrameOn_stretchFrame hρ)]
  refine integral_congr_ae (ae_of_all _ fun x => ?_)
  by_cases hx : x ∈ U
  · simp [hx]
  · simp [frameRatio_stretchFrame (he := he) (U := U) (τ := τ) hρ, neckScale,
      indicator_of_notMem hx]

/-- **The energy per level on a stretched manifold**: the energy of the monopoles of every unit
field with the direction of the collar on it is at most `2 r` times its level, up to a constant
which depends on neither the profile nor the field. -/
theorem exists_stretch_energy_le (hE : finrank ℝ E = 3)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    (hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ)
    (hθc : ∀ k x, frameCurl he (fun i y => θ y i) k x = 0)
    (hθU : ∀ x ∈ U, θ x = direction he u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ → ℝ) (hρ : IsNeckProfile ρ) (r N : ℝ)
      (v : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration (hU.isLocalFrameOn_stretchFrame hρ)),
      0 ≤ r →
      ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he v) →
      (∀ x, direction he v x 0 ^ 2 + direction he v x 1 ^ 2 + direction he v x 2 ^ 2 = 1) →
      (∀ x ∈ U, direction he v x = direction he u x) →
      (∀ x ∈ U, ∀ k : Fin 3,
        η x ![stretchFrame U τ ρ e (k + 1) x, stretchFrame U τ ρ e (k + 2) x] =
          r * direction he u x k) →
      (∀ k : Fin 3, MemLp (fun x => η x ![stretchFrame U τ ρ e (k + 1) x,
        stretchFrame U τ ρ e (k + 2) x]) 2 (frameVolume (stretchFrame U τ ρ e))) →
      (∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e) ≤ N →
      IsMonopole (hU.isLocalFrameOn_stretchFrame hρ) v η c →
      (∫ x in U, (∑ i, ‖spinorDeriv (hU.isLocalFrameOn_stretchFrame hρ) v x (c.1 x).1.2
              (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) i‖ ^ 2
            + (‖(c.1 x).1.1‖ ^ 2 - 4 * r) ^ 2 / 8
            + 2 * r * normalBetaSq (direction he v x) (c.1 x).1.1)
          ∂frameVolume (stretchFrame U τ ρ e))
        + ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖spinorDeriv (hU.isLocalFrameOn_stretchFrame hρ) v x
              (c.1 x).1.2 (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) i‖ ^ 2
            + ‖(c.1 x).1.1‖ ^ 4 / 16) ∂frameVolume (stretchFrame U τ ρ e) ≤
        2 * r * (∫ x, ∑ k : Fin 3, areaComponent e (direction he v) (k + 1) (k + 2) x * θ x k
            ∂frameVolume e)
          + C * (1 + r ^ 2) + 3 * N := by
  obtain ⟨K, hK0, hK⟩ := exists_bound_spinorRemainder hdir
  obtain ⟨T, hT⟩ := (isCompact_range (continuous_finsetSum (Finset.univ : Finset (Fin 3))
    fun k _ => ((continuous_apply k).comp hθ.continuous).abs)).bddAbove
  refine ⟨(8 * (3 * K + 14 * K ^ 2) ^ 2 + 9 * T ^ 2) * (frameVolume e).real Uᶜ,
    mul_nonneg (by positivity) measureReal_nonneg,
    fun ρ hρ r N v η c hr hdv hnv hvU hηU hη hN hc => ?_⟩
  set he' := hU.isLocalFrameOn_stretchFrame hρ
  have hR := hU.toIsRotatedFlatRegion
  have hdu : direction he' u = direction he u := hU.direction_stretchFrame hρ
  have hdv' : direction he' v = direction he v :=
    hU.direction_stretchFrame_of_horizontal hρ fun x hx => by
      rw [hvU x hx, hR.direction_two x hx]
  have hsd : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he' v) := by rwa [hdv']
  have hsn : ∀ x, direction he' v x 0 ^ 2 + direction he' v x 1 ^ 2 + direction he' v x 2 ^ 2 = 1 :=
    by rwa [hdv']
  have hrem : ∀ k, spinorRemainder he' v k = spinorRemainder he u k := fun k => by
    rw [spinorRemainder_eq_of_unit hsd hsn (by rwa [hdu]) (by rwa [hdu]) k]
    exact congrFun (hU.spinorRemainder_stretchFrame hdir hρ) k
  have hreg : IsEnergyRegion he' v η θ r U :=
    ⟨hU.isOpen, fun x hx f W => by
      simp only [hrem]
      exact (hR.isTurningRegion hdir).sum_inner_spinorRemainder hdir hn hx f W,
    fun x hx => by rw [hdv', hvU x hx, hθU x hx],
    fun x hx k => by rw [hdv', hvU x hx]; exact hηU x hx k⟩
  have hEn := hc.neck_energy_le hE hsd hsn hreg hθ
    (hU.frameCurl_stretchFrame_eq_zero hρ hθ hθc hθU) hr hη hK0
    (fun x _ k => by rw [hrem]; exact hK k x) (Θ := T) fun x _ k =>
      (Finset.single_le_sum (f := fun l => |θ x l|) (fun l _ => abs_nonneg _)
        (Finset.mem_univ k)).trans (hT ⟨x, rfl⟩)
  have hvol : (frameVolume (stretchFrame U τ ρ e)).real Uᶜ = (frameVolume e).real Uᶜ := by
    have h := hU.setIntegral_compl_stretchFrame hρ (fun _ => (1 : ℝ))
    simpa only [setIntegral_const, smul_eq_mul, mul_one] using h
  have hηc : ∫ x in Uᶜ, ∑ k, η x ![stretchFrame U τ ρ e (k + 1) x,
      stretchFrame U τ ρ e (k + 2) x] ^ 2 ∂frameVolume (stretchFrame U τ ρ e) ≤ N := by
    rw [hU.setIntegral_compl_stretchFrame hρ]
    refine le_of_eq_of_le (setIntegral_congr_fun hU.isOpen.measurableSet.compl fun x hx => ?_) hN
    simp only [hU.stretchFrame_eq_of_notMem hρ hx]
  simp only [hdv', hU.integral_areaComponent_mul_stretchFrame hρ hvU, hvol] at hEn
  have h0 : 0 ≤ (frameVolume e).real Uᶜ := measureReal_nonneg
  refine hEn.trans ?_
  nlinarith [hηc, mul_nonneg (mul_nonneg (sq_nonneg (3 * K + 14 * K ^ 2)) (sq_nonneg r)) h0,
    mul_nonneg (sq_nonneg T) h0]

end SeibergWitten.Cylinder.IsCollar

namespace SeibergWitten.Cylinder

variable {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M] [MeasurableSpace M]
  [BorelSpace M] [BoundarylessManifold I M] [T2Space M] [CompactSpace M]
  {e : Fin 3 → (x : M) → TangentSpace I x}
  {he : IsLocalFrameOn I (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : M) → TangentSpace I x} {U : Set M} {τ : M → ℝ}

/-- **The energy per level in terms of the degrees.**  When the form of a real class is the
direction on the collar, the energy of the monopoles on every stretched manifold is at most
`8 π r` times the pairing of the class with the degrees of the field, up to a constant. -/
theorem IsCollar.exists_stretch_energy_le_degree (hU : IsCollar he u U τ)
    (o : Manifold.Orientation I M) (ho : ∀ x, ((he.toBasisAt (mem_univ x)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = o.toFun x)
    (hdir : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ x, direction he u x 0 ^ 2 + direction he u x 1 ^ 2 + direction he u x 2 ^ 2 = 1)
    {ι : Type*} [Fintype ι] {F : ι → M → ℂ} (hF : ∀ j, ContMDiff I 𝓘(ℝ, ℂ) ∞ (F j))
    (hF1 : ∀ j x, ‖F j x‖ = 1) (p : ι → ℝ)
    (hFU : ∀ x ∈ U, (fun k => ∑ j, p j * angularForm I (F j) x fun _ => e k x) =
      direction he u x) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (ρ : ℝ → ℝ) (hρ : IsNeckProfile ρ) (r N : ℝ)
      (v : (x : M) → TangentSpace I x) (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ)
      (c : Configuration (hU.isLocalFrameOn_stretchFrame hρ)),
      0 ≤ r →
      ContMDiff I (I.prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
        (fun x => (⟨x, v x⟩ : TangentBundle I M)) →
      (∀ x, v x ≠ 0) →
      (∀ x ∈ U, direction he v x = direction he u x) →
      (∀ x ∈ U, ∀ k : Fin 3,
        η x ![stretchFrame U τ ρ e (k + 1) x, stretchFrame U τ ρ e (k + 2) x] =
          r * direction he u x k) →
      (∀ k : Fin 3, MemLp (fun x => η x ![stretchFrame U τ ρ e (k + 1) x,
        stretchFrame U τ ρ e (k + 2) x]) 2 (frameVolume (stretchFrame U τ ρ e))) →
      (∫ x in Uᶜ, ∑ k, η x ![e (k + 1) x, e (k + 2) x] ^ 2 ∂frameVolume e) ≤ N →
      IsMonopole (hU.isLocalFrameOn_stretchFrame hρ) v η c →
      (∫ x in U, (∑ i, ‖spinorDeriv (hU.isLocalFrameOn_stretchFrame hρ) v x (c.1 x).1.2
              (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) i‖ ^ 2
            + (‖(c.1 x).1.1‖ ^ 2 - 4 * r) ^ 2 / 8
            + 2 * r * normalBetaSq (direction he v x) (c.1 x).1.1)
          ∂frameVolume (stretchFrame U τ ρ e))
        + ∫ x in Uᶜ, ((1 / 2) * ∑ i, ‖spinorDeriv (hU.isLocalFrameOn_stretchFrame hρ) v x
              (c.1 x).1.2 (c.1 x).1.1 (fun j => ((c.1 x).2 j).1) i‖ ^ 2
            + ‖(c.1 x).1.1‖ ^ 4 / 16) ∂frameVolume (stretchFrame U τ ρ e) ≤
        8 * Real.pi * r * (∑ j, p j * IsTuraevClass.degree o he (F j) v)
          + C * (1 + r ^ 2) + 3 * N := by
  set θ : M → Fin 3 → ℝ := fun x k => ∑ j, p j * angularForm I (F j) x fun _ => e k x with hθdef
  have hθ : ContMDiff I 𝓘(ℝ, Fin 3 → ℝ) ∞ θ := contMDiff_pi_space.2 fun k =>
    contMDiff_finsetSum fun j _ => contMDiff_const.mul (contMDiff_angularForm_frame he (hF j) k)
  obtain ⟨C, hC0, hC⟩ := hU.exists_stretch_energy_le finrank_euclideanSpace_fin hdir hn hθ
    (frameCurl_sum_angularForm he hF hF1 p) hFU
  refine ⟨C, hC0, fun ρ hρ r N v η c hr hv hv0 hvU hηU hη hN hc => ?_⟩
  have hnv : ∀ x, direction he v x 0 ^ 2 + direction he v x 1 ^ 2 + direction he v x 2 ^ 2 = 1 :=
    fun x => by
      rw [← Fin.sum_univ_three fun i => direction he v x i ^ 2]
      exact sum_sq_direction he v (hv0 x)
  refine (hC ρ hρ r N v η c hr (contMDiff_direction he v hv hv0) hnv hvU hηU hη hN hc).trans ?_
  have hK : IsCompact (Uᶜ : Set M) := hU.isOpen.isClosed_compl.isCompact
  rw [integral_areaComponent_mul_sum_angularForm o he ho hF p hv hv0 hK fun x hx => by
    rw [hvU x (not_not.1 hx),
      hU.toIsRotatedFlatRegion.direction_two x (not_not.1 hx)]]
  exact le_of_eq (by ring)

end SeibergWitten.Cylinder

end
