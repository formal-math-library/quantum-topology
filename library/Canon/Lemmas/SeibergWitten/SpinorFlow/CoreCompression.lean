/-
The spectral flow to the pair with the cores, on the zero modes.
-/
import Canon.Lemmas.EmbeddedContact.Ends.CoupledLoops
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Slice.SmoothFlow
import Canon.Lemmas.SeibergWitten.SpinorFlow.ModeGap
import Canon.Lemmas.SpectralFlow.Compression

/-!
# Turning on the cores, on the zero modes

Small multiples of the cores are added to the spinor of an approximate solution near vortices. The
spectral flow of the extended Hessians is that of the equations of the zero modes along the orbits,
with a growing coupling by complex conjugations.

## Main result

* `SeibergWitten.SpinorFlow.exists_eventually_isSpectralFlow_coupled`
-/

open AffineMap Complex Filter MonopoleFloer Set SpectralFlow
open FurtherProofs.MonopoleKnot SeibergWitten.PlaneVortex SeibergWitten.VortexLine
open EmbeddedContact.Ends
open FarTopology.InstantonClosed
open scoped ContDiff Manifold Quaternion Topology

noncomputable section

namespace SeibergWitten.SpinorFlow

section Segment

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} [IsManifold (𝓡 3) ∞ Y]
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ} [CompactSpace Y]
  [MeasurableSpace Y] [BorelSpace Y] {u : (y : Y) → TangentSpace (𝓡 3) y}

/-- Along segments the extended Hessian changes by bounded operators. -/
theorem exists_norm_sliceOperator_sub_le
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun x => (⟨x, u x⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ x, u x ≠ 0)
    (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {x y : MonopoleFloer.Field Y}
    (hx : IsSmoothField x) (hy : IsSmoothField y) (hxy : ∀ t : ℝ, IsSmoothField (lineMap x y t)) :
    ∃ M, 0 ≤ M ∧ ∀ s t V, ‖sliceOperator (he := he) hn isSmoothMap_zero (hxy s) V -
      sliceOperator hn isSmoothMap_zero (hxy t) V‖ ≤ |s - t| * M * ‖V‖ := by
  obtain ⟨M, hM⟩ := isCompact_univ.exists_bound_of_continuousOn (E := SpinorPair →L[ℝ] SpinorPair)
    (contMDiff_sliceTerm (he := he) hu hu0 hx).continuous.continuousOn
  obtain ⟨M', hM'⟩ := isCompact_univ.exists_bound_of_continuousOn (E := SpinorPair →L[ℝ] SpinorPair)
    (contMDiff_sliceTerm (he := he) hu hu0 hy).continuous.continuousOn
  refine ⟨|M'| + |M|, by positivity, fun s t V => ?_⟩
  rw [FrameFields.norm_eq, FrameFields.norm_eq]
  refine meanNorm_le_mul he V.contMDiff.continuous (by positivity) fun p => ?_
  have h1 : (sliceOperator hn isSmoothMap_zero (hxy s) V -
      sliceOperator hn isSmoothMap_zero (hxy t) V) p =
      (s - t) • (sliceTerm u y he p (V p) - sliceTerm u x he p (V p)) := by
    have e1 := congrArg (· (V p)) (sliceTerm_lineMap_sub (u := u) (he := he) (x := x) y s p)
    have e2 := congrArg (· (V p)) (sliceTerm_lineMap_sub (u := u) (he := he) (x := x) y t p)
    simp only [_root_.sub_apply, _root_.smul_apply] at e1 e2
    rw [FrameFields.coe_sub, Pi.sub_apply, coe_sliceOperator_zero, coe_sliceOperator_zero]
    rw [sub_smul, ← e1, ← e2, systemApply, systemApply]
    abel
  rw [h1, norm_smul, Real.norm_eq_abs, mul_assoc]
  refine mul_le_mul_of_nonneg_left ((norm_sub_le _ _).trans ?_) (abs_nonneg _)
  rw [add_mul]
  exact add_le_add (((sliceTerm u y he p).le_opNorm _).trans
    (mul_le_mul_of_nonneg_right ((hM' p (mem_univ p)).trans (le_abs_self _)) (norm_nonneg _)))
    (((sliceTerm u x he p).le_opNorm _).trans
      (mul_le_mul_of_nonneg_right ((hM p (mem_univ p)).trans (le_abs_self _)) (norm_nonneg _)))

end Segment

variable (D : SliceDatum) {c : MonopoleFloer.Field D.Slice} {ι : Type*} [Fintype ι]
  {T : ι → LinearTube D.frame} {v b : D.Slice → Fin 3 → ℝ} {κ : ℝ} {d n : ι → ℕ} {g : ι → ℂ → ℝ}
  {η : ι → ℝ → ℂ → EuclideanSpace ℂ (Fin 2)} {x : MonopoleFloer.Field D.Slice}
  {a : ∀ i, Fin (n i) → ℝ → ℂ →L[ℝ] ℂ} {k : ∀ i, Fin (n i) → ℝ}
  {S : (i : ι) × Fin (n i) → ℝ → ℂ →L[ℝ] ℂ}

/-- **Turning on the cores, on the zero modes.** -/
theorem exists_eventually_isSpectralFlow_coupled (hq : D.perturbation = fun _ => c)
    (hT : ∀ i, (T i).IsAdapted D.isLocalFrameOn D.field v b)
    (hd : Pairwise fun i j => Disjoint ((T i).image (T i).radius) ((T j).image (T j).radius))
    (hκ : 0 < κ) (hg : ∀ i, ContDiff ℝ ∞ (g i))
    (h : ∀ i, IsVortex κ (realConnection (g i)) fun z => z ^ d i * Real.exp (g i z))
    (hη : ∀ i, IsDecaying (η i))
    (m : ∀ i, Module.Basis (Fin (n i)) ℂ (zeroModes κ (realConnection (g i))
      fun z => z ^ d i * Real.exp (g i z)))
    (hm : ∀ i, IsModeSystem (T i) κ (realConnection (g i)) (fun z => z ^ d i * Real.exp (g i z))
      (η i) (fun z => !₂[0, (Real.exp (g i z) : ℂ)]) (fun j => m i j) (a i) (k i))
    (hk : ∀ i j, 0 < k i j ∧ k i j.rev = k i j) (hS : ∀ s, IsSymmetricLoop (S s))
    (hSa : ∀ i j t z, S ⟨i, j⟩ t z = -((T i).period * I * a i j ((T i).period * t) z))
    (h0 : ∀ s f, loopOperator (hS s) f = 0 → f = 0) (C : ℝ) :
    ∃ ε₀ : ℝ, 0 < ε₀ ∧ ∀ ε, 0 < ε → ε ≤ ε₀ → ∀ᶠ ρ : ℝ in atTop, ∀ w,
      IsApproximate T κ (fun i => realConnection (g i)) (fun i z => z ^ d i * Real.exp (g i z))
        x η C ρ w →
      IsSpectralFlow (fun t => (coupledOperator (fun s => (T s.1).period) (fun s => k s.1 s.2)
        (fun s => ⟨s.1, s.2.rev⟩) hS (t * (ε * ρ))).toPMap ⊤) 0 1
        (D.flow w (w.1, fun y => w.2 y + ε • ∑ i, (T i).extend ((T i).core κ (g i) ρ) y)) := by
  have hn := SeibergWitten.contMDiff_direction D.isLocalFrameOn D.field D.contMDiff_field
    D.field_ne_zero
  have hms (i j) : ContDiff ℝ ∞ (m i j : ℂ → EuclideanSpace ℂ (Fin 2)) :=
    ((hm i).exists_isLineMode j).choose_spec.contDiff
  have hq' (i) := exists_norm_core_le hκ (hg i) (h i)
  obtain ⟨ε₁, c₀, hε₁, hc₀, hgap⟩ :=
    exists_eventually_gap (x := x) hT hd hκ hg h hη m hms hn D.field_ne_zero C
  obtain ⟨C', hC', hnear⟩ := exists_isNearVortex (g := g) hd hκ h (fun i => (hq' i).1) hη x C
  have hB (i) : ContDiff ℝ ∞ fun z => (!₂[0, (Real.exp (g i z) : ℂ)] : EuclideanSpace ℂ (Fin 2)) :=
    (contDiff_piLp 2).2 fun j => by
      fin_cases j
      · exact contDiff_const
      · exact ofRealCLM.contDiff.comp (Real.contDiff_exp.comp (hg i))
  obtain ⟨K, ρ₁, hK0, hρ₁, hK⟩ := exists_norm_modeField_sub_le hT hd hκ h (fun i => (hq' i).1) hB
    (fun i => (hq' i).2) hm hms hn hC'
  set E := coupledOperator (fun s => (T s.1).period) (fun s => k s.1 s.2)
    (fun s => ⟨s.1, s.2.rev⟩) hS with hE
  have hτ : Function.Involutive fun s : (i : ι) × Fin (n i) =>
      (⟨s.1, s.2.rev⟩ : (i : ι) × Fin (n i)) := fun s => by simp
  have hsol (r) : SolvableOperator (E r) := solvableOperator_coupledOperator hS
    (fun s => (T s.1).period_pos.ne') hτ (fun s => (hk s.1 s.2).2) r
  obtain ⟨k₀, M, hk₀, hM⟩ := exists_le_norm_coupledOperator (σ := (i : ι) × Fin (n i))
    (l := fun s => (T s.1).period) (k := fun s => k s.1 s.2) hS hτ (fun s => rfl)
    (fun s => (hk s.1 s.2).2) fun s => (hk s.1 s.2).1
  obtain ⟨K', hK0', hK'⟩ := exists_norm_coupledOperator_sub_le (σ := (i : ι) × Fin (n i))
    (l := fun s => (T s.1).period) (k := fun s => k s.1 s.2) (τ := fun s => ⟨s.1, s.2.rev⟩) hS
  obtain ⟨δ₀, hδ₀, hE0⟩ : ∃ δ, 0 < δ ∧ ∀ f, δ * ‖f‖ ≤ ‖E 0 f‖ := by
    obtain ⟨δ, hδ, h1⟩ := (hsol 0).toRegularOperator.exists_pos_le_norm_sub_orthogonal 0
    refine ⟨δ, hδ, fun f => (h1 f fun f' hf' => ?_).trans_eq (by rw [zero_smul, sub_zero])⟩
    rw [eq_zero_of_coupledOperator_zero hS (fun s => (T s.1).period_pos.ne') h0
      ((mem_ker_sub_smul_iff.1 hf').trans (zero_smul ℝ f')), inner_zero_left]
  refine ⟨min ε₁ (c₀ * k₀ / (32 * K ^ 2 + 1)), lt_min hε₁ (by positivity), fun ε hε hε' => ?_⟩
  filter_upwards [hgap, eventually_ge_atTop ρ₁, eventually_ge_atTop ε⁻¹,
    eventually_ge_atTop (2 * M / (k₀ * ε)), eventually_ge_atTop (16 * K / k₀),
    eventually_ge_atTop (4 * K ^ 2 / (c₀ * δ₀)), eventually_ge_atTop (4 * K / δ₀)]
    with ρ hgap hρ r1 r2 r3 r4 r5 w hw
  obtain ⟨c', hc', hKρ⟩ := hK ρ hρ
  have hρ1 : 1 ≤ ρ := hρ₁.trans hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  set B : D.Slice → ℍ[ℝ] := fun y => ∑ i, (T i).extend ((T i).core κ (g i) ρ) y with hBdef
  have hBs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ B := contMDiff_finsetSum fun i _ =>
    (T i).contMDiff_extend_core D.isLocalFrameOn (κ := κ) (hg i) ρ
  have hφs (t : ℝ) : IsSmoothField (w.1, fun y => w.2 y + t • B y) :=
    ⟨hw.smooth.1, hw.smooth.2.add
      ((t • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp hBs)⟩
  have hline (t : ℝ) : lineMap w (w.1, fun y => w.2 y + ε • B y) t =
      (w.1, fun y => w.2 y + (t * ε) • B y) := by
    rw [lineMap_apply_module']
    refine Prod.ext ?_ (funext fun y => ?_)
    · simp
    · show t • (w.2 y + ε • B y - w.2 y) + w.2 y = _
      module
  have hxy (t : ℝ) : IsSmoothField (lineMap w (w.1, fun y => w.2 y + ε • B y) t) := by
    rw [hline]
    exact hφs _
  set L := fun t => sliceOperator (he := D.isLocalFrameOn) hn isSmoothMap_zero (hxy t) with hL
  have hLφ (t) : L t = sliceOperator hn isSmoothMap_zero (hφs (t * ε)) := by
    have h1 {x y : MonopoleFloer.Field D.Slice} (e : x = y) (hx : IsSmoothField x)
        (hy : IsSmoothField y) : sliceOperator (he := D.isLocalFrameOn) hn isSmoothMap_zero hx =
          sliceOperator hn isSmoothMap_zero hy := by
      subst e
      rfl
    exact h1 (hline t) _ _
  have hσ := isCliffordSystem_sliceSymbol
  have hLsol (t) : SolvableOperator (L t) := solvableOperator_of_diracType hσ.skew hσ.clifford
    (contMDiff_sliceTerm D.contMDiff_field D.field_ne_zero (hxy t)) (coe_sliceOperator_zero hn _)
    (isSymmetric_sliceOperator hn isSmoothMap_zero _
      (isGradientOf_chernSimonsDirac _ _ D.contMDiff_field D.field_ne_zero))
  obtain ⟨M', hM0', hM'⟩ := exists_norm_sliceOperator_sub_le D.contMDiff_field D.field_ne_zero hn
    hw.smooth (hφs ε) hxy
  set N : (PiLp 2 fun _ : (i : ι) × Fin (n i) => loops) →ₗᵢ[ℝ] FrameFields D.isLocalFrameOn
    SpinorPair := ⟨modeField D.isLocalFrameOn T ρ c' hms, norm_modeField ρ c' hρ0 hd hc'⟩ with hN
  have hKt (t : ℝ) (f) : ‖L t (N f) - N (E (t * (ε * ρ)) f)‖ ≤ K * (1 + |t * (ε * ρ)|) * ‖f‖ ∧
      ‖modePart D.isLocalFrameOn T ρ c' hms (L t (N f)) - E (t * (ε * ρ)) f‖ ≤
        K * (1 + |t * (ε * ρ)|) / ρ * ‖f‖ := by
    have h1 := hnear ρ hρ1 w hw (t * ε) _ rfl
    rw [mul_assoc] at h1
    rw [hLφ]
    refine hKρ _ _ (hφs (t * ε)) h1 f _ fun i j θ => ?_
    rw [hE, coupledOperator_apply, Submodule.coe_sub, Pi.sub_apply, Submodule.coe_smul,
      Submodule.coe_smul, Pi.smul_apply, Pi.smul_apply, loopOperator_apply, loopConj_apply, hSa]
    simp only [real_smul]
    have h2 : ((T i).period : ℂ) ≠ 0 := ofReal_ne_zero.2 (T i).period_pos.ne'
    change _ = I * (_ * deriv _ _ - _) + _
    push_cast
    field_simp
    ring
  have hlim (t M : ℝ) {ε' : ℝ} (hε' : 0 < ε') : ∀ᶠ s in 𝓝[Icc 0 1] t, |s - t| * M ≤ ε' := by
    have h1 : Tendsto (fun s => |s - t| * M) (𝓝 t) (𝓝 0) :=
      Continuous.tendsto' (by fun_prop) _ _ (by simp)
    exact (h1.eventually (gt_mem_nhds hε')).filter_mono nhdsWithin_le_nhds |>.mono fun s hs => hs.le
  refine isSpectralFlow_compression (L := L) (g := c₀ * ρ) (fun t _ => hLsol t)
    (fun t _ => hsol (t * (ε * ρ))) (fun t _ ε' hε' => ?_) (fun t _ ε' hε' => ?_) N
    (modePart D.isLocalFrameOn T ρ c' hms) (inner_modePart ρ c') ⟨K * (1 + ε * ρ), fun t ht f => ?_⟩
    (by positivity) (fun t ht V hV f => ?_) ?_ (D.isSpectralFlow_flow hq hw.smooth (hφs ε) hxy)
  · filter_upwards [hlim t M' hε'] with s hs V
    exact (hM' s t V).trans (mul_le_mul_of_nonneg_right hs (norm_nonneg _))
  · filter_upwards [hlim t (ε * ρ * K') hε'] with s hs f
    refine (hK' _ _ f).trans (mul_le_mul_of_nonneg_right (hs.trans' (Eq.le ?_)) (norm_nonneg _))
    rw [← sub_mul, abs_mul, abs_of_pos (mul_pos hε hρ0)]
    ring
  · refine (hKt t f).1.trans ?_
    rw [abs_of_nonneg (mul_nonneg ht.1 (by positivity))]
    have h1 := mul_le_of_le_one_left (mul_pos hε hρ0).le ht.2
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left (by linarith) hK0) (norm_nonneg _)
  · rw [hLφ]
    refine hgap w hw (t * ε) (mul_nonneg ht.1 hε.le) ((mul_le_of_le_one_left hε.le ht.2).trans
      (hε'.trans (min_le_left _ _))) _ rfl (hφs _) c' (fun i j h1 => ?_) V f hV
    have h2 := hc' i j j
    rw [h1, if_pos rfl, ofReal_zero, mul_zero, zero_mul] at h2
    exact zero_ne_one h2
  · rintro t (rfl | rfl)
    · refine ⟨K, δ₀, hδ₀, ?_, fun f => ?_⟩
      · rw [div_le_iff₀ (by positivity)] at r4
        linarith
      · have h1 := hKt 0 f
        rw [zero_mul, abs_zero, add_zero, mul_one] at h1
        rw [zero_mul]
        refine ⟨hE0 f, h1.1, h1.2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
        rw [div_le_iff₀ hδ₀] at r5
        rw [div_le_div_iff₀ hρ0 (by norm_num)]
        linarith
    · have h1 : 1 ≤ ε * ρ := by
        rwa [inv_le_iff_one_le_mul₀' hε] at r1
      refine ⟨K * (1 + ε * ρ), ε * ρ * k₀ / 2, by positivity, ?_, fun f => ?_⟩
      · have h2 := hε'.trans (min_le_right _ _)
        rw [le_div_iff₀ (by positivity)] at h2
        have h3 : 32 * K ^ 2 * ε ≤ c₀ * k₀ := by linarith
        calc 4 * (K * (1 + ε * ρ)) ^ 2 ≤ 4 * (K * (2 * (ε * ρ))) ^ 2 := by
              gcongr
              linarith
          _ = 32 * K ^ 2 * ε * (ε * ρ ^ 2 / 2) := by ring
          _ ≤ c₀ * k₀ * (ε * ρ ^ 2 / 2) := by gcongr
          _ = _ := by ring
      · have h2 := hKt 1 f
        rw [one_mul, abs_of_pos (mul_pos hε hρ0)] at h2
        rw [one_mul]
        refine ⟨(mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)).trans
          (hM (ε * ρ) f (by positivity)), h2.1,
            h2.2.trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))⟩
        · rw [div_le_iff₀ (by positivity)] at r2
          linarith
        · rw [div_le_iff₀ hk₀] at r3
          rw [div_le_iff₀ hρ0]
          calc K * (1 + ε * ρ) ≤ K * (2 * (ε * ρ)) := by
                gcongr
                linarith
            _ = 16 * K * (ε * ρ / 8) := by ring
            _ ≤ ρ * k₀ * (ε * ρ / 8) := by gcongr
            _ = _ := by ring

end SeibergWitten.SpinorFlow
