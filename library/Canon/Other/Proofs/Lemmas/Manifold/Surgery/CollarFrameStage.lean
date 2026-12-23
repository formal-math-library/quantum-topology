import Canon.Other.Proofs.Lemmas.Manifold.Surgery.CollarFrames
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SpincPhase.FieldTransfer

/-!
# The field along shifted tubes and a finite stage of the shift

A diffeomorphism which keeps the times of disjoint tubes and agrees with their shift outside an open
set carries the field along the axes to a field which is continuous everywhere and agrees with the
field along the shifted lines outside the image of that set. Where both are in the collars their
segment has no zero, as their rates in the time have one sign.

## Main results

* `Canon.ShiftedTube.exists_stageField`
-/

noncomputable section

open Set Filter Topology Function
open scoped Manifold ContDiff

namespace Canon

namespace ShiftedTube

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
    [IsManifold (𝓡 3) ∞ M]
  {ι : Type*} [Finite ι] {S : ι → ShiftedTube M} {s : ι → ℝ}
  {b : ∀ q : M, TangentSpace (𝓡 3) q}

/-- A stage of the shift carries the field along the axes to a continuous field with the stated
properties. -/
theorem exists_stageField
    (hinj : ∀ i j p q, (S i).tube p = (S j).tube q → i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k)
    (hs : ∀ i, s i ≠ 0)
    (hb : ∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (b ((S i).tube ((S i).shift x)) :
        (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift x) ((s i * collarCutoff ‖x.2‖) •
        ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1)))
    (hb0 : ∀ q, (∀ i (x : ℝ × ℂ), ‖x.2‖ < 1 / 4 → (S i).tube ((S i).shift x) ≠ q) → b q = 0)
    (h : M ≃ₜ M) (hh : ∀ i x, h ((S i).tube x) = (S i).tube ((S i).shift x))
    (φ : M ≃ₘ⟮𝓡 3, 𝓡 3⟯ M) (hφ : ∀ i x, ∃ z, φ ((S i).tube x) = (S i).tube (x.1, z))
    {N : Set M} (hcore : ∀ i t, (S i).tube (t, 0) ∈ N) (heq : EqOn φ h Nᶜ) :
    ∃ bH : ∀ q : M, TangentSpace (𝓡 3) q,
      (Continuous fun q => (⟨q, bH q⟩ : TangentBundle (𝓡 3) M)) ∧
      (∀ x ∉ closure N, bH (h x) = b (h x)) ∧
      (∀ i (x : ℝ × ℂ), ‖x.2‖ ≤ 1 / 8 → (bH (φ ((S i).tube x)) : (EuclideanSpace ℝ (Fin 3))) =
        s i • differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ (S i).tube) x (1, 0)) ∧
      ∀ i x j z, ‖x.2‖ < 1 / 4 → ‖z.2‖ < 1 / 4 →
        (S i).tube ((S i).shift x) = φ ((S j).tube z) → ∀ r ∈ Icc (0 : ℝ) 1,
          (1 - r) • b ((S i).tube ((S i).shift x)) + r • bH ((S i).tube ((S i).shift x)) ≠ 0 := by
  classical
  have hσ : ∀ i j p q, ‖p.2‖ < 1 → ‖q.2‖ < 1 → (S i).tube p = (S j).tube q →
      i = j ∧ q.2 = p.2 ∧ ∃ k : ℤ, q.1 = p.1 + k := fun i j p q _ _ => hinj i j p q
  let v : ι → ℝ × ℂ → ℝ × ℂ := fun i y => (s i * collarCutoff ‖y.2‖) • ((1 : ℝ), (0 : ℂ))
  obtain ⟨w, hw, hw0⟩ := exists_tubeField (fun i => (S i).tube_localDiffeomorph)
    (fun i => (S i).tube_periodic) hσ (v := v) fun i t z => rfl
  have hwc : Continuous fun q => (⟨q, w q⟩ : TangentBundle (𝓡 3) M) := by
    have h := continuous_tubeField (fun i => (S i).tube_localDiffeomorph)
      (fun i => (S i).tube_periodic) hw hw0 (r := 3 / 4) (by norm_num) (fun i y hy => by
        simp only [v, collarCutoff_of_ge (by linarith : 1 / 4 ≤ ‖y.2‖), mul_zero, zero_smul])
      (A := univ) fun i y _ _ => (((continuous_const.mul (continuous_collarCutoff.comp
        continuous_snd.norm)).smul continuous_const).continuousWithinAt)
    exact h.comp (continuous_id.subtype_mk fun _ => mem_univ _)
  have hd : ∀ (g : M → M) i x, MDifferentiableAt (𝓡 3) (𝓡 3) g ((S i).tube x) →
      ∀ u, (differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (g ∘ (S i).tube) x u : (EuclideanSpace ℝ (Fin 3))) =
        mfderiv (𝓡 3) (𝓡 3) g ((S i).tube x) (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube x u) :=
    fun g i x hg u => DFunLike.congr_fun (hg.hasMFDerivAt.comp x
      (((S i).tube_localDiffeomorph x).contMDiffAt.mdifferentiableAt (by simp)
        ).hasMFDerivAt).mfderiv u
  have hdφ : ∀ x, MDifferentiableAt (𝓡 3) (𝓡 3) φ x := fun x =>
    φ.contMDiff.mdifferentiableAt (by simp)
  have hval : ∀ i x, ‖x.2‖ < 1 → (pushforwardField φ w (φ ((S i).tube x)) :
      (EuclideanSpace ℝ (Fin 3))) =
      differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ (S i).tube) x (v i x) := fun i x hx => by
    rw [pushforwardField_apply, hd φ i x (hdφ _)]
    exact congrArg _ (hw i x hx)
  refine ⟨pushforwardField φ w, continuous_pushforwardField φ hwc, fun x hx => ?_,
    fun i x hx => ?_, ?_⟩
  · have hxN : x ∉ N := fun hN => hx (subset_closure hN)
    have hev : φ =ᶠ[𝓝 x] h := by
      filter_upwards [isClosed_closure.isOpen_compl.mem_nhds hx] with y hy
      exact heq fun hN => hy (subset_closure hN)
    change (pushforwardField φ w (h x) : (EuclideanSpace ℝ (Fin 3))) = b (h x)
    by_cases hin : ∃ i z, ‖z.2‖ < 1 / 4 ∧ (S i).tube z = x
    · obtain ⟨i, z, hz, rfl⟩ := hin
      have hz1 : ‖z.2‖ < 1 := hz.trans_le (by norm_num)
      have hz0 : z.2 ≠ 0 := fun h0 => hxN (by
        rw [show z = (z.1, 0) from Prod.ext rfl h0]; exact hcore i z.1)
      have hcast : ∀ q, q = φ ((S i).tube z) → (pushforwardField φ w q :
          (EuclideanSpace ℝ (Fin 3))) =
          differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ (S i).tube) z (v i z) := fun q hq =>
        hq ▸ hval i z hz1
      rw [hcast _ hev.self_of_nhds.symm]
      have hev' : φ ∘ (S i).tube =ᶠ[𝓝 z] (S i).tube ∘ (S i).shift :=
        ((((S i).tube_localDiffeomorph z).contMDiffAt.continuousAt).eventually hev).mono
          fun y hy => hy.trans (hh i y)
      have hsd := (((S i).contDiffAt_shift hz0).differentiableAt (by simp)).hasFDerivAt
      have hcomp := ((((S i).tube_localDiffeomorph ((S i).shift z)).contMDiffAt.mdifferentiableAt
        (by simp)).hasMFDerivAt.comp z hsd.hasMFDerivAt).congr_of_eventuallyEq hev'
      refine (DFunLike.congr_fun hcomp.mfderiv _).trans ?_
      have hb' := hb i z hz
      rw [← hh i z] at hb'
      refine Eq.trans ?_ hb'.symm
      change (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube ((S i).shift z)
        (fderiv ℝ (S i).shift z (v i z)) : (EuclideanSpace ℝ (Fin 3))) = _
      rw [show fderiv ℝ (S i).shift z (v i z) =
        (s i * collarCutoff ‖z.2‖) • fderiv ℝ (S i).shift z (1, 0) from map_smul _ _ _,
        (S i).fderiv_shift_apply_one hz0]
      rfl
    · push Not at hin
      have hwx : w x = 0 := by
        by_cases hin' : ∃ i z, ‖z.2‖ < 1 ∧ (S i).tube z = x
        · obtain ⟨i, z, hz, rfl⟩ := hin'
          have h' := hw i z hz
          rw [show v i z = 0 by
            simp only [v, collarCutoff_of_ge (le_of_not_gt fun h => hin i z h rfl), mul_zero,
              zero_smul]] at h'
          exact h'.trans (map_zero _)
        · push Not at hin'
          exact hw0 x hin'
      have hzero : (b (h x) : (EuclideanSpace ℝ (Fin 3))) = 0 := hb0 _ fun i z hz e => hin i z hz
        (h.injective ((hh i z).trans e))
      have hcast : ∀ q, q = φ x → (pushforwardField φ w q : (EuclideanSpace ℝ (Fin 3))) = 0 := fun
          q hq => by
        rw [hq, pushforwardField_apply, hwx]
        exact map_zero _
      rw [hcast _ hev.self_of_nhds.symm, hzero]
  · rw [hval i x (hx.trans_lt (by norm_num))]
    simp only [v, collarCutoff_of_le hx, mul_one]
    exact map_smul _ _ _
  intro i x j z₀ hx hz₀ e r hr h0
  obtain ⟨u, hu⟩ := hφ j z₀
  obtain ⟨rfl, hu2, k, hk⟩ := hinj _ _ _ _ (e.trans hu)
  set y := (S i).shift x
  let z : ℝ × ℂ := (x.1, z₀.2)
  have hz : (S i).tube z = (S i).tube z₀ := by
    have hper : Periodic (fun t => (S i).tube (t, z₀.2)) 1 := fun t => (S i).tube_periodic t z₀.2
    have hk' : z₀.1 = x.1 + k := hk
    have := (hper.int_mul k) x.1
    rw [mul_one, ← hk'] at this
    exact this.symm
  have hφz : φ ((S i).tube z) = (S i).tube y := by rw [hz]; exact e.symm
  have hφσ : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (φ ∘ (S i).tube) z :=
    φ.contMDiff.contMDiffAt.comp z ((S i).tube_localDiffeomorph z).contMDiffAt
  obtain ⟨Φ, hy₀, hΦ⟩ := (S i).tube_localDiffeomorph y
  have htgt : φ ((S i).tube z) ∈ Φ.target := by
    rw [hφz, hΦ hy₀]; exact Φ.map_source hy₀
  set G := Φ.symm ∘ φ ∘ (S i).tube
  have hG : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) 𝓘(ℝ, ℝ × ℂ) ∞ G z :=
    (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds htgt)).comp z hφσ
  have hGz : G z = y := by
    change Φ.symm (φ ((S i).tube z)) = y
    rw [hφz, hΦ hy₀]; exact Φ.left_inv hy₀
  have hnear : ∀ᶠ p in 𝓝 z, (S i).tube (G p) = φ ((S i).tube p) := by
    filter_upwards [hφσ.continuousAt.eventually (Φ.open_target.mem_nhds htgt)] with p hp
    exact (hΦ (Φ.symm.map_source hp)).trans (Φ.right_inv hp)
  have htime : (fun p => (G p).1) =ᶠ[𝓝 z] fun p => p.1 := by
    have hlim : ∀ᶠ p in 𝓝 z, |(G p).1 - p.1| < 1 :=
      (((continuous_fst.continuousAt.comp hG.continuousAt).sub continuous_fst.continuousAt).abs
        ).tendsto.eventually (Iio_mem_nhds (by
          change |(G z).1 - z.1| < 1
          rw [hGz]; simp [y, z, shift_apply]))
    filter_upwards [hnear, hlim] with p hp hlt
    obtain ⟨u', hu'⟩ := hφ i p
    obtain ⟨-, -, m, hm⟩ := hinj _ _ _ _ (hp.trans hu')
    have hm' : p.1 = (G p).1 + m := hm
    rw [hm', sub_add_cancel_left, abs_neg] at hlt
    have hm0 : m = 0 := Int.abs_lt_one_iff.1 (by exact_mod_cast hlt)
    simpa [hm0] using hm'.symm
  have hGd := (contMDiffAt_iff_contDiffAt.1 hG).differentiableAt (by simp) |>.hasFDerivAt
  have hfst : (fderiv ℝ G z ((1 : ℝ), (0 : ℂ))).1 = 1 := by
    have h1 := ((ContinuousLinearMap.fst ℝ ℝ ℂ).hasFDerivAt.comp z hGd).congr_of_eventuallyEq
      htime.symm
    exact DFunLike.congr_fun (h1.unique hasFDerivAt_fst) ((1 : ℝ), (0 : ℂ))
  have hB : (pushforwardField φ w ((S i).tube y) : (EuclideanSpace ℝ (Fin 3))) =
      mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube y (fderiv ℝ G z (v i z)) := by
    have hcast : ∀ q, q = φ ((S i).tube z) → (pushforwardField φ w q : (EuclideanSpace ℝ (Fin 3))) =
        differential 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (φ ∘ (S i).tube) z (v i z) := fun q hq =>
      hq ▸ hval i z (hz₀.trans_le (by norm_num))
    rw [hcast _ hφz.symm]
    have hcomp := (HasMFDerivAt.comp (g := (S i).tube) z (by
      rw [hGz]
      exact ((((S i).tube_localDiffeomorph y).contMDiffAt.mdifferentiableAt (by simp))
        ).hasMFDerivAt) hGd.hasMFDerivAt).congr_of_eventuallyEq
          (hnear.mono fun p hp => hp.symm : φ ∘ (S i).tube =ᶠ[𝓝 z] (S i).tube ∘ G)
    exact DFunLike.congr_fun hcomp.mfderiv _
  let d : ℝ × ℂ →L[ℝ] (EuclideanSpace ℝ (Fin 3)) := mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (S i).tube y
  let bx : ℝ × ℂ :=
    (s i * collarCutoff ‖x.2‖) • ((1 : ℝ), deriv (fun t => (S i).family (‖x.2‖, t)) x.1)
  have hsum : d ((1 - r) • bx + r • fderiv ℝ G z (v i z)) = 0 := by
    refine ((d.map_add _ _).trans (congrArg₂ (· + ·) (d.map_smul _ _) (d.map_smul _ _))).trans ?_
    refine Eq.trans ?_ (h0 : ((1 - r) • (b ((S i).tube y) : (EuclideanSpace ℝ (Fin 3))) +
      r • (pushforwardField φ w ((S i).tube y) : (EuclideanSpace ℝ (Fin 3)))) = 0)
    rw [hb i x hx, hB]
    rfl
  have hvec : (1 - r) • bx + r • fderiv ℝ G z (v i z) = 0 :=
    ((((S i).tube_localDiffeomorph y).mfderivToContinuousLinearEquiv (by simp)).injective
      (hsum.trans (map_zero d).symm) :)
  have h1 := congrArg Prod.fst hvec
  rw [show fderiv ℝ G z (v i z) = (s i * collarCutoff ‖z₀.2‖) • fderiv ℝ G z (1, 0) from
    map_smul _ _ _] at h1
  simp only [bx, Prod.fst_add, Prod.smul_fst, smul_eq_mul, mul_one, hfst, Prod.fst_zero] at h1
  have hpos : 0 < (1 - r) * collarCutoff ‖x.2‖ + r * collarCutoff ‖z₀.2‖ := by
    rcases hr.1.eq_or_lt with rfl | hr0
    · simpa using collarCutoff_pos hx
    · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.2 hr.2) (collarCutoff_pos hx).le)
        (mul_pos hr0 (collarCutoff_pos hz₀))
  exact hs i ((mul_eq_zero.1 (show s i * ((1 - r) * collarCutoff ‖x.2‖ +
    r * collarCutoff ‖z₀.2‖) = 0 by linarith)).resolve_right hpos.ne')

end ShiftedTube

end Canon

end
