/-
The extended Hessian on pairs of different parity.
-/
import Canon.Lemmas.Manifold.FrameDiracType.Garding
import Canon.Lemmas.SeibergWitten.VortexLine.Parity
import Canon.Lemmas.Analysis.NormedShortcuts
import Canon.Lemmas.TopologicalTheories.InstantonClosed.Compact.JetNorm
import Mathlib.Geometry.Manifold.Instances.Real

/-!
# The extended Hessian on pairs of different parity

The extended Hessian maps even and odd pairs to pairs whose inner product is of order one: the terms
of order two cancel.

## Main results

* `SeibergWitten.VortexLine.integral_inner_of_parity`: the inner product, integrated by parts.
* `SeibergWitten.VortexLine.exists_abs_inner_le_of_parity`: its bound.
-/

open Manifold MeasureTheory MonopoleFloer FurtherProofs.MonopoleKnot
open FarTopology.InstantonClosed (FrameFields jetNorm meanNorm)
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  [T2Space Y] [CompactSpace Y] [MeasurableSpace Y] [BorelSpace Y]

omit [T2Space Y] in
/-- The square mean norm of a function that is bounded by two others. -/
theorem meanNorm_le_add {F G H : Type*} [NormedAddCommGroup F] [NormedAddCommGroup G]
    [NormedAddCommGroup H]
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {f : Y → F} {g : Y → G}
    {h : Y → H} (hg : Continuous g) (hh : Continuous h) {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b)
    (hf : ∀ y, ‖f y‖ ≤ a * ‖g y‖ + b * ‖h y‖) :
    meanNorm e f ≤ a * meanNorm e g + b * meanNorm e h := by
  have hg' : Continuous fun y => a * ‖g y‖ := continuous_const.mul hg.norm
  have hh' : Continuous fun y => b * ‖h y‖ := continuous_const.mul hh.norm
  have h1 := FarTopology.InstantonClosed.meanNorm_le_mul he (hg'.add hh') zero_le_one (f := f)
    fun y => by
      rw [one_mul]
      exact (hf y).trans (le_abs_self _)
  rw [one_mul] at h1
  refine h1.trans ((FarTopology.InstantonClosed.meanNorm_add_le he hg' hh').trans
    (add_le_add ?_ ?_))
  · exact FarTopology.InstantonClosed.meanNorm_le_mul he hg ha fun y => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg ha]
  · exact FarTopology.InstantonClosed.meanNorm_le_mul he hh hb fun y => by
      rw [norm_mul, norm_norm, Real.norm_of_nonneg hb]

/-- The terms of the extended Hessian by parts. -/
theorem integral_inner_sliceSymbol
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) (i : Fin 3)
    {X V : Y → SpinorPair} (hX : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ X)
    (hV : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V) :
    ∫ y, ⟪sliceSymbol i (frameDeriv e i X y), V y⟫ ∂frameVolume e =
      ∫ y, ⟪X y, sliceSymbol i (frameDeriv e i V y + frameDivergence he i y • V y)⟫
        ∂frameVolume e := by
  have h := FrameDiracType.integral_inner_frameDeriv he i hX ((sliceSymbol i).contMDiff.comp hV)
    (HasCompactSupport.of_compactSpace _)
  simp only [isCliffordSystem_sliceSymbol.skew, integral_neg]
  refine (congrArg Neg.neg h).trans ((neg_neg _).trans (integral_congr_ae
    (ae_of_all _ fun y => ?_)))
  have h1 := frameDeriv_clm_apply e i (sliceSymbol i) (hV.mdifferentiableAt (x := y) (by simp))
  simp only [Function.comp_def, h1, map_add, map_smul]

/-- **The extended Hessian on pairs of different parity.** -/
theorem integral_inner_of_parity
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) {X Z W : Y → SpinorPair}
    (hX : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ X) (hZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ Z)
    (hW : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W) (hXp : ∀ y, parity (X y) = -X y)
    (hZp : ∀ y, parity (Z y) = Z y) (hWp : ∀ y, parity (W y) = -W y) :
    ∫ y, ⟪∑ k, sliceSymbol k (frameDeriv e k X y) + pairTerm (W y) (X y),
        ∑ k, sliceSymbol k (frameDeriv e k Z y) + pairTerm (W y) (Z y)⟫ ∂frameVolume e =
      ∫ y, ⟪X y, sliceSymbol 0 (sliceSymbol 1 (∑ l, structureFunction he 0 1 l y •
            frameDeriv e l Z y) + sliceSymbol 2 (∑ l, structureFunction he 0 2 l y •
            frameDeriv e l Z y) + pairTerm (frameDeriv e 0 W y) (Z y) + frameDivergence he 0 y •
          (sliceSymbol 1 (frameDeriv e 1 Z y) + sliceSymbol 2 (frameDeriv e 2 Z y) +
            pairTerm (W y) (Z y))) +
        (frameDivergence he 1 y • sliceSymbol 1 (sliceSymbol 0 (frameDeriv e 0 Z y)) +
          frameDivergence he 2 y • sliceSymbol 2 (sliceSymbol 0 (frameDeriv e 0 Z y)))⟫
        ∂frameVolume e := by
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  have hdZ := fun k => contMDiff_frameDeriv (hf k) hZ
  have hdX := fun k => contMDiff_frameDeriv (hf k) hX
  have hpX : ∀ k y, parity (frameDeriv e k X y) = -frameDeriv e k X y := fun k y => by
    rw [← frameDeriv_clm_apply e k parity (hX.mdifferentiableAt (by simp)), funext hXp]
    exact frameDeriv_clm_apply e k (-ContinuousLinearMap.id ℝ SpinorPair)
      (hX.mdifferentiableAt (by simp))
  have hpZ : ∀ k y, parity (frameDeriv e k Z y) = frameDeriv e k Z y := fun k y => by
    rw [← frameDeriv_clm_apply e k parity (hZ.mdifferentiableAt (by simp)), funext hZp]
  set U : Y → SpinorPair := fun y => sliceSymbol 0 (frameDeriv e 0 Z y) with hU
  set V : Y → SpinorPair := fun y => sliceSymbol 1 (frameDeriv e 1 Z y) +
    sliceSymbol 2 (frameDeriv e 2 Z y) + pairTerm (W y) (Z y) with hV
  have hUs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ U := (sliceSymbol 0).contMDiff.comp (hdZ 0)
  have hBZ : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => pairTerm (W y) (Z y) :=
    contMDiff_bilin pairTerm hW hZ
  have hVs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ V := (((sliceSymbol 1).contMDiff.comp (hdZ 1)).add
    ((sliceSymbol 2).contMDiff.comp (hdZ 2))).add hBZ
  have p1 := fun v => parity_sliceSymbol v (k := 1) (by decide)
  have p2 := fun v => parity_sliceSymbol v (k := 2) (by decide)
  have h1 : ∀ y, ⟪∑ k, sliceSymbol k (frameDeriv e k X y) + pairTerm (W y) (X y),
        ∑ k, sliceSymbol k (frameDeriv e k Z y) + pairTerm (W y) (Z y)⟫ =
      ⟪sliceSymbol 0 (frameDeriv e 0 X y), V y⟫ + ⟪sliceSymbol 1 (frameDeriv e 1 X y), U y⟫ +
        ⟪sliceSymbol 2 (frameDeriv e 2 X y), U y⟫ + ⟪pairTerm (W y) (X y), U y⟫ := fun y => by
    have hUp : parity (U y) = U y := by rw [hU, parity_sliceSymbol_zero, hpZ]
    have hVp : parity (V y) = -V y := by
      simp only [hV, map_add, p1, p2, hpZ, parity_pairTerm, hWp, hZp, map_neg, _root_.neg_apply]
      abel
    have h2 : ⟪sliceSymbol 0 (frameDeriv e 0 X y), U y⟫ = 0 :=
      inner_eq_zero_of_parity (by rw [parity_sliceSymbol_zero, hpX, map_neg]) hUp
    have h3 : ⟪V y, sliceSymbol 1 (frameDeriv e 1 X y) + sliceSymbol 2 (frameDeriv e 2 X y) +
        pairTerm (W y) (X y)⟫ = 0 := by
      refine inner_eq_zero_of_parity hVp ?_
      simp only [map_add, p1, p2, hpX, parity_pairTerm, hWp, hXp, map_neg,
        neg_neg, _root_.neg_apply]
    have h4 : ∑ k, sliceSymbol k (frameDeriv e k Z y) + pairTerm (W y) (Z y) = U y + V y := by
      rw [Fin.sum_univ_three]
      simp only [hU, hV]
      abel
    rw [real_inner_comm] at h3
    rw [h4, Fin.sum_univ_three]
    simp only [inner_add_left, inner_add_right] at h3 ⊢
    linarith
  have i : ∀ {f g : Y → SpinorPair}, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ f →
      ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ g → Integrable (fun y => ⟪f y, g y⟫) (frameVolume e) :=
    fun hf hg => integrable_frameVolume he (hf.continuous.inner hg.continuous)
  have hdU := fun k => (contMDiff_frameDeriv (hf k) hUs).add
    ((contMDiff_frameDivergence he k).smul hUs)
  have hσX := fun k => (sliceSymbol k).contMDiff.comp (hdX k)
  have hBX : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => pairTerm (W y) (X y) :=
    contMDiff_bilin pairTerm hW hX
  have hBU : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ fun y => pairTerm (W y) (U y) :=
    contMDiff_bilin pairTerm hW hUs
  have hdV := (contMDiff_frameDeriv (hf 0) hVs).add ((contMDiff_frameDivergence he 0).smul hVs)
  have e0 := integral_inner_sliceSymbol he 0 hX hVs
  have e1 := integral_inner_sliceSymbol he 1 hX hUs
  have e2 := integral_inner_sliceSymbol he 2 hX hUs
  have e3 : ∫ y, ⟪pairTerm (W y) (X y), U y⟫ ∂frameVolume e =
      ∫ y, ⟪X y, pairTerm (W y) (U y)⟫ ∂frameVolume e := by
    simp only [inner_pairTerm (hWp _)]
  have i0 := i (hσX 0) hVs
  have i1 := i (hσX 1) hUs
  have i2 := i (hσX 2) hUs
  have j0 := i hX ((sliceSymbol 0).contMDiff.comp hdV)
  have j1 := i hX ((sliceSymbol 1).contMDiff.comp (hdU 1))
  have j2 := i hX ((sliceSymbol 2).contMDiff.comp (hdU 2))
  refine (integral_congr_ae (ae_of_all _ h1)).trans
    ((integral_add ((i0.add i1).add i2) (i hBX hUs)).trans ?_)
  refine (congrArg₂ _ ((integral_add (i0.add i1) i2).trans (congrArg₂ _ ((integral_add i0 i1).trans
    (congrArg₂ _ e0 e1)) e2)) e3).trans ?_
  refine (congrArg₂ _ ((congrArg₂ _ (integral_add j0 j1).symm rfl).trans
    (integral_add (j0.add j1) j2).symm) rfl).trans ((integral_add ((j0.add j1).add j2)
      (i hX hBU)).symm.trans (integral_congr_ae (ae_of_all _ fun y => ?_)))
  simp only [Pi.add_apply, Function.comp_apply, ← inner_add_right]
  congr 1
  have c1 : ∀ v, sliceSymbol 1 (sliceSymbol 0 v) = -sliceSymbol 0 (sliceSymbol 1 v) := fun v =>
    eq_neg_of_add_eq_zero_left ((isCliffordSystem_sliceSymbol.clifford 1 0 v).trans (by simp))
  have c2 : ∀ v, sliceSymbol 2 (sliceSymbol 0 v) = -sliceSymbol 0 (sliceSymbol 2 v) := fun v =>
    eq_neg_of_add_eq_zero_left ((isCliffordSystem_sliceSymbol.clifford 2 0 v).trans (by simp))
  have m : ∀ {f : Y → SpinorPair}, ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ f →
      MDifferentiableAt (𝓡 3) 𝓘(ℝ, SpinorPair) f y := fun hf => hf.mdifferentiableAt (by simp)
  have hV' : frameDeriv e 0 V y = sliceSymbol 1 (frameDeriv e 0 (frameDeriv e 1 Z) y) +
      sliceSymbol 2 (frameDeriv e 0 (frameDeriv e 2 Z) y) +
        (pairTerm (frameDeriv e 0 W y) (Z y) + pairTerm (W y) (frameDeriv e 0 Z y)) := by
    have s1 := (sliceSymbol 1).contMDiff.comp (hdZ 1)
    have s2 := (sliceSymbol 2).contMDiff.comp (hdZ 2)
    refine (frameDeriv_fun_add e 0 (m (s1.add s2)) (m hBZ)).trans (congrArg₂ _
      ((frameDeriv_fun_add e 0 (m s1) (m s2)).trans (congrArg₂ _ ?_ ?_)) ?_)
    · exact frameDeriv_clm_apply e 0 (sliceSymbol 1) (m (hdZ 1))
    · exact frameDeriv_clm_apply e 0 (sliceSymbol 2) (m (hdZ 2))
    · exact frameDeriv_fun_bilin e 0 pairTerm (m hW) (m hZ)
  have hU' : ∀ k, frameDeriv e k U y = sliceSymbol 0 (frameDeriv e k (frameDeriv e 0 Z) y) :=
    fun k => frameDeriv_clm_apply e k (sliceSymbol 0) (m (hdZ 0))
  have hB' : pairTerm (W y) (U y) = -sliceSymbol 0 (pairTerm (W y) (frameDeriv e 0 Z y)) := by
    rw [sliceSymbol_pairTerm (hWp y), neg_neg]
  rw [hV', hU', hU', hB', ← frameDeriv_frameDeriv_sub he 0 1 hZ,
    ← frameDeriv_frameDeriv_sub he 0 2 hZ]
  simp only [Pi.smul_apply', map_add, map_sub, c1, c2, map_smul, hU, hV]
  module

/-- **The extended Hessian on pairs of different parity** is of order one. -/
theorem exists_abs_inner_le_of_parity
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e Set.univ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (X Z A B : FrameFields he SpinorPair) (W : Y → SpinorPair) (K : ℝ),
      0 ≤ K → ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ W →
      (∀ y, ‖W y‖ ≤ K ∧ ‖frameDeriv e 0 W y‖ ≤ K) →
      (∀ y, parity (X y) = -X y ∧ parity (Z y) = Z y ∧ parity (W y) = -W y) →
      (∀ y, A y = ∑ k, sliceSymbol k (frameDeriv e k X y) + pairTerm (W y) (X y)) →
      (∀ y, B y = ∑ k, sliceSymbol k (frameDeriv e k Z y) + pairTerm (W y) (Z y)) →
      |⟪A, B⟫| ≤ C * ‖X‖ * (jetNorm e 1 Z + K * ‖Z‖) := by
  have hd := fun k => contMDiff_frameDivergence he k
  have hN1 := fun k => isCompact_univ.exists_bound_of_continuousOn (hd k).continuous.continuousOn
  have hN2 := fun k l => isCompact_univ.exists_bound_of_continuousOn
    (contMDiff_structureFunction he 0 k l).continuous.continuousOn
  choose N₁ hN₁ using hN1
  choose N₂ hN₂ using hN2
  set N : ℝ := ∑ k, |N₁ k| + ∑ k, ∑ l, |N₂ k l| with hN
  have hN0 : 0 ≤ N := by positivity
  have b1 : ∀ k y, ‖frameDivergence he k y‖ ≤ N := fun k y => by
    refine (hN₁ k y trivial).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (fun k _ => abs_nonneg (N₁ k)) (Finset.mem_univ k)).trans ?_
    exact le_add_of_nonneg_right (by positivity)
  have b2 : ∀ k l y, ‖structureFunction he 0 k l y‖ ≤ N := fun k l y => by
    refine (hN₂ k l y trivial).trans ((le_abs_self _).trans ?_)
    refine (Finset.single_le_sum (fun l _ => abs_nonneg (N₂ k l)) (Finset.mem_univ l)).trans ?_
    refine (Finset.single_le_sum (f := fun k => ∑ l, |N₂ k l|) (fun k _ => by positivity)
      (Finset.mem_univ k)).trans ?_
    exact le_add_of_nonneg_left (by positivity)
  refine ⟨8 * (1 + N), by positivity, fun X Z A B W K hK0 hW hK hp hA hB => ?_⟩
  have hf := contMDiff_totalSpace_of_isLocalFrameOn he
  have hdZ := fun k => contMDiff_frameDeriv (hf k) Z.contMDiff
  set E : Y → SpinorPair := fun y => sliceSymbol 0 (sliceSymbol 1 (∑ l,
          structureFunction he 0 1 l y • frameDeriv e l Z y) + sliceSymbol 2 (∑ l,
          structureFunction he 0 2 l y • frameDeriv e l Z y) +
        pairTerm (frameDeriv e 0 W y) (Z y) + frameDivergence he 0 y •
          (sliceSymbol 1 (frameDeriv e 1 Z y) + sliceSymbol 2 (frameDeriv e 2 Z y) +
            pairTerm (W y) (Z y))) +
        (frameDivergence he 1 y • sliceSymbol 1 (sliceSymbol 0 (frameDeriv e 0 Z y)) +
          frameDivergence he 2 y • sliceSymbol 2 (sliceSymbol 0 (frameDeriv e 0 Z y))) with hE
  have hEs : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ E := by
    have c := fun k => contMDiff_finsetSum (t := Finset.univ) fun l _ =>
      (contMDiff_structureFunction he 0 k l).smul (hdZ l)
    have p := contMDiff_bilin pairTerm hW Z.contMDiff
    have p' := contMDiff_bilin pairTerm (contMDiff_frameDeriv (hf 0) hW) Z.contMDiff
    have σ := fun (k : Fin 3) {f : Y → SpinorPair} (h : ContMDiff (𝓡 3) 𝓘(ℝ, SpinorPair) ∞ f) =>
      (sliceSymbol k).contMDiff.comp h
    exact (σ 0 (((((σ 1 (c 1)).add (σ 2 (c 2))).add p')).add ((hd 0).smul
      (((σ 1 (hdZ 1)).add (σ 2 (hdZ 2))).add p)))).add
        (((hd 1).smul (σ 1 (σ 0 (hdZ 0)))).add ((hd 2).smul (σ 2 (σ 0 (hdZ 0)))))
  have e0 : ⟪A, B⟫ = ⟪X, FrameFields.mk he E hEs⟫ := by
    rw [FrameFields.inner_def, FrameFields.inner_def]
    simp only [hA, hB]
    exact integral_inner_of_parity he X.contMDiff Z.contMDiff hW (fun y => (hp y).1)
      (fun y => (hp y).2.1) fun y => (hp y).2.2
  have e1 : ∀ y, ‖E y‖ ≤ 5 * N * ∑ k, ‖frameDeriv e k Z y‖ + 2 * (1 + N) * K * ‖Z y‖ := fun y => by
    have s1 : ∀ k, ‖∑ l, structureFunction he 0 k l y • frameDeriv e l Z y‖ ≤
        N * ∑ k, ‖frameDeriv e k Z y‖ := fun k => by
      refine (norm_sum_le _ _).trans ?_
      rw [Finset.mul_sum]
      exact Finset.sum_le_sum fun l _ => by
        rw [norm_smul]
        exact mul_le_mul_of_nonneg_right (b2 k l y) (norm_nonneg _)
    have s2 := fun k => Finset.single_le_sum (f := fun k => ‖frameDeriv e k Z y‖)
      (fun k _ => norm_nonneg _) (Finset.mem_univ k)
    have hS : ∑ k, ‖frameDeriv e k Z y‖ = ‖frameDeriv e 0 Z y‖ + ‖frameDeriv e 1 Z y‖ +
      ‖frameDeriv e 2 Z y‖ := Fin.sum_univ_three _
    have s3 := (norm_pairTerm_le (frameDeriv e 0 W y) (Z y)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK y).2 two_pos.le) (norm_nonneg _))
    have s4 := (norm_pairTerm_le (W y) (Z y)).trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_left (hK y).1 two_pos.le) (norm_nonneg _))
    refine (norm_add_le _ _).trans ((add_le_add ((norm_sliceSymbol _ _).trans_le
      ((norm_add_le _ _).trans (add_le_add ((norm_add_le _ _).trans
        (add_le_add (norm_add_le _ _) s3)) (norm_smul_le _ _)))) ((norm_add_le _ _).trans
          (add_le_add (norm_smul_le _ _) (norm_smul_le _ _)))).trans ?_)
    simp only [norm_sliceSymbol]
    have s5 := (norm_add_le (sliceSymbol 1 (frameDeriv e 1 Z y) +
      sliceSymbol 2 (frameDeriv e 2 Z y)) (pairTerm (W y) (Z y))).trans
        (add_le_add (norm_add_le _ _) s4)
    simp only [norm_sliceSymbol] at s5
    have s6 := mul_le_mul (b1 0 y) s5 (norm_nonneg _) hN0
    have s7 := mul_le_mul_of_nonneg_right (b1 1 y) (norm_nonneg (frameDeriv e 0 Z y))
    have s8 := mul_le_mul_of_nonneg_right (b1 2 y) (norm_nonneg (frameDeriv e 0 Z y))
    have s9 := s1 1
    have s10 := s1 2
    rw [hS] at s9 s10 ⊢
    nlinarith [mul_nonneg hN0 (norm_nonneg (frameDeriv e 0 Z y)),
      mul_nonneg hN0 (norm_nonneg (frameDeriv e 1 Z y)),
      mul_nonneg hN0 (norm_nonneg (frameDeriv e 2 Z y))]
  have c := fun k => (hdZ k).continuous
  have e2 : meanNorm e (fun y => ∑ k, ‖frameDeriv e k Z y‖) ≤ jetNorm e 1 Z := by
    have h0 : 0 ≤ meanNorm e Z := ENNReal.toReal_nonneg
    have h1 := meanNorm_le_add he (g := fun y => ‖frameDeriv e 0 Z y‖ + ‖frameDeriv e 1 Z y‖)
      ((c 0).norm.add (c 1).norm) (c 2) zero_le_one zero_le_one
      (f := fun y => ∑ k, ‖frameDeriv e k Z y‖) fun y => by
        rw [Fin.sum_univ_three, one_mul, one_mul, Real.norm_of_nonneg (by positivity),
          Real.norm_of_nonneg (by positivity)]
    have h2 := meanNorm_le_add he (c 0) (c 1) zero_le_one zero_le_one
      (f := fun y => ‖frameDeriv e 0 Z y‖ + ‖frameDeriv e 1 Z y‖) fun y => by
        rw [one_mul, one_mul, Real.norm_of_nonneg (by positivity)]
    simp only [jetNorm, Fin.sum_univ_three] at h1 ⊢
    linarith
  have e3 := meanNorm_le_add he (f := E) (continuous_finsetSum Finset.univ fun k _ => (c k).norm)
    Z.contMDiff.continuous (a := 5 * N) (b := 2 * (1 + N) * K) (by positivity) (by positivity)
    fun y => (e1 y).trans_eq (by
      rw [Real.norm_of_nonneg (Finset.sum_nonneg fun k _ => norm_nonneg _)])
  rw [e0]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [FrameFields.norm_eq (FrameFields.mk he E hEs), mul_comm (8 * (1 + N)), mul_assoc]
  refine mul_le_mul_of_nonneg_left (e3.trans ?_) (norm_nonneg _)
  rw [← FrameFields.norm_eq]
  have h0 : 0 ≤ jetNorm e 1 Z := FarTopology.InstantonClosed.jetNorm_nonneg _ _
  nlinarith [mul_le_mul_of_nonneg_left e2 hN0, mul_nonneg hN0 h0, mul_nonneg hK0 (norm_nonneg Z),
    mul_nonneg hN0 (mul_nonneg hK0 (norm_nonneg Z))]

end SeibergWitten.VortexLine
