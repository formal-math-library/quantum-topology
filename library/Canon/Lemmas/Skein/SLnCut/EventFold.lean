/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldBridge
import Canon.Lemmas.Skein.SLnCut.SweepExists
import Canon.Lemmas.Skein.SLnCut.TurnCases
import Canon.Lemmas.Skein.SLnCut.TwistInvariant

/-!
# A fold keeps the sum over lifts

At a nondegenerate critical point of the coordinate across the wall a strand turns back.  The
levels just before and after it are joined, inside a window at the point, to the two standard
positions of a fold, which have one sum over lifts.  So the event keeps the sum.

## Main results

* `Skein.SLnCut.exists_foldWindow`: the window of a fold in coordinates.
* `Skein.SLnCut.IsSweepWindow.exists_fold_invariant`: folds keep the sum.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n nC nE : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- A pushed vector vanishes only with the vector. -/
theorem pushCoords_zero_injective (ε : ℝ) : Function.Injective (pushCoords (0, ε)) :=
  fun u v h => by
  have := congrArg (pushCoords (-(0, ε))) h
  rwa [pushCoords_neg_pushCoords, pushCoords_neg_pushCoords] at this

omit [T2Space S] in
/-- The web with the strand itself put into the window is the web. -/
theorem IsFoldWindow.splice_self {κ : Fin nC ⊕ Fin nE} {t₀ ρ R : ℝ} {N : Set (S × ℝ)} {a : ℝ × ℝ}
    {γ φ : ℝ → Coords} {B : Set Coords} (hF : IsFoldWindow ψ U Kc c e κ t₀ ρ R N a γ φ B)
    (hp : IsWebParam n c e) :
    spliceCircles c κ t₀ R (foldPatch ψ a γ φ) = c ∧
      spliceEdges e κ t₀ R (foldPatch ψ a γ φ) = e := by
  have key : ∀ t, spliceCurve (strandCurve c e κ) (foldPatch ψ a γ φ) (strandOffset κ t₀) R t =
      strandCurve c e κ t := by
    intro t
    unfold spliceCurve
    split_ifs with h
    · rw [← hF.eq _ (abs_lt.1 (h.trans hF.lt)), IsStrandWindow.curve_eq_add_offset hp]
    · rfl
  refine ⟨funext fun i => ?_, funext fun j => ?_⟩
  · unfold spliceCircles
    split_ifs with h
    · subst h
      exact funext key
    · rfl
  · unfold spliceEdges
    split_ifs with h
    · subst h
      exact funext key
    · rfl

/-- **The window of a fold.**  At a nondegenerate critical point of `x` on a strand there is a
window in whose pushed coordinates the strand, up to a half turn of the plane, is a fold. -/
theorem exists_foldWindow (hw : IsSweepWindow o A ch ψ χ U Kc) (hp : IsWebParam n c e)
    {κ : Fin nC ⊕ Fin nE} {t₀ : ℝ} (ht : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1) {q : Coords}
    (hq : q ∈ U) (hqK : ψ q ∈ interior Kc) (htq : (strandCurve c e κ t₀).proj = ψ q)
    (hX : deriv (coordX ψ (strandCurve c e κ)) t₀ = 0)
    (hX2 : deriv (deriv (coordX ψ (strandCurve c e κ))) t₀ ≠ 0) (ε : ℝ) :
    ∃ (ρ R : ℝ) (N : Set (S × ℝ)) (B : Set Coords) (γ φ : ℝ → Coords) (σ : ℝ),
      σ * σ = 1 ∧ IsOpen N ∧ ψ q ∈ N ∧
      IsFoldWindow ψ U Kc c e κ t₀ ρ R N (-q 0, ε) γ φ B ∧
      IsFold (flipCoords σ ∘ γ) (flipCoords σ ∘ φ) ρ R (flipCoords σ ⁻¹' B)
        (flipCoords σ (pushCoords (-q 0, ε) q)) := by
  have hFc := hw.isWallChart.isFibreChart
  set a : ℝ × ℝ := (-q 0, ε) with ha
  set F := strandCurve c e κ with hFdef
  set T := strandTimes κ with hTdef
  have hFr : IsFramedCurve F T := by
    rcases κ with i | j
    exacts [(hp.1 i).1, (hp.2.1 j).1]
  have hT0 : T ∈ 𝓝 t₀ := by
    rcases κ with i | j
    · exact univ_mem
    · exact Icc_mem_nhds (ht j rfl).1 (ht j rfl).2
  have hcont : ContinuousAt (fun t => (F t).proj) t₀ := (hFr.1.contMDiffAt hT0).continuousAt
  set γ₀ : ℝ → Coords := fun s => fibreInv ψ (F (t₀ + s)).proj with hγ₀
  set γ : ℝ → Coords := fun s => pushCoords a (γ₀ s) with hγdef
  set φ : ℝ → Coords := fun s =>
    pushCoords (0, a.2) (fibreCoord ψ (F (t₀ + s)).proj (F (t₀ + s)).2) with hφdef
  -- what holds near the middle
  have hev : ∀ᶠ t in 𝓝 t₀, (F t).proj ∈ ψ '' U ∧ T ∈ 𝓝 t :=
    Filter.Eventually.and
      (hcont.preimage_mem_nhds (hw.isOpen_image.mem_nhds ⟨q, hq, htq.symm⟩))
      (eventually_mem_nhds_iff.2 hT0)
  have hsh : Tendsto (fun s => t₀ + s) (𝓝 (0 : ℝ)) (𝓝 t₀) := by
    simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun s => t₀ + s)
  have hreg : ∀ s, (F (t₀ + s)).proj ∈ ψ '' U → T ∈ 𝓝 (t₀ + s) →
      ContDiffAt ℝ ∞ γ s ∧ ContinuousAt φ s ∧ LinearIndependent ℝ ![deriv γ s, φ s] ∧
      deriv γ s 0 = deriv (coordX ψ F) (t₀ + s) := by
    intro s hsU hsT
    obtain ⟨r, -, hr⟩ := hsU
    have hrange : (F (t₀ + s)).proj ∈ range ψ := ⟨r, hr⟩
    have hm : ContMDiffAt 𝓘(ℝ, ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞ (fun t => (F t).proj) (t₀ + s) :=
      hFr.1.contMDiffAt hsT
    have hd : HasDerivAt γ₀
        (fibreCoord ψ (F (t₀ + s)).proj (curveVelocity F T (t₀ + s))) s :=
      HasDerivAt.comp_const_add t₀ s ((hasDerivWithinAt_fibreInv hFc
        ((hm.mdifferentiableAt (by simp)).mdifferentiableWithinAt) hrange).hasDerivAt hsT)
    have hsm' : ContMDiffAt 𝓘(ℝ, ℝ) 𝓘(ℝ, Coords) ∞ (fun t => fibreInv ψ (F t).proj) (t₀ + s) :=
      (hFc.contMDiffAt_fibreInv hrange).comp (t₀ + s) hm
    have hsm : ContDiffAt ℝ ∞ γ₀ s :=
      hsm'.contDiffAt.comp s (contDiffAt_const.add contDiffAt_id)
    have hdγ := hasDerivAt_pushCoords a hd
    refine ⟨(contDiff_pushCoords a).contDiffAt.comp s hsm, ?_, ?_, ?_⟩
    · refine (contDiff_pushCoords _).continuous.continuousAt.comp ?_
      have hc : ContinuousAt (fun r => (⟨(F (t₀ + r)).proj, (F (t₀ + r)).2⟩ :
          TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))) s :=
        (hFr.2.1.continuousAt hsT).comp (continuous_const.add continuous_id).continuousAt
      rw [← continuousWithinAt_univ]
      exact continuousWithinAt_fibreCoord hFc (P := fun r => (F (t₀ + r)).proj)
        (g := fun r => (F (t₀ + r)).2) hc.continuousWithinAt hrange
    · rw [hdγ.deriv]
      have hli := (linearIndependent_fibreCoord_iff hFc hrange).2 (hFr.2.2 _ (mem_of_mem_nhds hsT))
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      refine LinearIndependent.pair_iff.1 hli x y (pushCoords_zero_injective a.2 ?_)
      rw [show pushCoords (0, a.2) (0 : Coords) = 0 by simp [pushCoords], ← hxy]
      simp only [hφdef, pushCoords, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, zero_smul,
        zero_add]
      module
    · rw [hdγ.deriv, (pushCoords_apply _ _).1]
      have hX' : HasDerivAt (fun r => coordX ψ F (t₀ + r))
          (fibreCoord ψ (F (t₀ + s)).proj (curveVelocity F T (t₀ + s)) 0) s :=
        hasDerivAt_apply hd 0
      rw [← hX'.deriv, deriv_comp_const_add]
      simp
  obtain ⟨hsm0, -, hli0, hd0⟩ := hreg 0 (by simpa using hev.self_of_nhds.1)
    (by simpa using hev.self_of_nhds.2)
  rw [add_zero, hX] at hd0
  -- a coordinate over which it is a graph
  obtain ⟨i, hi, hi0⟩ : ∃ i : Fin 3, i ≠ 0 ∧ deriv γ 0 i ≠ 0 := by
    by_contra hcon
    push Not at hcon
    refine hli0.ne_zero 0 (PiLp.ext fun k => ?_)
    by_cases hk : k = 0
    · subst hk
      simpa using hd0
    · simpa using hcon k hk
  -- the sign
  set X' := deriv (coordX ψ F) with hX'def
  set σ : ℝ := if deriv X' t₀ < 0 then 1 else -1 with hσdef
  have hσ : σ * σ = 1 := by rw [hσdef]; split_ifs <;> norm_num
  have hσneg : σ * deriv X' t₀ < 0 := by
    rw [hσdef]
    split_ifs with h
    · linarith
    · have : 0 < deriv X' t₀ := lt_of_le_of_ne (not_lt.1 h) hX2.symm
      linarith
  have hslope : ∀ᶠ s in 𝓝[≠] (0 : ℝ), σ * (s⁻¹ * X' (t₀ + s)) < 0 := by
    have hdd : HasDerivAt X' (deriv X' t₀) t₀ :=
      (differentiableAt_of_deriv_ne_zero hX2).hasDerivAt
    have h := (hdd.tendsto_slope_zero.const_mul σ).eventually (eventually_lt_nhds hσneg)
    filter_upwards [h] with s hs
    simpa [hX, smul_eq_mul] using hs
  rw [eventually_nhdsWithin_iff] at hslope
  have hγi : ∀ᶠ s in 𝓝 (0 : ℝ), deriv γ s i ≠ 0 := by
    have hc : ContinuousAt (deriv γ) 0 := by
      have h := hsm0.fderiv_right (m := 0) (by simp)
      exact (h.continuousAt.clm_apply continuousAt_const).congr
        (Eventually.of_forall fun s => fderiv_apply_one_eq_deriv)
    exact ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).continuousAt.comp hc).eventually_ne hi0
  obtain ⟨δ, hδ, hδall⟩ := Metric.eventually_nhds_iff.1
    ((hsh.eventually hev).and (hslope.and hγi))
  obtain ⟨ρ, ⟨N₀, hN₀, hqN₀, hwin⟩, hρpos, hρδ⟩ :=
    ((exists_isStrandWindow (I := 𝓡∂ 2) ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp))
      hp κ ht).and (Ioo_mem_nhdsGT hδ)).exists
  have hall : ∀ s ∈ Ioo (-ρ) ρ, ((F (t₀ + s)).proj ∈ ψ '' U ∧ T ∈ 𝓝 (t₀ + s)) ∧
      (s ≠ 0 → σ * (s⁻¹ * X' (t₀ + s)) < 0) ∧ deriv γ s i ≠ 0 := fun s hs =>
    hδall (by rw [Real.dist_eq, sub_zero]; exact (abs_lt.2 hs).trans hρδ)
  -- the set
  set N := N₀ ∩ (ψ '' U ∩ interior Kc) with hNdef
  have hNo : IsOpen N := hN₀.inter (hw.isOpen_image.inter isOpen_interior)
  have hqN : ψ q ∈ N := ⟨htq ▸ hqN₀, ⟨q, hq, rfl⟩, hqK⟩
  have hWin : IsStrandWindow c e κ t₀ ρ N :=
    ⟨hwin.lt_half, hwin.inside, fun p hp' => hwin.interior p hp'.1,
      fun κ' t ht' hN => hwin.only κ' t ht' hN.1⟩
  obtain ⟨r, hr, hball⟩ := Metric.mem_nhds_iff.1
    ((hFc.contMDiff.continuous.comp (contDiff_pushCoords (-a)).continuous).continuousAt
      (x := pushCoords a q) |>.preimage_mem_nhds
        (hNo.mem_nhds (show ψ (pushCoords (-a) (pushCoords a q)) ∈ N by
        rwa [pushCoords_neg_pushCoords])))
  set B := Metric.ball (pushCoords a q) r with hBdef
  have hγ0 : γ 0 = pushCoords a q := by
    simp only [hγdef, hγ₀, add_zero, htq, hFc.fibreInv_apply]
  obtain ⟨R₀, hR₀, hR₀B⟩ := Metric.eventually_nhds_iff.1
    (hsm0.continuousAt.preimage_mem_nhds (Metric.isOpen_ball.mem_nhds
      (show γ 0 ∈ B by rw [hγ0]; exact Metric.mem_ball_self hr)))
  set R := min (R₀ / 2) (ρ / 2) with hRdef
  have hRpos : 0 < R := lt_min (half_pos hR₀) (half_pos hρpos)
  have hRρ : R < ρ := (min_le_right _ _).trans_lt (by linarith)
  refine ⟨ρ, R, N, B, γ, φ, σ, hσ, hNo, hqN, ⟨hWin, hRpos, hRρ, fun p hp' => hp'.2,
    fun s hs => (hall s hs).1.1, fun s hs => ?_, fun x hx => hball hx⟩, ?_⟩
  · obtain ⟨r, -, hr⟩ := (hall s hs).1.1
    have h1 := coordFrame_fibreCoord (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) hFc (x := F (t₀ + s)) ⟨r, hr⟩
    refine h1.symm.trans ?_
    simp only [foldPatch, hγdef, hφdef, pushCoords_neg_pushCoords]
    rw [show ((0 : ℝ), -a.2) = -((0 : ℝ), a.2) by simp, pushCoords_neg_pushCoords]
  · have hat : ∀ s ∈ Ioo (-ρ) ρ, ContDiffAt ℝ ∞ γ s ∧ ContinuousAt φ s ∧
        LinearIndependent ℝ ![deriv γ s, φ s] ∧ deriv γ s 0 = X' (t₀ + s) := fun s hs =>
      hreg s (hall s hs).1.1 (hall s hs).1.2
    have hder : ∀ s ∈ Ioo (-ρ) ρ,
        deriv (flipCoords σ ∘ γ) s = flipCoords σ (deriv γ s) := fun s hs =>
      ((flipCoords σ).hasFDerivAt.comp_hasDerivAt s
        ((hat s hs).1.differentiableAt (by simp)).hasDerivAt).deriv
    have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ.trans_ne one_ne_zero)
    refine ⟨hRpos, hRρ, fun s hs =>
      ((flipCoords σ).contDiff.contDiffAt.comp s (hat s hs).1).contDiffWithinAt, fun s hs =>
      ((flipCoords σ).continuous.continuousAt.comp (hat s hs).2.1).continuousWithinAt,
      fun s hs => ?_, congrArg (flipCoords σ) hγ0, ?_, fun s hs hs0 => ?_, fun s hs => ?_, ?_,
      i, hi, fun s hs => ?_⟩
    · rw [hder s hs]
      refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
      refine LinearIndependent.pair_iff.1 (hat s hs).2.2.1 x y
        ((Function.LeftInverse.injective (flipCoords_flipCoords hσ)) ?_)
      simpa using hxy
    · simp [flipCoords_apply, ha, pushCoords]
    · rw [hder s hs, flipCoords_apply]
      simp only [(hat s hs).2.2.2, Matrix.cons_val_zero]
      have h := (hall s hs).2.1 hs0
      have hss : 0 < s * s := mul_self_pos.2 hs0
      have h' := mul_neg_of_pos_of_neg hss h
      rw [show s * s * (σ * (s⁻¹ * X' (t₀ + s))) = s * (σ * X' (t₀ + s)) by field_simp] at h'
      simpa using h'
    · have hopen : IsOpen (flipCoords σ ⁻¹' B) :=
        Metric.isOpen_ball.preimage (flipCoords σ).continuous
      rw [hopen.interior_eq, mem_preimage, Function.comp_apply, flipCoords_flipCoords hσ]
      refine hR₀B ?_
      rw [Real.dist_eq, sub_zero]
      linarith [min_le_left (R₀ / 2) (ρ / 2)]
    · exact (convex_ball _ _).linear_preimage (flipCoords σ : Coords →L[ℝ] Coords).toLinearMap
    · rw [hder s hs, flipCoords_apply]
      have h := (hall s hs).2.2
      fin_cases i
      · exact absurd rfl hi
      · simpa [hσ0] using h
      · simpa using h

/-- Crossings of small pushes of a fold towards the level have their heights in one order. -/
theorem eventually_separates_of_ne_zero {γ φ : ℝ → Coords} {ρ R σ : ℝ} {B : Set Coords}
    {z : Coords} (h : IsFold γ φ ρ R B z) (hσ : 0 < σ * deriv γ 0 2) :
    ∀ᶠ v in 𝓝[>] (0 : ℝ), Separates γ ρ R σ v γ := by
  have hc : ContinuousAt (deriv γ) 0 :=
    (h.contDiffOn.continuousOn_deriv_of_isOpen isOpen_Ioo (by simp)).continuousAt
      (isOpen_Ioo.mem_nhds h.zero_mem)
  have hev : ∀ᶠ s in 𝓝 (0 : ℝ), 0 < σ * deriv γ s 2 ∧ s ∈ Ioo (-ρ) ρ :=
    (((((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 2).continuousAt.comp hc)).const_mul σ
      ).eventually_const_lt (by simpa using hσ)).and (isOpen_Ioo.mem_nhds h.zero_mem)
  obtain ⟨δ, hδ, hball⟩ := Metric.eventually_nhds_iff.1 hev
  have hin : ∀ s ∈ Ioo (-δ) δ, 0 < σ * deriv γ s 2 ∧ s ∈ Ioo (-ρ) ρ := fun s hs =>
    hball (by rw [Real.dist_eq, sub_zero]; exact abs_lt.2 hs)
  have hd : ∀ s ∈ Ioo (-δ) δ, HasDerivAt (fun t => σ * γ t 2) (σ * deriv γ s 2) s := fun s hs =>
    (hasDerivAt_apply (h.hasDerivAt (hin s hs).2) 2).const_mul σ
  have hmono : StrictMonoOn (fun t => σ * γ t 2) (Ioo (-δ) δ) := by
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun s hs => (hd s hs).continuousAt.continuousWithinAt) fun s hs => ?_
    rw [interior_Ioo] at hs
    rw [(hd s hs).deriv]
    exact (hin s hs).1
  filter_upwards [(h.eventually_crossing hδ).filter_mono
    (nhdsWithin_mono _ fun v (hv : 0 < v) => hv.ne')] with v hv s hs s' hs' hlt h0 h0'
  have h1 := hmono (abs_lt.1 (hv s hs h0).1) (abs_lt.1 (hv s' hs' h0').1) hlt
  simp only at h1
  linarith [mul_sub σ (γ s' 2) (γ s 2)]

/-- If the crossings of a push of a fold have different heights, these are in one of the two
orders. -/
theorem separates_or {γ φ : ℝ → Coords} {ρ R v : ℝ} {B : Set Coords} {z : Coords}
    (h : IsFold γ φ ρ R B z) (hv : ∀ s ∈ Ioo (-ρ) ρ, γ s 0 + v * foldBump R s = 0 →
      s ≠ 0 ∧ foldBump R s = 1)
    (hne : ∀ s ∈ Ioo (-ρ) ρ, ∀ s' ∈ Ioo (-ρ) ρ, γ s 0 + v = 0 → γ s' 0 + v = 0 →
      γ s 2 = γ s' 2 → s = s') :
    Separates γ ρ R 1 v γ ∨ Separates γ ρ R (-1) v γ := by
  by_contra hcon
  simp only [Separates, not_or, not_forall, not_lt] at hcon
  obtain ⟨⟨s, hs, s', hs', hlt, h0, h0', hle⟩, ⟨u, hu, u', hu', hlt', k0, k0', hle'⟩⟩ := hcon
  have key : ∀ x ∈ Ioo (-ρ) ρ, γ x 0 + v * foldBump R x = 0 → x ≠ 0 ∧ γ x 0 + v = 0 :=
    fun x hx hx0 => by
      obtain ⟨a, b⟩ := hv x hx hx0
      exact ⟨a, by rwa [b, mul_one] at hx0⟩
  have sides : ∀ x ∈ Ioo (-ρ) ρ, ∀ y ∈ Ioo (-ρ) ρ, x < y → γ x 0 + v = 0 → γ y 0 + v = 0 →
      x < 0 ∧ 0 < y ∨ x = 0 ∨ y = 0 := by
    intro x hx y hy hxy a b
    rcases lt_trichotomy x 0 with hx0 | hx0 | hx0
    · rcases lt_trichotomy y 0 with hy0 | hy0 | hy0
      · exact absurd (h.strictMonoOn_zero ⟨hx.1, hx0.le⟩ ⟨hy.1, hy0.le⟩ hxy)
          (not_lt.2 (by linarith))
      · exact .inr (.inr hy0)
      · exact .inl ⟨hx0, hy0⟩
    · exact .inr (.inl hx0)
    · exact absurd (h.strictAntiOn_zero ⟨hx0.le, hx.2⟩ ⟨(hx0.trans hxy).le, hy.2⟩ hxy)
        (not_lt.2 (by linarith))
  obtain ⟨ns, es⟩ := key s hs h0
  obtain ⟨ns', es'⟩ := key s' hs' h0'
  obtain ⟨nu, eu⟩ := key u hu k0
  obtain ⟨nu', eu'⟩ := key u' hu' k0'
  obtain ⟨hs0, hs0'⟩ := (sides s hs s' hs' hlt es es').resolve_right (by simp [ns, ns'])
  obtain ⟨hu0, hu0'⟩ := (sides u hu u' hu' hlt' eu eu').resolve_right (by simp [nu, nu'])
  obtain rfl : s = u := h.strictMonoOn_zero.injOn ⟨hs.1, hs0.le⟩ ⟨hu.1, hu0.le⟩ (by linarith)
  obtain rfl : s' = u' :=
    h.strictAntiOn_zero.injOn ⟨hs0'.le, hs'.2⟩ ⟨hu0'.le, hu'.2⟩ (by linarith)
  exact hlt.ne (hne s hs s' hs' es es' (by linarith))

section Sum

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {pr : S₀ → S}

/-- **Folds keep the sum.**  At an event of a sweep which is a fold and no vertex the sums before
and after agree. -/
theorem IsSweepWindow.exists_fold_invariant (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hj : IsCutMap pr A) (ho : o₀.Preserves o pr) (hn : 2 ≤ n) {Rg : Type*} [CommRing Rg]
    (v : Rgˣ) (htwist : IsTwistInvariant (n := n) pr A ψ (StatedSLnSkein.mk o₀ Rg v)) :
    ∃ T ∈ 𝓝 (0 : ℝ × ℝ),
      ∀ ⦃nC nE : ℕ⦄ ⦃c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)⦄
      ⦃W : FramedWeb (𝓡∂ 2) S n⦄, IsWebParam n c e → W.frames = webFrames c e →
      W.vertices = webVertices e → Sigma.fst '' W.frames ⊆ interior Kc →
      ∀ ⦃δ : ℝ⦄, IsSweepGeneric ψ U δ c e → ∀ ⦃q : Coords⦄, q ∈ sweepEvents ψ U δ c e →
      ∀ ⦃ε η₀ : ℝ⦄, 0 < η₀ → (∀ η : ℝ, |η| < η₀ → (-q 0 + η, ε) ∈ T) → |q 0| + η₀ ≤ δ →
      InjOn (levelHeight ε) (levelPoints ψ U W.frames (-q 0)) →
      (∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e) →
      (∀ x, (endFrame e x).proj ≠ ψ q) → ∀ ⦃κ : Fin nC ⊕ Fin nE⦄ ⦃t : ℝ⦄,
      (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) → (strandCurve c e κ t).proj = ψ q →
      deriv (coordX ψ (strandCurve c e κ)) t = 0 →
      deriv (deriv (coordX ψ (strandCurve c e κ))) t ≠ 0 →
      ∃ η ∈ Ioo (0 : ℝ) η₀, ∀ ⦃m m' : StatedSLnSkein n o₀ Rg v⦄,
        HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (-q 0 - η, ε) W m →
        HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (-q 0 + η, ε) W m' → m = m' := by
  have hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' →
      StatedSLnSkein.mk o₀ Rg v V = StatedSLnSkein.mk o₀ Rg v V' := fun V V' hV =>
    StatedSLnSkein.mk_eq_of_isotopic (.rel _ _ hV)
  obtain ⟨r, hr, hfam⟩ := hw.exists_pos_forall_diffeomorph_family
  refine ⟨_, inter_mem (Metric.ball_mem_nhds (0 : ℝ × ℝ) hr) hw.eventually_fst_mem_iff, ?_⟩
  intro nC nE c e W hp hf hv hK δ hg q hq ε η₀ hη₀ hT hδ hinj hgood hne κ t ht htq hX hX2
  have hFc := hw.isWallChart.isFibreChart
  have hiff : ∀ η : ℝ, |η| < η₀ → ∀ p ∈ Kc, (wallPush ψ χ (-q 0 + η, ε) p).1 ∈ A ↔
      ∃ x ∈ U, ψ x = p ∧ x 0 + (-q 0 + η) = 0 := fun η h => (hT η h).2
  have hdiffeo : ∀ η : ℝ, |η| < η₀ →
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (-q 0 + η, ε) ∧
          ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x := fun η h => by
    have hnorm : ‖((-q 0 + η, ε) : ℝ × ℝ)‖ < r := by simpa using (hT η h).1
    obtain ⟨Φ, -, hΦ, hΦb⟩ := hfam _ hnorm
    exact ⟨Φ 1, funext fun x => by rw [hΦ, Real.smoothTransition.one, one_smul], hΦb 1⟩
  have hmem : ψ q ∈ Sigma.fst '' webFrames c e := by
    rw [← htq]
    rcases κ with i | j
    exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩),
      mem_fst_webFrames_iff.2 (.inr ⟨j, t, Ioo_subset_Icc_self (ht j rfl), rfl⟩)]
  rw [hf] at hK hinj
  obtain ⟨ρ, R, N, B, γ, φ, σ, hσ, hNo, hqN, hF, hfold⟩ :=
    exists_foldWindow hw hp ht hq.1 (hK hmem) htq hX hX2 ε
  set a : ℝ × ℝ := (-q 0, ε) with ha
  set z := pushCoords a q with hz
  obtain ⟨d, hd, hdη, hclear⟩ :=
    hw.exists_clearLevels hp hK hg hq hmem hη₀ hiff hdiffeo hinj hgood hNo hqN
  have hiff' : ∀ v, |v| < d → ∀ p ∈ Kc,
      (wallPush ψ χ (a.1 + v, a.2) p).1 ∈ A ↔ ∃ x ∈ U, ψ x = p ∧ x 0 + (a.1 + v) = 0 :=
    fun v hv => hiff v (hv.trans_le hdη)
  have hd' : ∀ v, |v| < d →
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (a.1 + v, a.2) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x :=
    fun v hv => hdiffeo v (hv.trans_le hdη)
  obtain ⟨s, hs⟩ := exists_states hp hf
  obtain ⟨hsc, hse⟩ := hF.splice_self hp
  set γf := flipCoords σ ∘ γ with hγf
  set φf := flipCoords σ ∘ φ with hφf
  set Bf := flipCoords σ ⁻¹' B with hBf
  set zf := flipCoords σ z with hzf
  have hback : ∀ P : ℝ → Coords, flipCoords σ ∘ (flipCoords σ ∘ P) = P := fun P =>
    funext fun x => flipCoords_flipCoords hσ (P x)
  have hBback : flipCoords σ ⁻¹' Bf = B := by
    ext x
    simp [hBf, flipCoords_flipCoords hσ]
  have hzback : flipCoords σ zf = z := flipCoords_flipCoords hσ z
  have hσ0 : σ ≠ 0 := left_ne_zero_of_mul (hσ.trans_ne one_ne_zero)
  -- the conclusion at a small push
  set Concl : ℝ → Prop := fun w => ∀ m m' : StatedSLnSkein n o₀ Rg v,
    HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (a.1 + σ * w, a.2) W m →
    HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (a.1 + σ * -w, a.2) W m' → m = m'
    with hConcl
  have main : ∀ σ' : ℝ, σ' ≠ 0 → (deriv γf 0 2 ≠ 0 → 0 < σ' * deriv γf 0 2) →
      ∀ᶠ w in 𝓝[>] (0 : ℝ), Separates γf ρ R σ' w γf → Concl w := by
    intro σ' hσ' hσ''
    obtain ⟨μ, ν, p, Φ, Tp, Tm, hμ, hν, hp0, hνd, hboxB, hbox, hsame, hfar, hpos, hneg⟩ :=
      hfold.exists_models hd hσ' hσ''
    have hneg' := (tendsto_neg_nhdsGT (a := (0 : ℝ))).eventually (by rw [neg_zero]; exact hneg)
    have hbase := (hfold.foldStep_base (σ := σ') hd).filter_mono
      (nhdsWithin_mono _ fun w (hw' : 0 < w) => hw'.ne')
    have hbase' := (tendsto_neg_nhdsGT (a := (0 : ℝ))).eventually (by
      rw [neg_zero]
      exact (hfold.foldStep_base (σ := σ') hd).filter_mono
        (nhdsWithin_mono _ fun w (hw' : w < 0) => hw'.ne))
    filter_upwards [hpos, hneg', hbase, hbase', self_mem_nhdsWithin] with w h1 h2 h3 h4 hw0 hsep
    replace hw0 : 0 < w := hw0
    have hsep' : Separates γf ρ R σ' (-w) γf := by
      intro x hx y hy _ h0 _
      exfalso
      by_cases hx0 : x = 0
      · rw [hx0, hfold.apply_zero, hfold.level, foldBump_eq_one hfold.radius_pos
          (by simpa using (half_pos hfold.radius_pos).le)] at h0
        linarith
      · nlinarith [hfold.zero_neg hx hx0, (foldBump_mem R x).1]
    -- back from the flipped coordinates
    have chain : ∀ {w : ℝ} {T : ℝ → Coords},
        Relation.EqvGen (FoldStep γf φf ρ R Bf zf d) (w, γf, φf) (0, T, Φ) →
        IsFoldPatch γf φf ρ R Bf zf d (w, γf, φf) →
        ∀ m : StatedSLnSkein n o₀ Rg v,
          HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) (a.1 + σ * w, a.2) W m →
          IsFoldPatch γ φ ρ R B z d (0, flipCoords σ ∘ T, flipCoords σ ∘ Φ) ∧
          ∃ W' : FramedWeb (𝓡∂ 2) S n,
            HasPatchDrawing ψ c e κ t R a (0, flipCoords σ ∘ T, flipCoords σ ∘ Φ) s W' ∧
            HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) a W' m := by
      intro w T hwT hpatch m hm
      have hx := hpatch.flip hσ
      have hgen := eqvGen_foldStep_flip hσ hwT
      simp only [hγf, hφf, hback, hBback, hzback, mul_zero] at hx hgen
      have hWx : HasPatchDrawing ψ c e κ t R a (σ * w, γ, φ) s W :=
        ⟨by rw [hsc, hse]; exact hf, by rw [hse]; exact hv, by rw [hse]; exact hs⟩
      obtain ⟨hiffP, heq⟩ := hF.hasSweepSum_eq_of_eqvGen hw hp hK hclear hiff' hd' hj hn hfun
        htwist hgen
      obtain ⟨W', hW', m', hm'⟩ := hF.exists_hasSweepSum hw hp hK hclear hiff' hd' hj hn hfun
        htwist (hiffP.1 hx) s
      obtain rfl := heq hx s W W' hWx hW' m m' hm hm'
      exact ⟨hiffP.1 hx, W', hW', by simpa using hm'⟩
    intro m m' hm hm'
    obtain ⟨hPm, Wm, hWm, hm₁⟩ := chain (h1 hsep) (h3 hsep).left m hm
    obtain ⟨hPp, Wp, hWp, hm₂⟩ := chain h2 (h4 hsep').left m' hm'
    refine (hF.hasSweepSum_eq_of_isStandardPair hw hp hK (hclear 0 (by simpa using hd))
      (fun x hx => by simpa [ha] using hiff' 0 (by simpa using hd) x hx)
      (by simpa [ha] using hd' 0 (by simpa using hd)) hj ho (by omega)
      (ν := ν) (p := p) (ax := σ * μ) (ay := σ * ν) ⟨?_, ?_, hν, hp0, fun x hx => ?_,
        fun x hx => congrArg (flipCoords σ) (hsame x hx), fun x hx h3x => ?_⟩
      hνd hPp hPm (fun m hm => ?_) v hWp hWm hm₂ hm₁).symm
    · simp [pushCoords]
    · rw [show σ * μ * (σ * ν) = σ * σ * (μ * ν) by ring, hσ, one_mul]
      exact mul_pos hμ hν
    · obtain ⟨b1, b2, b3, b4⟩ := hbox x hx
      have hflip : ∀ m, flipCoords σ (foldBox zf μ ν ν m) = foldBox z (σ * μ) (σ * ν) ν m := by
        intro m
        ext k
        fin_cases k <;> simp [hzf, foldBox, flipCoords_apply, mul_add, ← mul_assoc, hσ]
      refine ⟨b1, ?_, (congrArg (flipCoords σ) b3).trans (hflip _),
        (congrArg (flipCoords σ) b4).trans (hflip _)⟩
      rw [Function.comp_apply, b2, flipCoords_apply]
      ext k
      fin_cases k <;> simp
    · simpa [flipCoords_apply, hσ0, mul_div_mul_left] using (div_lt_iff₀ hμ).2 (hfar x hx h3x)
    · have h := hboxB m hm
      rw [hBf, mem_preimage] at h
      convert h using 1
      ext k
      fin_cases k <;> simp [hzf, hz, ha, foldBox, flipCoords_apply, mul_add, ← mul_assoc, hσ]
  -- a small push with separated crossings
  have hsmall : ∀ᶠ w in 𝓝[>] (0 : ℝ), w ∈ Ioo 0 η₀ :=
    Ioo_mem_nhdsGT hη₀
  obtain ⟨w, hwη, hC⟩ : ∃ w ∈ Ioo 0 η₀, Concl w := by
    by_cases hd2 : deriv γf 0 2 = 0
    · have h1 := main 1 one_ne_zero (fun h => absurd hd2 h)
      have h2 := main (-1) (by norm_num) (fun h => absurd hd2 h)
      have hx : ∀ᶠ w in 𝓝[>] (0 : ℝ), ∀ x ∈ Ioo (-ρ) ρ, γf x 0 + w * foldBump R x = 0 →
          |x| < ρ ∧ foldBump R =ᶠ[𝓝 x] (fun _ => 1) ∧ deriv γf x 0 ≠ 0 :=
        (hfold.eventually_crossing (hfold.radius_pos.trans hfold.lt)).filter_mono
          (nhdsWithin_mono _ fun w (hw' : 0 < w) => hw'.ne')
      have hlt : ∀ᶠ w in 𝓝[>] (0 : ℝ), w < d := eventually_lt_nhds hd |>.filter_mono
        nhdsWithin_le_nhds
      obtain ⟨w, a1, a2, a3, a4, hwη⟩ := (h1.and (h2.and (hx.and (hlt.and hsmall)))).exists
      have hwd : |σ * w| < d := by
        rw [abs_mul, show |σ| = 1 from (abs_eq zero_le_one).2 (mul_self_eq_one_iff.1 hσ), one_mul,
          abs_of_pos hwη.1]
        exact a4
      refine ⟨w, hwη, (separates_or hfold (fun x hx' h0 => ⟨?_, (a3 x hx' h0).2.1.self_of_nhds⟩)
        fun x hx' y hy' h0 h0' he => ?_).elim a1 a2⟩
      · rintro rfl
        have hb := (a3 0 hx' h0).2.1.self_of_nhds
        rw [hfold.apply_zero, hfold.level, hb] at h0
        linarith [hwη.1]
      · have hpt : ∀ x ∈ Ioo (-ρ) ρ, γf x 0 + w = 0 → pushCoords (-a) (γ x) ∈
            levelPoints ψ U (webFrames c e) (a.1 + σ * w) := by
          intro x hx h0
          obtain ⟨y, hy, hy'⟩ := hF.mem_window x hx
          have he : y = pushCoords (-a) (γ x) := hFc.injective (hy'.trans
            (congrArg TotalSpace.proj (hF.eq x hx)))
          refine ⟨he ▸ hy, ?_, ?_⟩
          · have hcur : (strandCurve c e κ (t + x)).proj = ψ (pushCoords (-a) (γ x)) :=
              congrArg TotalSpace.proj (hF.eq x hx)
            rw [← hcur]
            have htimes := (hF.window.mem_times (abs_lt.2 hx)).1
            rcases κ with i | j
            exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, _, rfl⟩),
              mem_fst_webFrames_iff.2 (.inr ⟨j, _, htimes, rfl⟩)]
          · rw [hγf, Function.comp_apply, flipCoords_apply] at h0
            simp at h0
            have h0' : γ x 0 + σ * w = 0 := by
              have := congrArg (σ * ·) h0
              simp only [mul_add, ← mul_assoc, hσ, one_mul, mul_zero] at this
              exact this
            rw [(pushCoords_apply _ _).1]
            simp
            linarith
        have h2 : ∀ x, γf x 2 = γ x 2 := fun x => by simp [hγf, flipCoords_apply]
        rw [h2, h2] at he
        have he' := (hclear (σ * w) hwd).heights (hpt x hx' h0) (hpt y hy' h0')
          (by rw [levelHeight_pushCoords_neg, levelHeight_pushCoords_neg, he])
        refine hfold.isFoldStage.curve.self_of_nhds.injOn hx' hy' ?_
        simp only [foldShift_zero, hγf, Function.comp_apply]
        have he'' := congrArg (pushCoords a) he'
        rw [pushCoords_pushCoords_neg, pushCoords_pushCoords_neg] at he''
        exact congrArg (flipCoords σ) he''
    · have hs0 : 0 < deriv γf 0 2 * deriv γf 0 2 := mul_self_pos.2 hd2
      obtain ⟨w, a1, a2, hwη⟩ := ((main _ hd2 fun _ => hs0).and
        ((eventually_separates_of_ne_zero hfold hs0).and hsmall)).exists
      exact ⟨w, hwη, a1 a2⟩
  refine ⟨w, hwη, fun m m' hm hm' => ?_⟩
  rcases mul_self_eq_one_iff.1 hσ with h | h
  · exact (hC m' m (by simpa [ha, h] using hm') (by simpa [ha, h, sub_eq_add_neg] using hm)).symm
  · exact hC m m' (by simpa [ha, h, sub_eq_add_neg] using hm) (by simpa [ha, h] using hm')

end Sum

end Skein.SLnCut
