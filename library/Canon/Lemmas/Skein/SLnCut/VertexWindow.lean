/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.SweepEvents
import Canon.Lemmas.Skein.SLnCut.VertexSplice
import Canon.Lemmas.Skein.SLnCut.VertexLinear
import Canon.Lemmas.Skein.SLnCut.VertexStandard
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The window of a vertex in coordinates

At a standard vertex of a sweep the edges, listed by their slopes seen from above, are in a small
window germs of a standard vertex in the coordinates pushed to its level.

## Main results

* `Skein.SLnCut.IsSweepWindow.exists_isVertexGerms`: the window.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle

/-- A pushed frame is independent as the frame. -/
theorem linearIndependent_pushCoords {u v : Coords} (ε : ℝ)
    (h : LinearIndependent ℝ ![u, v]) :
    LinearIndependent ℝ ![pushCoords (0, ε) u, pushCoords (0, ε) v] := by
  refine LinearIndependent.pair_iff.2 fun x y hxy => LinearIndependent.pair_iff.1 h x y ?_
  have h0 := congrArg (fun w : Coords => w 0) hxy
  have h1 := congrArg (fun w : Coords => w 1) hxy
  have h2 := congrArg (fun w : Coords => w 2) hxy
  simp [pushCoords] at h0 h1 h2
  ext l
  fin_cases l
  · simpa using h0
  · simpa using h1
  · simp
    linear_combination h2 - ε * h1

/-- Velocities with a nonzero triple product with `F` are not on one ray modulo `F`. -/
theorem ne_smul_add_smul_of_tiltDet {F v w : Coords} (h : tiltDet F v w ≠ 0) (a r : ℝ) :
    v ≠ a • w + r • F := by
  rintro rfl
  exact h (by simp [tiltDet]; ring)

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n nC nE : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **The window of a vertex.**  At a standard vertex there is a window in whose pushed
coordinates the edges, in the order of their slopes, are germs of a standard vertex. -/
theorem IsSweepWindow.exists_isVertexGerms (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hp : IsWebParam n c e) {δ : ℝ} (hst : IsStandardVertices ψ U δ e) {q : Coords}
    (hq : q ∈ U) (hqd : |q 0| ≤ δ) (hqK : ψ q ∈ interior Kc) {x : Fin nE × Bool}
    (hx : (endFrame e x).proj = ψ q) {ε : ℝ} (hε : |ε| < 1) :
    ∃ (b : Bool) (J : Fin n → Fin nE) (ρ R : ℝ) (N : Set (S × ℝ))
      (γ φ : Fin n → ℝ → Coords) (B : Set Coords) (k s t : Fin n → ℝ),
      IsOpen N ∧ ψ q ∈ N ∧ IsVertexGerms ψ U Kc c e (ψ q) b J ρ R N (-q 0, ε) γ φ B ∧
      IsVertexStart γ φ ρ R B (pushCoords (-q 0, ε) q) k s t := by
  have hFc := hw.isWallChart.isFibreChart
  have hint : (endFrame e x).proj.1 ∈ (𝓡∂ 2).interior S := hx ▸ fst_mem_interior hw.isWallChart q
  set b := x.2 with hb
  set a : ℝ × ℝ := (-q 0, ε) with ha
  have hdir : ∀ y, (endFrame e y).proj = ψ q → y.2 = b := fun y hy =>
    (hw.eq_of_mem_endsAt hp hx hy).1
  have hlev : ∀ y, (endFrame e y).proj = ψ q → InLevels ψ U δ (endFrame e y).proj := fun y hy => by
    rw [hy]
    exact ⟨mem_image_of_mem ψ hq, by rwa [hFc.fibreInv_apply]⟩
  -- the list of the edges
  set α := {j : Fin nE // (endFrame e (j, b)).proj = ψ q}
  have hcard : Nat.card α = n := by
    have h1 := (hp.2.2.2.2.2.2.2 x hint).1
    have hset : {y | (endFrame e y).proj = (endFrame e x).proj} =
        (fun j : Fin nE => (j, b)) '' {j | (endFrame e (j, b)).proj = ψ q} := by
      ext y
      simp only [hx, mem_ofPred_eq]
      refine ⟨fun hy => ⟨y.1, ?_⟩, ?_⟩
      · rw [← hdir y hy]
        exact ⟨hy, rfl⟩
      · rintro ⟨j, hj, rfl⟩
        exact hj
    rw [hset, ncard_image_of_injective _ fun j j' h => congrArg Prod.fst h] at h1
    exact (Nat.card_coe_set_eq _).trans h1
  set J₀ : Fin n → α := ⇑(Finite.equivFinOfCardEq hcard).symm with hJ₀
  set V : Fin nE → Coords := fun j => outCoord ψ e (j, b) with hV
  set slope : α → ℝ := fun j => V j.1 1 / V j.1 0 with hslope
  have hpos : ∀ j : α, 0 < V j.1 0 := fun j => (hst.forward _ (hlev _ j.2)).pos
  have hasc : ∀ j j' : α, j' ≠ j → IsAscending (V j.1) (V j'.1) := fun j j' h =>
    hst.ascending (j.1, b) (j'.1, b) (hlev _ j.2) (by rw [j.2, j'.2])
      fun he => h (Subtype.ext (congrArg Prod.fst he))
  have hinj : Function.Injective slope := fun j j' h => by
    by_contra hne
    refine (hasc j j' (Ne.symm hne)).planeDet_ne_zero ?_
    simp only [hslope, div_eq_div_iff (hpos j).ne' (hpos j').ne'] at h
    simp only [planeDet]
    linarith
  set σ := Tuple.sort (slope ∘ J₀)
  set J' : Fin n → α := J₀ ∘ σ with hJ'
  set J : Fin n → Fin nE := fun i => (J' i).1 with hJ
  have hJ'inj : Function.Injective J' :=
    (Finite.equivFinOfCardEq hcard).symm.injective.comp σ.injective
  have hJinj : Function.Injective J := Subtype.val_injective.comp hJ'inj
  have hends : ∀ j, (endFrame e (j, b)).proj = ψ q ↔ ∃ i, J i = j := by
    refine fun j => ⟨fun h => ?_, fun ⟨i, hi⟩ => hi ▸ (J' i).2⟩
    obtain ⟨i, hi⟩ := ((Finite.equivFinOfCardEq hcard).symm.surjective.comp σ.surjective) ⟨j, h⟩
    exact ⟨i, congrArg Subtype.val hi⟩
  set k : Fin n → ℝ := fun i => V (J i) 0 with hk
  set s : Fin n → ℝ := fun i => V (J i) 1 / V (J i) 0 with hs
  set t : Fin n → ℝ := fun i => (V (J i) 2 + ε * V (J i) 1) / V (J i) 0 with ht
  have hsmono : StrictMono s :=
    (Tuple.monotone_sort (slope ∘ J₀)).strictMono_of_injective (hinj.comp hJ'inj)
  have hkpos : ∀ i, 0 < k i := fun i => hpos (J' i)
  have hplane : ∀ i j, i < j → IsAscending (V (J i)) (V (J j)) ∧
      0 < planeDet 1 (V (J i)) (V (J j)) := fun i j hij => by
    refine ⟨hasc _ _ fun h => hij.ne (hJ'inj h).symm, ?_⟩
    have h := (div_lt_div_iff₀ (hkpos i) (hkpos j)).1 (hsmono hij)
    simp only [planeDet]
    linarith
  have htmono : StrictMono t := fun i j hij =>
    ((hplane i j hij).1.height_lt_iff (hkpos i) (hkpos j) hε).2 (hplane i j hij).2
  -- the germs
  set Fr : Fin n → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun i u =>
    e (J i) (depth b u) with hFr
  set γ : Fin n → ℝ → Coords := fun i u => pushCoords a (fibreInv ψ (Fr i u).proj) with hγ
  set φ : Fin n → ℝ → Coords := fun i u =>
    pushCoords (0, ε) (fibreCoord ψ (Fr i u).proj (Fr i u).2) with hφ
  set Dγ : Fin n → ℝ → Coords := fun i u =>
    pushCoords (0, ε) (endSign b • curveCoord ψ (e (J i)) (Icc 0 1) (depth b u)) with hDγ
  have hFr0 : ∀ i, (Fr i 0).proj = ψ q := fun i => by
    have h : depth b 0 = endTime b := by rw [depth_eq_add, mul_zero, add_zero]
    show (e (J i) (depth b 0)).proj = ψ q
    rw [h]
    exact (J' i).2
  have hreg : ∀ i, ∀ u ∈ Icc (0 : ℝ) 1, (Fr i u).proj ∈ ψ '' U →
      HasDerivWithinAt (γ i) (Dγ i u) (Icc 0 1) u ∧ ContDiffWithinAt ℝ ∞ (γ i) (Icc 0 1) u ∧
      ContinuousWithinAt (φ i) (Icc 0 1) u ∧ LinearIndependent ℝ ![Dγ i u, φ i u] ∧
      ContinuousWithinAt (Dγ i) (Icc 0 1) u := by
    intro i u hu hU
    have hF := (hp.2.1 (J i)).1
    have hr : (Fr i u).proj ∈ range ψ := image_subset_range _ _ hU
    have htm : depth b u ∈ Icc (0 : ℝ) 1 := depth_mem hu
    have hmaps : MapsTo (depth b) (Icc (0 : ℝ) 1) (Icc 0 1) := fun v hv => depth_mem hv
    have hd : ContDiff ℝ ∞ (depth b) := contDiff_depth b
    refine ⟨?_, ?_, ?_, ?_, ?_⟩
    · refine hasDerivWithinAt_pushCoords a ?_
      exact (hw.hasDerivWithinAt_curveCoord hF htm hr).scomp u
        (hasDerivAt_depth_endSign b u).hasDerivWithinAt hmaps
    · refine (contDiff_pushCoords a).contDiffAt.comp_contDiffWithinAt u ?_
      refine ContDiffWithinAt.comp u ?_ hd.contDiffWithinAt hmaps
        (g := fun t => fibreInv ψ (e (J i) t).proj)
      exact ((hFc.contMDiffAt_fibreInv hr).comp_contMDiffWithinAt (depth b u)
        (hF.1 _ htm)).contDiffWithinAt
    · refine (contDiff_pushCoords _).continuous.continuousAt.comp_continuousWithinAt ?_
      exact continuousWithinAt_fibreCoord hFc (P := fun r => (Fr i r).proj)
        (g := fun r => (Fr i r).2)
        ((hF.2.1 _ htm).comp hd.continuous.continuousWithinAt hmaps) hr
    · refine linearIndependent_pushCoords ε ?_
      have h := (linearIndependent_fibreCoord_iff hFc hr).2 (hF.2.2 _ htm)
      refine LinearIndependent.pair_iff.2 fun y z hyz => ?_
      obtain ⟨h1, h2⟩ := LinearIndependent.pair_iff.1 h (y * endSign b) z (by
        rw [mul_smul]; exact hyz)
      exact ⟨(mul_eq_zero.1 h1).resolve_right (endSign_ne_zero b), h2⟩
    · refine (contDiff_pushCoords _).continuous.continuousAt.comp_continuousWithinAt ?_
      exact ((hw.continuousWithinAt_curveCoord hF (uniqueDiffOn_Icc zero_lt_one) htm hr).comp
        hd.continuous.continuousWithinAt hmaps).const_smul (endSign b)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hD0 : ∀ i, Dγ i 0 = k i • !₂[1, s i, t i] := by
    intro i
    have h : endSign b • curveCoord ψ (e (J i)) (Icc 0 1) (depth b 0) = V (J i) := by
      rw [depth_eq_add, mul_zero, add_zero]
      rfl
    show pushCoords (0, ε) (endSign b • curveCoord ψ (e (J i)) (Icc 0 1) (depth b 0)) = _
    rw [h]
    have := (hkpos i).ne'
    ext l
    fin_cases l <;> simp [pushCoords, hs, ht, hk] <;> exact (mul_div_cancel₀ _ this).symm
  -- the times
  have hev : ∀ᶠ u in 𝓝[Icc (0 : ℝ) 1] 0,
      ∀ i, (Fr i u).proj ∈ ψ '' U ∧ 0 < Dγ i u 0 := by
    refine eventually_all.2 fun i => ?_
    have hU0 : (Fr i 0).proj ∈ ψ '' U := hFr0 i ▸ mem_image_of_mem ψ hq
    refine Eventually.and ?_ ?_
    · refine (((hp.2.1 (J i)).1.1 _ (depth_mem h01)).continuousWithinAt.comp
        (f := depth b) ?_ fun v hv => depth_mem hv).preimage_mem_nhdsWithin
          (hw.isOpen_image.mem_nhds hU0)
      exact (hasDerivAt_depth_endSign b 0).continuousAt.continuousWithinAt
    · refine ((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) 0).continuousAt.comp_continuousWithinAt
        (hreg i 0 h01 hU0).2.2.2.2).eventually (eventually_gt_nhds ?_)
      show 0 < Dγ i 0 0
      rw [hD0]
      simpa using hkpos i
  obtain ⟨ρ₁, hρ₁, hball⟩ := Metric.mem_nhdsWithin_iff.1 hev
  set ρ := min (1 / 4) ρ₁ with hρdef
  have hρ : 0 < ρ := lt_min (by norm_num) hρ₁
  have hρ4 : ρ ≤ 1 / 4 := min_le_left _ _
  have hin : ∀ u ∈ Ico 0 ρ, ∀ i, (Fr i u).proj ∈ ψ '' U ∧ 0 < Dγ i u 0 := fun u hu =>
    hball ⟨by rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
              exact hu.2.trans_le (min_le_right _ _), hu.1, by linarith [hu.2]⟩
  have hsub : Ico 0 ρ ⊆ Icc (0 : ℝ) 1 := fun u hu => ⟨hu.1, by linarith [hu.2]⟩
  have hder : ∀ i, ∀ u ∈ Ico 0 ρ, derivWithin (γ i) (Ico 0 ρ) u = Dγ i u := fun i u hu =>
    (((hreg i u (hsub hu) (hin u hu i).1).1).mono hsub).derivWithin (uniqueDiffOn_Ico 0 ρ u hu)
  -- the set
  obtain ⟨N, hNo, hNO, hW⟩ := exists_isVertexWindow
    ((𝓡∂ 2).isOpen_interior (M := S) (n := ∞) (by simp)) hp hint hρ (by linarith)
    (hw.isOpen_image.inter isOpen_interior)
    (show (endFrame e x).proj ∈ ψ '' U ∩ interior Kc from hx ▸ ⟨mem_image_of_mem ψ hq, hqK⟩)
  rw [hx] at hW
  have hqN : ψ q ∈ N := hW.mem
  obtain ⟨r, hr, hNball⟩ := Metric.mem_nhds_iff.1
    ((hFc.contMDiff.continuous.comp (contDiff_pushCoords (-a)).continuous).continuousAt
      (x := pushCoords a q) |>.preimage_mem_nhds (hNo.mem_nhds
        (show ψ (pushCoords (-a) (pushCoords a q)) ∈ N by rwa [pushCoords_neg_pushCoords])))
  set B := Metric.ball (pushCoords a q) r with hB
  have hγ0 : ∀ i, γ i 0 = pushCoords a q := fun i => by
    show pushCoords a (fibreInv ψ (Fr i 0).proj) = _
    rw [hFr0, hFc.fibreInv_apply]
  have hevB : ∀ᶠ u in 𝓝[Ico 0 ρ] (0 : ℝ), ∀ i, γ i u ∈ B := eventually_all.2 fun i =>
    ((hreg i 0 h01 (hFr0 i ▸ mem_image_of_mem ψ hq)).1.continuousWithinAt.mono hsub).eventually
      (Metric.isOpen_ball.mem_nhds (by rw [hγ0]; exact Metric.mem_ball_self hr))
  obtain ⟨R₁, hR₁, hballB⟩ := Metric.mem_nhdsWithin_iff.1 hevB
  set R := min R₁ (ρ / 2) with hRdef
  have hR : 0 < R := lt_min hR₁ (half_pos hρ)
  have hRρ : R < ρ := (min_le_right _ _).trans_lt (half_lt_self hρ)
  have hframe : ∀ i j, γ i 0 = γ j 0 ∧ φ i 0 = φ j 0 := fun i j => by
    have h : Fr i 0 = Fr j 0 := by
      simp only [hFr, depth_eq_add, mul_zero, add_zero]
      exact ((hw.eq_of_mem_endsAt hp hx (J' i).2).2).trans
        (hw.eq_of_mem_endsAt hp hx (J' j).2).2.symm
    exact ⟨congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        pushCoords a (fibreInv ψ z.proj)) h,
      congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
        pushCoords (0, ε) (fibreCoord ψ z.proj z.2)) h⟩
  -- the framing and the velocities at the vertex
  set F := fibreCoord ψ (endFrame e x).proj (endFrame e x).2 with hF
  have hφ0 : ∀ i, φ i 0 = pushCoords (0, ε) F := fun i => by
    have h : Fr i 0 = endFrame e x := by
      simp only [hFr, depth_eq_add, mul_zero, add_zero]
      exact (hw.eq_of_mem_endsAt hp hx (J' i).2).2
    exact congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      pushCoords (0, ε) (fibreCoord ψ z.proj z.2)) h
  have hvert : IsNearlyVertical F := hst.framing x (hlev x hx)
  have htilt : ∀ i j, i < j → 0 < tiltDet (φ i 0) !₂[1, s i, t i] !₂[1, s j, t j] := by
    intro i j hij
    have hd := ((hplane i j hij).1.planeDet_tilt_pos_iff (hst.forward _ (hlev _ (J' i).2))
      (hst.forward _ (hlev _ (J' j).2)) (a := F 0 / F 2) (b := F 1 / F 2) ?_ ?_).2
      (hplane i j hij).2
    · have h2 := hvert.pos
      have e1 : k i * k j * tiltDet (φ i 0) !₂[1, s i, t i] !₂[1, s j, t j] =
          F 2 * ((V (J i) 0 - F 0 / F 2 * V (J i) 2) * (V (J j) 1 - F 1 / F 2 * V (J j) 2) -
            (V (J i) 1 - F 1 / F 2 * V (J i) 2) * (V (J j) 0 - F 0 / F 2 * V (J j) 2)) := by
        rw [hφ0]
        have hi : V (J i) 0 ≠ 0 := (hkpos i).ne'
        have hj : V (J j) 0 ≠ 0 := (hkpos j).ne'
        simp [tiltDet, pushCoords, hs, ht, hk]
        field_simp
        ring
      exact (mul_pos_iff_of_pos_left (mul_pos (hkpos i) (hkpos j))).1 (e1 ▸ mul_pos h2 hd)
    all_goals
      rw [abs_div, abs_of_pos hvert.pos, div_le_iff₀ hvert.pos]
      linarith [hvert.1, hvert.2]
  refine ⟨b, J, ρ, R, N, γ, φ, B, k, s, t, hNo, hqN, ⟨hW, hR, hRρ, hNO, hJinj, hends,
    fun i u hu => ?_, fun i u hu => ?_, fun y hy => hNball hy⟩, ⟨⟨fun i u hu => ?_,
    fun i u hu => ?_,
      fun i u hu => ?_, fun i u hu => ?_, fun i u _ _ => ⟨rfl, rfl⟩, fun i u hu => ?_,
      fun i j u hu u' hu' he => ?_, hframe, fun i j hne c₀ r₀ hc => ?_⟩, hR, hRρ, hγ0, ?_,
      fun i => by rw [hder i 0 ⟨le_rfl, hρ⟩, hD0], hkpos, hsmono, htmono, htilt,
      Metric.ball_mem_nhds _ hr, convex_ball _ _⟩⟩
  · have := (hin (depth b u) ⟨(depth_mem hu.1).1, hu.2⟩ i).1
    simpa [hFr, depth_depth] using this
  · obtain ⟨r', -, hr'⟩ := (hin (depth b u) ⟨(depth_mem hu.1).1, hu.2⟩ i).1
    have h1 := coordFrame_fibreCoord (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) hFc (x := e (J i) u)
      ⟨r', hr'.trans (by simp [hFr, depth_depth])⟩
    refine h1.symm.trans ?_
    simp only [foldPatch, hγ, hφ, pushCoords_neg_pushCoords]
    rw [show ((0 : ℝ), -a.2) = -((0 : ℝ), ε) by simp [ha], pushCoords_neg_pushCoords]
    exact congrArg (fun z : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) =>
      coordFrame (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (fibreInv ψ z.proj) (fibreCoord ψ z.proj z.2))
      (congrArg (e (J i)) (depth_depth b u).symm)
  · exact (hreg i u (hsub hu) (hin u hu i).1).2.1.mono hsub
  · exact (hreg i u (hsub hu) (hin u hu i).1).2.2.1.mono hsub
  · rw [hder i u hu]
    exact (hin u hu i).2
  · rw [hder i u hu]
    exact (hreg i u (hsub hu) (hin u hu i).1).2.2.2.1
  · refine hballB ⟨?_, hu.1, hu.2.trans hRρ⟩ i
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hu.1]
    exact hu.2.trans_le (min_le_left _ _)
  · have heq : (Fr i u).proj = (Fr j u').proj := by
      obtain ⟨y, -, hy⟩ := (hin u hu i).1
      obtain ⟨y', -, hy'⟩ := (hin u' hu' j).1
      have h := congrArg (pushCoords (-a)) he
      simp only [hγ, pushCoords_neg_pushCoords, ← hy, ← hy', hFc.fibreInv_apply] at h
      rw [← hy, ← hy', h]
    have hz : ∀ v : ℝ, v ∈ Ico 0 ρ → depth b v = 0 ∨ depth b v = 1 → v = 0 := fun v hv h => by
      rcases h with h | h <;> have := congrArg (depth b) h <;> rw [depth_depth] at this <;>
        cases hbb : b <;> simp [depth, hbb] at this <;> linarith [hv.2]
    rcases hp.2.2.2.2.1 (J i) (J j) _ (depth_mem (hsub hu)) _ (depth_mem (hsub hu')) heq with
      ⟨h1, h2⟩ | ⟨h1, h2, -⟩
    · exact .inl ⟨hJinj h1, depth_injective b h2⟩
    · exact .inr ⟨hz u hu h1, hz u' hu' h2⟩
  · rw [hder i 0 ⟨le_rfl, hρ⟩, hder j 0 ⟨le_rfl, hρ⟩, hD0, hD0]
    refine ne_smul_add_smul_of_tiltDet ?_ c₀ r₀
    have hlin : ∀ (F v w : Coords) (k k' : ℝ),
        tiltDet F (k • v) (k' • w) = k * k' * tiltDet F v w := fun F v w k k' => by
      simp [tiltDet]; ring
    rw [hlin]
    refine mul_ne_zero (mul_pos (hkpos i) (hkpos j)).ne' ?_
    rw [show φ j 0 = φ i 0 from (hframe j i).2]
    rcases hne.lt_or_gt with h | h
    · exact (htilt i j h).ne'
    · rw [tiltDet_swap, neg_ne_zero, show φ i 0 = φ j 0 from (hframe i j).2]
      exact (htilt j i h).ne'
  · simp [pushCoords, ha]

end Skein.SLnCut
