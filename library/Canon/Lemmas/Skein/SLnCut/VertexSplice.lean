/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.VertexGerms

/-!
# Curves at a vertex put into a web

Curves at a vertex given in pushed coordinates become, in the window, edges near their ends.  At
a clear level the web so changed is good, and steps keep the sums over lifts.

## Main results

* `Skein.SLnCut.IsVertexGerms.isVertexPatch`: the curves can be put into the window.
* `Skein.SLnCut.IsVertexGerms.isSweepGood`: at clear levels the changed web is good.
* `Skein.SLnCut.IsVertexGerms.exists_hasSweepSum`: it has a sum.
* `Skein.SLnCut.IsVertexGerms.hasSweepSum_eq_of_vertexStep`: steps keep the sum.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WallTangle

/-- Only the end itself has depth zero from an end. -/
theorem eq_endTime_of_depth_eq_zero {b : Bool} {t : ℝ} (h : depth b t = 0) : t = endTime b :=
  depth_injective b (h.trans (depth_endTime b).symm)

/-- A push is affine with the linear part `pushCoords (0, ε)`. -/
theorem hasDerivWithinAt_pushCoords (a : ℝ × ℝ) {Γ : ℝ → Coords} {v : Coords} {s : Set ℝ} {t : ℝ}
    (h : HasDerivWithinAt Γ v s t) :
    HasDerivWithinAt (fun r => pushCoords a (Γ r)) (pushCoords (0, a.2) v) s t := by
  refine (h.add ((((EuclideanSpace.proj (1 : Fin 3) :
    Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivWithinAt
      t h).const_mul a.2).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      |>.const_add (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).congr_deriv ?_
  simp [pushCoords]

/-- The linear part of a push is linear. -/
theorem pushCoords_smul_add_smul (ε x y : ℝ) (v w : Coords) :
    pushCoords (0, ε) (x • v + y • w) = x • pushCoords (0, ε) v + y • pushCoords (0, ε) w := by
  simp [pushCoords]
  module

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}
  {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {p : S × ℝ} {b : Bool}
  {J : Fin n → Fin nE} {ρ R d : ℝ} {N : Set (S × ℝ)} {a : ℝ × ℝ}
  {γ φ Γ Φ : Fin n → ℝ → Coords} {B : Set Coords} {z : Coords}

namespace IsVertexGerms

variable (hw : IsSweepWindow o A ch ψ χ U Kc)
  (hG : IsVertexGerms ψ U Kc c e p b J ρ R N a γ φ B)
include hw hG

/-- The curves can be put into the window. -/
theorem isVertexPatch (h : IsVertexCurves γ φ ρ R B Γ Φ) :
    IsVertexPatch e p b ρ R N (vertexPatch ψ e J b a Γ Φ) := by
  have hFc := hw.isWallChart.isFibreChart
  have hρ : ρ ≤ 1 := by linarith [hG.window.lt_half]
  have hpt := vertexPatch_apply ψ (e := e) hG.inj b a Γ Φ
  have hsm : ∀ i, ContDiffOn ℝ ∞ (fun r => pushCoords (-a) (Γ i (depth b r))) (endTimes b ρ) :=
    fun i => (contDiff_pushCoords _).comp_contDiffOn
      ((h.contDiffOn i).comp (contDiff_depth b).contDiffOn fun r hr => depth_mem_Ico hr)
  have hder : ∀ i, ∀ t ∈ endTimes b ρ,
      derivWithin (fun r => pushCoords (-a) (Γ i (depth b r))) (endTimes b ρ) t =
        pushCoords (0, -a.2) (endSign b • derivWithin (Γ i) (Ico 0 ρ) (depth b t)) :=
    fun i t ht =>
    (hasDerivWithinAt_pushCoords (-a)
      ((((h.contDiffOn i).differentiableOn (by simp)) _ (depth_mem_Ico ht)).hasDerivWithinAt.scomp t
        (hasDerivAt_depth_endSign b t).hasDerivWithinAt fun r hr => depth_mem_Ico hr)).derivWithin
      (uniqueDiffOn_endTimes hρ t ht)
  refine ⟨hG.lt, hG.radius_pos, fun j hj => ?_, fun j hj t ht hR => ?_, fun j hj t ht hR => ?_,
    fun j j' hj hj' t ht t' ht' he => ?_, fun j j' hj hj' => ?_,
    fun j j' hj hj' hne x r hx he => ?_⟩ <;> obtain ⟨i, rfl⟩ := (hG.ends j).1 hj
  · rw [hpt i]
    refine isFramedCurve_coordFrame_within hw.isWallChart (uniqueDiffOn_endTimes hρ) (hsm i)
      ((contDiff_pushCoords _).continuous.comp_continuousOn ((h.continuousOn i).comp
        (contDiff_depth b).continuous.continuousOn fun r hr => depth_mem_Ico hr)) fun t ht => ?_
    rw [hder i t ht]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    rw [← pushCoords_smul_add_smul, smul_smul] at hxy
    have h0 : x * endSign b = 0 ∧ y = 0 := by
      refine LinearIndependent.pair_iff.1 (h.indep i _ (depth_mem_Ico ht)) _ _ ?_
      have h1 := congrArg (pushCoords (-((0 : ℝ), -a.2))) hxy
      rw [pushCoords_neg_pushCoords] at h1
      simpa [pushCoords] using h1
    exact ⟨(mul_eq_zero.1 h0.1).resolve_right (endSign_ne_zero b), h0.2⟩
  · obtain ⟨h1, h2⟩ := h.eq_of_le i _ (depth_mem_Ico ht) hR
    simp only [hpt i, foldPatch, h1, h2]
    exact (hG.eq i t ht).symm
  · rw [hpt i]
    exact hG.mem _ (h.mem i _ ⟨(depth_mem ht.1).1, hR⟩)
  · obtain ⟨i', rfl⟩ := (hG.ends j').1 hj'
    rw [hpt i, hpt i'] at he
    have h1 := congrArg (pushCoords a) (hFc.injective he)
    rw [pushCoords_pushCoords_neg, pushCoords_pushCoords_neg] at h1
    rcases h.injOn i i' _ (depth_mem_Ico ht) _ (depth_mem_Ico ht') h1 with ⟨rfl, h2⟩ | ⟨h2, h3⟩
    exacts [.inl ⟨rfl, depth_injective b h2⟩,
      .inr ⟨eq_endTime_of_depth_eq_zero h2, eq_endTime_of_depth_eq_zero h3⟩]
  · obtain ⟨i', rfl⟩ := (hG.ends j').1 hj'
    simp only [hpt i, hpt i', depth_endTime, foldPatch, (h.frame i i').1, (h.frame i i').2]
  · obtain ⟨i', rfl⟩ := (hG.ends j').1 hj'
    have h0 : endTime b ∈ endTimes b ρ :=
      ⟨endTime_mem_Icc b, show depth b (endTime b) < ρ by
        rw [depth_endTime]; exact hG.radius_pos.trans hG.lt⟩
    have hvel : ∀ k, @Eq (EuclideanSpace ℝ (Fin 2) × ℝ)
        (curveVelocity (vertexPatch ψ e J b a Γ Φ (J k)) (endTimes b ρ) (endTime b))
        (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (pushCoords (-a) (Γ k 0))
          (pushCoords (0, -a.2) (endSign b • derivWithin (Γ k) (Ico 0 ρ) 0))) := fun k => by
      rw [hpt k]
      have h1 := curveVelocity_coordFrame_within hFc
        (φ := fun r => pushCoords (0, -a.2) (Φ k (depth b r)))
        (uniqueDiffOn_endTimes hρ _ h0) (((hsm k).differentiableOn (by simp)) _ h0)
      rw [hder k _ h0, depth_endTime] at h1
      exact h1
    rw [hvel i, hvel i', (h.frame i i').1, hpt i'] at he
    simp only [foldPatch] at he
    generalize hu : depth b (endTime b) = u at he
    rw [depth_endTime] at hu
    subst hu
    replace he : fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (pushCoords (-a) (Γ i' 0))
        (pushCoords (0, -a.2) (endSign b • derivWithin (Γ i) (Ico 0 ρ) 0)) =
        fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (pushCoords (-a) (Γ i' 0))
          (x • pushCoords (0, -a.2) (endSign b • derivWithin (Γ i') (Ico 0 ρ) 0) +
            r • pushCoords (0, -a.2) (Φ i' 0)) := by
      refine he.trans (Eq.symm ?_)
      exact (map_add _ _ _).trans (congrArg₂ (· + ·) (map_smul _ x _) (map_smul _ r _))
    rw [← pushCoords_smul_add_smul] at he
    have h1 := congrArg (fun w => fibreCoord (I := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ
      (ψ (pushCoords (-a) (Γ i' 0))) w) he
    simp only [fibreVec, fibreCoord_mfderiv hFc] at h1
    have h2 := congrArg (pushCoords (-((0 : ℝ), -a.2))) h1
    rw [pushCoords_neg_pushCoords, pushCoords_neg_pushCoords] at h2
    refine h.rays i i' (fun hii => hne (hii ▸ rfl)) x ((endSign b)⁻¹ * r) hx ?_
    have h3 := congrArg ((endSign b)⁻¹ • ·) h2
    simp only [smul_add, smul_smul, inv_mul_cancel₀ (endSign_ne_zero b), one_smul] at h3
    rw [h3, show (endSign b)⁻¹ * (x * endSign b) = x by field_simp [endSign_ne_zero b]]

/-- A point of a curve on a level. -/
theorem exists_crossing {j : Fin nE} (hj : (endFrame e (j, b)).proj = p) {t : ℝ}
    (ht : t ∈ endTimes b ρ) {r : Coords} (hr : (vertexPatch ψ e J b a Γ Φ j t).proj = ψ r) {v : ℝ}
    (h0 : r 0 + (a.1 + v) = 0) :
    ∃ i, J i = j ∧ depth b t ∈ Ico 0 ρ ∧ Γ i (depth b t) 0 + v = 0 ∧
      levelHeight a.2 r = Γ i (depth b t) 2 := by
  obtain ⟨i, rfl⟩ := (hG.ends j).1 hj
  rw [vertexPatch_apply ψ hG.inj] at hr
  obtain rfl := hw.isWallChart.isFibreChart.injective hr
  refine ⟨i, rfl, depth_mem_Ico ht, ?_, levelHeight_pushCoords_neg a _⟩
  rw [(pushCoords_apply (-a) (Γ i (depth b t))).1] at h0
  simp at h0
  linarith

/-- **Curves at clear levels are good.** -/
theorem isSweepGood (hp : IsWebParam n c e) (hK : Sigma.fst '' webFrames c e ⊆ interior Kc)
    {x : VertexData n} (hx : IsVertexData γ φ ρ R B z d x)
    (hclear : IsClearLevel ψ U c e N a z d x.1)
    (hiff : ∀ q ∈ Kc, (wallPush ψ χ (a.1 + x.1, a.2) q).1 ∈ A ↔
      ∃ r ∈ U, ψ r = q ∧ r 0 + (a.1 + x.1) = 0) :
    IsSweepGood n A ψ χ Kc {(a.1 + x.1, a.2)} c
      (spliceEnds e p b R (vertexPatch ψ e J b a x.2.1 x.2.2)) := by
  obtain ⟨v, Γ, Φ⟩ := x
  obtain ⟨hcur, hcr, -⟩ := hx
  dsimp only at hcur hcr hclear hiff ⊢
  have hFc := hw.isWallChart.isFibreChart
  have hP := hG.isVertexPatch hw hcur
  have hK' : Sigma.fst '' webFrames c (spliceEnds e p b R (vertexPatch ψ e J b a Γ Φ)) ⊆
      interior Kc := fun q hq => by
    by_cases hN : q ∈ N
    exacts [(hG.subset hN).2, hK (hP.mem_carrier_of_splice hG.window hq hN)]
  refine hw.isSweepGood_of_notMem_sweepEvents hiff (hP.isWebParam hG.window hp) hK' le_rfl ?_ ?_
  · intro r hr h0
    rcases hP.mem_sweepEvents_of_splice hG.window hr with
      ⟨hold, hN⟩ | ⟨j, hj, t, ht, hjt, hcase⟩
    · exact hN (hclear.events r hold h0)
    obtain ⟨i, rfl, hu, hΓ0, -⟩ := hG.exists_crossing hw hj ht hjt h0
    rcases hcase with rfl | ⟨hne, hd0⟩
    · exact hcr.vertex i (by rwa [depth_endTime] at hΓ0)
    have hpos : 0 < depth b t :=
      lt_of_le_of_ne hu.1 fun h => hne (eq_endTime_of_depth_eq_zero h.symm)
    have hnhds : Ico 0 ρ ∈ 𝓝 (depth b t) := Ico_mem_nhds hpos hu.2
    have h1 : coordX ψ (vertexPatch ψ e J b a Γ Φ (J i)) =
        fun r => Γ i (depth b r) 0 + (-a).1 := funext fun r => by
      rw [coordX, vertexPatch_apply ψ hG.inj, ← (pushCoords_apply (-a) (Γ i (depth b r))).1]
      exact congrArg (fun v : Coords => v 0) (hFc.fibreInv_apply _)
    have h2 : HasDerivAt (fun r => Γ i (depth b r) 0 + (-a).1)
        (endSign b * derivWithin (Γ i) (Ico 0 ρ) (depth b t) 0) t := by
      have h3 := ((((hcur.contDiffOn i).differentiableOn (by simp)) _
        hu).hasDerivWithinAt.hasDerivAt hnhds).scomp t (hasDerivAt_depth_endSign b t)
      exact ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt t
        h3).add_const _
    rw [h1, h2.deriv] at hd0
    exact (hcur.forward i _ hu).ne' ((mul_eq_zero.1 hd0).resolve_left (endSign_ne_zero b))
  · have key : ∀ r ∈ levelPoints ψ U
          (webFrames c (spliceEnds e p b R (vertexPatch ψ e J b a Γ Φ))) (a.1 + v),
        (∃ i, ∃ u ∈ Ioo 0 ρ, r = pushCoords (-a) (Γ i u) ∧ Γ i u 0 + v = 0 ∧
          levelHeight a.2 r = Γ i u 2) ∨
        (r ∈ levelPoints ψ U (webFrames c e) (a.1 + v) ∧ ψ r ∉ N) := by
      rintro r ⟨hrU, hrW, h0⟩
      by_cases hN : ψ r ∈ N
      · obtain ⟨j, hj, t, ht, hjt⟩ := hP.exists_of_mem_carrier hG.window hrW hN
        obtain ⟨i, rfl, hu, hΓ0, hh⟩ := hG.exists_crossing hw hj ht hjt h0
        refine .inl ⟨i, depth b t, ⟨lt_of_le_of_ne hu.1 fun h => ?_, hu.2⟩, ?_, hΓ0, hh⟩
        · exact hcr.vertex i (by rwa [← h] at hΓ0)
        · rw [vertexPatch_apply ψ hG.inj] at hjt
          exact (hFc.injective hjt).symm
      · exact .inr ⟨⟨hrU, hP.mem_carrier_of_splice hG.window hrW hN, h0⟩, hN⟩
    intro r hr r' hr' he
    rcases key r hr with ⟨i, u, hu, rfl, h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases key r' hr' with ⟨i', u', hu', rfl, h1', h2'⟩ | ⟨h1', h2'⟩
    · obtain ⟨rfl, rfl⟩ := hcr.heights i i' u hu u' hu' h1 h1' (h2.symm.trans (he.trans h2'))
      rfl
    · exact absurd (hclear.far r' h1' h2')
        (not_le.2 (by rw [← he, h2]; exact hcr.near i u hu h1))
    · exact absurd (hclear.far r h1 h2)
        (not_le.2 (by rw [he, h2']; exact hcr.near i' u' hu' h1'))
    · exact hclear.heights h1 h1' he

section Sum

variable [T2Space S] {S₀ : Type u} [TopologicalSpace S₀]
  [ChartedSpace (EuclideanHalfSpace 2) S₀] [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {pr : S₀ → S}
  {M : Type*} [AddCommMonoid M] {f : FramedWeb (𝓡∂ 2) S₀ n → M}
  (hp : IsWebParam n c e) (hK : Sigma.fst '' webFrames c e ⊆ interior Kc)
  (hclear : ∀ v, |v| < d → IsClearLevel ψ U c e N a z d v)
  (hiff : ∀ v, |v| < d → ∀ p ∈ Kc,
    (wallPush ψ χ (a.1 + v, a.2) p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + (a.1 + v) = 0)
  (hd : ∀ v, |v| < d → ∃ Ψ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
    ⇑Ψ = wallPush ψ χ (a.1 + v, a.2) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Ψ x = x)
  (hj : IsCutMap pr A) (hn : 2 ≤ n)
  (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
  (htwist : IsTwistInvariant pr A ψ f)
include hp hK hclear hiff hd hj hn hfun htwist

/-- Such curves have a web and a sum. -/
theorem exists_hasSweepSum {x : VertexData n} (hx : IsVertexData γ φ ρ R B z d x)
    (s : Fin nE → Bool → Fin n) :
    ∃ W : FramedWeb (𝓡∂ 2) S n, HasVertexDrawing ψ c e p b J R a x s W ∧
      ∃ m, HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m := by
  have hg := hG.isSweepGood hw hp hK hx (hclear _ hx.level) (hiff _ hx.level)
  let W : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, _, _, s, hg.1, rfl, rfl, rfl⟩
  exact ⟨W, ⟨rfl, rfl, rfl⟩, (hw.existsUnique_hasSweepSum hj hn hfun htwist (hd _ hx.level)
    (W := W) hg.1 rfl rfl rfl (hg.2.1.trans interior_subset) (hg.2.2 _ rfl)).exists⟩

/-- They have one sum. -/
theorem hasSweepSum_eq_of_eq {x : VertexData n} (hx : IsVertexData γ φ ρ R B z d x)
    {s : Fin nE → Bool → Fin n} {W W' : FramedWeb (𝓡∂ 2) S n}
    (hW : HasVertexDrawing ψ c e p b J R a x s W) (hW' : HasVertexDrawing ψ c e p b J R a x s W')
    {m m' : M} (hm : HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m)
    (hm' : HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W' m') : m = m' := by
  obtain rfl : W = W' := FramedWeb.ext (hW.1.trans hW'.1.symm) (hW.2.1.trans hW'.2.1.symm)
    (hW.2.2.trans hW'.2.2.symm)
  have hg := hG.isSweepGood hw hp hK hx (hclear _ hx.level) (hiff _ hx.level)
  exact (hw.existsUnique_hasSweepSum hj hn hfun htwist (hd _ hx.level) (W := W) hg.1 hW.1 hW.2.1
    hW.2.2 (hW.1 ▸ hg.2.1.trans interior_subset) (hg.2.2 _ rfl)).unique hm hm'

/-- **A step keeps the sums.** -/
theorem hasSweepSum_eq_of_vertexStep {x y : VertexData n} (h : VertexStep γ φ ρ R B z d x y)
    {s : Fin nE → Bool → Fin n} {W W' : FramedWeb (𝓡∂ 2) S n}
    (hW : HasVertexDrawing ψ c e p b J R a x s W) (hW' : HasVertexDrawing ψ c e p b J R a y s W')
    {m m' : M} (hm : HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m)
    (hm' : HasSweepSum pr A ψ χ f (a.1 + y.1, a.2) W' m') : m = m' := by
  have hFc := hw.isWallChart.isFibreChart
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set X : ℝ → VertexData n := fun u => (1 - σ u) • x + σ u • y with hX
  have hxy : ∀ u, IsVertexData γ φ ρ R B z d (X u) := fun u => h _ (hσ u)
  set G : ℝ → Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun u =>
    vertexPatch ψ e J b a (X u).2.1 (X u).2.2 with hGdef
  have hpatch : ∀ u, IsVertexPatch e p b ρ R N (G u) := fun u =>
    hG.isVertexPatch hw (hxy u).curves
  have hfam : ∀ j, ContMDiffOn 𝓘(ℝ, ℝ × ℝ) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ∞
      (fun q : ℝ × ℝ => (spliceEnds e p b R (G q.1) j q.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun q : ℝ × ℝ => spliceEnds e p b R (G q.1) j q.2) (univ ×ˢ Icc 0 1) := by
    refine fun j => contMDiffOn_spliceEnds hp hpatch j fun hjp => ?_
    obtain ⟨i, rfl⟩ := (hG.ends j).1 hjp
    have hmaps : MapsTo (fun q : ℝ × ℝ => depth b q.2) (univ ×ˢ endTimes b ρ) (Ico 0 ρ) :=
      fun q hq => depth_mem_Ico hq.2
    have hdep : ContDiff ℝ ∞ fun q : ℝ × ℝ => depth b q.2 :=
      (contDiff_depth b).comp contDiff_snd
    have hs : ContDiff ℝ ∞ fun q : ℝ × ℝ => σ q.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    have hsm : ContDiffOn ℝ ∞
        (fun q : ℝ × ℝ => pushCoords (-a) ((X q.1).2.1 i (depth b q.2)))
        (univ ×ˢ endTimes b ρ) :=
      (contDiff_pushCoords _).comp_contDiffOn ((((contDiff_const.sub hs).contDiffOn).smul
        ((h.left.curves.contDiffOn i).comp hdep.contDiffOn hmaps)).add
        (hs.contDiffOn.smul ((h.right.curves.contDiffOn i).comp hdep.contDiffOn hmaps)))
    have hcont : ContinuousOn
        (fun q : ℝ × ℝ => pushCoords (0, -a.2) ((X q.1).2.2 i (depth b q.2)))
        (univ ×ˢ endTimes b ρ) :=
      (contDiff_pushCoords _).continuous.comp_continuousOn
        ((((continuous_const.sub hs.continuous).continuousOn).smul
          ((h.left.curves.continuousOn i).comp hdep.continuous.continuousOn hmaps)).add
        (hs.continuous.continuousOn.smul
          ((h.right.curves.continuousOn i).comp hdep.continuous.continuousOn hmaps)))
    simp only [hGdef, vertexPatch_apply ψ hG.inj]
    exact ⟨hFc.contMDiff.comp_contMDiffOn hsm.contMDiffOn,
      continuousOn_coordFrame hFc hsm.continuousOn hcont⟩
  have e0 : X 0 = x := by simp [hX, σ, Real.smoothTransition.zero]
  have e1 : X 1 = y := by simp [hX, σ, Real.smoothTransition.one]
  refine hw.hasSweepSum_eq_of_family hj hn hfun htwist
    (C := fun _ => c) (D := fun u => spliceEnds e p b R (G u)) (fun i => ?_) hfam
    (b := fun u => (a.1 + (X u).1, a.2)) ?_ (fun u _ => hd _ (hxy u).level)
    (fun u _ => hG.isSweepGood hw hp hK (hxy u) (hclear _ (hxy u).level) (hiff _ (hxy u).level))
    (W := W) (W' := W') (s := s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · exact ⟨(contMDiffOn_univ.1 (hp.1 i).1.1).comp contDiff_snd.contMDiff,
      (continuousOn_univ.1 (hp.1 i).1.2.1).comp continuous_snd⟩
  · have h1 : ContDiff ℝ ∞ fun u => (1 - σ u) * x.1 + σ u * y.1 :=
      ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
        (Real.smoothTransition.contDiff.mul contDiff_const)
    exact (contDiff_const.add h1).prodMk contDiff_const
  all_goals simp only [hGdef, e0, e1]
  exacts [hW.1, hW.2.1, hW.2.2, hW'.1, hW'.2.1, hW'.2.2, hm, hm']

/-- **Chains of steps keep the sums.** -/
theorem hasSweepSum_eq_of_eqvGen {x y : VertexData n}
    (h : Relation.EqvGen (VertexStep γ φ ρ R B z d) x y) :
    (IsVertexData γ φ ρ R B z d x ↔ IsVertexData γ φ ρ R B z d y) ∧
      (IsVertexData γ φ ρ R B z d x →
        ∀ (s : Fin nE → Bool → Fin n) (W W' : FramedWeb (𝓡∂ 2) S n),
        HasVertexDrawing ψ c e p b J R a x s W → HasVertexDrawing ψ c e p b J R a y s W' →
        ∀ m m' : M, HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m →
          HasSweepSum pr A ψ χ f (a.1 + y.1, a.2) W' m' → m = m') := by
  induction h with
  | rel x y hxy =>
    exact ⟨iff_of_true hxy.left hxy.right, fun _ s W W' hW hW' m m' hm hm' =>
      hG.hasSweepSum_eq_of_vertexStep hw hp hK hclear hiff hd hj hn hfun htwist hxy hW hW' hm hm'⟩
  | refl x =>
    exact ⟨Iff.rfl, fun hx s W W' hW hW' m m' hm hm' =>
      hG.hasSweepSum_eq_of_eq hw hp hK hclear hiff hd hj hn hfun htwist hx hW hW' hm hm'⟩
  | symm x y _ ih =>
    exact ⟨ih.1.symm, fun hy s W W' hW hW' m m' hm hm' =>
      (ih.2 (ih.1.2 hy) s W' W hW' hW m' m hm' hm).symm⟩
  | trans x y z' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hx s W W' hW hW' m m' hm hm' => ?_⟩
    obtain ⟨V, hV, k, hk⟩ :=
      hG.exists_hasSweepSum hw hp hK hclear hiff hd hj hn hfun htwist (ih.1.1 hx) s
    exact (ih.2 hx s W V hW hV m k hm hk).trans (ih'.2 (ih.1.1 hx) s V W' hV hW' k m' hk hm')

end Sum

end IsVertexGerms

end Skein.SLnCut
