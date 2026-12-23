/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.BoxTurning

/-!
# The sums of the two standard positions of a fold

Let the fold of a web in a window be put into the two standard positions in a box at a clear
level.  One angle of turning serves both webs and leaves the box alone, so after pushing and
turning the two webs are a fold pair and have the same sum over lifts.

## Main definitions

* `Skein.SLnCut.IsStandardPair`: the two positions of the patch.

## Main results

* `Skein.SLnCut.IsFoldWindow.hasSweepSum_eq_of_isStandardPair`: their sums are equal.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel WebPicture

/-- The patches `Tp`, `Tm` with the framing `Φ` are the two standard curves in the box around `z`
with the half-sides `3 ax`, `3 ay`, `3 ν`, equal outside, and left of it further out. -/
structure IsStandardPair (ρ ν p ax ay : ℝ) (z : Coords) (Φ Tp Tm : ℝ → Coords) : Prop where
  /-- The centre is on the level. -/
  level : z 0 = 0
  /-- The box keeps the orientation. -/
  orient : 0 < ax * ay
  /-- It has a height. -/
  height_pos : 0 < ν
  /-- The time has a direction. -/
  speed_ne : p ≠ 0
  /-- In the box they are the standard curves. -/
  box : ∀ s, |p * s| ≤ 3 * ν → s ∈ Ioo (-ρ) ρ ∧
    Φ s = EuclideanSpace.single (2 : Fin 3) (1 : ℝ) ∧
    Tm s = foldBox z ax ay ν (foldTurn (p * s / ν)) ∧
    Tp s = foldBox z ax ay ν (foldCap (p * s / ν))
  /-- Outside they agree. -/
  same : ∀ s, 2 * ν ≤ |p * s| → Tm s = Tp s
  /-- Further out they are left of the box. -/
  far : ∀ s ∈ Ioo (-ρ) ρ, 3 * ν < |p * s| → Tp s 0 / ax < -3

/-- The cap is in the cube exactly for parameters of absolute value at most `2`. -/
theorem foldCap_mem_foldCube_iff {u : ℝ} : foldCap u ∈ foldCube ↔ |u| ≤ 2 := by
  constructor
  · intro h
    by_contra hlt
    have h0 : |foldCap u 0| ≤ 3 := h 0
    rw [foldCap_zero_of_one_le (by linarith), abs_le] at h0
    linarith [h0.1]
  · intro h l
    fin_cases l
    · rcases le_or_gt 1 |u| with h1 | h1
      · show |foldCap u 0| ≤ 3
        rw [foldCap_zero_of_one_le h1, abs_le]
        constructor <;> linarith
      · show |-WallTangle.turnProfile u| ≤ 3
        rw [abs_neg, abs_of_pos (one_pos.trans_le (one_le_turnProfile u))]
        linarith [(WallTangle.turnProfile_mem ⟨(abs_lt.1 h1).1.le, (abs_lt.1 h1).2.le⟩).2]
    · exact (abs_turnY_le u).trans (by norm_num)
    · simp [foldCap_two_apply]

/-- The turn is in the cube exactly for parameters of absolute value at most `2`. -/
theorem foldTurn_mem_foldCube_iff {u : ℝ} : foldTurn u ∈ foldCube ↔ |u| ≤ 2 := by
  rcases le_or_gt 2 |u| with h | h
  · rw [foldTurn_eq_foldCap h, foldCap_mem_foldCube_iff]
  refine iff_of_true (fun l => ?_) h.le
  fin_cases l
  · have ht : foldTime u ∈ Icc (-9 / 2 : ℝ) (9 / 2) :=
      image_foldTime_Icc ▸ mem_image_of_mem _ (abs_le.1 h.le)
    have h1 := one_le_turnProfile (foldTime u)
    have h2 : WallTangle.turnProfile (foldTime u) ≤ 11 / 2 := by
      rcases le_or_gt (foldTime u) (-1) with a | a
      · rw [WallTangle.turnProfile_of_le a]; linarith [ht.1]
      rcases le_or_gt 1 (foldTime u) with b | b
      · rw [WallTangle.turnProfile_of_ge b]; linarith [ht.2]
      · linarith [(WallTangle.turnProfile_mem (t := foldTime u) ⟨a.le, b.le⟩).2]
    show |5 / 2 - WallTangle.turnProfile (foldTime u)| ≤ 3
    rw [abs_le]
    constructor <;> linarith
  · exact (abs_turnY_le (foldTime u)).trans (by norm_num)
  · exact (abs_foldTurn_two_le u).trans (by norm_num)

variable {S₀ S : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] {n nC nE : ℕ}
  {o₀ : Manifold.Orientation (𝓡∂ 2) S₀} {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S}
  {A : Set S} {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t₀ ρ R d : ℝ} {N : Set (S × ℝ)} {a : ℝ × ℝ} {γ φ Φ Tp Tm : ℝ → Coords} {B : Set Coords}
  {z : Coords} {ν p ax ay : ℝ}

/-- **The two standard positions have one sum.** -/
theorem IsFoldWindow.hasSweepSum_eq_of_isStandardPair (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hF : IsFoldWindow ψ U Kc c e κ t₀ ρ R N a γ φ B) (hp : IsWebParam n c e)
    (hK : Sigma.fst '' webFrames c e ⊆ interior Kc)
    (hclear : IsClearLevel ψ U c e N a z d 0)
    (hiff : ∀ q ∈ Kc, (wallPush ψ χ a q).1 ∈ A ↔ ∃ r ∈ U, ψ r = q ∧ r 0 + a.1 = 0)
    (hd : ∃ Ψ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Ψ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Ψ x = x)
    (hj : IsCutMap pr A) (ho : o₀.Preserves o pr) (hn : 0 < n)
    (hS : IsStandardPair ρ ν p ax ay z Φ Tp Tm) (hνd : 8 * ν < d)
    (hTp : IsFoldPatch γ φ ρ R B z d (0, Tp, Φ)) (hTm : IsFoldPatch γ φ ρ R B z d (0, Tm, Φ))
    (hcube : ∀ m ∈ foldCube, foldBox z ax ay ν m ∈ B)
    {Rg : Type*} [CommRing Rg] (v : Rgˣ) {s : Fin nE → Bool → Fin n}
    {W W' : FramedWeb (𝓡∂ 2) S n} (hW : HasPatchDrawing ψ c e κ t₀ R a (0, Tp, Φ) s W)
    (hW' : HasPatchDrawing ψ c e κ t₀ R a (0, Tm, Φ) s W') {m m' : StatedSLnSkein n o₀ Rg v}
    (hm : HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) a W m)
    (hm' : HasSweepSum pr A ψ χ (StatedSLnSkein.mk o₀ Rg v) a W' m') : m = m' := by
  classical
  have : Nonempty (Fin n) := ⟨⟨0, hn⟩⟩
  have hψ := hw.isWallChart
  have hFc := hψ.isFibreChart
  have hz := hS.level
  have hν := hS.height_pos
  have hax : ax ≠ 0 := left_ne_zero_of_mul hS.orient.ne'
  have hay : ay ≠ 0 := right_ne_zero_of_mul hS.orient.ne'
  have hd0 : 0 < d := by linarith
  obtain ⟨Ψ, hΨ, hΨb⟩ := hd
  set P := wallPush ψ χ a with hP
  have hPinj : Function.Injective P := hΨ ▸ Ψ.injective
  have hPψ : ∀ q ∈ U, P (ψ q) = ψ (pushCoords a q) := fun q hq => hw.wallPush_apply a hq
  set Box := foldRegion ψ z ax ay ν with hBox
  set Out := tangentPairMap (J' := (𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P '' outerFrames c e κ t₀ ρ with hOut
  have hOutBox : ∀ x ∈ Out, x.1 ∉ Box := by
    rintro _ ⟨x, hx, rfl⟩ ⟨_, ⟨m, hmc, rfl⟩, he⟩
    have hB := hF.mem _ (hcube m hmc)
    obtain ⟨q, hqU, hq⟩ := (hF.subset hB).1
    refine fst_notMem_of_mem_outerFrames hF.window hx ?_
    have h1 : P (ψ (pushCoords (-a) (foldBox z ax ay ν m))) = P x.1 := by
      rw [← hq, hPψ q hqU, hFc.injective hq, pushCoords_pushCoords_neg]
      exact he
    exact hPinj h1 ▸ hB
  -- the pushed web of a standard position
  set ray : (ℝ → Coords) → ℝ → Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) := fun T s =>
    {x | ∃ α β δ : ℝ, 0 < α ∧ 0 < β ∧ x = ⟨ψ (T s),
      α • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T s) (deriv T s),
      β • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T s) (Φ s) +
        δ • fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T s) (deriv T s)⟩} with hray
  have hweb : ∀ (T : ℝ → Coords) (W₀ : FramedWeb (𝓡∂ 2) S n),
      IsFoldPatch γ φ ρ R B z d (0, T, Φ) → HasPatchDrawing ψ c e κ t₀ R a (0, T, Φ) s W₀ →
      ∃ (c₁ : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (e₁ : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
        (W₁ : FramedWeb (𝓡∂ 2) S n),
        IsWebParam n c₁ e₁ ∧ IsTransversePosition A c₁ e₁ ∧ W₁.frames = webFrames c₁ e₁ ∧
        W₁.vertices = webVertices e₁ ∧ W₁.frames = tangentPairMap P '' W₀.frames ∧
        W₁.vertices = P '' W₀.vertices ∧ (∀ k, W₁.states k = P '' W₀.states k) ∧
        W₁.frames = Out ∪ ⋃ s ∈ Ioo (-ρ) ρ, ray T s ∧
        W₁.vertices = P '' webVertices e ∧ (∀ k, W₁.states k = P '' webStates e s k) ∧
        (∀ q ∈ Sigma.fst '' W₁.frames, q.1 ∈ A → q ∈ range ψ) := by
    intro T W₀ hT hW₀
    have hG := hF.isStrandPatch hw hT.curve
    set G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := foldPatch ψ a T Φ
    set c' := spliceCircles c κ t₀ R G
    set e' := spliceEdges e κ t₀ R G
    have hgood := hF.isSweepGood hw hp hK hT hclear (x := (0, T, Φ))
      (fun q hq => by simpa using hiff q hq)
    have hpa : IsWebParam n (moved P c') (moved P e') := by
      rw [← hΨ]
      exact hgood.1.tangentMap_diffeomorph Ψ hΨb
    have hTr : IsTransversePosition A (moved P c') (moved P e') := by
      have h := hgood.2.2 _ rfl
      simpa using h
    have hfr : webFrames (moved P c') (moved P e') = tangentPairMap P '' W₀.frames := by
      rw [hW₀.1, ← hΨ]
      exact webFrames_moved hgood.1 Ψ
    have hvx : webVertices (moved P e') = P '' W₀.vertices := by
      rw [hW₀.2.1, ← hΨ]
      exact webVertices_moved Ψ
    have hst : webStates (moved P e') s = fun k => P '' W₀.states k := by
      rw [hW₀.2.2, ← hΨ]
      exact webStates_moved Ψ s
    let W₁ : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, _, _, s, hpa, rfl, rfl, rfl⟩
    have hend : ∀ x, endFrame e' x = endFrame e x := fun x =>
      (hG.endFrame_splice hF.window x).self_of_nhds
    have hvold : W₀.vertices = webVertices e := by
      rw [hW₀.2.1]
      show webVertices e' = _
      simp only [webVertices, hend]
    have hsold : ∀ k, W₀.states k = webStates e s k := fun k => by
      rw [hW₀.2.2]
      show webStates e' s k = _
      simp only [webStates, hend]
    refine ⟨_, _, W₁, hpa, hTr, rfl, rfl, hfr, hvx, congrFun hst, ?_, hvold ▸ hvx,
      fun k => (congrFun hst k).trans (by rw [hsold]), ?_⟩
    · show webFrames (moved P c') (moved P e') = _
      rw [hfr, hW₀.1]
      show tangentPairMap P '' webFrames c' e' = _
      rw [hG.webFrames_splice hF.window hp, image_union]
      refine congrArg (Out ∪ ·) ?_
      have hmd : MDifferentiable ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P :=
        hΨ ▸ Ψ.mdifferentiable (by simp)
      rw [← framedPoints_tangentMap hmd isOpen_Ioo.uniqueMDiffOn fun t ht =>
        (hG.isFramedCurve.1 t ht).mdifferentiableWithinAt (by simp)]
      have hval : ∀ r ∈ Ioo (-ρ) ρ,
          tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G r) =
            coordFrame ψ (T r) (Φ r) := by
        intro r hr
        refine (hw.tangentMap_wallPush_coordFrame a (hF.mem_window_patch hw hT.curve hr)
          (pushCoords (0, -a.2) (Φ r))).trans (congrArg₂ (coordFrame ψ) ?_ ?_)
        · exact pushCoords_pushCoords_neg a (T r)
        · ext i
          fin_cases i <;> simp [pushCoords]
      have hvel : ∀ r ∈ Ioo (-ρ) ρ, @Eq ModelVec
          (curveVelocity (fun t => tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G t))
            (Ioo (-ρ) ρ) r)
          (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T r) (deriv T r)) := fun r hr =>
        (curveVelocity_congr hr fun t ht => congrArg TotalSpace.proj (hval t ht)).trans
          (curveVelocity_coordFrame hFc isOpen_Ioo hr hT.curve.contDiffOn)
      have hsnd : ∀ r ∈ Ioo (-ρ) ρ, @Eq ModelVec
          (tangentMap ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) P (G r)).2
          (fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T r) (Φ r)) := fun r hr =>
        congrArg (fun x : TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) => (x.2 : ModelVec))
          (hval r hr)
      ext x
      simp only [hray, mem_iUnion, exists_prop, mem_ofPred_eq]
      constructor
      · rintro ⟨r, hr, α, β, δ, hα, hβ, rfl⟩
        refine ⟨r, hr, α, β, δ, hα, hβ, tangentPair_ext (congrArg TotalSpace.proj (hval r hr))
          (congrArg (α • · : ModelVec → ModelVec) (hvel r hr)) ?_⟩
        exact congrArg₂ (fun x y : ModelVec => β • x + δ • y) (hsnd r hr) (hvel r hr)
      · rintro ⟨r, hr, α, β, δ, hα, hβ, rfl⟩
        refine ⟨r, hr, α, β, δ, hα, hβ, tangentPair_ext (congrArg TotalSpace.proj (hval r hr)).symm
          (congrArg (α • · : ModelVec → ModelVec) (hvel r hr)).symm ?_⟩
        exact congrArg₂ (fun x y : ModelVec => β • x + δ • y) (hsnd r hr).symm (hvel r hr).symm
    · intro q hq hqA
      rw [show W₁.frames = tangentPairMap P '' W₀.frames from hfr] at hq
      obtain ⟨_, ⟨x, hx, rfl⟩, rfl⟩ := hq
      refine hw.wallPush_mem_range a (interior_subset (hgood.2.1 ?_)) hqA
      rw [← hW₀.1]
      exact mem_image_of_mem _ hx
  obtain ⟨cp, ep, Wp, hpp, hTrp, hfp, hvp, hfP, hvP, hsP, hUp, hVp, hSp, -⟩ := hweb Tp W hTp hW
  obtain ⟨cm, em, Wm, hpm, hTrm, hfm, hvm, hfM, hvM, hsM, hUm, hVm, hSm, hran⟩ :=
    hweb Tm W' hTm hW'
  -- the rays in the box
  set dir : ℝ := bif decide (p < 0) then -1 else 1 with hdir
  have hpdir : p / ν = |p / ν| * dir := by
    rw [abs_div, abs_of_pos hν, hdir]
    rcases lt_or_gt_of_ne hS.speed_ne with h | h
    · simp [h, abs_of_neg h, neg_div]
    · simp [not_lt.2 h.le, abs_of_pos h]
  have hpos : 0 < |p / ν| := abs_pos.2 (div_ne_zero hS.speed_ne hν.ne')
  have hu : ∀ {x k : ℝ}, |p * x / ν| ≤ k ↔ |p * x| ≤ k * ν := fun {x k} => by
    rw [abs_div, abs_of_pos hν, div_le_iff₀ hν]
  have hu' : ∀ {x k : ℝ}, |p * x / ν| < k ↔ |p * x| < k * ν := fun {x k} => by
    rw [abs_div, abs_of_pos hν, div_lt_iff₀ hν]
  have model : ∀ (T : ℝ → Coords) (M : ℝ → Coords), Differentiable ℝ M →
      (∀ u, M u ∈ foldCube ↔ |u| ≤ 2) →
      (∀ x, |p * x| ≤ 3 * ν → T x = foldBox z ax ay ν (M (p * x / ν))) →
      (∀ x, 2 * ν ≤ |p * x| → T x = Tp x) →
      (∀ x ∈ Ioo (-ρ) ρ, T x ∈ foldBox z ax ay ν '' foldCube ↔ |p * x| ≤ 2 * ν) ∧
      (∀ x, |p * x| ≤ 2 * ν → x ∈ Ioo (-ρ) ρ →
        ray T x = upRays ψ (foldBox z ax ay ν (M (p * x / ν)))
          (dir • foldLin ax ay ν (deriv M (p * x / ν)))) := by
    intro T M hM hMc hTM hsame
    refine ⟨fun x hx => ⟨?_, fun h => ?_⟩, fun x hx hxI => ?_⟩
    · rintro ⟨m, hm, he⟩
      rcases le_or_gt |p * x| (3 * ν) with h3 | h3
      · rw [hTM x h3] at he
        rw [← hu, ← hMc, ← foldBox_injective hax hay hν.ne' he]
        exact hm
      · exfalso
        have h0 : Tp x 0 / ax < -3 := hS.far x hx h3
        rw [hsame x (by linarith)] at he
        rw [← he] at h0
        simp [foldBox, hz, hax] at h0
        linarith [(abs_le.1 (hm 0)).1]
    · exact ⟨_, (hMc _).2 (hu.2 h), (hTM x (by linarith)).symm⟩
    · have heq : T =ᶠ[𝓝 x] fun r => foldBox z ax ay ν (M (p * r / ν)) := by
        filter_upwards [((continuous_const.mul continuous_id).abs.continuousAt
          (x := x)).eventually_lt_const (show |p * id x| < 3 * ν by simp only [id]; linarith)]
          with r hr
        exact hTM r hr.le
      have hder : deriv T x = (p / ν) • foldLin ax ay ν (deriv M (p * x / ν)) := by
        rw [heq.deriv_eq]
        simp only [foldBox_eq_add]
        have hd1 : HasDerivAt (fun r => z + foldLin ax ay ν (M (p * r / ν)))
            ((p / ν) • foldLin ax ay ν (deriv M (p * x / ν))) x :=
          (((foldLin ax ay ν).hasFDerivAt.comp_hasDerivAt x ((hM _).hasDerivAt.scomp x
            (((hasDerivAt_id' x).const_mul p).div_const ν))).const_add z).congr_deriv
              (by rw [map_smul, mul_one])
        exact hd1.deriv
      rw [hpdir, ← smul_smul] at hder
      rw [← upRays_smul _ (dir • foldLin ax ay ν (deriv M (p * x / ν))) hpos, ← hder,
        ← hTM x (by linarith)]
      have h2 : fibreVec ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ψ (T x) (Φ x) = ((0, 1) : ModelVec) := by
        rw [(hS.box x (by linarith)).2.1, ← one_smul ℝ (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))]
        exact (fibreVec_single_two hψ (T x) 1).trans rfl
      ext y
      simp only [hray, upRays, mem_ofPred_eq, h2]
  obtain ⟨hcP, hrP⟩ := model Tp foldCap (contDiff_foldCap.differentiable (by simp))
    (fun u => foldCap_mem_foldCube_iff) (fun x h => (hS.box x h).2.2.2) (fun _ _ => rfl)
  obtain ⟨hcM, hrM⟩ := model Tm foldTurn (contDiff_foldTurn.differentiable (by simp))
    (fun u => foldTurn_mem_foldCube_iff) (fun x h => (hS.box x h).2.2.1) hS.same
  have hTm_eq : ∀ x, 2 * ν < |p * x| → Tm x = Tp x ∧ deriv Tm x = deriv Tp x := fun x hx => by
    refine ⟨hS.same x hx.le, EventuallyEq.deriv_eq ?_⟩
    filter_upwards [((continuous_const.mul continuous_id).abs.continuousAt
      (x := x)).eventually_const_lt (show 2 * ν < |p * id x| by simpa using hx)] with r hr
    exact hS.same r hr.le
  have hray_eq : ∀ x, 2 * ν < |p * x| → ray Tm x = ray Tp x := fun x hx => by
    obtain ⟨h1, h2⟩ := hTm_eq x hx
    ext y
    simp only [hray, h1, h2, mem_ofPred_eq]
    constructor <;> rintro ⟨α, β, δ, hα, hβ, rfl⟩ <;> refine ⟨α, β, δ, hα, hβ, ?_⟩
    exacts [tangentPair_ext (congrArg ψ h1) rfl rfl, tangentPair_ext (congrArg ψ h1.symm) rfl rfl]
  have hray1 : ∀ T x y, y ∈ ray T x → y.1 = ψ (T x) := by
    rintro T x y ⟨α, β, δ, -, -, rfl⟩
    rfl
  have inbox : ∀ (T M : ℝ → Coords) (F : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))),
      (∀ u, M u ∈ foldCube ↔ |u| ≤ 2) →
      (∀ x ∈ Ioo (-ρ) ρ, T x ∈ foldBox z ax ay ν '' foldCube ↔ |p * x| ≤ 2 * ν) →
      (∀ x, |p * x| ≤ 2 * ν → x ∈ Ioo (-ρ) ρ →
        ray T x = upRays ψ (foldBox z ax ay ν (M (p * x / ν)))
          (dir • foldLin ax ay ν (deriv M (p * x / ν)))) →
      F = Out ∪ ⋃ s ∈ Ioo (-ρ) ρ, ray T s →
      F ∩ pairsOver Box = foldRays ψ z ax ay ν dir M := by
    intro T M F hMc hcT hrT hFd
    ext y
    simp only [hFd, foldRays, mem_inter_iff, mem_union, mem_iUnion, exists_prop, pairsOver,
      mem_ofPred_eq, hMc]
    constructor
    · rintro ⟨hy | ⟨x, hx, hy⟩, hyB⟩
      · exact absurd hyB (hOutBox y hy)
      · obtain ⟨q, hq, hqe⟩ := hyB
        rw [hray1 T x y hy] at hqe
        have h2 := (hcT x hx).1 (hFc.injective hqe ▸ hq)
        exact ⟨_, hu.2 h2, hrT x h2 hx ▸ hy⟩
    · rintro ⟨u, hu2, hy⟩
      set x := u * ν / p with hxdef
      have hpx : p * x / ν = u := by
        rw [hxdef]
        field_simp [hS.speed_ne, hν.ne']
      have h2 : |p * x| ≤ 2 * ν := hu.1 (by rw [hpx]; exact hu2)
      have hxI := (hS.box x (by linarith)).1
      refine ⟨.inr ⟨x, hxI, by rwa [hrT x h2 hxI, hpx]⟩, ?_⟩
      rw [fst_of_mem_upRays hy]
      exact mem_image_of_mem _ (mem_image_of_mem _ ((hMc u).2 hu2))
  have hPbox := inbox Tp foldCap _ (fun _ => foldCap_mem_foldCube_iff) hcP hrP hUp
  have hMbox := inbox Tm foldTurn _ (fun _ => foldTurn_mem_foldCube_iff) hcM hrM hUm
  have hdiff : Wp.frames \ pairsOver Box = Wm.frames \ pairsOver Box := by
    ext y
    rw [hUp, hUm]
    simp only [Set.mem_sdiff, mem_union, mem_iUnion, exists_prop, pairsOver, mem_ofPred_eq]
    constructor <;> rintro ⟨hy | ⟨x, hx, hy⟩, hyB⟩ <;> refine ⟨?_, hyB⟩
    · exact .inl hy
    · have h2 : 2 * ν < |p * x| := not_le.1 fun h => hyB (by
        rw [hray1 Tp x y hy]
        exact mem_image_of_mem _ ((hcP x hx).2 h))
      exact .inr ⟨x, hx, hray_eq x h2 ▸ hy⟩
    · exact .inl hy
    · have h2 : 2 * ν < |p * x| := not_le.1 fun h => hyB (by
        rw [hray1 Tm x y hy]
        exact mem_image_of_mem _ ((hcM x hx).2 h))
      exact .inr ⟨x, hx, (hray_eq x h2).symm ▸ hy⟩
  -- the framed points and vertices in the box
  have hmem : ∀ q, ψ q ∈ Box → ∃ m ∈ foldCube, foldBox z ax ay ν m = q := by
    rintro q ⟨_, ⟨m, hm, rfl⟩, he⟩
    exact ⟨m, hm, hFc.injective he⟩
  have hboxh : ∀ q, ψ q ∈ Box → |q 2 - z 2| ≤ 3 * ν := fun q hq => by
    obtain ⟨m, hm, rfl⟩ := hmem q hq
    rw [(foldBox_apply _ _ _ _ _).2.2, add_sub_cancel_left, abs_mul, abs_of_pos hν, mul_comm]
    exact mul_le_mul_of_nonneg_right (hm 2) hν.le
  have hrays : ∀ (M : ℝ → Coords) (F : Set (TangentPair ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))),
      F ∩ pairsOver Box = foldRays ψ z ax ay ν dir M → ∀ y ∈ F, y.1 ∈ Box →
      ∃ q w, y ∈ upRays ψ q w := fun M F hFb y hy hyB => by
    obtain ⟨u, -, hyu⟩ := mem_iUnion₂.1 (hFb.subset ⟨hy, hyB⟩)
    exact ⟨_, _, hyu⟩
  have hvB : Disjoint (P '' webVertices e) Box := by
    rw [Set.disjoint_left]
    rintro _ ⟨x, ⟨-, w, rfl⟩, rfl⟩ ⟨_, ⟨m, hmc, rfl⟩, he⟩
    have hB := hF.mem _ (hcube m hmc)
    obtain ⟨q, hqU, hq⟩ := (hF.subset hB).1
    have h1 : P (ψ (pushCoords (-a) (foldBox z ax ay ν m))) = P (endFrame e w).proj := by
      rw [← hq, hPψ q hqU, hFc.injective hq, pushCoords_pushCoords_neg]
      exact he
    obtain ⟨h2, h3⟩ := hF.window.only (.inr w.1) (endTime w.2)
      (by cases w.2 <;> simp [strandTimes, endTime]) (hPinj h1 ▸ hB)
    exact absurd h3 (not_lt.2 (hF.window.le_abs_offset_endTime h2.symm w.2))
  -- a turning for both
  obtain ⟨K, β, θ, Zp, Zm, hTp', hTm', hZp, hZm, hLp, hLm, hP1, hM1, hout, hcons⟩ :=
    exists_turned_boxPair (Box := Box) (h := z 2) (ν := 3 * ν) (δ := |ax|) (d := d) hψ hj hn hpp
      hTrp hfp hvp hpm hTrm hfm hvm hran (by linarith) (by linarith) (abs_pos.2 hax)
      (image_subset_range _ _) hboxh (hrays _ _ hPbox) (hrays _ _ hMbox)
      (fun q hqB hq => by
        rcases hq with ⟨y, hy, hye⟩ | hqV
        · obtain ⟨u, -, hyu⟩ :=
            mem_iUnion₂.1 (hPbox.subset ⟨hy, (by rw [hye]; exact hqB : y.1 ∈ Box)⟩)
          obtain rfl : q = foldBox z ax ay ν (foldCap u) :=
            hFc.injective (hye.symm.trans (fst_of_mem_upRays hyu))
          rw [(foldBox_apply _ _ _ _ _).1, hz, zero_add, abs_mul]
          refine le_mul_of_one_le_right (abs_nonneg _) ?_
          rw [abs_of_neg (by linarith [foldCap_zero_le u])]
          linarith [foldCap_zero_le u]
        · exact absurd hqB (Set.disjoint_left.1 hvB (hVp ▸ hqV)))
      hdiff (by rw [hVp, hVm])
      (fun y hy hyA hyB q hq => by
        rw [hUm] at hy
        rcases hy with hy | hy
        · obtain ⟨x, hx, rfl⟩ := hy
          have hxw : x.1 ∈ Sigma.fst '' webFrames c e := mem_image_of_mem _ (outerFrames_subset hx)
          obtain ⟨r, hrU, hr, hr0⟩ := (hiff x.1 (interior_subset (hK hxw))).1 hyA
          have hfar := hclear.far r ⟨hrU, hr ▸ hxw, by simpa using hr0⟩
            (hr ▸ fst_notMem_of_mem_outerFrames hF.window hx)
          have he : q = pushCoords a r := hFc.injective (hq.trans (by
            show P x.1 = _
            rw [← hr, hPψ r hrU]))
          rwa [he, (pushCoords_apply a r).2.2]
        · exfalso
          obtain ⟨x, hxI, hy⟩ := mem_iUnion₂.1 hy
          have hqT : q = Tm x := hFc.injective (hq.trans (hray1 Tm x y hy))
          have hgt : 2 * ν < |p * x| := not_le.1 fun h2 => hyB (by
            rw [hray1 Tm x y hy]
            exact mem_image_of_mem _ ((hcM x hxI).2 h2))
          have hq0 : q 0 = 0 := by
            rw [← hq] at hyA
            have := (hψ.mem_wall_iff _ (hFc.proj_mem_source q)).1 hyA
            rw [hFc.chart_proj] at this
            simpa using this
          rw [hqT, hS.same x hgt.le] at hq0
          rcases le_or_gt |p * x| (3 * ν) with h3 | h3
          · rw [(hS.box x h3).2.2.2] at hq0
            simp [foldBox, hz, hax] at hq0
            linarith [foldCap_zero_le (p * x / ν)]
          · have := hS.far x hxI h3
            rw [hq0, zero_div] at this
            linarith)
  rw [← hm hfP hvP hsP hTp' hZp, ← hm' hfM hvM hsM hTm' hZm]
  obtain ⟨ψd, ψp, ψm, f, hpair⟩ := exists_isFoldPair (Vp := Zp) (Vm := Zm) hj ho hψ hz hS.orient hν
    (decide (p < 0)) hLp hLm (hP1.trans hPbox) (hM1.trans hMbox) hout
    (by rw [hZp.2.1, hZm.2.1, hVp, hVm]) (by rw [hZm.2.1, hVm]; exact hvB)
    (by rw [hZp.2.2, hZm.2.2]; exact funext fun k => (hSp k).trans (hSm k).symm)
    (fun q hq hqd => hcons q hq (by linarith))
  exact hpair.finsum_lifts_eq hj v

end Skein.SLnCut
