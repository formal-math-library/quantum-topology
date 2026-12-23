/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.FoldPatch
import Canon.Lemmas.Skein.SLnCut.WindowMove

/-!
# Patches of a fold put into a web

A patch at a fold is given in the coordinates pushed by the parameter `a` of the fold.  Put into
the window it gives a web which is good at the parameters of its level, if this level is clear:
apart from the window it has no events and its crossings have different heights, away from that
of the fold.  Steps between patches keep the sums.

## Main definitions

* `Skein.SLnCut.pushCoords`, `Skein.SLnCut.foldPatch`: patches in the coordinates of a window.
* `Skein.SLnCut.IsFoldWindow`, `Skein.SLnCut.IsClearLevel`.

## Main results

* `Skein.SLnCut.IsFoldWindow.isSweepGood`: patches at clear levels are good.
* `Skein.SLnCut.IsSweepWindow.exists_clearLevels`: the levels near a single event are clear.
* `Skein.SLnCut.IsFoldWindow.hasSweepSum_eq_of_eqvGen`: steps keep the sums.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

/-- The push by `a = (w, ε)` in coordinates: `(x, y, h) ↦ (x + w, y, h + ε y)`. -/
def pushCoords (a : ℝ × ℝ) (q : Coords) : Coords :=
  q + (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) +
    (a.2 * q 1) • EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The coordinates of a pushed point. -/
theorem pushCoords_apply (a : ℝ × ℝ) (q : Coords) :
    pushCoords a q 0 = q 0 + a.1 ∧ pushCoords a q 1 = q 1 ∧
      pushCoords a q 2 = q 2 + a.2 * q 1 := by
  simp [pushCoords]

/-- The opposite push undoes a push. -/
theorem pushCoords_neg_pushCoords (a : ℝ × ℝ) (q : Coords) :
    pushCoords (-a) (pushCoords a q) = q := by
  ext i
  fin_cases i <;> simp [pushCoords]

/-- A push undoes the opposite push. -/
theorem pushCoords_pushCoords_neg (a : ℝ × ℝ) (q : Coords) :
    pushCoords a (pushCoords (-a) q) = q := by
  simpa using pushCoords_neg_pushCoords (-a) q

/-- A push is smooth. -/
theorem contDiff_pushCoords (a : ℝ × ℝ) : ContDiff ℝ ∞ (pushCoords a) :=
  contDiff_id.add (contDiff_const.add
    (((contDiff_const (c := a.2)).mul
      (contDiff_piLp_apply (p := 2) (i := (1 : Fin 3)))).smul contDiff_const))

/-- A pushed curve has the velocity pushed by the linear part. -/
theorem hasDerivAt_pushCoords (a : ℝ × ℝ) {Γ : ℝ → Coords} {v : Coords} {s : ℝ}
    (h : HasDerivAt Γ v s) :
    HasDerivAt (fun t => pushCoords a (Γ t)) (pushCoords (0, a.2) v) s := by
  refine (h.add ((((EuclideanSpace.proj (1 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
    s h).const_mul a.2).smul_const (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))
      |>.const_add (a.1 • EuclideanSpace.single (0 : Fin 3) (1 : ℝ)))).congr_deriv ?_
  simp [pushCoords]

/-- The pushed coordinates of an unpushed point: the height is `h + ε y`. -/
theorem levelHeight_pushCoords_neg (a : ℝ × ℝ) (q : Coords) :
    levelHeight a.2 (pushCoords (-a) q) = q 2 := by
  simp [levelHeight, pushCoords]

section Patch

variable {M : Type*} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*}
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]

/-- The framed curve with the coordinates `Γ`, `Φ` pushed by `a`. -/
def foldPatch (ψ : Coords → M) (a : ℝ × ℝ) (Γ Φ : ℝ → Coords) (s : ℝ) : TangentBundle I M :=
  coordFrame ψ (pushCoords (-a) (Γ s)) (pushCoords (0, -a.2) (Φ s))

end Patch

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}

/-- A window of the web at a fold: in the pushed coordinates its strand is `γ`, `φ`, and the set
`B` is pushed back into it. -/
structure IsFoldWindow (ψ : Coords → S × ℝ) (U : Set Coords) (Kc : Set (S × ℝ))
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (t₀ ρ R : ℝ) (N : Set (S × ℝ)) (a : ℝ × ℝ) (γ φ : ℝ → Coords) (B : Set Coords) : Prop where
  /-- The window. -/
  window : IsStrandWindow c e κ t₀ ρ N
  /-- The radius of the changes is positive. -/
  radius_pos : 0 < R
  /-- It is less than that of the window. -/
  lt : R < ρ
  /-- The set is in the window of the sweep. -/
  subset : N ⊆ ψ '' U ∩ interior Kc
  /-- The strand is in the window of the sweep. -/
  mem_window : ∀ s ∈ Ioo (-ρ) ρ, (strandCurve c e κ (t₀ + s)).proj ∈ ψ '' U
  /-- The strand in pushed coordinates. -/
  eq : ∀ s ∈ Ioo (-ρ) ρ, strandCurve c e κ (t₀ + s) = foldPatch ψ a γ φ s
  /-- The set of changes. -/
  mem : ∀ x ∈ B, ψ (pushCoords (-a) x) ∈ N

/-- The level `x = -(w + v)` is clear of the fold at the height `z 2`: all its events are in `N`,
its crossings outside `N` are at least `d` away from this height, and the heights at `ε` of all
crossings are different. -/
structure IsClearLevel (ψ : Coords → S × ℝ) (U : Set Coords)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (N : Set (S × ℝ)) (a : ℝ × ℝ) (z : Coords) (d v : ℝ) : Prop where
  /-- The events are in the window. -/
  events : ∀ r ∈ sweepEvents ψ U |a.1 + v| c e, r 0 + (a.1 + v) = 0 → ψ r ∈ N
  /-- The other crossings are away in height. -/
  far : ∀ r ∈ levelPoints ψ U (webFrames c e) (a.1 + v), ψ r ∉ N →
    d ≤ |levelHeight a.2 r - z 2|
  /-- The heights are different. -/
  heights : InjOn (levelHeight a.2) (levelPoints ψ U (webFrames c e) (a.1 + v))

variable [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)} {κ : Fin nC ⊕ Fin nE}
  {t₀ ρ R d : ℝ} {N : Set (S × ℝ)} {a : ℝ × ℝ} {γ φ Γ Φ : ℝ → Coords} {B : Set Coords}
  {z : Coords}

namespace IsFoldWindow

variable (hw : IsSweepWindow o A ch ψ χ U Kc)
  (hF : IsFoldWindow ψ U Kc c e κ t₀ ρ R N a γ φ B)
include hw hF

omit [T2Space S] in
/-- The patch of a curve. -/
theorem isStrandPatch (h : IsFoldCurve γ φ ρ R B Γ Φ) :
    IsStrandPatch c e κ t₀ ρ R N (foldPatch ψ a Γ Φ) := by
  have hd : ∀ s ∈ Ioo (-ρ) ρ, HasDerivAt Γ (deriv Γ s) s := fun s hs =>
    ((h.contDiffOn.differentiableOn (by simp)).differentiableAt
      (isOpen_Ioo.mem_nhds hs)).hasDerivAt
  refine ⟨hF.lt, isFramedCurve_coordFrame hw.isWallChart isOpen_Ioo
    ((contDiff_pushCoords _).comp_contDiffOn h.contDiffOn)
    ((contDiff_pushCoords _).continuous.comp_continuousOn h.continuousOn) fun s hs => ?_,
    fun s hs hsρ => ?_, fun s hs => hF.mem _ (h.mem s hs), ?_⟩
  · rw [show deriv (fun t => pushCoords (-a) (Γ t)) s = pushCoords (0, -a.2) (deriv Γ s) from
      (hasDerivAt_pushCoords (-a) (hd s hs)).deriv]
    refine LinearIndependent.pair_iff.2 fun x y hxy => ?_
    have h0 := congrArg (fun w : Coords => w 0) hxy
    have h1 := congrArg (fun w : Coords => w 1) hxy
    have h2 := congrArg (fun w : Coords => w 2) hxy
    simp [pushCoords] at h0 h1 h2
    refine LinearIndependent.pair_iff.1 (h.indep s hs) x y ?_
    ext i
    fin_cases i
    · simpa using h0
    · simpa using h1
    · simp
      linear_combination h2 + a.2 * h1
  · obtain ⟨h1, h2⟩ := h.eq_of_le s (abs_lt.1 hsρ) hs
    rw [hF.eq s (abs_lt.1 hsρ), foldPatch, foldPatch, h1, h2]
  · intro s hs s' hs' hss
    refine h.injOn hs hs' ?_
    have := congrArg (pushCoords a) (hw.isWallChart.isFibreChart.injective hss)
    rwa [pushCoords_pushCoords_neg, pushCoords_pushCoords_neg] at this

omit [T2Space S] in
/-- A crossing time of a patch gives a point of the window of the sweep. -/
theorem mem_window_patch (h : IsFoldCurve γ φ ρ R B Γ Φ) {s : ℝ} (hs : s ∈ Ioo (-ρ) ρ) :
    pushCoords (-a) (Γ s) ∈ U := by
  have hinj := hw.isWallChart.isFibreChart.injective
  by_cases hsR : |s| < R
  · obtain ⟨q, hq, hqs⟩ := (hF.subset (hF.mem _ (h.mem s hsR))).1
    rwa [← hinj hqs]
  · obtain ⟨q, hq, hqs⟩ := hF.mem_window s hs
    rw [hF.eq s hs] at hqs
    rw [(h.eq_of_le s hs (not_lt.1 hsR)).1]
    exact (hinj hqs : q = pushCoords (-a) (γ s)) ▸ hq

omit [T2Space S] in
/-- **Patches at clear levels are good.** -/
theorem isSweepGood (hp : IsWebParam n c e) (hK : Sigma.fst '' webFrames c e ⊆ interior Kc)
    {x : FoldData} (hx : IsFoldPatch γ φ ρ R B z d x)
    (hclear : IsClearLevel ψ U c e N a z d x.1)
    (hiff : ∀ p ∈ Kc, (wallPush ψ χ (a.1 + x.1, a.2) p).1 ∈ A ↔
      ∃ q ∈ U, ψ q = p ∧ q 0 + (a.1 + x.1) = 0) :
    IsSweepGood n A ψ χ Kc {(a.1 + x.1, a.2)}
      (spliceCircles c κ t₀ R (foldPatch ψ a x.2.1 x.2.2))
      (spliceEdges e κ t₀ R (foldPatch ψ a x.2.1 x.2.2)) := by
  obtain ⟨v, Γ, Φ⟩ := x
  obtain ⟨hcur, hcr, -⟩ := hx
  dsimp only at hcur hcr hclear hiff ⊢
  have hFc := hw.isWallChart.isFibreChart
  have hG := hF.isStrandPatch hw hcur
  set G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := foldPatch ψ a Γ Φ
  set c' := spliceCircles c κ t₀ R G
  set e' := spliceEdges e κ t₀ R G
  have hold : ∀ κ' : Fin nC ⊕ Fin nE, ∀ t ∈ strandTimes κ',
      (strandCurve c e κ' t).proj ∈ Sigma.fst '' webFrames c e := by
    rintro (i | j) t ht
    exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩),
      mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩)]
  -- a point of the new web is on the patch or is an old point outside the set
  have hcases : ∀ κ', ∀ t ∈ strandTimes κ',
      (∃ b, t - b ∈ Ioo (-ρ) ρ ∧ strandCurve c' e' κ' =ᶠ[𝓝 t] fun r => G (r - b)) ∨
      ((strandCurve c e κ' t).proj ∉ N ∧
        strandCurve c' e' κ' =ᶠ[𝓝 t] strandCurve c e κ') := by
    intro κ' t ht
    rcases hG.splice_cases hF.window hp κ' t with ⟨b, -, hb, -, heq⟩ | ⟨hne, heq⟩
    · exact .inl ⟨b, hb, heq⟩
    · exact .inr ⟨fun hN => by
        obtain ⟨h1, h2⟩ := hF.window.only κ' t ht hN
        exact absurd h2 (not_lt.2 (hne h1)), heq⟩
  have hlev : ∀ {r : Coords} {s : ℝ}, ψ r = (G s).proj → r 0 + (a.1 + v) = 0 →
      r = pushCoords (-a) (Γ s) ∧ Γ s 0 + v = 0 ∧ levelHeight a.2 r = Γ s 2 := by
    intro r s hrs h0
    obtain rfl := hFc.injective hrs
    refine ⟨rfl, ?_, levelHeight_pushCoords_neg a _⟩
    rw [(pushCoords_apply (-a) (Γ s)).1] at h0
    simp at h0
    linarith
  have hK' : Sigma.fst '' webFrames c' e' ⊆ interior Kc := by
    have key : ∀ κ', ∀ t ∈ strandTimes κ', (strandCurve c' e' κ' t).proj ∈ interior Kc := by
      intro κ' t ht
      rcases hcases κ' t ht with ⟨b, hb, heq⟩ | ⟨-, heq⟩
      · rw [show _ = G (t - b) from heq.self_of_nhds]
        rcases lt_or_ge |t - b| R with hs | hs
        · exact (hF.subset (hG.mem _ hs)).2
        · rw [hG.eq_of_le _ hs (abs_lt.2 hb)]
          exact hK (hold κ _ (hF.window.mem_times (abs_lt.2 hb)).1)
      · rw [heq.self_of_nhds]
        exact hK (hold κ' t ht)
    intro p hp'
    rcases mem_fst_webFrames_iff.1 hp' with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
    exacts [key (.inl i) t (mem_univ t), key (.inr j) t ht]
  refine hw.isSweepGood_of_notMem_sweepEvents hiff (hG.isWebParam hF.window hp) hK' le_rfl ?_ ?_
  · -- no events
    have key : ∀ κ', ∀ t ∈ strandTimes κ', ∀ r : Coords, r ∈ U → r 0 + (a.1 + v) = 0 →
        (strandCurve c' e' κ' t).proj = ψ r → deriv (coordX ψ (strandCurve c' e' κ')) t = 0 →
        (strandCurve c e κ' t).proj = ψ r ∧ (strandCurve c e κ' t).proj ∉ N ∧
          deriv (coordX ψ (strandCurve c e κ')) t = 0 := by
      intro κ' t ht r _ h0 hr hd0
      rcases hcases κ' t ht with ⟨b, hb, heq⟩ | ⟨hN, heq⟩
      · exfalso
        rw [show _ = G (t - b) from heq.self_of_nhds] at hr
        obtain ⟨-, hΓ0, -⟩ := hlev hr.symm h0
        have h1 : coordX ψ (strandCurve c' e' κ') =ᶠ[𝓝 t] fun r => Γ (r - b) 0 + (-a).1 := by
          filter_upwards [heq] with x hx
          rw [coordX, hx, ← (pushCoords_apply (-a) (Γ (x - b))).1]
          exact congrArg (fun v : Coords => v 0) (hFc.fibreInv_apply _)
        have h2 : HasDerivAt (fun r => Γ (r - b) 0 + (-a).1) (deriv Γ (t - b) 0) t :=
          (((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (t - b)
            ((hcur.contDiffOn.differentiableOn (by simp)).differentiableAt
              (isOpen_Ioo.mem_nhds hb)).hasDerivAt).comp_sub_const t b).add_const _
        rw [h1.deriv_eq, h2.deriv] at hd0
        exact hcr.transverse _ hb hΓ0 hd0
      · refine ⟨heq.self_of_nhds ▸ hr, hN, hd0 ▸ EventuallyEq.deriv_eq ?_⟩
        filter_upwards [heq] with x hx
        rw [coordX, coordX, hx]
    rintro r ⟨hrU, hrd, hr⟩ h0
    rcases hr with ⟨i, t, hrt, hd0⟩ | ⟨j, t, ht, hrt, hd0⟩ | ⟨y, hy⟩
    · obtain ⟨h1, h2, h3⟩ := key (.inl i) t (mem_univ t) r hrU h0 hrt hd0
      exact h2 (h1 ▸ hclear.events r ⟨hrU, hrd, .inl ⟨i, t, h1, h3⟩⟩ h0)
    · obtain ⟨h1, h2, h3⟩ := key (.inr j) t (Ioo_subset_Icc_self ht) r hrU h0 hrt hd0
      exact h2 (h1 ▸ hclear.events r ⟨hrU, hrd, .inr (.inl ⟨j, t, ht, h1, h3⟩)⟩ h0)
    · rw [endFrame, show e' y.1 (endTime y.2) = e y.1 (endTime y.2) from
        (hG.endFrame_splice hF.window y).self_of_nhds] at hy
      have hN := hclear.events r ⟨hrU, hrd, .inr (.inr ⟨y, hy⟩)⟩ h0
      obtain ⟨h1, h2⟩ := hF.window.only (.inr y.1) (endTime y.2)
        (by cases y.2 <;> simp [strandTimes, endTime]) (hy ▸ hN)
      exact absurd h2 (not_lt.2 (hF.window.le_abs_offset_endTime h1.symm y.2))
  · -- the heights
    have key : ∀ r ∈ levelPoints ψ U (webFrames c' e') (a.1 + v),
        (∃ s ∈ Ioo (-ρ) ρ, r = pushCoords (-a) (Γ s) ∧ Γ s 0 + v = 0 ∧
          levelHeight a.2 r = Γ s 2) ∨
        (r ∈ levelPoints ψ U (webFrames c e) (a.1 + v) ∧ ψ r ∉ N) := by
      rintro r ⟨hrU, hrW, h0⟩
      have key' : ∀ κ', ∀ t ∈ strandTimes κ', (strandCurve c' e' κ' t).proj = ψ r →
          (∃ s ∈ Ioo (-ρ) ρ, r = pushCoords (-a) (Γ s) ∧ Γ s 0 + v = 0 ∧
            levelHeight a.2 r = Γ s 2) ∨
          (r ∈ levelPoints ψ U (webFrames c e) (a.1 + v) ∧ ψ r ∉ N) := by
        intro κ' t ht hr
        rcases hcases κ' t ht with ⟨b, hb, heq⟩ | ⟨hN, heq⟩
        · rw [show _ = G (t - b) from heq.self_of_nhds] at hr
          exact .inl ⟨_, hb, hlev hr.symm h0⟩
        · rw [heq.self_of_nhds] at hr
          exact .inr ⟨⟨hrU, hr ▸ hold κ' t ht, h0⟩, hr ▸ hN⟩
      rcases mem_fst_webFrames_iff.1 hrW with ⟨i, t, ht⟩ | ⟨j, t, ht, htr⟩
      exacts [key' (.inl i) t (mem_univ t) ht, key' (.inr j) t ht htr]
    intro r hr r' hr' he
    rcases key r hr with ⟨s, hs, rfl, h1, h2⟩ | ⟨h1, h2⟩ <;>
      rcases key r' hr' with ⟨s', hs', rfl, h1', h2'⟩ | ⟨h1', h2'⟩
    · rw [hcr.heights s hs s' hs' h1 h1' (h2.symm.trans (he.trans h2'))]
    · exact absurd (hclear.far r' h1' h2')
        (not_le.2 (by rw [← he, h2]; exact hcr.near s hs h1))
    · exact absurd (hclear.far r h1 h2)
        (not_le.2 (by rw [he, h2']; exact hcr.near s' hs' h1'))
    · exact hclear.heights h1 h1' he

end IsFoldWindow

/-- **Clear levels.**  Near an event which is alone on its level and at a height different from
those of the crossings of the level, the levels are clear of it. -/
theorem IsSweepWindow.exists_clearLevels {n : ℕ} (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hp : IsWebParam n c e) (hK : Sigma.fst '' webFrames c e ⊆ interior Kc) {δ η₀ ε : ℝ}
    (hg : IsSweepGeneric ψ U δ c e) {q : Coords} (hq : q ∈ sweepEvents ψ U δ c e)
    (hmem : ψ q ∈ Sigma.fst '' webFrames c e) (hη₀ : 0 < η₀)
    (hiff : ∀ η : ℝ, |η| < η₀ → ∀ p ∈ Kc, (wallPush ψ χ (-q 0 + η, ε) p).1 ∈ A ↔
      ∃ r ∈ U, ψ r = p ∧ r 0 + (-q 0 + η) = 0)
    (hd : ∀ η : ℝ, |η| < η₀ →
      ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
        ⇑Φ = wallPush ψ χ (-q 0 + η, ε) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hinj : InjOn (levelHeight ε) (levelPoints ψ U (webFrames c e) (-q 0)))
    (hgood : ∀ η : ℝ, η ≠ 0 → |η| < η₀ → IsSweepGood n A ψ χ Kc {(-q 0 + η, ε)} c e)
    (hN : IsOpen N) (hqN : ψ q ∈ N) :
    ∃ d > 0, d ≤ η₀ ∧ ∀ v, |v| < d →
      IsClearLevel ψ U c e N (-q 0, ε) (pushCoords (-q 0, ε) q) d v := by
  set z2 := levelHeight ε q with hz2
  have hz : pushCoords (-q 0, ε) q 2 = z2 := by simp [hz2, pushCoords, levelHeight]
  set C := (Sigma.fst '' webFrames c e) \ N
  have hC : _root_.IsCompact C := (isCompact_fst_webFrames hp).diff hN
  obtain ⟨P, hPdef⟩ : ∃ P : ℝ → S × ℝ → S × ℝ, ∀ v, P v = wallPush ψ χ (-q 0 + v, ε) :=
    ⟨_, fun _ => rfl⟩
  have hmap : Continuous fun z : ℝ × S × ℝ => (((-q 0 + z.1, ε) : ℝ × ℝ), z.2) := by fun_prop
  have hP' := hw.continuous_wallPush.comp hmap
  simp only [Function.comp_def] at hP'
  have hP : Continuous fun z : ℝ × S × ℝ => P z.1 z.2 := by
    simp only [hPdef]
    exact hP'
  have hP0 : Continuous fun x : S × ℝ => P 0 x := hP.comp (Continuous.prodMk_right 0)
  set D := (fun x => (P 0 x).2) '' (C ∩ {x | (P 0 x).1 ∈ A})
  have hD : IsClosed D := ((hC.inter_right (hw.isClosed_wall.preimage
    (continuous_fst.comp hP0))).image (continuous_snd.comp hP0)).isClosed
  have hzD : z2 ∉ D := by
    rintro ⟨x, ⟨hx, hxA⟩, hx2⟩
    simp only [mem_ofPred_eq, hPdef] at hxA hx2
    obtain ⟨r, hrU, rfl, hr0⟩ :=
      (hiff 0 (by simpa using hη₀) x (interior_subset (hK hx.1))).1 hxA
    rw [hw.wallPush_apply _ hrU, hw.isWallChart.height] at hx2
    simp at hx2
    rw [add_zero] at hr0
    obtain rfl : r = q := hinj ⟨hrU, hx.1, hr0⟩ ⟨hq.1, hmem, by ring⟩
      (by simpa [levelHeight, hz2] using hx2)
    exact hx.2 hqN
  obtain ⟨d₁, hd₁, hball⟩ := Metric.mem_nhds_iff.1 (hD.isOpen_compl.mem_nhds hzD)
  have hev : ∀ᶠ v in 𝓝 (0 : ℝ), ∀ x ∈ C, (P v x).1 ∈ A → d₁ / 2 < |(P v x).2 - z2| := by
    refine hC.eventually_forall_of_forall_eventually fun x hx => ?_
    by_cases hA : (P 0 x).1 ∈ A
    · have hfar : d₁ / 2 < |(P 0 x).2 - z2| := by
        by_contra hle
        exact hball (show (P 0 x).2 ∈ Metric.ball z2 d₁ by
          rw [Metric.mem_ball, Real.dist_eq]; linarith) ⟨x, ⟨hx, hA⟩, rfl⟩
      filter_upwards [(((continuous_snd.comp hP).sub continuous_const).abs.continuousAt
        (x := ((0 : ℝ), x))).eventually_const_lt hfar] with y hy _
      exact hy
    · filter_upwards [((continuous_fst.comp hP).continuousAt (x := ((0 : ℝ), x))).preimage_mem_nhds
        (hw.isClosed_wall.isOpen_compl.mem_nhds hA)] with y hy hyA
      exact absurd hyA hy
  obtain ⟨d₂, hd₂, hball₂⟩ := Metric.eventually_nhds_iff.1 hev
  refine ⟨min η₀ (min (d₁ / 2) d₂), lt_min hη₀ (lt_min (half_pos hd₁) hd₂), min_le_left _ _,
    fun v hv => ?_⟩
  obtain ⟨hv₀, -, hv₂⟩ : |v| < η₀ ∧ |v| < d₁ / 2 ∧ |v| < d₂ := by
    rw [lt_min_iff, lt_min_iff] at hv
    exact hv
  refine ⟨fun r hr h0 => ?_, fun r hr hrN => ?_, ?_⟩
  · rcases eq_or_ne v 0 with rfl | hne
    · have hr0 : r 0 = q 0 := by simp at h0; linarith
      rw [hg.levels r ⟨hr.1, by rw [hr0]; exact hq.2.1, hr.2.2⟩ q hq hr0]
      exact hqN
    · exact absurd h0 (hw.notMem_sweepEvents_of_isSweepGood (hd v hv₀) (hiff v hv₀)
        (hgood v hne hv₀) r hr)
  · have hA : (P v (ψ r)).1 ∈ A := by
      rw [hPdef]
      exact (hiff v hv₀ _ (interior_subset (hK hr.2.1))).2 ⟨r, hr.1, rfl, hr.2.2⟩
    have h := hball₂ (show dist v 0 < d₂ by rwa [Real.dist_eq, sub_zero]) _ ⟨hr.2.1, hrN⟩ hA
    rw [hPdef, hw.wallPush_apply _ hr.1, hw.isWallChart.height] at h
    rw [hz]
    refine (((min_le_right _ _).trans (min_le_left _ _)).trans h.le).trans_eq ?_
    simp [levelHeight]
  · rcases eq_or_ne v 0 with rfl | hne
    · simpa using hinj
    · exact hw.injOn_levelHeight (hiff v hv₀) (hgood v hne hv₀)

section Sum

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {pr : S₀ → S} {M : Type*} [AddCommMonoid M]
  {f : FramedWeb (𝓡∂ 2) S₀ n → M}

/-- The web with the patch `x` put into the window has the drawing `x`. -/
def HasPatchDrawing (ψ : Coords → S × ℝ)
    (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (κ : Fin nC ⊕ Fin nE)
    (t₀ R : ℝ) (a : ℝ × ℝ) (x : FoldData) (s : Fin nE → Bool → Fin n)
    (W : FramedWeb (𝓡∂ 2) S n) : Prop :=
  W.frames = webFrames (spliceCircles c κ t₀ R (foldPatch ψ a x.2.1 x.2.2))
      (spliceEdges e κ t₀ R (foldPatch ψ a x.2.1 x.2.2)) ∧
    W.vertices = webVertices (spliceEdges e κ t₀ R (foldPatch ψ a x.2.1 x.2.2)) ∧
    W.states = webStates (spliceEdges e κ t₀ R (foldPatch ψ a x.2.1 x.2.2)) s

namespace IsFoldWindow

variable (hw : IsSweepWindow o A ch ψ χ U Kc)
  (hF : IsFoldWindow ψ U Kc c e κ t₀ ρ R N a γ φ B) (hp : IsWebParam n c e)
  (hK : Sigma.fst '' webFrames c e ⊆ interior Kc)
  (hclear : ∀ v, |v| < d → IsClearLevel ψ U c e N a z d v)
  (hiff : ∀ v, |v| < d → ∀ p ∈ Kc,
    (wallPush ψ χ (a.1 + v, a.2) p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + (a.1 + v) = 0)
  (hd : ∀ v, |v| < d → ∃ Ψ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
    ⇑Ψ = wallPush ψ χ (a.1 + v, a.2) ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Ψ x = x)
  (hj : IsCutMap pr A) (hn : 2 ≤ n)
  (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
  (htwist : IsTwistInvariant pr A ψ f)
include hw hF hp hK hclear hiff hd hj hn hfun htwist

/-- A patch has a web and a sum. -/
theorem exists_hasSweepSum {x : FoldData} (hx : IsFoldPatch γ φ ρ R B z d x)
    (s : Fin nE → Bool → Fin n) :
    ∃ W : FramedWeb (𝓡∂ 2) S n, HasPatchDrawing ψ c e κ t₀ R a x s W ∧
      ∃ m, HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m := by
  have hg := hF.isSweepGood hw hp hK hx (hclear _ hx.level) (hiff _ hx.level)
  let W : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, _, _, s, hg.1, rfl, rfl, rfl⟩
  exact ⟨W, ⟨rfl, rfl, rfl⟩, (hw.existsUnique_hasSweepSum hj hn hfun htwist (hd _ hx.level)
    (W := W) hg.1 rfl rfl rfl (hg.2.1.trans interior_subset) (hg.2.2 _ rfl)).exists⟩

/-- A patch has one sum. -/
theorem hasSweepSum_eq_of_eq {x : FoldData} (hx : IsFoldPatch γ φ ρ R B z d x)
    {s : Fin nE → Bool → Fin n} {W W' : FramedWeb (𝓡∂ 2) S n}
    (hW : HasPatchDrawing ψ c e κ t₀ R a x s W) (hW' : HasPatchDrawing ψ c e κ t₀ R a x s W')
    {m m' : M} (hm : HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m)
    (hm' : HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W' m') : m = m' := by
  obtain rfl : W = W' := FramedWeb.ext (hW.1.trans hW'.1.symm) (hW.2.1.trans hW'.2.1.symm)
    (hW.2.2.trans hW'.2.2.symm)
  have hg := hF.isSweepGood hw hp hK hx (hclear _ hx.level) (hiff _ hx.level)
  exact (hw.existsUnique_hasSweepSum hj hn hfun htwist (hd _ hx.level) (W := W) hg.1 hW.1 hW.2.1
    hW.2.2 (hW.1 ▸ hg.2.1.trans interior_subset) (hg.2.2 _ rfl)).unique hm hm'

/-- **A step keeps the sums.** -/
theorem hasSweepSum_eq_of_foldStep {x y : FoldData} (h : FoldStep γ φ ρ R B z d x y)
    {s : Fin nE → Bool → Fin n} {W W' : FramedWeb (𝓡∂ 2) S n}
    (hW : HasPatchDrawing ψ c e κ t₀ R a x s W) (hW' : HasPatchDrawing ψ c e κ t₀ R a y s W')
    {m m' : M} (hm : HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m)
    (hm' : HasSweepSum pr A ψ χ f (a.1 + y.1, a.2) W' m') : m = m' := by
  have hFc := hw.isWallChart.isFibreChart
  set σ : ℝ → ℝ := Real.smoothTransition
  have hσ : ∀ u, σ u ∈ Icc (0 : ℝ) 1 := fun u =>
    ⟨Real.smoothTransition.nonneg u, Real.smoothTransition.le_one u⟩
  set X : ℝ → FoldData := fun u => (1 - σ u) • x + σ u • y with hX
  have hxy : ∀ u, IsFoldPatch γ φ ρ R B z d (X u) := fun u => h _ (hσ u)
  set G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun p =>
    foldPatch ψ a (X p.1).2.1 (X p.1).2.2 p.2
  have hsm : ContDiffOn ℝ ∞ (fun p : ℝ × ℝ => pushCoords (-a) ((X p.1).2.1 p.2))
      (univ ×ˢ Ioo (-ρ) ρ) := by
    refine (contDiff_pushCoords _).comp_contDiffOn ?_
    have h1 : ContDiff ℝ ∞ fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.contDiff.comp contDiff_fst
    exact (((contDiff_const.sub h1).contDiffOn).smul
      (h.left.curve.contDiffOn.comp contDiff_snd.contDiffOn fun p hp => hp.2)).add
      (h1.contDiffOn.smul (h.right.curve.contDiffOn.comp contDiff_snd.contDiffOn fun p hp => hp.2))
  have hcont : ContinuousOn (fun p : ℝ × ℝ => pushCoords (0, -a.2) ((X p.1).2.2 p.2))
      (univ ×ˢ Ioo (-ρ) ρ) := by
    refine (contDiff_pushCoords _).continuous.comp_continuousOn ?_
    have h1 : Continuous fun p : ℝ × ℝ => σ p.1 :=
      Real.smoothTransition.continuous.comp continuous_fst
    exact (((continuous_const.sub h1).continuousOn).smul
      (h.left.curve.continuousOn.comp continuousOn_snd fun p hp => hp.2)).add
      (h1.continuousOn.smul (h.right.curve.continuousOn.comp continuousOn_snd fun p hp => hp.2))
  have hpatch : ∀ u, IsStrandPatch c e κ t₀ ρ R N fun r => G (u, r) := fun u =>
    hF.isStrandPatch hw (hxy u).curve
  have hfam := contMDiffOn_spliceCurve hp hF.window hpatch
    (hFc.contMDiff.comp_contMDiffOn hsm.contMDiffOn)
    (continuousOn_coordFrame hFc hsm.continuousOn hcont)
  have e0 : X 0 = x := by simp [hX, σ, Real.smoothTransition.zero]
  have e1 : X 1 = y := by simp [hX, σ, Real.smoothTransition.one]
  refine hw.hasSweepSum_eq_of_family hj hn hfun htwist
    (C := fun u => spliceCircles c κ t₀ R fun r => G (u, r))
    (D := fun u => spliceEdges e κ t₀ R fun r => G (u, r)) (fun i => ?_) (fun j => hfam (.inr j))
    (b := fun u => (a.1 + (X u).1, a.2)) ?_ (fun u _ => hd _ (hxy u).level)
    (fun u _ => hF.isSweepGood hw hp hK (hxy u) (hclear _ (hxy u).level) (hiff _ (hxy u).level))
    (W := W) (W' := W') (s := s) ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_
  · have h1 := hfam (.inl i)
    simp only [strandTimes, Sum.elim_inl, univ_prod_univ, contMDiffOn_univ,
      continuousOn_univ] at h1
    exact h1
  · have h1 : ContDiff ℝ ∞ fun u => (1 - σ u) * x.1 + σ u * y.1 :=
      ((contDiff_const.sub Real.smoothTransition.contDiff).mul contDiff_const).add
        (Real.smoothTransition.contDiff.mul contDiff_const)
    exact (contDiff_const.add h1).prodMk contDiff_const
  all_goals simp only [G, e0, e1]
  exacts [hW.1, hW.2.1, hW.2.2, hW'.1, hW'.2.1, hW'.2.2, hm, hm']

/-- **Chains of steps keep the sums.** -/
theorem hasSweepSum_eq_of_eqvGen {x y : FoldData}
    (h : Relation.EqvGen (FoldStep γ φ ρ R B z d) x y) :
    (IsFoldPatch γ φ ρ R B z d x ↔ IsFoldPatch γ φ ρ R B z d y) ∧
      (IsFoldPatch γ φ ρ R B z d x → ∀ (s : Fin nE → Bool → Fin n) (W W' : FramedWeb (𝓡∂ 2) S n),
        HasPatchDrawing ψ c e κ t₀ R a x s W → HasPatchDrawing ψ c e κ t₀ R a y s W' →
        ∀ m m' : M, HasSweepSum pr A ψ χ f (a.1 + x.1, a.2) W m →
          HasSweepSum pr A ψ χ f (a.1 + y.1, a.2) W' m' → m = m') := by
  induction h with
  | rel x y hxy =>
    exact ⟨iff_of_true hxy.left hxy.right, fun _ s W W' hW hW' m m' hm hm' =>
      hF.hasSweepSum_eq_of_foldStep hw hp hK hclear hiff hd hj hn hfun htwist hxy hW hW' hm hm'⟩
  | refl x =>
    exact ⟨Iff.rfl, fun hx s W W' hW hW' m m' hm hm' =>
      hF.hasSweepSum_eq_of_eq hw hp hK hclear hiff hd hj hn hfun htwist hx hW hW' hm hm'⟩
  | symm x y _ ih =>
    exact ⟨ih.1.symm, fun hy s W W' hW hW' m m' hm hm' =>
      (ih.2 (ih.1.2 hy) s W' W hW' hW m' m hm' hm).symm⟩
  | trans x y z' _ _ ih ih' =>
    refine ⟨ih.1.trans ih'.1, fun hx s W W' hW hW' m m' hm hm' => ?_⟩
    obtain ⟨V, hV, k, hk⟩ :=
      hF.exists_hasSweepSum hw hp hK hclear hiff hd hj hn hfun htwist (ih.1.1 hx) s
    exact (ih.2 hx s W V hW hV m k hm hk).trans (ih'.2 (ih.1.1 hx) s V W' hV hW' k m' hk hm')

end IsFoldWindow

end Sum

end Skein.SLnCut
