import Canon.Lemmas.Skein.SLnCut.CoordFrame
import Canon.Lemmas.Skein.SLnCut.StraightenPath
import Canon.Lemmas.Skein.SLnCut.StraightPatch
import Canon.Lemmas.Skein.SLnCut.SweepAgree

/-!
# Straight crossings of a level

Inside a window a web is moved near the crossings of one level `x = -w` without events, keeping
the crossings and creating no others on the level, until near each crossing it is a straight
horizontal segment across the level with upward framing.  The parameters `(w, ε)` at which the
heights of the crossings differ stay good, so their sums are kept.

## Main definitions

* `Skein.SLnCut.IsStraightCrossing`: straight across the level with upward framing.
* `Skein.SLnCut.IsLevelWeb`: a web without events on a level, with given crossings.

## Main results

* `Skein.SLnCut.IsStrandPatch.splice_cases`: the changed drawing near a time.
* `Skein.SLnCut.IsSweepWindow.exists_straightCrossings`: all crossings of a level made straight.
* `Skein.SLnCut.IsSweepWindow.exists_hasSweepSum_of_chain`: steps keep the sums.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle Relation

universe u

noncomputable section

namespace Skein.SLnCut

open Fibred KRel

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {n nC nE : ℕ}

/-- Near the time `t` the framed curve is a straight horizontal segment across the levels of the
chart `ψ`, at constant speed, with the height axis as framing. -/
def IsStraightCrossing (ψ : Coords → S × ℝ)
    (F : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) (t : ℝ) : Prop :=
  ∃ k : ℝ, k ≠ 0 ∧ ∀ᶠ s in 𝓝 0, F (t + s) = coordFrame ψ
    (fibreInv ψ (F t).proj + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
    (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))

/-- The web lies in the interior of `K` and has no events on the level `x = -w`, on which its
crossings are the points `L`. -/
structure IsLevelWeb (n : ℕ) (ψ : Coords → S × ℝ) (U : Set Coords) (K : Set (S × ℝ)) (w : ℝ)
    (L : Set Coords) (c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- It is a web. -/
  isWebParam : IsWebParam n c e
  /-- It lies in the interior. -/
  subset : Sigma.fst '' webFrames c e ⊆ interior K
  /-- The level has no events. -/
  noEvents : ∀ q ∈ sweepEvents ψ U |w| c e, q 0 + w ≠ 0
  /-- The crossings. -/
  levelPoints_eq : levelPoints ψ U (webFrames c e) w = L

variable [T2Space S] {o : Manifold.Orientation (𝓡∂ 2) S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {w : ℝ} {L : Set Coords}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- A point of a web on a level which is no event is a crossing with nonzero velocity across the
level. -/
theorem exists_time_of_notMem_sweepEvents {r : Coords} {δ : ℝ}
    (hr : r ∈ levelPoints ψ U (webFrames c e) w) (hd : |r 0| ≤ δ)
    (he : r ∉ sweepEvents ψ U δ c e) :
    ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
      (strandCurve c e κ t).proj = ψ r ∧ deriv (coordX ψ (strandCurve c e κ)) t ≠ 0 := by
  obtain ⟨hrU, hrW, -⟩ := hr
  rcases mem_fst_webFrames_iff.1 hrW with ⟨i, t, ht⟩ | ⟨j, t, ht, hjt⟩
  · exact ⟨Sum.inl i, t, fun j h => absurd h Sum.inl_ne_inr, ht,
      fun h0 => he ⟨hrU, hd, .inl ⟨i, t, ht, h0⟩⟩⟩
  · have hin : t ∈ Ioo (0 : ℝ) 1 := by
      by_contra hcon
      obtain ⟨b, rfl⟩ : ∃ b, t = endTime b := by
        rcases eq_or_lt_of_le ht.1 with h0 | h0
        · exact ⟨false, h0.symm⟩
        · exact ⟨true, le_antisymm ht.2 (not_lt.1 fun h1 => hcon ⟨h0, h1⟩)⟩
      exact he ⟨hrU, hd, .inr (.inr ⟨(j, b), hjt⟩)⟩
    exact ⟨Sum.inr j, t, fun j' _ => hin, hjt,
      fun h0 => he ⟨hrU, hd, .inr (.inl ⟨j, t, hin, hjt, h0⟩)⟩⟩

omit [T2Space S] in
/-- A point of a level without events is a crossing with nonzero velocity across the level. -/
theorem IsLevelWeb.exists_time (h : IsLevelWeb n ψ U Kc w L c e) {r : Coords} (hr : r ∈ L) :
    ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
      (strandCurve c e κ t).proj = ψ r ∧ deriv (coordX ψ (strandCurve c e κ)) t ≠ 0 := by
  rw [← h.levelPoints_eq] at hr
  exact exists_time_of_notMem_sweepEvents hr
    (le_of_eq (by rw [show r 0 = -w by linarith [hr.2.2], abs_neg])) fun he =>
      h.noEvents r he hr.2.2

omit [T2Space S] in
/-- On a level with finitely many crossings the sums of changed webs are compared at the
parameters with different heights. -/
theorem IsLevelWeb.isSweepGood (h : IsLevelWeb n ψ U Kc w L c e)
    (hw : IsSweepWindow o A ch ψ χ U Kc) {ε : ℝ}
    (hiff : ∀ p ∈ Kc, (wallPush ψ χ (w, ε) p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + w = 0)
    (hinj : InjOn (levelHeight ε) L) : IsSweepGood n A ψ χ Kc {(w, ε)} c e :=
  hw.isSweepGood_of_notMem_sweepEvents hiff h.isWebParam h.subset le_rfl h.noEvents
    (h.levelPoints_eq ▸ hinj)

omit [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] in
/-- Being straight depends only on the curve near the time. -/
theorem IsStraightCrossing.congr {F F' : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    {t : ℝ} (h : IsStraightCrossing ψ F t) (heq : F' =ᶠ[𝓝 t] F) : IsStraightCrossing ψ F' t := by
  obtain ⟨k, hk, hev⟩ := h
  have hadd : Tendsto (fun s : ℝ => t + s) (𝓝 0) (𝓝 t) := by
    simpa using (continuous_const.add continuous_id).tendsto (0 : ℝ) (f := fun s : ℝ => t + s)
  refine ⟨k, hk, ?_⟩
  filter_upwards [hev, hadd.eventually heq] with s hs hs'
  rw [hs', heq.self_of_nhds, hs]

namespace IsSweepWindow

variable (hw : IsSweepWindow o A ch ψ χ U Kc)
include hw

omit [T2Space S] in
/-- A good parameter has finitely many crossings on its level. -/
theorem finite_levelPoints_of_isSweepGood {a : ℝ × ℝ}
    (hd : ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    (hiff : ∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + a.1 = 0)
    (hg : IsSweepGood n A ψ χ Kc {a} c e) :
    (levelPoints ψ U (webFrames c e) a.1).Finite := by
  obtain ⟨Φ, hΦ, hΦb⟩ := hd
  obtain ⟨hp, hK, hT⟩ := hg
  have hpm : IsWebParam n (moved (wallPush ψ χ a) c) (moved (wallPush ψ χ a) e) := by
    rw [← hΦ]
    exact hp.tangentMap_diffeomorph Φ hΦb
  obtain ⟨hend, hcirc, hedge, -⟩ := hT a rfl
  have hfin := finite_webPoints_over hw.isClosed_wall hpm hcirc fun j t ht hA =>
    have hin : t ∈ Ioo (0 : ℝ) 1 :=
      ⟨lt_of_le_of_ne ht.1 fun h => hend (j, false) (by subst h; exact hA),
        lt_of_le_of_ne ht.2 fun h => hend (j, true) (by subst h; exact hA)⟩
    ⟨hin, hedge j t hin hA⟩
  refine (hfin.preimage (f := fun q => wallPush ψ χ a (ψ q)) fun q _ q' _ hqq => ?_).subset
    fun q hq => ⟨?_, (hiff _ (interior_subset (hK hq.2.1))).2 ⟨q, hq.1, rfl, hq.2.2⟩⟩
  · simp only [← hΦ] at hqq
    exact hw.isWallChart.isFibreChart.injective (Φ.injective hqq)
  · rcases mem_fst_webFrames_iff.1 hq.2.1 with ⟨i, t, ht⟩ | ⟨j, t, ht, htq⟩
    · exact mem_fst_webFrames_iff.2 (.inl ⟨i, t, congrArg (wallPush ψ χ a) ht⟩)
    · exact mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, congrArg (wallPush ψ χ a) htq⟩)

omit [T2Space S] in
/-- A patch whose `x` is injective replaces the crossing `r` of a level without events by its
point on the level and keeps the other crossings. -/
theorem isLevelWeb_splice (h : IsLevelWeb n ψ U Kc w L c e) {κ : Fin nC ⊕ Fin nE} {t₀ ρ R : ℝ}
    (hR : 0 ≤ R) (ht₀ : ∀ j, κ = Sum.inr j → t₀ ∈ Ioo (0 : ℝ) 1) {r : Coords}
    (hκr : (strandCurve c e κ t₀).proj = ψ r) {N : Set (S × ℝ)}
    (hNK : N ⊆ interior Kc) (hrN : ψ r ∈ N) (hW : IsStrandWindow c e κ t₀ ρ N) {Γ Φ : ℝ → Coords}
    (hΓ : ContDiffOn ℝ ∞ Γ (Ioo (-ρ) ρ))
    (hG : IsStrandPatch c e κ t₀ ρ R N fun s => coordFrame ψ (Γ s) (Φ s))
    (hd : ∀ s ∈ Ioo (-ρ) ρ, deriv Γ s 0 ≠ 0) (hΓU : Γ 0 ∈ U) (hΓw : Γ 0 0 + w = 0)
    (honly : ∀ s ∈ Ioo (-ρ) ρ, Γ s 0 + w = 0 → s = 0)
    (honce : ∀ s ∈ Ioo (-ρ) ρ, (strandCurve c e κ (t₀ + s)).proj ∈ ψ '' L → s = 0) :
    IsLevelWeb n ψ U Kc w (insert (Γ 0) (L \ {r}))
      (spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s))
      (spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s)) := by
  have hF := hw.isWallChart.isFibreChart
  set G : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun s => coordFrame ψ (Γ s) (Φ s)
  have hρ : 0 < ρ := hR.trans_lt hG.lt
  -- the points of the new web
  have hold : ∀ κ' : Fin nC ⊕ Fin nE, ∀ t ∈ strandTimes κ',
      (strandCurve c e κ' t).proj ∈ Sigma.fst '' webFrames c e := by
    rintro (i | j) t ht
    exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩),
      mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩)]
  have hmem : ∀ κ' : Fin nC ⊕ Fin nE, ∀ t ∈ strandTimes κ',
      (strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ' t).proj ∈
        interior Kc := by
    intro κ' t ht
    rcases hG.splice_cases hW h.isWebParam κ' t with ⟨a, rfl, ha, hoff, heq⟩ | ⟨-, heq⟩
    · rw [show _ = G (t - a) from heq.self_of_nhds]
      rcases lt_or_ge |t - a| R with hs | hs
      · exact hNK (hG.mem _ hs)
      · rw [hG.eq_of_le _ hs (abs_lt.2 ha), hoff, IsStrandWindow.curve_eq_add_offset h.isWebParam]
        exact h.subset (hold κ' t ht)
    · rw [heq.self_of_nhds]
      exact h.subset (hold κ' t ht)
  have htimes : ∀ κ', κ' = κ → t₀ ∈ strandTimes κ' := by
    rintro (i | j) hκ
    exacts [mem_univ _, Ioo_subset_Icc_self (ht₀ j hκ.symm)]
  refine ⟨hG.isWebParam hW h.isWebParam, ?_, ?_, ?_⟩
  · intro p hp
    rcases mem_fst_webFrames_iff.1 hp with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
    exacts [hmem (.inl i) t (mem_univ t), hmem (.inr j) t ht]
  · -- a critical point of the new web on the level is one of the old web
    have key : ∀ (κ' : Fin nC ⊕ Fin nE) (t : ℝ) (q : Coords),
        (strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ' t).proj = ψ q →
        q 0 + w = 0 →
        deriv (coordX ψ (strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ')) t
          = 0 →
        (strandCurve c e κ' t).proj = ψ q ∧ deriv (coordX ψ (strandCurve c e κ')) t = 0 := by
      intro κ' t q hq _ hd0
      rcases hG.splice_cases hW h.isWebParam κ' t with ⟨a, rfl, ha, -, heq⟩ | ⟨-, heq⟩
      · exfalso
        have h1 : coordX ψ (strandCurve (spliceCircles c κ' t₀ R G) (spliceEdges e κ' t₀ R G) κ')
            =ᶠ[𝓝 t] fun z => Γ (z - a) 0 := by
          filter_upwards [heq] with z hz
          rw [coordX, hz]
          exact congrArg (fun v : Coords => v 0) (hF.fibreInv_apply (Γ (z - a)))
        have h2 : HasDerivAt (fun z => Γ (z - a) 0) (deriv Γ (t - a) 0) t :=
          ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt (t - a)
            ((hΓ.differentiableOn (by simp)).differentiableAt
              (Ioo_mem_nhds ha.1 ha.2)).hasDerivAt).comp_sub_const t a
        rw [h1.deriv_eq, h2.deriv] at hd0
        exact hd _ ha hd0
      · refine ⟨heq.self_of_nhds ▸ hq, ?_⟩
        rw [← hd0]
        refine EventuallyEq.deriv_eq ?_
        filter_upwards [heq] with z hz
        rw [coordX, coordX, hz]
    rintro q ⟨hqU, hqd, hq⟩ hq0
    refine h.noEvents q ⟨hqU, hqd, ?_⟩ hq0
    rcases hq with ⟨i, t, hqt, hd0⟩ | ⟨j, t, ht, hqt, hd0⟩ | ⟨x, hx⟩
    · exact .inl ⟨i, t, key (.inl i) t q hqt hq0 hd0⟩
    · exact .inr (.inl ⟨j, t, ht, key (.inr j) t q hqt hq0 hd0⟩)
    · refine .inr (.inr ⟨x, ?_⟩)
      rw [endFrame, (hG.endFrame_splice hW x).self_of_nhds] at hx
      exact hx
  · have hnew : ∀ κ' : Fin nC ⊕ Fin nE, ∀ t ∈ strandTimes κ',
        (strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ' t).proj ∈ Sigma.fst ''
          webFrames (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) := by
      rintro (i | j) t ht
      exacts [mem_fst_webFrames_iff.2 (.inl ⟨i, t, rfl⟩),
        mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, rfl⟩)]
    ext q
    constructor
    · rintro ⟨hqU, hqW, hq0⟩
      have key : ∀ κ' : Fin nC ⊕ Fin nE, ∀ t ∈ strandTimes κ',
          (strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ' t).proj = ψ q →
          q ∈ insert (Γ 0) (L \ {r}) := by
        intro κ' t ht hq
        rcases hG.splice_cases hW h.isWebParam κ' t with ⟨a, rfl, ha, -, heq⟩ | ⟨hne, heq⟩
        · rw [show _ = G (t - a) from heq.self_of_nhds] at hq
          have hq' : Γ (t - a) = q := hF.injective hq
          have hs : t - a = 0 := honly _ ha (by rw [hq']; exact hq0)
          exact .inl (by rw [← hq', hs])
        · rw [heq.self_of_nhds] at hq
          refine .inr ⟨h.levelPoints_eq ▸ ⟨hqU, hq ▸ hold κ' t ht, hq0⟩, fun hqr => ?_⟩
          obtain ⟨rfl, hlt⟩ := hW.only κ' t ht (by
            rw [hq, show q = r from hqr]; exact hrN)
          exact absurd hlt (not_lt.2 (hne rfl))
      rcases mem_fst_webFrames_iff.1 hqW with ⟨i, t, ht⟩ | ⟨j, t, ht, htq⟩
      exacts [key (.inl i) t (mem_univ t) ht, key (.inr j) t ht htq]
    · rintro (rfl | ⟨hqL, hqr⟩)
      · refine ⟨hΓU, ?_, hΓw⟩
        have h1 : strandCurve (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) κ t₀ = G 0 := by
          rw [strandCurve_splice, if_pos rfl,
            hG.splice_eq_of_lt h.isWebParam (by simpa [strandOffset_self] using hρ),
            strandOffset_self]
        have h2 := hnew κ t₀ (htimes κ rfl)
        rw [h1] at h2
        exact h2
      · have hq : q ∈ levelPoints ψ U (webFrames c e) w := h.levelPoints_eq ▸ hqL
        refine ⟨hq.1, ?_, hq.2.2⟩
        have key : ∀ κ' : Fin nC ⊕ Fin nE, ∀ t ∈ strandTimes κ',
            (strandCurve c e κ' t).proj = ψ q → ψ q ∈ Sigma.fst ''
              webFrames (spliceCircles c κ t₀ R G) (spliceEdges e κ t₀ R G) := by
          intro κ' t ht hq'
          rcases hG.splice_cases hW h.isWebParam κ' t with ⟨a, rfl, ha, hoff, -⟩ | ⟨-, heq⟩
          · have hs : t - a = 0 := honce _ ha ⟨q, hqL, by
              rw [hoff, IsStrandWindow.curve_eq_add_offset h.isWebParam]; exact hq'.symm⟩
            refine absurd (hF.injective (hq'.symm.trans ?_)) hqr
            rw [← IsStrandWindow.curve_eq_add_offset h.isWebParam (t := t), ← hoff, hs, add_zero]
            exact hκr
          · rw [← hq', ← heq.self_of_nhds]
            exact hnew κ' t ht
        rcases mem_fst_webFrames_iff.1 hq.2.1 with ⟨i, t, ht⟩ | ⟨j, t, ht, htq⟩
        exacts [key (.inl i) t (mem_univ t) ht, key (.inr j) t ht htq]

omit [T2Space S] in
/-- A patch which near the time `0` is a straight segment through `r` with upward framing gives
a straight crossing. -/
theorem isStraightCrossing_splice {κ : Fin nC ⊕ Fin nE} {t₀ ρ R r₀ k : ℝ} {N : Set (S × ℝ)}
    {Γ Φ : ℝ → Coords} {r : Coords} (hp : IsWebParam n c e) (hW : IsStrandWindow c e κ t₀ ρ N)
    (hG : IsStrandPatch c e κ t₀ ρ R N fun s => coordFrame ψ (Γ s) (Φ s)) (hr₀ : 0 < r₀)
    (hr₀R : r₀ < R) (hk : k ≠ 0)
    (h : ∀ s, |s| ≤ r₀ → Γ s = r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ) ∧
      Φ s = EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) :
    (strandCurve (spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s))
        (spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s)) κ t₀).proj = ψ r ∧
      IsStraightCrossing ψ (strandCurve (spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s))
        (spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s)) κ) t₀ := by
  have hval : ∀ s : ℝ, |s| ≤ r₀ → strandCurve
      (spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s))
      (spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ s) (Φ s)) κ (t₀ + s) =
      coordFrame ψ (r + (s * k) • EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
        (EuclideanSpace.single (2 : Fin 3) (1 : ℝ)) := by
    intro s hs
    have hsρ : |s| < ρ := by linarith [hG.lt]
    have hoff : strandOffset κ t₀ (t₀ + s) = s := strandOffset_add (hsρ.trans hW.lt_half)
    rw [strandCurve_splice, if_pos rfl, hG.splice_eq_of_lt hp (by rwa [hoff]), hoff]
    obtain ⟨h1, h2⟩ := h s hs
    show coordFrame ψ (Γ s) (Φ s) = _
    rw [h1, h2]
  have h0 := hval 0 (by simpa using hr₀.le)
  rw [add_zero, zero_mul, zero_smul, add_zero] at h0
  refine ⟨by rw [h0]; rfl, k, hk, ?_⟩
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hr₀] with s hs
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hs
  rw [h0, show (coordFrame ψ r (EuclideanSpace.single (2 : Fin 3) (1 : ℝ))).proj = ψ r from rfl,
    hw.isWallChart.isFibreChart.fibreInv_apply r]
  exact hval s hs.le

omit [T2Space S] in
/-- A smooth family of patches which starts at the strand and keeps the parameters in `T` good is
a step. -/
theorem sweepStep_splice {κ : Fin nC ⊕ Fin nE} {t₀ ρ R : ℝ} {N : Set (S × ℝ)}
    {Γ Φ : ℝ × ℝ → Coords} {T : Set (ℝ × ℝ)} (hp : IsWebParam n c e)
    (hW : IsStrandWindow c e κ t₀ ρ N)
    (hG : ∀ u, IsStrandPatch c e κ t₀ ρ R N fun s => coordFrame ψ (Γ (u, s)) (Φ (u, s)))
    (hΓ : ContDiffOn ℝ ∞ Γ (univ ×ˢ Ioo (-ρ) ρ))
    (hΦ : ContinuousOn Φ (univ ×ˢ Ioo (-ρ) ρ))
    (h0 : ∀ s ∈ Ioo (-ρ) ρ, coordFrame ψ (Γ (0, s)) (Φ (0, s)) = strandCurve c e κ (t₀ + s))
    (hgood : ∀ u, IsSweepGood n A ψ χ Kc T
      (spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ (u, s)) (Φ (u, s)))
      (spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ (u, s)) (Φ (u, s)))) :
    SweepStep n A ψ χ Kc T (c, e)
      (spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ (1, s)) (Φ (1, s)),
        spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ (1, s)) (Φ (1, s))) := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨hc0, he0⟩ := (hG 0).splice_eq_self hp fun s hs =>
    h0 s (abs_lt.1 (hs.trans (hG 0).lt))
  have hsmooth := contMDiffOn_spliceCurve hp hW hG
    (hF.contMDiff.comp_contMDiffOn hΓ.contMDiffOn) (continuousOn_coordFrame hF hΓ.continuousOn hΦ)
  refine ⟨fun u => spliceCircles c κ t₀ R fun s => coordFrame ψ (Γ (u, s)) (Φ (u, s)),
    fun u => spliceEdges e κ t₀ R fun s => coordFrame ψ (Γ (u, s)) (Φ (u, s)), fun i => ?_,
    fun j => hsmooth (.inr j), fun u _ => hgood u, Prod.ext hc0 he0, rfl⟩
  have h1 := hsmooth (.inl i)
  simp only [strandTimes, Sum.elim_inl, univ_prod_univ, contMDiffOn_univ,
    continuousOn_univ] at h1
  exact h1

/-- **One crossing made straight**: a step keeps the crossings of the level, makes `r` straight
and changes nothing near the others. -/
theorem exists_straighten (h : IsLevelWeb n ψ U Kc w L c e) (hfin : L.Finite) {T : Set (ℝ × ℝ)}
    (hT : ∀ a ∈ T, a.1 = w ∧ InjOn (levelHeight a.2) L ∧
      ∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + w = 0)
    {r : Coords} (hr : r ∈ L) :
    ∃ c' e', SweepStep n A ψ χ Kc T (c, e) (c', e') ∧ IsLevelWeb n ψ U Kc w L c' e' ∧
      (∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ), (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧
        (strandCurve c' e' κ t).proj = ψ r ∧ IsStraightCrossing ψ (strandCurve c' e' κ) t) ∧
      ∀ (κ : Fin nC ⊕ Fin nE) (t : ℝ), t ∈ strandTimes κ →
        (strandCurve c e κ t).proj ∈ ψ '' (L \ {r}) →
        strandCurve c' e' κ =ᶠ[𝓝 t] strandCurve c e κ := by
  have hF := hw.isWallChart.isFibreChart
  obtain ⟨κ, t₀, ht₀, hκr, hd₀⟩ := h.exists_time hr
  set F := strandCurve c e κ
  have hrU : r ∈ U ∧ r 0 + w = 0 := by
    have h1 : r ∈ levelPoints ψ U (webFrames c e) w := h.levelPoints_eq ▸ hr
    exact ⟨h1.1, h1.2.2⟩
  obtain ⟨ρ, R, r₀, k, N, Γ, Φ, hr₀, hr₀R, hk, -, hNO, hrN, hW, hpatch, hΓ, hΦ, hk0, hΓ0, hstrand,
      hΓ1⟩ := hw.exists_straightPatch h.isWebParam ht₀ hκr hd₀
    (O := ψ '' U ∩ interior Kc ∩ (ψ '' (L \ {r}))ᶜ)
    ((hw.isOpen_image.inter isOpen_interior).inter (hfin.sdiff.image ψ).isClosed.isOpen_compl)
    (by
      refine ⟨⟨mem_image_of_mem ψ hrU.1, ?_⟩, fun ⟨q, hq, hqr⟩ => hq.2 (hF.injective hqr)⟩
      have h1 : r ∈ levelPoints ψ U (webFrames c e) w := h.levelPoints_eq ▸ hr
      exact h.subset h1.2.1)
  have hR : 0 < R := hr₀.trans hr₀R
  have hρ : 0 < ρ := hR.trans (hpatch 0).lt
  -- the family of patches
  set G : ℝ × ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
    fun z => coordFrame ψ (Γ z) (Φ z) with hG
  have hslice : ∀ u : ℝ, ContDiffOn ℝ ∞ (fun s => Γ (u, s)) (Ioo (-ρ) ρ) := fun u =>
    hΓ.comp (contDiff_const.prodMk contDiff_id).contDiffOn fun s hs => ⟨trivial, hs⟩
  have hm : ∀ u : ℝ, StrictMonoOn (fun z => k * Γ (u, z) 0) (Ioo (-ρ) ρ) := fun u => by
    have hd' : ∀ z ∈ Ioo (-ρ) ρ, HasDerivAt (fun z => k * Γ (u, z) 0)
        (k * deriv (fun z => Γ (u, z)) z 0) z := fun z hz =>
      ((EuclideanSpace.proj (0 : Fin 3) : Coords →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt z
        (((hslice u).differentiableOn (by simp)).differentiableAt
          (Ioo_mem_nhds hz.1 hz.2)).hasDerivAt).const_mul _
    refine strictMonoOn_of_deriv_pos (convex_Ioo _ _)
      (fun z hz => (hd' z hz).continuousAt.continuousWithinAt) fun z hz => ?_
    rw [interior_Ioo] at hz
    rw [(hd' z hz).deriv]
    exact hk0 u z hz
  have hmono : ∀ u : ℝ, ∀ s ∈ Ioo (-ρ) ρ, Γ (u, s) 0 + w = 0 → s = 0 := fun u s hs hs0 => by
    refine (hm u).injOn hs ⟨neg_lt_zero.2 hρ, hρ⟩ ?_
    show k * Γ (u, s) 0 = k * Γ (u, 0) 0
    rw [hΓ0, show Γ (u, s) 0 = r 0 by linarith [hrU.2]]
  have honce : ∀ s ∈ Ioo (-ρ) ρ, (F (t₀ + s)).proj ∈ ψ '' L → s = 0 := by
    rintro s hs ⟨q, hq, hqs⟩
    refine hmono 0 s hs ?_
    rw [show Γ (0, s) = q from hF.injective
      ((congrArg TotalSpace.proj (hstrand s hs)).trans hqs.symm)]
    have h1 : q ∈ levelPoints ψ U (webFrames c e) w := h.levelPoints_eq ▸ hq
    exact h1.2.2
  have hlev : ∀ u : ℝ, IsLevelWeb n ψ U Kc w L
      (spliceCircles c κ t₀ R fun s => G (u, s)) (spliceEdges e κ t₀ R fun s => G (u, s)) :=
    fun u => by
      have h1 := hw.isLevelWeb_splice h hR.le ht₀ hκr (fun p hp => (hNO hp).1.2) hrN hW (hslice u)
        (hpatch u) (fun s hs h0 => (mul_ne_zero_iff.1 (hk0 u s hs).ne').2 h0)
        (by rw [hΓ0]; exact hrU.1) (by rw [hΓ0]; exact hrU.2) (hmono u) honce
      rwa [hΓ0, insert_sdiff_singleton, insert_eq_of_mem hr] at h1
  obtain ⟨hrs, hst⟩ := hw.isStraightCrossing_splice h.isWebParam hW (hpatch 1) hr₀ hr₀R hk hΓ1
  refine ⟨_, _, hw.sweepStep_splice h.isWebParam hW hpatch hΓ hΦ hstrand fun u =>
    ⟨(hlev u).isWebParam, (hlev u).subset, fun a ha => ?_⟩, hlev 1,
    ⟨κ, t₀, ht₀, hrs, hst⟩, fun κ' t ht hq => ?_⟩
  · obtain ⟨rfl, hinj, hiff⟩ := hT a ha
    exact ((hlev u).isSweepGood hw hiff hinj).2.2 a rfl
  · rcases (hpatch 1).splice_cases hW h.isWebParam κ' t with ⟨a, rfl, ha, hoff, -⟩ | ⟨-, heq⟩
    · obtain ⟨q, ⟨hqL, hqr⟩, hq⟩ := hq
      have hs : t - a = 0 := honce _ ha ⟨q, hqL, by
        rw [hoff]
        exact hq.trans (congrArg TotalSpace.proj
          (IsStrandWindow.curve_eq_add_offset h.isWebParam t).symm)⟩
      refine absurd (hF.injective (hq.trans ?_)) hqr
      rw [← IsStrandWindow.curve_eq_add_offset h.isWebParam (t := t), ← hoff, hs, add_zero]
      exact hκr
    · exact heq

/-- **Straight crossings.**  All crossings of a level without events are made straight by
steps through which the parameters of the level with different heights stay good. -/
theorem exists_straightCrossings (h : IsLevelWeb n ψ U Kc w L c e) (hfin : L.Finite)
    {T : Set (ℝ × ℝ)} (hT : ∀ a ∈ T, a.1 = w ∧ InjOn (levelHeight a.2) L ∧
      ∀ p ∈ Kc, (wallPush ψ χ a p).1 ∈ A ↔ ∃ q ∈ U, ψ q = p ∧ q 0 + w = 0) :
    ∃ c' e', ReflTransGen (SweepStep n A ψ χ Kc T) (c, e) (c', e') ∧
      IsLevelWeb n ψ U Kc w L c' e' ∧ ∀ r ∈ L, ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ),
        (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧ (strandCurve c' e' κ t).proj = ψ r ∧
          IsStraightCrossing ψ (strandCurve c' e' κ) t := by
  classical
  suffices key : ∀ Q : Finset Coords, ↑Q ⊆ L →
      ∃ c' e', ReflTransGen (SweepStep n A ψ χ Kc T) (c, e) (c', e') ∧
      IsLevelWeb n ψ U Kc w L c' e' ∧ ∀ r ∈ Q, ∃ (κ : Fin nC ⊕ Fin nE) (t : ℝ),
        (∀ j, κ = Sum.inr j → t ∈ Ioo (0 : ℝ) 1) ∧ (strandCurve c' e' κ t).proj = ψ r ∧
          IsStraightCrossing ψ (strandCurve c' e' κ) t by
    obtain ⟨c', e', h1, h2, h3⟩ := key hfin.toFinset (by simp)
    exact ⟨c', e', h1, h2, fun r hr => h3 r (hfin.mem_toFinset.2 hr)⟩
  intro Q
  induction Q using Finset.induction_on with
  | empty => exact fun _ => ⟨c, e, .refl, h, fun r hr => absurd hr (Finset.notMem_empty r)⟩
  | @insert x Q hx ih =>
    intro hQ
    rw [Finset.coe_insert, insert_subset_iff] at hQ
    obtain ⟨c₁, e₁, hchain, h₁, hs⟩ := ih hQ.2
    obtain ⟨c₂, e₂, hstep, h₂, hx', hkeep⟩ := hw.exists_straighten h₁ hfin hT hQ.1
    refine ⟨c₂, e₂, hchain.tail hstep, h₂, fun r hr => ?_⟩
    rcases Finset.mem_insert.1 hr with rfl | hr
    · exact hx'
    obtain ⟨κ, t, ht, htr, hst⟩ := hs r hr
    have htimes : t ∈ strandTimes κ := by
      rcases κ with i | j
      exacts [mem_univ _, Ioo_subset_Icc_self (ht j rfl)]
    have heq := hkeep κ t htimes ⟨r, ⟨hQ.2 hr, fun hrx => hx (hrx ▸ hr)⟩, htr.symm⟩
    exact ⟨κ, t, ht, by rw [heq.self_of_nhds]; exact htr, hst.congr heq⟩

end IsSweepWindow

section Chain

variable {S₀ : Type u} [TopologicalSpace S₀] [ChartedSpace (EuclideanHalfSpace 2) S₀]
  [IsManifold (𝓡∂ 2) ∞ S₀] [T2Space S₀] {S : Type u} [TopologicalSpace S]
  [ChartedSpace (EuclideanHalfSpace 2) S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S]
  {o : Manifold.Orientation (𝓡∂ 2) S} {pr : S₀ → S} {A : Set S}
  {ch : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2))} {ψ : Coords → S × ℝ}
  {χ : Coords → ℝ} {U : Set Coords} {Kc : Set (S × ℝ)} {M : Type*} [AddCommMonoid M]
  {f : FramedWeb (𝓡∂ 2) S₀ n → M} {T : Set (ℝ × ℝ)}
  {c : Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)}

/-- **Chains of steps keep the sums.**  A chain of steps from a web gives a web with the same
states and the same sums at all parameters through which the steps stay good. -/
theorem IsSweepWindow.exists_hasSweepSum_of_chain (hw : IsSweepWindow o A ch ψ χ U Kc)
    (hj : IsCutMap pr A) (hn : 2 ≤ n)
    (hfun : ∀ V V' : FramedWeb (𝓡∂ 2) S₀ n, V.Deformation V' → f V = f V')
    (htwist : IsTwistInvariant pr A ψ f)
    (hd : ∀ a ∈ T, ∃ Φ : (S × ℝ) ≃ₘ⟮(𝓡∂ 2).prod 𝓘(ℝ, ℝ), (𝓡∂ 2).prod 𝓘(ℝ, ℝ)⟯ (S × ℝ),
      ⇑Φ = wallPush ψ χ a ∧ ∀ x : S × ℝ, x.1 ∈ (𝓡∂ 2).boundary S → Φ x = x)
    {W : FramedWeb (𝓡∂ 2) S n} {s : Fin nE → Bool → Fin n} (hp : IsWebParam n c e)
    (hf : W.frames = webFrames c e) (hv : W.vertices = webVertices e)
    (hs : W.states = webStates e s)
    {y : (Fin nC → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ)) ×
      (Fin nE → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (S × ℝ))}
    (hy : ReflTransGen (SweepStep n A ψ χ Kc T) (c, e) y) :
    ∃ W' : FramedWeb (𝓡∂ 2) S n, IsWebParam n y.1 y.2 ∧ W'.frames = webFrames y.1 y.2 ∧
      W'.vertices = webVertices y.2 ∧ W'.states = webStates y.2 s ∧
      ∀ a ∈ T, ∀ m : M, HasSweepSum pr A ψ χ f a W m → HasSweepSum pr A ψ χ f a W' m := by
  induction hy with
  | refl => exact ⟨W, hp, hf, hv, hs, fun a _ m hm => hm⟩
  | @tail x y _ hxy ih =>
    obtain ⟨V, -, h1, h2, h3, h4⟩ := ih
    obtain ⟨hpy, hKy, hTy⟩ := hxy.isSweepGood
    let V' : FramedWeb (𝓡∂ 2) S n := ⟨_, _, _, nC, nE, y.1, y.2, s, hpy, rfl, rfl, rfl⟩
    refine ⟨V', hpy, rfl, rfl, rfl, fun a ha m hm => ?_⟩
    obtain ⟨k, hk, -⟩ := hw.existsUnique_hasSweepSum hj hn hfun htwist (hd a ha) (W := V')
      hpy rfl rfl rfl (hKy.trans interior_subset) (hTy a ha)
    rwa [hw.hasSweepSum_sweepStep hj hn hfun htwist (hd a ha) ha hxy h1 h2 h3 (W' := V')
      rfl rfl rfl (h4 a ha m hm) hk]

end Chain

end Skein.SLnCut
