/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Skein.SLnCut.StraightPatch
import Canon.Lemmas.Skein.SLnCut.EdgeUpdate
import Canon.Lemmas.Skein.SLnCut.FanTangle

/-!
# Changing all edges at a vertex

A web is changed on the edges at one vertex at the times near their ends there, inside a set
which meets the web only in these times.  The vertex may move in the set.  The changed drawing is
again a web if the new ends have one framed point and velocities in general position modulo the
framing and the new short pieces meet only there.

## Main definitions

* `Skein.SLnCut.IsVertexWindow`: a set which the web meets only near its ends at one point.
* `Skein.SLnCut.IsVertexPatch`: short framed curves to be put there.
* `Skein.SLnCut.spliceEnds`: the changed edges.

## Main results

* `Skein.SLnCut.exists_isVertexWindow`: windows exist.
* `Skein.SLnCut.IsVertexPatch.isWebParam`: the changed web.
* `Skein.SLnCut.contMDiffOn_spliceEnds`: families of changes.
-/

open scoped Manifold ContDiff Topology
open Set Filter Bundle

noncomputable section

namespace Skein.SLnCut

open WallTangle

/-- The times of an edge within `ρ` of its end `b`. -/
def endTimes (b : Bool) (ρ : ℝ) : Set ℝ :=
  Icc 0 1 ∩ {t | depth b t < ρ}

/-- In the unit interval the depth is the distance from the end. -/
theorem depth_eq_abs {b : Bool} {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    depth b t = |t - endTime b| := by
  cases b <;> simp only [depth, endTime, cond_true, cond_false]
  · rw [sub_zero, abs_of_nonneg ht.1]
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.2 ht.2)]

/-- The opposite end has depth `1`. -/
theorem depth_endTime_not (b : Bool) : depth b (endTime (!b)) = 1 := by
  cases b <;> simp [depth, endTime]

/-- Reading depths from an end is an involution. -/
theorem depth_depth (b : Bool) (u : ℝ) : depth b (depth b u) = u := by
  cases b <;> simp [depth]

/-- A time near an end has depth in `[0, ρ)`. -/
theorem depth_mem_Ico {b : Bool} {ρ t : ℝ} (ht : t ∈ endTimes b ρ) : depth b t ∈ Ico 0 ρ :=
  ⟨(depth_mem ht.1).1, ht.2⟩

/-- The depth is the affine function leaving the end with the sign of the end. -/
theorem depth_eq_add (b : Bool) (u : ℝ) : depth b u = endTime b + endSign b * u := by
  cases b <;> simp [depth, endTime, endSign]
  ring

/-- The time measured from an end changes at the rate of the direction there. -/
theorem hasDerivAt_depth_endSign (b : Bool) (u : ℝ) : HasDerivAt (depth b) (endSign b) u := by
  rw [show depth b = fun u => endTime b + endSign b * u from funext (depth_eq_add b)]
  simpa using ((hasDerivAt_id u).const_mul (endSign b)).const_add (endTime b)

/-- The depth is a smooth function of the time. -/
theorem contDiff_depth (b : Bool) : ContDiff ℝ ∞ (depth b) := by
  rw [show depth b = fun u => endTime b + endSign b * u from funext (depth_eq_add b)]
  exact contDiff_const.add (contDiff_const.mul contDiff_id)

/-- The sign of an end is non-zero. -/
theorem endSign_ne_zero (b : Bool) : endSign b ≠ 0 := by
  cases b <;> norm_num [endSign, endTime]

/-- An end of depth less than `r ≤ 1` from another is that end. -/
theorem eq_of_ne_endTime {b b' : Bool} {r : ℝ} (hr : r ≤ 1) (h : depth b (endTime b') < r) :
    b' = b := by
  by_contra hne
  obtain rfl : b' = !b := by cases b <;> cases b' <;> simp_all
  rw [depth_endTime_not] at h
  linarith

/-- The times near an end are open in the unit interval. -/
theorem endTimes_mem_nhdsWithin {b : Bool} {ρ t : ℝ} (ht : t ∈ endTimes b ρ) :
    endTimes b ρ ∈ 𝓝[Icc (0 : ℝ) 1] t :=
  inter_mem self_mem_nhdsWithin (mem_nhdsWithin_of_mem_nhds
    ((isOpen_Iio.preimage (IsBase.continuous_depth b)).mem_nhds ht.2))

/-- For `ρ ≤ 1` the times near an end form a half-open interval. -/
theorem endTimes_eq {b : Bool} {ρ : ℝ} (hρ : ρ ≤ 1) :
    endTimes b ρ = bif b then Ioc (1 - ρ) 1 else Ico 0 ρ := by
  cases b
  · ext t
    simp only [endTimes, depth, cond_false, mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_Ico]
    exact ⟨fun h => ⟨h.1.1, h.2⟩, fun h => ⟨⟨h.1, by linarith⟩, h.2⟩⟩
  · ext t
    simp only [endTimes, depth, cond_true, mem_inter_iff, mem_Icc, mem_ofPred_eq, mem_Ioc]
    exact ⟨fun h => ⟨by linarith [h.2], h.1.2⟩, fun h => ⟨⟨by linarith, h.2⟩, by linarith⟩⟩

/-- The times near an end have unique derivatives. -/
theorem uniqueDiffOn_endTimes {b : Bool} {ρ : ℝ} (hρ : ρ ≤ 1) :
    UniqueDiffOn ℝ (endTimes b ρ) := by
  rw [endTimes_eq hρ]
  cases b
  exacts [uniqueDiffOn_Ico 0 ρ, uniqueDiffOn_Ioc _ 1]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {S : Type*} [TopologicalSpace S] [ChartedSpace H S]
  [IsManifold I ∞ S] {n nC nE : ℕ}
  {c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  {p : S × ℝ} {b : Bool} {ρ R : ℝ} {N : Set (S × ℝ)}

omit [IsManifold I ∞ S] in
/-- On the times near an end the velocity does not depend on whether they are all times. -/
theorem curveVelocity_endTimes (F : ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) {t : ℝ}
    (ht : t ∈ endTimes b ρ) :
    @Eq (E × ℝ) (curveVelocity F (endTimes b ρ) t) (curveVelocity F (Icc 0 1) t) := by
  have h : (endTimes b ρ : Set ℝ) =ᶠ[𝓝 t] (Icc 0 1 : Set ℝ) := by
    filter_upwards [(isOpen_Iio.preimage (IsBase.continuous_depth b)).mem_nhds ht.2] with z hz
    exact propext ⟨fun h => h.1, fun h => ⟨h, hz⟩⟩
  exact congrArg (fun L : ℝ →L[ℝ] E × ℝ => L 1)
    (mfderivWithin_congr_set (I := 𝓘(ℝ, ℝ)) (I' := I.prod 𝓘(ℝ, ℝ))
      (f := fun t => (F t).proj) h)

/-- The web meets `N` only at times of edges within `ρ` of their ends at `p`, which all have the
direction `b`. -/
structure IsVertexWindow (c : Fin nC → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ))
    (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ) (b : Bool) (ρ : ℝ)
    (N : Set (S × ℝ)) : Prop where
  /-- The window is short. -/
  lt_half : ρ < 1 / 2
  /-- The ends at the point have one direction. -/
  dir : ∀ y, (endFrame e y).proj = p → y.2 = b
  /-- The set lies over the interior. -/
  interior : ∀ z ∈ N, z.1 ∈ I.interior S
  /-- The point is in it. -/
  mem : p ∈ N
  /-- The circles avoid it. -/
  circle : ∀ i t, (c i t).proj ∉ N
  /-- The edges meet it only near their ends at the point. -/
  only : ∀ j, ∀ t ∈ Icc (0 : ℝ) 1, (e j t).proj ∈ N →
    (endFrame e (j, b)).proj = p ∧ depth b t < ρ

/-- **Windows exist** at a vertex, as small as wanted. -/
theorem exists_isVertexWindow [T2Space S] (hI : IsOpen (I.interior S)) (h : IsWebParam n c e)
    {x : Fin nE × Bool} (hx : (endFrame e x).proj.1 ∈ I.interior S) (hρ : 0 < ρ) (hρ' : ρ < 1 / 2)
    {O : Set (S × ℝ)} (hO : IsOpen O) (hxO : (endFrame e x).proj ∈ O) :
    ∃ N, IsOpen N ∧ N ⊆ O ∧ IsVertexWindow c e (endFrame e x).proj x.2 ρ N := by
  obtain ⟨N, hN, hxN, hcirc, honly⟩ := h.exists_nhds_ends x hρ
  have hdir : ∀ y, (endFrame e y).proj = (endFrame e x).proj → y.2 = x.2 := fun y hy =>
    ((h.2.2.2.2.2.2.2 x hx).2 y hy).1
  refine ⟨N ∩ O ∩ Prod.fst ⁻¹' I.interior S, (hN.inter hO).inter (hI.preimage continuous_fst),
    fun z hz => hz.1.2, hρ', hdir, fun z hz => hz.2, ⟨⟨hxN, hxO⟩, hx⟩,
    fun i t ht => hcirc i t ht.1.1, fun j t ht htN => ?_⟩
  obtain ⟨y, rfl, hy, hty⟩ := honly j t ht htN.1.1
  rw [← hdir y hy, depth_eq_abs ht]
  exact ⟨hy, hty⟩

open scoped Classical in
/-- The edges with their pieces within `R` of their ends `b` at `p` replaced by `G`. -/
def spliceEnds (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ) (b : Bool)
    (R : ℝ) (G : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (j : Fin nE) (t : ℝ) :
    TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) :=
  if (endFrame e (j, b)).proj = p ∧ t ∈ endTimes b R then G j t else e j t

/-- The framed curves `G` can be put into the window: they agree with the edges from `R` on, are
in `N` before, meet only at their common framed end, and leave it in general position. -/
structure IsVertexPatch (e : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) (p : S × ℝ)
    (b : Bool) (ρ R : ℝ) (N : Set (S × ℝ))
    (G : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)) : Prop where
  /-- The changed times are inside. -/
  lt : R < ρ
  /-- The end is changed. -/
  pos : 0 < R
  /-- They are framed curves. -/
  isFramedCurve : ∀ j, (endFrame e (j, b)).proj = p → IsFramedCurve (G j) (endTimes b ρ)
  /-- Outside they are the edges. -/
  eq_of_le : ∀ j, (endFrame e (j, b)).proj = p → ∀ t ∈ endTimes b ρ, R ≤ depth b t →
    G j t = e j t
  /-- Inside they stay in the set. -/
  mem : ∀ j, (endFrame e (j, b)).proj = p → ∀ t ∈ endTimes b ρ, depth b t < R → (G j t).proj ∈ N
  /-- They meet only at their ends. -/
  injOn : ∀ j j', (endFrame e (j, b)).proj = p → (endFrame e (j', b)).proj = p →
    ∀ t ∈ endTimes b ρ, ∀ t' ∈ endTimes b ρ, (G j t).proj = (G j' t').proj →
    (j = j' ∧ t = t') ∨ (t = endTime b ∧ t' = endTime b)
  /-- They have one framed end. -/
  frame : ∀ j j', (endFrame e (j, b)).proj = p → (endFrame e (j', b)).proj = p →
    G j (endTime b) = G j' (endTime b)
  /-- They leave it in general position. -/
  rays : ∀ j j', (endFrame e (j, b)).proj = p → (endFrame e (j', b)).proj = p → j ≠ j' →
    ∀ a r : ℝ, 0 < a → (show E × ℝ from curveVelocity (G j) (endTimes b ρ) (endTime b)) ≠
      a • (show E × ℝ from curveVelocity (G j') (endTimes b ρ) (endTime b)) +
        r • (show E × ℝ from (G j' (endTime b)).2)

namespace IsVertexPatch

variable {G : Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
  (hG : IsVertexPatch e p b ρ R N G)
include hG

/-- The end belongs to the times near it. -/
theorem endTime_mem_endTimes : endTime b ∈ endTimes b ρ :=
  ⟨endTime_mem_Icc b, by
    show depth b (endTime b) < ρ
    rw [depth_endTime]
    exact hG.pos.trans hG.lt⟩

/-- In the window the changed edge is the patch. -/
theorem spliceEnds_of_mem {j : Fin nE} (hj : (endFrame e (j, b)).proj = p) {t : ℝ}
    (ht : t ∈ endTimes b ρ) : spliceEnds e p b R G j t = G j t := by
  unfold spliceEnds
  split_ifs with h
  · rfl
  · exact (hG.eq_of_le j hj t ht (not_lt.1 fun h' => h ⟨hj, ht.1, h'⟩)).symm

/-- At an end at the vertex the changed edge starts like the new piece. -/
theorem spliceEnds_endTime {j : Fin nE} (hj : (endFrame e (j, b)).proj = p) :
    spliceEnds e p b R G j (endTime b) = G j (endTime b) :=
  hG.spliceEnds_of_mem hj hG.endTime_mem_endTimes

/-- Away from the window the changed edge is near the time the edge. -/
theorem eventually_spliceEnds_eq {j : Fin nE} {t : ℝ}
    (ht : (endFrame e (j, b)).proj = p → ρ ≤ depth b t) :
    spliceEnds e p b R G j =ᶠ[𝓝 t] e j := by
  by_cases hj : (endFrame e (j, b)).proj = p
  · filter_upwards [(isOpen_Ioi.preimage (IsBase.continuous_depth b)).mem_nhds
      (show R < depth b t from hG.lt.trans_le (ht hj))] with z hz
    exact if_neg fun h => absurd (show depth b z < R from h.2.2) (not_lt.2 (le_of_lt hz))
  · exact Eventually.of_forall fun z => if_neg fun h => hj h.1

/-- In the window the changed edge has the velocity of the patch. -/
theorem curveVelocity_spliceEnds_of_mem {j : Fin nE} (hj : (endFrame e (j, b)).proj = p) {t : ℝ}
    (ht : t ∈ endTimes b ρ) :
    @Eq (E × ℝ) (curveVelocity (spliceEnds e p b R G j) (Icc 0 1) t)
      (curveVelocity (G j) (endTimes b ρ) t) := by
  rw [← curveVelocity_endTimes _ ht]
  exact curveVelocity_congr ht fun r hr =>
    congrArg TotalSpace.proj (hG.spliceEnds_of_mem hj hr)

/-- The changed edges are framed curves. -/
theorem isFramedCurve_spliceEnds (h : IsWebParam n c e) (j : Fin nE) :
    IsFramedCurve (spliceEnds e p b R G j) (Icc 0 1) := by
  have hF := (h.2.1 j).1
  set F' := spliceEnds e p b R G j
  have hcases : ∀ t ∈ Icc (0 : ℝ) 1,
      ((endFrame e (j, b)).proj = p ∧ t ∈ endTimes b ρ) ∨ F' =ᶠ[𝓝 t] e j := by
    intro t ht
    by_cases hc : (endFrame e (j, b)).proj = p ∧ depth b t < ρ
    · exact .inl ⟨hc.1, ht, hc.2⟩
    · exact .inr (hG.eventually_spliceEnds_eq fun hj => not_lt.1 fun h' => hc ⟨hj, h'⟩)
  refine ⟨fun t ht => ?_, fun t ht => ?_, fun t ht => ?_⟩
  · rcases hcases t ht with ⟨hj, htm⟩ | heq
    · exact (((hG.isFramedCurve j hj).1 t htm).congr
        (fun r hr => congrArg TotalSpace.proj (hG.spliceEnds_of_mem hj hr))
        (congrArg TotalSpace.proj (hG.spliceEnds_of_mem hj htm))).mono_of_mem_nhdsWithin
          (endTimes_mem_nhdsWithin htm)
    · exact (hF.1 t ht).congr_of_eventuallyEq
        ((heq.mono fun z hz => congrArg TotalSpace.proj hz).filter_mono nhdsWithin_le_nhds)
        (congrArg TotalSpace.proj heq.self_of_nhds)
  · rcases hcases t ht with ⟨hj, htm⟩ | heq
    · exact (((hG.isFramedCurve j hj).2.1 t htm).congr (fun r hr => hG.spliceEnds_of_mem hj hr)
        (hG.spliceEnds_of_mem hj htm)).mono_of_mem_nhdsWithin (endTimes_mem_nhdsWithin htm)
    · exact (hF.2.1 t ht).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
        heq.self_of_nhds
  · rcases hcases t ht with ⟨hj, htm⟩ | heq
    · have hv := hG.curveVelocity_spliceEnds_of_mem hj htm
      have hval : @Eq (E × ℝ) (F' t).2 (G j t).2 :=
        congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
          (hG.spliceEnds_of_mem hj htm)
      have h5 : LinearIndependent ℝ ![(curveVelocity (G j) (endTimes b ρ) t : E × ℝ),
          ((G j t).2 : E × ℝ)] := (hG.isFramedCurve j hj).2.2 t htm
      rw [← hv, ← hval] at h5
      exact h5
    · have hv : @Eq (E × ℝ) (curveVelocity F' (Icc 0 1) t) (curveVelocity (e j) (Icc 0 1) t) :=
        curveVelocity_congr_nhds heq
      have hval : @Eq (E × ℝ) (F' t).2 (e j t).2 :=
        congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
          heq.self_of_nhds
      have h5 : LinearIndependent ℝ ![(curveVelocity (e j) (Icc 0 1) t : E × ℝ),
          ((e j t).2 : E × ℝ)] := hF.2.2 t ht
      rw [← hv, ← hval] at h5
      exact h5

variable (hW : IsVertexWindow c e p b ρ N)
include hW

/-- A time of an edge is in the window, or there the changed edge is the edge and outside `N`. -/
theorem cases (j : Fin nE) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ((endFrame e (j, b)).proj = p ∧ t ∈ endTimes b ρ) ∨
      ((e j t).proj ∉ N ∧ spliceEnds e p b R G j =ᶠ[𝓝 t] e j) := by
  by_cases hc : (endFrame e (j, b)).proj = p ∧ depth b t < ρ
  · exact .inl ⟨hc.1, ht, hc.2⟩
  · exact .inr ⟨fun hN => hc (hW.only j t ht hN),
      hG.eventually_spliceEnds_eq fun hj => not_lt.1 fun h' => hc ⟨hj, h'⟩⟩

/-- An end away from the point keeps its framed point and velocity. -/
theorem endFrame_of_ne {y : Fin nE × Bool} (hy : (endFrame e y).proj ≠ p) :
    endFrame (spliceEnds e p b R G) y = endFrame e y ∧
      @Eq (E × ℝ) (endVelocity (spliceEnds e p b R G) y) (endVelocity e y) ∧
      (endFrame e y).proj ∉ N := by
  rcases hG.cases hW y.1 (endTime_mem_Icc y.2) with ⟨hj, ht⟩ | ⟨hN, heq⟩
  · obtain ⟨j, b'⟩ := y
    obtain rfl : b' = b :=
      eq_of_ne_endTime (by linarith [hW.lt_half]) ht.2
    exact absurd hj hy
  · exact ⟨heq.self_of_nhds, curveVelocity_congr_nhds heq, hN⟩

/-- An end at the point is one end of the patch. -/
theorem endFrame_of_eq {y : Fin nE × Bool} (hy : (endFrame e y).proj = p) :
    endFrame (spliceEnds e p b R G) y = G y.1 (endTime b) ∧
      @Eq (E × ℝ) (endVelocity (spliceEnds e p b R G) y)
        (curveVelocity (G y.1) (endTimes b ρ) (endTime b)) ∧
      (G y.1 (endTime b)).proj ∈ N := by
  obtain ⟨j, b'⟩ := y
  obtain rfl : b' = b := hW.dir (j, b') hy
  refine ⟨hG.spliceEnds_endTime hy, hG.curveVelocity_spliceEnds_of_mem hy hG.endTime_mem_endTimes,
    hG.mem j hy _ hG.endTime_mem_endTimes ?_⟩
  rw [depth_endTime]
  exact hG.pos

/-- The ends at one point are the old ones, or the old ones at the vertex. -/
theorem endFrame_eq_iff (x y : Fin nE × Bool) :
    (endFrame (spliceEnds e p b R G) y).proj = (endFrame (spliceEnds e p b R G) x).proj ↔
      (endFrame e y).proj = (endFrame e x).proj := by
  by_cases hx : (endFrame e x).proj = p <;> by_cases hy : (endFrame e y).proj = p
  · rw [(hG.endFrame_of_eq hW hx).1, (hG.endFrame_of_eq hW hy).1, hx, hy]
    obtain ⟨jx, bx⟩ := x
    obtain ⟨jy, by'⟩ := y
    obtain rfl : bx = b := hW.dir (jx, bx) hx
    obtain rfl : by' = bx := hW.dir (jy, by') hy
    exact iff_of_true (congrArg TotalSpace.proj (hG.frame jy jx hy hx)) rfl
  · rw [(hG.endFrame_of_ne hW hy).1, (hG.endFrame_of_eq hW hx).1, hx]
    exact iff_of_false (fun h => (hG.endFrame_of_ne hW hy).2.2 (h ▸ (hG.endFrame_of_eq hW hx).2.2))
      hy
  · rw [(hG.endFrame_of_ne hW hx).1, (hG.endFrame_of_eq hW hy).1, hy]
    exact iff_of_false (fun h => (hG.endFrame_of_ne hW hx).2.2 (h ▸ (hG.endFrame_of_eq hW hy).2.2))
      (Ne.symm hx)
  · rw [(hG.endFrame_of_ne hW hx).1, (hG.endFrame_of_ne hW hy).1]

/-- **The changed web.** -/
theorem isWebParam (h : IsWebParam n c e) : IsWebParam n c (spliceEnds e p b R G) := by
  set e' := spliceEnds e p b R G
  have hnear : ∀ j, (endFrame e (j, b)).proj = p → ∀ t ∈ endTimes b ρ,
      (e' j t).proj ∈ N ∨ e' j t = e j t := by
    intro j hj t ht
    rw [show e' j t = G j t from hG.spliceEnds_of_mem hj ht]
    rcases lt_or_ge (depth b t) R with hR | hR
    exacts [.inl (hG.mem j hj t ht hR), .inr (hG.eq_of_le j hj t ht hR)]
  have hend : ∀ {t : ℝ}, t = endTime b → t = 0 ∨ t = 1 := fun h => by
    cases b <;> simp [h, endTime]
  have hint : ∀ y, (endFrame e y).proj = p → (endFrame e' y).proj.1 ∈ I.interior S := fun y hy => by
    rw [(hG.endFrame_of_eq hW hy).1]
    exact hW.interior _ (hG.endFrame_of_eq hW hy).2.2
  have hnb : ∀ x, (endFrame e' x).proj.1 ∈ I.boundary S →
      endFrame e' x = endFrame e x := fun x hx => by
    by_cases hp : (endFrame e x).proj = p
    · exact absurd hx (Set.disjoint_left.1 (I.disjoint_interior_boundary (M := S)) (hint x hp))
    · exact (hG.endFrame_of_ne hW hp).1
  refine ⟨h.1, fun j => ⟨hG.isFramedCurve_spliceEnds h j, fun t ht => ?_⟩, h.2.2.1,
    fun i j t t' ht' => ?_, fun j j' t ht t' ht' heq => ?_, fun x hx => ?_,
    fun x y hx hy hc hh => ?_, fun x hx => ?_⟩
  · rcases hG.cases hW j (Ioo_subset_Icc_self ht) with ⟨hj, htm⟩ | ⟨-, heq⟩
    · rcases hnear j hj t htm with hN | hN
      · exact hW.interior _ hN
      · rw [hN]
        exact (h.2.1 j).2 t ht
    · rw [show e' j t = e j t from heq.self_of_nhds]
      exact (h.2.1 j).2 t ht
  · intro hct
    rcases hG.cases hW j ht' with ⟨hj, htm⟩ | ⟨-, heq⟩
    · rcases hnear j hj t' htm with hN | hN
      · exact hW.circle i t (hct ▸ hN)
      · exact h.2.2.2.1 i j t t' ht' (by rw [hct, hN])
    · exact h.2.2.2.1 i j t t' ht' (by rw [hct, show e' j t' = e j t' from heq.self_of_nhds])
  · rcases hG.cases hW j ht with ⟨hj, htm⟩ | ⟨hN₁, heq₁⟩ <;>
      rcases hG.cases hW j' ht' with ⟨hj', htm'⟩ | ⟨hN₂, heq₂⟩
    · rw [show e' j t = G j t from hG.spliceEnds_of_mem hj htm,
        show e' j' t' = G j' t' from hG.spliceEnds_of_mem hj' htm'] at heq
      rcases hG.injOn j j' hj hj' t htm t' htm' heq with h' | ⟨rfl, rfl⟩
      · exact .inl h'
      · exact .inr ⟨hend rfl, hend rfl, hint (j, b) hj⟩
    · rw [show e' j' t' = e j' t' from heq₂.self_of_nhds] at heq
      rcases hnear j hj t htm with hN | hN
      · exact absurd (heq ▸ hN) hN₂
      · rw [hN] at heq ⊢
        exact h.2.2.2.2.1 j j' t ht t' ht' heq
    · rw [show e' j t = e j t from heq₁.self_of_nhds] at heq ⊢
      rcases hnear j' hj' t' htm' with hN | hN
      · exact absurd (heq ▸ hN) hN₁
      · rw [hN] at heq
        exact h.2.2.2.2.1 j j' t ht t' ht' heq
    · rw [show e' j t = e j t from heq₁.self_of_nhds] at heq ⊢
      rw [show e' j' t' = e j' t' from heq₂.self_of_nhds] at heq
      exact h.2.2.2.2.1 j j' t ht t' ht' heq
  · have h1 := hnb x hx
    rw [h1] at hx
    obtain ⟨r, hr, hr'⟩ := h.2.2.2.2.2.1 x hx
    exact ⟨r, hr, (congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ))
      h1).trans hr'⟩
  · have hbx := hnb x hx
    have hby := hnb y hy
    rw [hbx] at hx hc hh
    rw [hby] at hy hc hh
    exact h.2.2.2.2.2.2.1 x y hx hy hc hh
  · have hxi : (endFrame e x).proj.1 ∈ I.interior S := by
      by_cases hp : (endFrame e x).proj = p
      · rw [hp]
        exact hW.interior _ hW.mem
      · rwa [← (hG.endFrame_of_ne hW hp).1]
    obtain ⟨hcard, hv⟩ := h.2.2.2.2.2.2.2 x hxi
    refine ⟨?_, fun y hy => ?_⟩
    · rw [Set.ext (fun y => hG.endFrame_eq_iff hW x y) (a := {y | (endFrame e' y).proj =
        (endFrame e' x).proj}) (b := {y | (endFrame e y).proj = (endFrame e x).proj})]
      exact hcard
    rw [hG.endFrame_eq_iff hW] at hy
    obtain ⟨h1, h2, h3⟩ := hv y hy
    by_cases hxp : (endFrame e x).proj = p
    · have hyp : (endFrame e y).proj = p := hy.trans hxp
      obtain ⟨hex, hvx, -⟩ := hG.endFrame_of_eq hW hxp
      obtain ⟨hey, hvy, -⟩ := hG.endFrame_of_eq hW hyp
      obtain ⟨jx, bx⟩ := x
      obtain ⟨jy, by'⟩ := y
      obtain rfl : bx = b := hW.dir (jx, bx) hxp
      obtain rfl : by' = bx := hW.dir (jy, by') hyp
      have hf := hG.frame jy jx hyp hxp
      refine ⟨rfl, hey.trans (hf.trans hex.symm), ?_⟩
      by_cases hj : jy = jx
      · exact .inl (by rw [hj])
      · refine .inr fun a r ha => ?_
        rw [hvy, hvx, show @Eq (E × ℝ) (endFraming e' (jx, by')) (G jx (endTime by')).2 from
          congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) hex]
        exact hG.rays jy jx hyp hxp hj a r ha
    · have hyp : (endFrame e y).proj ≠ p := hy.symm ▸ hxp
      obtain ⟨hex, hvx, -⟩ := hG.endFrame_of_ne hW hxp
      obtain ⟨hey, hvy, -⟩ := hG.endFrame_of_ne hW hyp
      refine ⟨h1, hey.trans (h2.trans hex.symm), h3.imp_right fun h4 a r ha => ?_⟩
      rw [hvy, hvx, show @Eq (E × ℝ) (endFraming e' x) (endFraming e x) from
          congrArg (fun z : TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) => (z.2 : E × ℝ)) hex]
      exact h4 a r ha

/-- A point of the changed web outside the set is a point of the web. -/
theorem mem_carrier_of_splice {z : S × ℝ}
    (hz : z ∈ Sigma.fst '' webFrames c (spliceEnds e p b R G)) (hzN : z ∉ N) :
    z ∈ Sigma.fst '' webFrames c e := by
  rcases mem_fst_webFrames_iff.1 hz with ⟨i, t, ht⟩ | ⟨j, t, ht, rfl⟩
  · exact mem_fst_webFrames_iff.2 (.inl ⟨i, t, ht⟩)
  refine mem_fst_webFrames_iff.2 (.inr ⟨j, t, ht, ?_⟩)
  rcases hG.cases hW j ht with ⟨hj, htm⟩ | ⟨-, heq⟩
  · rw [hG.spliceEnds_of_mem hj htm] at hzN ⊢
    rcases lt_or_ge (depth b t) R with hR | hR
    · exact absurd (hG.mem j hj t htm hR) hzN
    · rw [hG.eq_of_le j hj t htm hR]
  · rw [heq.self_of_nhds]

/-- A point of the changed web in the set is a point of a patch. -/
theorem exists_of_mem_carrier {z : S × ℝ}
    (hz : z ∈ Sigma.fst '' webFrames c (spliceEnds e p b R G)) (hzN : z ∈ N) :
    ∃ j, (endFrame e (j, b)).proj = p ∧ ∃ t ∈ endTimes b ρ, (G j t).proj = z := by
  rcases mem_fst_webFrames_iff.1 hz with ⟨i, t, rfl⟩ | ⟨j, t, ht, rfl⟩
  · exact absurd hzN (hW.circle i t)
  rcases hG.cases hW j ht with ⟨hj, htm⟩ | ⟨hN, heq⟩
  · exact ⟨j, hj, t, htm, congrArg TotalSpace.proj (hG.spliceEnds_of_mem hj htm).symm⟩
  · exact absurd (heq.self_of_nhds ▸ hzN) hN

/-- An event of the changed web is an event of the web outside the set, a critical point of a
patch or its end. -/
theorem mem_sweepEvents_of_splice {ψ : Coords → S × ℝ} {U : Set Coords} {d : ℝ} {z : Coords}
    (hz : z ∈ sweepEvents ψ U d c (spliceEnds e p b R G)) :
    (z ∈ sweepEvents ψ U d c e ∧ ψ z ∉ N) ∨
      ∃ j, (endFrame e (j, b)).proj = p ∧ ∃ t ∈ endTimes b ρ, (G j t).proj = ψ z ∧
        (t = endTime b ∨ (t ≠ endTime b ∧ deriv (coordX ψ (G j)) t = 0)) := by
  obtain ⟨hzU, hzd, h⟩ := hz
  rcases h with ⟨i, t, hit, hd0⟩ | ⟨j, t, ht, hjt, hd0⟩ | ⟨x, hx⟩
  · exact .inl ⟨⟨hzU, hzd, .inl ⟨i, t, hit, hd0⟩⟩, hit ▸ hW.circle i t⟩
  · rcases hG.cases hW j (Ioo_subset_Icc_self ht) with ⟨hj, htm⟩ | ⟨hN, heq⟩
    · have hne : t ≠ endTime b := by cases b <;> simp [endTime, ht.1.ne', ht.2.ne]
      refine .inr ⟨j, hj, t, htm, by rw [← hG.spliceEnds_of_mem hj htm]; exact hjt,
        .inr ⟨hne, ?_⟩⟩
      have h1 : coordX ψ (spliceEnds e p b R G j) =ᶠ[𝓝 t] coordX ψ (G j) := by
        filter_upwards [Ioo_mem_nhds ht.1 ht.2,
          (isOpen_Iio.preimage (IsBase.continuous_depth b)).mem_nhds htm.2] with r hr hr'
        rw [coordX, coordX, hG.spliceEnds_of_mem hj ⟨Ioo_subset_Icc_self hr, hr'⟩]
      rw [← h1.deriv_eq]
      exact hd0
    · have hpt : (e j t).proj = ψ z := by rw [← heq.self_of_nhds]; exact hjt
      refine .inl ⟨⟨hzU, hzd, .inr (.inl ⟨j, t, ht, hpt, ?_⟩)⟩, hpt ▸ hN⟩
      rw [← hd0]
      refine EventuallyEq.deriv_eq ?_
      filter_upwards [heq] with r hr
      rw [coordX, coordX, hr]
  · by_cases hxp : (endFrame e x).proj = p
    · obtain ⟨j, b'⟩ := x
      obtain rfl : b' = b := hW.dir (j, b') hxp
      exact .inr ⟨j, hxp, _, hG.endTime_mem_endTimes, by
        rw [← hx, (hG.endFrame_of_eq hW hxp).1], .inl rfl⟩
    · obtain ⟨hex, -, hN⟩ := hG.endFrame_of_ne hW hxp
      rw [hex] at hx
      exact .inl ⟨⟨hzU, hzd, .inr (.inr ⟨x, hx⟩)⟩, hx ▸ hN⟩

end IsVertexPatch

/-- A smooth family of patches gives a smooth family of changed edges. -/
theorem contMDiffOn_spliceEnds (h : IsWebParam n c e)
    {G : ℝ → Fin nE → ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ)}
    (hG : ∀ u, IsVertexPatch e p b ρ R N (G u)) (j : Fin nE)
    (hGs : (endFrame e (j, b)).proj = p →
      ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞ (fun z : ℝ × ℝ => (G z.1 j z.2).proj)
          (univ ×ˢ endTimes b ρ) ∧
        ContinuousOn (fun z : ℝ × ℝ => G z.1 j z.2) (univ ×ˢ endTimes b ρ)) :
    ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
        (fun z : ℝ × ℝ => (spliceEnds e p b R (G z.1) j z.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun z : ℝ × ℝ => spliceEnds e p b R (G z.1) j z.2) (univ ×ˢ Icc 0 1) := by
  set F : ℝ × ℝ → TangentBundle (I.prod 𝓘(ℝ, ℝ)) (S × ℝ) := fun z =>
    spliceEnds e p b R (G z.1) j z.2
  have hold : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) (I.prod 𝓘(ℝ, ℝ)) ∞
      (fun z : ℝ × ℝ => (e j z.2).proj) (univ ×ˢ Icc 0 1) ∧
      ContinuousOn (fun z : ℝ × ℝ => e j z.2) (univ ×ˢ Icc 0 1) :=
    ⟨(h.2.1 j).1.1.comp contDiff_snd.contMDiff.contMDiffOn fun z hz => hz.2,
      (h.2.1 j).1.2.1.comp continuousOn_snd fun z hz => hz.2⟩
  have hwin : ∀ z ∈ (univ : Set ℝ) ×ˢ Icc (0 : ℝ) 1,
      ((endFrame e (j, b)).proj = p ∧ z.2 ∈ endTimes b ρ ∧
        (univ : Set ℝ) ×ˢ endTimes b ρ ∈ 𝓝[univ ×ˢ Icc (0 : ℝ) 1] z) ∨
      F =ᶠ[𝓝 z] fun y => e j y.2 := by
    intro z hz
    by_cases hc : (endFrame e (j, b)).proj = p ∧ depth b z.2 < ρ
    · refine .inl ⟨hc.1, ⟨hz.2, hc.2⟩, ?_⟩
      filter_upwards [self_mem_nhdsWithin, mem_nhdsWithin_of_mem_nhds
        ((isOpen_Iio.preimage ((IsBase.continuous_depth b).comp continuous_snd)).mem_nhds hc.2)]
          with y
        hy hy'
      exact ⟨trivial, hy.2, hy'⟩
    · refine .inr ?_
      by_cases hj : (endFrame e (j, b)).proj = p
      · filter_upwards [(isOpen_Ioi.preimage
            ((IsBase.continuous_depth b).comp continuous_snd)).mem_nhds
          (show R < depth b z.2 from (hG 0).lt.trans_le (not_lt.1 fun h' => hc ⟨hj, h'⟩))] with y hy
        exact if_neg fun h' =>
          absurd (show depth b y.2 < R from h'.2.2) (not_lt.2 (le_of_lt hy))
      · exact Eventually.of_forall fun y => if_neg fun h' => hj h'.1
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩ <;> rcases hwin z hz with ⟨hj, hzm, hn⟩ | heq
  · exact (((hGs hj).1 z ⟨trivial, hzm⟩).congr
      (fun y hy => congrArg TotalSpace.proj ((hG y.1).spliceEnds_of_mem hj hy.2))
      (congrArg TotalSpace.proj ((hG z.1).spliceEnds_of_mem hj hzm))).mono_of_mem_nhdsWithin hn
  · exact (hold.1 z hz).congr_of_eventuallyEq
      ((heq.mono fun y hy => congrArg TotalSpace.proj hy).filter_mono nhdsWithin_le_nhds)
      (congrArg TotalSpace.proj heq.self_of_nhds)
  · exact (((hGs hj).2 z ⟨trivial, hzm⟩).congr (fun y hy => (hG y.1).spliceEnds_of_mem hj hy.2)
      ((hG z.1).spliceEnds_of_mem hj hzm)).mono_of_mem_nhdsWithin hn
  · exact (hold.2 z hz).congr_of_eventuallyEq (heq.filter_mono nhdsWithin_le_nhds)
      heq.self_of_nhds

end Skein.SLnCut
