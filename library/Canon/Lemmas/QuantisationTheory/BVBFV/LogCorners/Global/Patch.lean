/-
Maps of pieces of the half space to a manifold made of translated charts.
-/
import Canon.Lemmas.FieldTheory.BVBFV.Faces.Chart

/-!
# Patches

Finitely many charts of a manifold with boundary, translated horizontally to disjoint places in
the half space, form one map of an open piece of the half space to the manifold.  So configurations
near any given one are read by one such map.

## Main definitions

* `QuantisationTheory.BVBFV.Patch`: these maps.
* `QuantisationTheory.BVBFV.Patch.tangentMap`: their differentials.

## Main results

* `QuantisationTheory.BVBFV.Patch.exists_patch_insert`: a patch can be changed away from finitely
  many of its points to reach one point more.
* `QuantisationTheory.BVBFV.exists_patch`: finitely many points lie in one patch.

This file contains lemmas and auxiliary definitions only.
-/

open Set Filter
open BVBFV
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ}

/-- A map of an open piece of the half space to `M` which is near each point the inverse of a
chart after a horizontal translation, with its restriction to the boundary. -/
structure Patch (Q : PolarisedManifold n) where
  /-- The piece. -/
  domain : Set (EuclideanSpace ℝ (Fin (n + 1)))
  /-- It is open. -/
  isOpen_domain : IsOpen domain
  /-- The map. -/
  toM : EuclideanSpace ℝ (Fin (n + 1)) → Q.M
  /-- The map on the hyperplane. -/
  toN : EuclideanSpace ℝ (Fin n) → Q.N
  /-- It is that of the map. -/
  incl_toN : ∀ h, horizontalLift n h ∈ domain → Q.incl (toN h) = toM (horizontalLift n h)
  /-- It is smooth. -/
  contMDiffAt_toN : ∀ h, horizontalLift n h ∈ domain →
    ContMDiffAt 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) ∞ toN h
  /-- Locally the map is a translated chart. -/
  exists_chart : ∀ u ∈ domain, 0 ≤ u 0 → ∃ (x₀ : Q.M) (v : EuclideanSpace ℝ (Fin (n + 1)))
    (O : Set (EuclideanSpace ℝ (Fin (n + 1)))), IsOpen O ∧ u ∈ O ∧ v 0 = 0 ∧
      ∀ u' ∈ O, 0 ≤ u' 0 → u' - v ∈ (extChartAt (𝓡∂ (n + 1)) x₀).target ∧
        toM u' = (extChartAt (𝓡∂ (n + 1)) x₀).symm (u' - v)
  /-- Different points have different images. -/
  injOn : InjOn toM (domain ∩ {u | 0 ≤ u 0})

namespace Patch

variable {Q : PolarisedManifold n} (C : Patch Q)

/-- The differential of the map within the half space. -/
def tangentMap (u : EuclideanSpace ℝ (Fin (n + 1))) :
    EuclideanSpace ℝ (Fin (n + 1)) →L[ℝ] EuclideanSpace ℝ (Fin (n + 1)) :=
  mfderivWithin 𝓘(ℝ, EuclideanSpace ℝ (Fin (n + 1))) (𝓡∂ (n + 1)) C.toM {u | 0 ≤ u 0} u

/-- The differential on the hyperplane. -/
def tangentMapN (h : EuclideanSpace ℝ (Fin n)) :
    EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n) :=
  mfderiv 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) (𝓡 n) C.toN h

/-- The map is continuous on the piece within the half space. -/
theorem continuousWithinAt_toM {u : EuclideanSpace ℝ (Fin (n + 1))} (hu : u ∈ C.domain)
    (h0 : 0 ≤ u 0) : ContinuousWithinAt C.toM {u | 0 ≤ u 0} u := by
  obtain ⟨x₀, v, O, hO, huO, -, hC⟩ := C.exists_chart u hu h0
  refine ContinuousWithinAt.mono_of_mem_nhdsWithin (t := {u | 0 ≤ u 0} ∩ O) ?_
    (inter_mem_nhdsWithin _ (hO.mem_nhds huO))
  refine ((continuousOn_extChartAt_symm x₀).comp (continuous_sub_right v).continuousOn
    fun w hw => (hC w hw.2 hw.1).1).congr (fun w hw => (hC w hw.2 hw.1).2) u ⟨h0, huO⟩

/-- The empty patch. -/
def empty (x : Q.M) (y : Q.N) : Patch Q where
  domain := ∅
  isOpen_domain := isOpen_empty
  toM _ := x
  toN _ := y
  incl_toN _ h := h.elim
  contMDiffAt_toN _ h := h.elim
  exists_chart _ h := h.elim
  injOn _ h := h.1.elim

/-- **One point more.**  Given finitely many points of a patch and a point of `M` there is a
patch which agrees with the given one near these points and reaches this point. -/
theorem exists_patch_insert (hn : 1 ≤ n) (hN : Nonempty Q.N) {A : Set (EuclideanSpace ℝ (Fin (n + 1)))}
    (hA : A.Finite) (hAC : ∀ a ∈ A, a ∈ C.domain ∧ 0 ≤ a 0) (p : Q.M) :
    ∃ (C' : Patch Q) (O : Set (EuclideanSpace ℝ (Fin (n + 1)))),
      IsOpen O ∧ A ⊆ O ∧ O ⊆ C.domain ∧ O ⊆ C'.domain ∧
      (∀ u ∈ O, C'.toM u = C.toM u) ∧ (∀ h, horizontalLift n h ∈ O → C'.toN h = C.toN h) ∧
      ∃ u ∈ C'.domain, 0 ≤ u 0 ∧ C'.toM u = p := by
  classical
  by_cases hp : p ∈ C.toM '' A
  · obtain ⟨a, ha, rfl⟩ := hp
    exact ⟨C, C.domain, C.isOpen_domain, fun a ha => (hAC a ha).1, subset_rfl, subset_rfl,
      fun _ _ => rfl, fun _ _ => rfl, a, (hAC a ha).1, (hAC a ha).2, rfl⟩
  -- disjoint neighbourhoods of the images and of the new point
  obtain ⟨WA, Wp, hWA, hWp, hAW, hpW, hdisj⟩ := SeparatedNhds.of_isCompact_isCompact
    (hA.image C.toM).isCompact isCompact_singleton (Set.disjoint_singleton_right.2 hp)
  have hball : ∀ a ∈ A, ∃ r : ℝ, 0 < r ∧ r ≤ 1 ∧
      Metric.ball a r ⊆ C.domain ∧ ∀ u ∈ Metric.ball a r, 0 ≤ u 0 → C.toM u ∈ WA := by
    intro a ha
    obtain ⟨r₁, hr₁, hb₁⟩ := Metric.isOpen_iff.1 C.isOpen_domain a (hAC a ha).1
    obtain ⟨r₂, hr₂, hb₂⟩ := Metric.mem_nhdsWithin_iff.1
      ((C.continuousWithinAt_toM (hAC a ha).1 (hAC a ha).2).preimage_mem_nhdsWithin
        (hWA.mem_nhds (hAW (mem_image_of_mem _ ha))))
    exact ⟨min 1 (min r₁ r₂), by positivity, min_le_left _ _,
      (Metric.ball_subset_ball ((min_le_right _ _).trans (min_le_left _ _))).trans hb₁,
      fun u hu hu0 => hb₂ ⟨Metric.ball_subset_ball
        ((min_le_right _ _).trans (min_le_right _ _)) hu, hu0⟩⟩
  choose! r hr hr1 hrd hrW using hball
  set O := ⋃ a ∈ A, Metric.ball a (r a) with hOdef
  obtain ⟨R, hR⟩ := hA.isBounded.exists_norm_le
  -- the translated chart at the new point
  set e := extChartAt (𝓡∂ (n + 1)) p
  have he : e p ∈ e.target := mem_extChartAt_target p
  have he0 : 0 ≤ e p 0 := by
    have := extChartAt_target_subset_range (I := 𝓡∂ (n + 1)) p he
    rwa [range_modelWithCornersEuclideanHalfSpace] at this
  have hbd : e p 0 = 0 ↔ p ∈ range Q.incl := by
    rw [Q.isBoundary.2.2.1]
    exact (Manifold.HalfSpace.isBoundaryPoint_iff_extChartAt_apply_zero
      (mem_chart_source _ p)).symm
  have hin : ∀ᶠ w in 𝓝[range (𝓡∂ (n + 1))] e p, w ∈ e.target ∧ e.symm w ∈ Wp := by
    refine inter_mem (extChartAt_target_mem_nhdsWithin p) (nhdsWithin_le_nhds ?_)
    refine (continuousAt_extChartAt_symm p).preimage_mem_nhds ?_
    rw [extChartAt_to_inv]
    exact hWp.mem_nhds (hpW rfl)
  obtain ⟨δ, hδ, hball'⟩ := Metric.mem_nhdsWithin_iff.1 hin
  set δ' := if e p 0 = 0 then min 1 δ else min (min 1 δ) (e p 0) with hδ'def
  have hδ' : 0 < δ' ∧ δ' ≤ 1 ∧ δ' ≤ δ ∧ (e p 0 ≠ 0 → δ' ≤ e p 0) := by
    rw [hδ'def]
    split_ifs with h
    · exact ⟨by positivity, min_le_left _ _, min_le_right _ _, fun h' => absurd h h'⟩
    · exact ⟨lt_min (by positivity) (lt_of_le_of_ne he0 (Ne.symm h)),
        (min_le_left _ _).trans (min_le_left _ _), (min_le_left _ _).trans (min_le_right _ _),
        fun _ => min_le_right _ _⟩
  set v : EuclideanSpace ℝ (Fin (n + 1)) :=
    EuclideanSpace.single (Fin.last n) (|R| + ‖e p‖ + 3) with hvdef
  have hlast : (0 : Fin (n + 1)) ≠ Fin.last n := by
    intro h
    have := congrArg Fin.val h
    simp at this
    omega
  have hv0 : v 0 = 0 := by simp [hvdef, hlast]
  have hvn : ‖v‖ = |R| + ‖e p‖ + 3 := by
    rw [hvdef, EuclideanSpace.single, PiLp.norm_single, Real.norm_eq_abs, abs_of_pos]
    positivity
  set O' := Metric.ball (e p + v) δ'
  have hdisjO : ∀ u ∈ O', u ∉ O := by
    intro u hu hu'
    obtain ⟨a, ha, hua⟩ : ∃ a ∈ A, u ∈ Metric.ball a (r a) := by simpa [hOdef] using hu'
    rw [Metric.mem_ball, dist_eq_norm] at hu hua
    have h1 : ‖u‖ ≤ ‖u - a‖ + ‖a‖ := norm_le_norm_sub_add u a
    have h2 : ‖v‖ ≤ ‖u - (e p + v)‖ + ‖u‖ + ‖e p‖ := by
      calc ‖v‖ = ‖-(u - (e p + v)) + u + -e p‖ := by congr 1; abel
        _ ≤ _ := (norm_add₃_le).trans (by rw [norm_neg, norm_neg])
    have := hr1 a ha
    have := hR a ha
    have := le_abs_self R
    linarith [hδ'.2.1]
  have hshift : ∀ u ∈ O', 0 ≤ u 0 → u - v ∈ e.target ∧ e.symm (u - v) ∈ Wp := by
    intro u hu hu0
    refine hball' ⟨?_, ?_⟩
    · rw [Metric.mem_ball, dist_eq_norm] at hu ⊢
      rw [show u - v - e p = u - (e p + v) by abel]
      exact hu.trans_le hδ'.2.2.1
    · rw [range_modelWithCornersEuclideanHalfSpace]
      simpa [hv0] using hu0
  -- the boundary piece
  have hO'N : ∀ h, horizontalLift n h ∈ O' → ∃ y₀, Q.incl y₀ = p := by
    intro h hh
    refine hbd.1 ?_
    by_contra hne
    rw [Metric.mem_ball, dist_eq_norm] at hh
    have h1 := PiLp.norm_apply_le (horizontalLift n h - (e p + v)) (0 : Fin (n + 1))
    simp [hv0, abs_of_nonneg he0] at h1
    linarith [hδ'.2.2.2 hne]
  set y₀ : Q.N := if h : ∃ y₀, Q.incl y₀ = p then h.choose else hN.some with hy₀
  have hy₀p : ∀ h, horizontalLift n h ∈ O' → Q.incl y₀ = p := fun h hh => by
    rw [hy₀, dif_pos (hO'N h hh)]
    exact (hO'N h hh).choose_spec
  have hrange : ∀ h, horizontalLift n h ∈ O' →
      h - horizontalPart v ∈ boundaryCoordRange Q y₀ ∧
        horizontalLift n (h - horizontalPart v) = horizontalLift n h - v := by
    intro h hh
    have hl : horizontalLift n (h - horizontalPart v) = horizontalLift n h - v := by
      rw [map_sub, horizontalLift_horizontalPart hv0]
    refine ⟨?_, hl⟩
    rw [boundaryCoordRange, mem_preimage, hl, hy₀p h hh]
    exact (hshift _ hh (by simp)).1
  have hOd : O ⊆ C.domain := by
    simp only [hOdef, iUnion_subset_iff]
    exact hrd
  have hOo : IsOpen O := isOpen_biUnion fun a _ => Metric.isOpen_ball
  refine ⟨⟨O ∪ O', hOo.union Metric.isOpen_ball,
      fun u => if u ∈ O then C.toM u else e.symm (u - v),
      fun h => if horizontalLift n h ∈ O then C.toN h else
        boundaryParam Q y₀ (h - horizontalPart v),
      fun h hh => ?_, fun h hh => ?_, fun u hu hu0 => ?_, ?_⟩, O, hOo,
    fun a ha => by
      simp only [hOdef, mem_iUnion]
      exact ⟨a, ha, Metric.mem_ball_self (hr a ha)⟩,
    hOd, subset_union_left, fun u hu => if_pos hu, fun h hh => if_pos hh,
    e p + v, Or.inr (Metric.mem_ball_self hδ'.1), by simpa [hv0] using he0, ?_⟩
  · rcases hh with hh | hh
    · rw [if_pos hh, if_pos hh]
      exact C.incl_toN h (hOd hh)
    · rw [if_neg (hdisjO _ hh), if_neg (hdisjO _ hh), incl_boundaryParam (hrange h hh).1,
        hy₀p h hh, (hrange h hh).2]
  · rcases hh with hh | hh
    · refine (C.contMDiffAt_toN h (hOd hh)).congr_of_eventuallyEq ?_
      filter_upwards [(hOo.preimage (horizontalLift n).continuous).mem_nhds hh] with h' hh'
      exact if_pos hh'
    · refine ((contMDiffAt_boundaryParam (hrange h hh).1).comp h
        (contDiff_id.sub contDiff_const).contMDiff.contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [(Metric.isOpen_ball.preimage (horizontalLift n).continuous).mem_nhds hh]
        with h' hh'
      exact if_neg (hdisjO _ hh')
  · rcases hu with hu | hu
    · obtain ⟨x₀, w, B, hB, huB, hw0, hBC⟩ := C.exists_chart u (hOd hu) hu0
      refine ⟨x₀, w, B ∩ O, hB.inter hOo, ⟨huB, hu⟩, hw0, fun u' hu' h0' => ?_⟩
      rw [if_pos hu'.2]
      exact hBC u' hu'.1 h0'
    · exact ⟨p, v, O', Metric.isOpen_ball, hu, hv0, fun u' hu' h0' =>
        ⟨(hshift u' hu' h0').1, if_neg (hdisjO _ hu')⟩⟩
  · intro u hu w hw huw
    obtain ⟨hu, hu0⟩ := hu
    obtain ⟨hw, hw0⟩ := hw
    have hWOA : ∀ u ∈ O, 0 ≤ u 0 → C.toM u ∈ WA := fun u hu hu0 => by
      obtain ⟨a, ha, hua⟩ : ∃ a ∈ A, u ∈ Metric.ball a (r a) := by simpa [hOdef] using hu
      exact hrW a ha u hua hu0
    rcases hu with hu | hu <;> rcases hw with hw | hw
    · simp only [if_pos hu, if_pos hw] at huw
      exact C.injOn ⟨hOd hu, hu0⟩ ⟨hOd hw, hw0⟩ huw
    · simp only [if_pos hu, if_neg (hdisjO _ hw)] at huw
      exact absurd (huw ▸ (hshift w hw hw0).2) (Set.disjoint_left.1 hdisj (hWOA u hu hu0))
    · simp only [if_neg (hdisjO _ hu), if_pos hw] at huw
      exact absurd (huw ▸ (hshift u hu hu0).2)
        (Set.disjoint_left.1 hdisj (hWOA w hw hw0))
    · simp only [if_neg (hdisjO _ hu), if_neg (hdisjO _ hw)] at huw
      exact sub_left_injective (e.symm.injOn (hshift u hu hu0).1 (hshift w hw hw0).1 huw)
  · show (if e p + v ∈ O then _ else _) = p
    rw [if_neg (hdisjO _ (Metric.mem_ball_self hδ'.1)), add_sub_cancel_right]
    exact extChartAt_to_inv p

end Patch

/-- **Finitely many points lie in one patch.** -/
theorem exists_patch (hn : 1 ≤ n) {Q : PolarisedManifold n} (hN : Nonempty Q.N) (A : Finset Q.M) :
    ∃ C : Patch Q, ∀ p ∈ A, ∃ u ∈ C.domain, 0 ≤ u 0 ∧ C.toM u = p := by
  classical
  induction A using Finset.induction_on with
  | empty => exact ⟨Patch.empty (Q.incl hN.some) hN.some, by simp⟩
  | insert p A _ ih =>
    obtain ⟨C, hC⟩ := ih
    choose! u hu hu0 hup using hC
    obtain ⟨C', O, -, hAO, -, hOC', heq, -, hp⟩ := C.exists_patch_insert hn hN
      (A.finite_toSet.image u) (by rintro _ ⟨q, hq, rfl⟩; exact ⟨hu q hq, hu0 q hq⟩) p
    refine ⟨C', fun q hq => ?_⟩
    rcases Finset.mem_insert.1 hq with rfl | hq
    · exact hp
    · exact ⟨u q, hOC' (hAO (mem_image_of_mem u hq)), hu0 q hq,
        (heq _ (hAO (mem_image_of_mem u hq))).trans (hup q hq)⟩

end QuantisationTheory.BVBFV

end
