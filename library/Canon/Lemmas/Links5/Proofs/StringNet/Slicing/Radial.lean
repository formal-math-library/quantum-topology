/-
Maps of convex plates that are linear on the segments from a point inside.
-/
import Canon.Bridge.Proofs.Manifold.LocalDegree
import Canon.Lemmas.BordismPresentation.StringNet.Local.RayMap
import Canon.Lemmas.BordismPresentation.StringNet.Surgery.StarDisc
import Canon.Lemmas.BordismPresentation.StringNet.Value.Convex
import Canon.Lemmas.Links5.Proofs.StringNet.Slicing.Defs
import Canon.Lemmas.Manifold.Orientation.HomeomorphLocalDegree
import Mathlib.Analysis.Convex.Gauge

/-!
# Radial maps of convex plates

A convex plate is star-shaped from a point `a` inside. A positive cone map turns the rays at `a`
into the rays at a point `b` inside another convex plate, and the two gauges say how far along the
rays the points go. So there is a map of the plates that is linear on the segments from `a` and
carries given points of the first frontier to given points of the second one, if they are in
counterclockwise order.

## Main results

* `BordismPresentation.StringNets.IsPositiveConeMap.exists_rightInverse`: cone maps are undone by
  cone maps.
* `BordismPresentation.StringNets.IsPositiveConeMap.ccwVec`: they keep the order of the rays.
* `Links5.StringNet.exists_radialMap`: the map of the plates.
-/

open Set Filter Topology

noncomputable section

namespace BordismPresentation.StringNets.IsPositiveConeMap

variable {F : ℂ → ℂ}

theorem map_zero (hF : IsPositiveConeMap F) : F 0 = 0 := by
  simpa using hF.smul 0 le_rfl 0

theorem isOpenMap (hF : IsPositiveConeMap F) : IsOpenMap F := fun _ hU =>
  Canon.isOpen_image_of_continuousOn_injOn hU hF.continuous.continuousOn hF.injective.injOn

theorem surjective (hF : IsPositiveConeMap F) : Function.Surjective F := fun w => by
  obtain ⟨ε, hε, hb⟩ := Metric.isOpen_iff.1 hF.isOpenMap.isOpen_range 0 ⟨0, hF.map_zero⟩
  have ht : 0 < ε / (‖w‖ + 1) := by positivity
  obtain ⟨v, hv⟩ := hb (mem_ball_zero_iff.2 (show ‖(ε / (‖w‖ + 1)) • w‖ < ε by
    rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
    nlinarith))
  exact ⟨_, by rw [hF.smul _ (inv_nonneg.2 ht.le), hv, inv_smul_smul₀ ht.ne']⟩

/-- A positive cone map is undone by one. -/
theorem exists_rightInverse (hF : IsPositiveConeMap F) :
    ∃ G, IsPositiveConeMap G ∧ ∀ w, F (G w) = w := by
  classical
  let e := (Equiv.ofBijective F ⟨hF.injective, hF.surjective⟩).toHomeomorphOfContinuousOpen
    hF.continuous hF.isOpenMap
  have he : ∀ w, F (e.symm w) = w := e.apply_symm_apply
  obtain ⟨A, hA, hsel⟩ := hF.pieces
  refine ⟨e.symm, ⟨e.symm.continuous, e.symm.injective, fun r hr w => hF.injective ?_,
    A.attach.image fun a => (LinearMap.equivOfDetNeZero a.1 (hA a.1 a.2).ne').symm.toLinearMap,
    fun b hb => ?_, fun w => ?_⟩, he⟩
  · rw [he, hF.smul r hr, he]
  · obtain ⟨a, -, rfl⟩ := Finset.mem_image.1 hb
    refine pos_of_mul_pos_right (a := LinearMap.det a.1) ?_ (hA a.1 a.2).le
    exact zero_lt_one.trans_eq
      (LinearEquiv.det_mul_det_symm (LinearMap.equivOfDetNeZero a.1 (hA a.1 a.2).ne')).symm
  · obtain ⟨a, ha, h⟩ := hsel (e.symm w)
    refine ⟨_, Finset.mem_image_of_mem _ (Finset.mem_attach _ ⟨a, ha⟩), ?_⟩
    exact ((LinearMap.equivOfDetNeZero a (hA a ha).ne').symm_apply_eq.2 ((he w).symm.trans h)).symm

/-- A positive cone map is near each point a selection among affine maps of positive
determinant. -/
theorem isSignedAffineSelectionAt (hF : IsPositiveConeMap F) (w : ℂ) :
    PL.IsSignedAffineSelectionAt 1 (_root_.id : ℂ → ℂ) F w := by
  simpa using isSignedAffineSelectionAt_coneMap hF one_pos 0 0 w

/-- A positive cone map keeps the counterclockwise order of the rays. -/
theorem ccwVec (hF : IsPositiveConeMap F) {u v w : ℂ} (h : CcwVec u v w) :
    CcwVec (F u) (F v) (F w) := by
  obtain ⟨ε, G, hε, -, hom, hG, -, hccw⟩ := exists_rayMap_ccwVec (hF.isSignedAffineSelectionAt 0)
    univ_mem hF.continuous.continuousOn hF.injective.injOn
  have e : ∀ v, F v = G v := fun v => by
    have ht : 0 < ε / (‖v‖ + 1) := by positivity
    have := hG ((ε / (‖v‖ + 1)) • v) (by
      rw [norm_smul, Real.norm_of_nonneg ht.le, div_mul_eq_mul_div, div_lt_iff₀ (by positivity)]
      nlinarith)
    rw [zero_add, hF.map_zero, zero_add, hF.smul _ ht.le, hom _ _ ht] at this
    exact smul_right_injective ℂ ht.ne' this
  rw [e, e, e]
  exact hccw u v w h

end BordismPresentation.StringNets.IsPositiveConeMap

namespace Links5.StringNet

open BordismPresentation.StringNets (IsPositiveConeMap IsCcwList Ccw ccwVec_smul_iff not_sameRay
  exists_isPositiveConeMap_rays isSignedAffineSelectionAt_coneMap below)

/-- A map preserves the orientation at a point if its displacements from there are positive
multiples of those of a map that does. -/
theorem isPlaneOrientationPreservingAt_of_pos_smul {f g : ℂ → ℂ} {p : ℂ}
    (hg : Canon.IsPlaneOrientationPreservingAt g p) (hgc : Continuous g) (hfc : Continuous f)
    (h : ∀ z ≠ p, g z ≠ g p ∧ ∃ r : ℝ, 0 < r ∧ f z - f p = r • (g z - g p)) :
    Canon.IsPlaneOrientationPreservingAt f p := by
  let c := Complex.orthonormalBasisOneI.repr
  refine Bridge.otherPreservingAt_of_preservingAt
    ((Bridge.preservingAt_of_otherPreservingAt (.of_forall fun y => ?_) hg).of_segment_ne_zero
      (.of_forall fun y => ?_) (.of_forall fun y hy t ht e => ?_))
  · exact (c.continuous.comp (hgc.comp c.symm.continuous)).continuousAt
  · exact (c.continuous.comp (hfc.comp c.symm.continuous)).continuousAt
  · obtain ⟨h1, r, hr, h2⟩ := h (c.symm y) fun h => hy (c.symm_apply_eq.1 h)
    have e' := congrArg c.symm e
    simp only [Function.comp_apply, map_add, map_smul, map_sub, map_zero,
      LinearIsometryEquiv.symm_apply_apply, c] at e' h1 h2
    rw [h2, smul_smul, ← add_smul] at e'
    refine sub_ne_zero.2 h1 ((smul_eq_zero.1 e').resolve_left ?_)
    rcases ht.1.eq_or_lt with rfl | ht0
    · simp
    · exact (add_pos_of_nonneg_of_pos (sub_nonneg.2 ht.2) (mul_pos ht0 hr)).ne'

/-- The gauge of a convex plate seen from a point `a` inside: it is one on the frontier and linear
on the rays from `a`. -/
theorem gauge_plate {A : Set ℂ} (hA : IsCompact A) (hA' : Convex ℝ A) {a : ℂ}
    (ha : a ∈ interior A) :
    ∃ g : ℂ → ℝ, Continuous g ∧ (∀ v, v ≠ 0 → 0 < g v) ∧ comap g (𝓝 0) = 𝓝 0 ∧
      (∀ t : ℝ, 0 ≤ t → ∀ v, g (t • v) = t * g v) ∧ (∀ v, a + v ∈ A ↔ g v ≤ 1) ∧
      ∀ v, a + v ∈ frontier A ↔ g v = 1 := by
  have h0 : (a + ·) ⁻¹' A ∈ 𝓝 (0 : ℂ) :=
    (continuous_const_add a).continuousAt.preimage_mem_nhds (by
      simpa using mem_interior_iff_mem_nhds.1 ha)
  have hc : Convex ℝ ((a + ·) ⁻¹' A) := hA'.translate_preimage_right a
  have hk : IsCompact ((a + ·) ⁻¹' A) := (Homeomorph.addLeft a).isCompact_preimage.2 hA
  have hb : Bornology.IsVonNBounded ℝ ((a + ·) ⁻¹' A) :=
    NormedSpace.isVonNBounded_of_isBounded ℝ hk.isBounded
  refine ⟨gauge ((a + ·) ⁻¹' A), continuous_gauge hc h0,
    fun v hv => (gauge_pos (absorbent_nhds_zero h0) hb).2 hv, comap_gauge_nhds_zero hb h0,
    fun t ht v => gauge_smul_of_nonneg ht v, fun v => ?_, fun v => ?_⟩
  · rw [gauge_le_one_iff_mem_closure hc h0, hk.isClosed.closure_eq]
    rfl
  · rw [gauge_eq_one_iff_mem_frontier hc h0]
    exact Set.ext_iff.1 ((Homeomorph.addLeft a).preimage_frontier A).symm v |>.symm

/-- **Radial maps with given rays.** A positive cone map turns the rays at a point inside a convex
plate into those at a point inside another one, and the gauges give a map of the plates. -/
theorem exists_radialMap_of_coneMap {A B : Set ℂ} (hA : IsCompact A) (hA' : Convex ℝ A)
    (hB : IsCompact B) (hB' : Convex ℝ B) {a b : ℂ} (ha : a ∈ interior A) (hb : b ∈ interior B)
    {H : ℂ → ℂ} (hH : IsPositiveConeMap H) :
    ∃ F : ℂ → ℂ, IsPlateMap F A B ∧
      (∀ x, ∀ t : ℝ, 0 ≤ t → F (a + t • (x - a)) = b + t • (F x - b)) ∧
      (∀ x ≠ a, ∃ r : ℝ, 0 < r ∧ F x = b + r • H (x - a)) ∧
      ∀ x ∈ frontier A, F x ∈ frontier B := by
  obtain ⟨g, hgc, hgp, hg0, hgs, hgA, hgf⟩ := gauge_plate hA hA' ha
  obtain ⟨k, hkc, hkp, hk0, hks, hkB, hkf⟩ := gauge_plate hB hB' hb
  have hz : ∀ {l : ℂ → ℝ}, (∀ t : ℝ, 0 ≤ t → ∀ v, l (t • v) = t * l v) → l 0 = 0 := fun h => by
    simpa using h 0 le_rfl 0
  have hH0 : ∀ v, v ≠ 0 → H v ≠ 0 := fun v hv e => hv (hH.injective (e.trans hH.map_zero.symm))
  have hr : ∀ v, v ≠ 0 → 0 < g v / k (H v) := fun v hv => div_pos (hgp v hv) (hkp _ (hH0 v hv))
  have hg1 : ∀ v, 0 ≤ g v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [(hz hgs).ge, (hgp v hv).le]
  have hk1 : ∀ v, 0 ≤ k v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    exacts [(hz hks).ge, (hkp v hv).le]
  set φ : ℂ → ℂ := fun v => (g v / k (H v)) • H v with hφ
  -- the gauges agree
  have hkg : ∀ v, k (φ v) = g v := fun v => by
    rcases eq_or_ne v 0 with rfl | hv
    · simp [hφ, hz hgs, hz hks]
    · rw [hφ, hks _ (div_nonneg (hg1 v) (hk1 _)), div_mul_cancel₀ _ (hkp _ (hH0 v hv)).ne']
  have hφs : ∀ t : ℝ, 0 ≤ t → ∀ v, φ (t • v) = t • φ v := fun t ht v => by
    rcases ht.eq_or_lt with rfl | ht'
    · simp [hφ, hz hgs]
    · simp only [hφ]
      rw [hH.smul t ht, hgs t ht, hks t ht, mul_div_mul_left _ _ ht'.ne', smul_comm]
  have hφc : Continuous φ := by
    refine continuous_iff_continuousAt.2 fun v => ?_
    rcases eq_or_ne v 0 with rfl | hv
    · have h0 : φ 0 = 0 := by simp [hφ, hz hgs]
      have h1 : Tendsto (k ∘ φ) (𝓝 0) (𝓝 0) := by
        rw [show k ∘ φ = g from funext hkg]
        exact hgc.tendsto' 0 0 (hz hgs)
      rw [ContinuousAt, h0]
      exact (tendsto_comap_iff.2 h1).mono_right hk0.le
    · exact (hgc.continuousAt.div (hkc.comp hH.continuous).continuousAt
        (hkp _ (hH0 v hv)).ne').smul hH.continuous.continuousAt
  have hφi : Function.Injective φ := fun v w e => by
    have e1 : g v = g w := by rw [← hkg, e, hkg]
    rcases eq_or_ne v 0 with rfl | hv
    · by_contra hw
      exact (hgp w (Ne.symm hw)).ne (by rw [← e1, hz hgs])
    · have hw : w ≠ 0 := by
        rintro rfl
        exact (hgp v hv).ne' (by rw [e1, hz hgs])
      simp only [hφ] at e
      rw [← hH.smul _ (hr v hv).le, ← hH.smul _ (hr w hw).le] at e
      have e2 := hH.injective e
      have e3 := congrArg g e2
      rw [hgs _ (hr v hv).le, hgs _ (hr w hw).le, e1] at e3
      have e4 := mul_right_cancel₀ (hgp w hw).ne' e3
      rw [e1, e4] at e2
      exact smul_right_injective ℂ (hr w hw).ne' e2
  have hφo : Function.Surjective φ := fun w => by
    rcases eq_or_ne w 0 with rfl | hw
    · exact ⟨0, by simp [hφ, hz hgs]⟩
    obtain ⟨v, rfl⟩ := hH.surjective w
    have hv : v ≠ 0 := fun e => hw (by rw [e, hH.map_zero])
    refine ⟨(g v / k (H v))⁻¹ • v, ?_⟩
    rw [hφs _ (inv_nonneg.2 (hr v hv).le), hφ, inv_smul_smul₀ (hr v hv).ne']
  have hF : ∀ x ≠ a, ∃ r : ℝ, 0 < r ∧ b + φ (x - a) = b + r • H (x - a) := fun x hx =>
    ⟨_, hr _ (sub_ne_zero.2 hx), rfl⟩
  have hφ0 : φ 0 = 0 := by simp [hφ, hz hgs]
  refine ⟨fun x => b + φ (x - a), .of_isPreconnected (by fun_prop)
    (fun x _ y _ e => sub_left_injective (hφi (add_right_injective b e))) ?_
    hA'.interior.isPreconnected ha ?_, fun x t ht => ?_, hF, fun x hx => ?_⟩
  · ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      rw [hkB, hkg, ← hgA, add_sub_cancel]
      exact hx
    · intro hw
      obtain ⟨v, hv⟩ := hφo (w - b)
      refine ⟨a + v, (hgA v).2 ?_, by simp [hv]⟩
      rw [← hkg, hv, ← hkB, add_sub_cancel]
      exact hw
  · have hHa := isPlaneOrientationPreservingAt_of_selection (f := fun y => H (y - a)) isOpen_univ
      (hH.continuous.comp (continuous_sub_right a)).continuousOn
      (hH.injective.comp sub_left_injective).injOn (mem_univ a)
      (by simpa using isSignedAffineSelectionAt_coneMap hH one_pos 0 a a)
    refine isPlaneOrientationPreservingAt_of_pos_smul hHa
      (hH.continuous.comp (continuous_sub_right a)) (by fun_prop) fun z hz => ⟨?_, ?_⟩
    · rw [sub_self, hH.map_zero]
      exact hH0 _ (sub_ne_zero.2 hz)
    · obtain ⟨r, hr, hrz⟩ := hF z hz
      exact ⟨r, hr, by simp [hrz, hφ0, hH.map_zero]⟩
  · simp only [add_sub_cancel_left, hφs t ht]
  · rw [hkf, hkg, ← hgf, add_sub_cancel]
    exact hx

/-- Points of the frontier of a convex plate in counterclockwise order are on the images of rays
below the origin, from left to right. -/
theorem exists_coneMap_marks {A : Set ℂ} (hA : Convex ℝ A) {a : ℂ} (ha : a ∈ interior A)
    {p : List ℂ} (hp : ∀ x ∈ p, x ∈ frontier A) (hp' : p.Nodup) (hpo : IsCcwList a id p) :
    ∃ G, IsPositiveConeMap G ∧ ∀ (i : ℕ) x, p[i]? = some x →
      ∃ r : ℝ, 0 < r ∧ G (below i) = r • (x - a) := by
  obtain ⟨G, hG, h⟩ := exists_isPositiveConeMap_rays (t := fun i : Fin p.length => ((i : ℕ) : ℝ))
    (fun i j hij => Nat.cast_lt.2 hij) (v := fun i => p[i] - a)
    (fun i e => (hp _ (List.getElem_mem i.2)).2 (sub_eq_zero.1 e ▸ ha))
    (fun i j hij => not_sameRay hA ha (hp _ (List.getElem_mem i.2)) (hp _ (List.getElem_mem j.2))
      fun e => hij (Fin.ext (hp'.getElem_inj_iff.1 e)))
    fun i j l hij hjl => List.triplewise_iff_getElem.1 hpo i j l hij hjl l.2
  refine ⟨G, hG, fun i x hx => ?_⟩
  obtain ⟨hi, rfl⟩ := List.getElem?_eq_some_iff.1 hx
  exact h ⟨i, hi⟩

/-- **Radial maps with given marks.** If points `p` and `q` of the frontiers of two convex plates
are in counterclockwise order seen from points inside, there is a map of the plates that carries
each of the first to that of the second with the same number and is linear on the segments from the
point inside. It keeps the counterclockwise order seen from there. -/
theorem exists_radialMap {A B : Set ℂ} (hA : IsCompact A) (hA' : Convex ℝ A) (hB : IsCompact B)
    (hB' : Convex ℝ B) {a b : ℂ} (ha : a ∈ interior A) (hb : b ∈ interior B) {p q : List ℂ}
    (hp : ∀ x ∈ p, x ∈ frontier A) (hq : ∀ x ∈ q, x ∈ frontier B) (hp' : p.Nodup) (hq' : q.Nodup)
    (hpo : IsCcwList a id p) (hqo : IsCcwList b id q) :
    ∃ F : ℂ → ℂ, IsPlateMap F A B ∧ (∀ x ∈ frontier A, ∀ t ∈ Icc (0 : ℝ) 1,
        F ((1 - t : ℝ) * a + (t : ℝ) * x) = (1 - t : ℝ) * b + (t : ℝ) * F x) ∧
      (∀ (i : ℕ) x y, p[i]? = some x → q[i]? = some y → F x = y) ∧
      ∀ x ∈ A, ∀ y ∈ A, ∀ z ∈ A, Ccw a x y z → Ccw b (F x) (F y) (F z) := by
  obtain ⟨G₁, hG₁, h₁⟩ := exists_coneMap_marks hA' ha hp hp' hpo
  obtain ⟨G₂, hG₂, h₂⟩ := exists_coneMap_marks hB' hb hq hq' hqo
  obtain ⟨K, hK, hGK⟩ := hG₁.exists_rightInverse
  obtain ⟨F, hF, hlin, hray, hfr⟩ := exists_radialMap_of_coneMap hA hA' hB hB' ha hb (hG₂.comp hK)
  refine ⟨F, hF, fun x _ t ht => ?_, fun i x y hx hy => ?_, fun x _ y _ z _ h => ?_⟩
  · have := hlin x t ht.1
    simp only [Complex.real_smul] at this
    rw [show ((1 - t : ℝ) : ℂ) * a + t * x = a + t * (x - a) by push_cast; ring, this]
    push_cast
    ring
  · have hxA := hp x (List.mem_of_getElem? hx)
    obtain ⟨r, hr, hrx⟩ := h₁ i x hx
    obtain ⟨s, hs, hsy⟩ := h₂ i y hy
    obtain ⟨u, hu, e⟩ := hray x fun e => hxA.2 (e ▸ ha)
    refine BordismPresentation.StringNets.eq_of_sameRay hB' hb (hfr x hxA)
      (hq y (List.mem_of_getElem? hy)) ?_
    have hKx : K (x - a) = r⁻¹ • below i := hG₁.injective (by
      rw [hGK, hG₁.smul _ (inv_nonneg.2 hr.le), hrx, inv_smul_smul₀ hr.ne'])
    rw [e, add_sub_cancel_left, Function.comp_apply, hKx, hG₂.smul _ (inv_nonneg.2 hr.le), hsy]
    exact ((SameRay.refl _).pos_smul_left hs |>.pos_smul_left (inv_pos.2 hr)).pos_smul_left hu
  · have hne : ∀ {u v w : ℂ}, Ccw a u v w → u ≠ a := fun h e =>
      BordismPresentation.StringNets.CcwVec.ne h (by rw [e, sub_self]; exact .zero_left _)
    obtain ⟨r, hr, ex⟩ := hray x (hne h)
    obtain ⟨s, hs, ey⟩ := hray y (hne h.rotate)
    obtain ⟨t, ht, ez⟩ := hray z (hne h.rotate.rotate)
    simp only [Ccw, ex, ey, ez, add_sub_cancel_left]
    exact (ccwVec_smul_iff hr hs ht).2 ((hG₂.comp hK).ccwVec h)

end Links5.StringNet

end
