/-
The chart disc of a cone move in a half-planar chart.
-/
import Canon.Lemmas.MarkedSurface.Moves.ConePatch
import Canon.Lemmas.MarkedSurface.Moves.ConeIsotopy
import Canon.Lemmas.Jordan.Annulus

/-!
# The cone patch of a half-planar chart

A cone move at a marked point `m` in a half-planar chart `e` happens in the closed unit half disc
of the chart.  This file shows that the half disc is a cone patch: it is parametrised by the
closed unit half disc `closedBall 0 1 ∩ halfPlane` of the plane through the inverse of `e`, and
the open unit half disc `ball 0 1 ∩ {z | 0 < z.im}` is the image of a planar chart of the
surface.  A point of the new diagram on the bounding line of the half disc is the marked point
`m`, because a curve diagram is a line in a planar chart at each of its unmarked points and a
point of the bounding line has no planar chart.

## Main results

* `MarkedSurface.exists_chart_of_halfChart_of_subset_target`: the planar chart on the open unit
  half disc of a half-planar chart.
* `MarkedSurface.inside_subset_ball_inter_of_subset_insert`: the inside of a compact subset of
  the open unit half disc with the origin lies in the open unit half disc.
* `MarkedSurface.exists_isConePatch_of_halfPlanar`: the cone patch of a cone move in a
  half-planar chart.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S] {M : Set S}

/-- **The planar chart on the open unit half disc of a half-planar chart.**  If the image of a
half-planar chart contains the closed unit half disc, the points that it maps to the open unit
half disc off the bounding line form the domain of a planar chart with the same values, whose
image is the open unit half disc and whose inverse is that of the half-planar chart. -/
theorem exists_chart_of_halfChart_of_subset_target (e : OpenPartialHomeomorph S halfPlane)
    (hball : {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ e.target) :
    ∃ E : OpenPartialHomeomorph S ℂ,
      E.source = {x | x ∈ e.source ∧ ‖(e x : ℂ)‖ < 1 ∧ 0 < (e x : ℂ).im} ∧
      E.target = ball 0 1 ∩ {z | 0 < z.im} ∧ (∀ x, E x = (e x : ℂ)) ∧
      ∀ z, E.symm z = e.symm (halfPlaneFold z) := by
  have htar : ∀ z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im}, halfPlaneFold z ∈ e.target ∧
      (halfPlaneFold z : ℂ) = z := fun z hz => by
    have h := coe_halfPlaneFold (le_of_lt hz.2)
    exact ⟨hball (by
      show ‖(halfPlaneFold z : ℂ)‖ ≤ 1
      rw [h]
      exact (mem_ball_zero_iff.1 hz.1).le), h⟩
  have hright : ∀ z ∈ ball (0 : ℂ) 1 ∩ {z | 0 < z.im},
      (e (e.symm (halfPlaneFold z)) : ℂ) = z := fun z hz => by
    rw [e.right_inv (htar z hz).1]
    exact (htar z hz).2
  have hopen : IsOpen {w : halfPlane | ‖(w : ℂ)‖ < 1 ∧ 0 < (w : ℂ).im} :=
    (isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const).inter
      (isOpen_lt continuous_const (Complex.continuous_im.comp continuous_subtype_val))
  exact ⟨{ toFun := fun x => (e x : ℂ)
           invFun := fun z => e.symm (halfPlaneFold z)
           source := {x | x ∈ e.source ∧ ‖(e x : ℂ)‖ < 1 ∧ 0 < (e x : ℂ).im}
           target := ball 0 1 ∩ {z | 0 < z.im}
           map_source' := fun x hx => ⟨mem_ball_zero_iff.2 hx.2.1, hx.2.2⟩
           map_target' := fun z hz => by
             refine ⟨e.map_target (htar z hz).1, ?_, ?_⟩
             · rw [hright z hz]
               exact mem_ball_zero_iff.1 hz.1
             · rw [hright z hz]
               exact hz.2
           left_inv' := fun x hx => by
             have h : halfPlaneFold (e x : ℂ) = e x := Subtype.ext (coe_halfPlaneFold (e x).2)
             show e.symm (halfPlaneFold (e x : ℂ)) = x
             rw [h, e.left_inv hx.1]
           right_inv' := hright
           open_source := e.isOpen_inter_preimage hopen
           open_target := isOpen_ball.inter (isOpen_lt continuous_const Complex.continuous_im)
           continuousOn_toFun :=
             continuous_subtype_val.comp_continuousOn (e.continuousOn.mono fun x hx => hx.1)
           continuousOn_invFun := e.continuousOn_symm.comp
             continuous_halfPlaneFold.continuousOn fun z hz => (htar z hz).1 },
    rfl, rfl, fun _ => rfl, fun _ => rfl⟩

/-- **The inside of a curve in the half disc.**  The inside of a compact set that lies in the
open unit half disc together with the origin, lies in the open unit half disc: the points
outside the open unit disc and those of the open lower half-plane lie in the outside of the
set, and the inside is open. -/
theorem inside_subset_ball_inter_of_subset_insert {J : Set ℂ} (hJ : IsCompact J)
    (hJD : J ⊆ insert 0 (ball 0 1 ∩ {z | 0 < z.im})) :
    Jordan.inside J ⊆ ball 0 1 ∩ {z | 0 < z.im} := by
  have hJball : J ⊆ ball 0 1 :=
    hJD.trans (insert_subset (mem_ball_self one_pos) inter_subset_left)
  have hout := Jordan.compl_ball_subset_outside hJ hJball
  have hdis : Disjoint {w : ℂ | w.im < 0} J := by
    rw [disjoint_left]
    intro w hw hwJ
    rcases hJD hwJ with rfl | h
    · exact lt_irrefl _ (show (0 : ℝ) < 0 from hw)
    · exact lt_asymm (show w.im < 0 from hw) (show 0 < w.im from h.2)
  have hlow : {w : ℂ | w.im < 0} ⊆ Jordan.outside J :=
    Jordan.subset_outside_of_isPreconnected (convex_halfSpace_im_lt 0).isPreconnected hdis
      (a := -(2 : ℂ) * Complex.I) (by simp) (hout (by simp))
  intro z hz
  have hzout : z ∉ Jordan.outside J := fun h => (Jordan.disjoint_inside_outside J).le_bot ⟨hz, h⟩
  have hzim : 0 ≤ z.im := not_lt.1 fun h => hzout (hlow h)
  refine ⟨by_contra fun h => hzout (hout h), show 0 < z.im from lt_of_le_of_ne hzim fun h0 => ?_⟩
  obtain ⟨r, hr, hrz⟩ := Metric.isOpen_iff.1 (Jordan.isOpen_inside hJ.isClosed) z hz
  have hw : z - ((r / 2 : ℝ) : ℂ) * Complex.I ∈ ball z r := by
    rw [mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_mul, Complex.norm_I, mul_one,
      Complex.norm_real, Real.norm_of_nonneg (by linarith)]
    linarith
  refine (Jordan.disjoint_inside_outside J).le_bot ⟨hrz hw, hlow ?_⟩
  show (z - ((r / 2 : ℝ) : ℂ) * Complex.I).im < 0
  rw [Complex.sub_im, Complex.im_ofReal_mul, Complex.I_im, mul_one, ← h0]
  linarith

/-- **The cone patch of a half-planar chart.**  A cone move from `L` to a curve diagram `L'`
relative to `K` at the marked point `m`, in the half-planar chart `e`, gives a cone patch on the
closed unit half disc of the plane, parametrised through the inverse of `e`, with a planar chart
on the open unit half disc. -/
theorem exists_isConePatch_of_halfPlanar {K L L' : Set S} {m : S} {dK dL : Finset ℂ}
    (hL's : IsCurveDiagram M L') (hm : m ∈ M) (hdd : Disjoint dK dL)
    (hn : ∀ v ∈ dK ∪ dL, ‖v‖ = 1) (e : OpenPartialHomeomorph S halfPlane) (hme : m ∈ e.source)
    (hm0 : (e m : ℂ) = 0) (hball : {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} ⊆ e.target)
    (hM : e.source ∩ M = {m}) (him : ∀ v ∈ dK ∪ dL, 0 < v.im)
    (hK : e '' (K ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dK ∩ e.target)
    (hL : e '' (L ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star dL ∩ e.target)
    {A : Set halfPlane} (hA : A ⊆ {z : halfPlane | ‖(z : ℂ)‖ < 1})
    (hLA : L' \ e.symm '' A = L \ e.symm '' A) {arc : ℂ → Set S}
    (harc : ∀ v ∈ dL, ∃ z : halfPlane, (z : ℂ) = v ∧ Jordan.IsArc (arc v) m (e.symm z))
    (hdisj : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m})
    (hL' : L' ∩ e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} = ⋃ v ∈ dL, arc v) :
    ∃ E : OpenPartialHomeomorph S ℂ, IsConePatch M K L L' m dK dL (closedBall 0 1 ∩ halfPlane)
      (ball 0 1 ∩ {z | 0 < z.im}) (fun z => e.symm (halfPlaneFold z)) E arc := by
  obtain ⟨E, hEs, hEt, -, hEsymm⟩ := exists_chart_of_halfChart_of_subset_target e hball
  have hfold : ∀ w : halfPlane, halfPlaneFold (w : ℂ) = w := fun w =>
    Subtype.ext (coe_halfPlaneFold w.2)
  -- the parametrisation of the closed half disc
  have hfoldT : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ halfPlane, halfPlaneFold z ∈ e.target :=
    fun z hz => hball (by
      show ‖(halfPlaneFold z : ℂ)‖ ≤ 1
      rw [coe_halfPlaneFold hz.2]
      exact mem_closedBall_zero_iff.1 hz.1)
  have hψs : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ halfPlane, e.symm (halfPlaneFold z) ∈ e.source :=
    fun z hz => e.map_target (hfoldT z hz)
  have heψ : ∀ z ∈ closedBall (0 : ℂ) 1 ∩ halfPlane, (e (e.symm (halfPlaneFold z)) : ℂ) = z :=
    fun z hz => by rw [e.right_inv (hfoldT z hz), coe_halfPlaneFold hz.2]
  have hψi : InjOn (fun z => e.symm (halfPlaneFold z)) (closedBall (0 : ℂ) 1 ∩ halfPlane) :=
    fun z₁ h₁ z₂ h₂ h => by
      have h' : (e (e.symm (halfPlaneFold z₁)) : ℂ) = e (e.symm (halfPlaneFold z₂)) :=
        congrArg (fun x => (e x : ℂ)) h
      rwa [heψ z₁ h₁, heψ z₂ h₂] at h'
  have h0T : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 ∩ halfPlane :=
    ⟨mem_closedBall_self zero_le_one, le_of_eq Complex.zero_im.symm⟩
  have hψ0 : e.symm (halfPlaneFold 0) = m := by
    have h : halfPlaneFold 0 = e m := Subtype.ext ((coe_halfPlaneFold h0T.2).trans hm0.symm)
    rw [h, e.left_inv hme]
  have hψT : (fun z => e.symm (halfPlaneFold z)) '' (closedBall (0 : ℂ) 1 ∩ halfPlane)
      = e.symm '' {z : halfPlane | ‖(z : ℂ)‖ ≤ 1} := by
    ext x
    constructor
    · rintro ⟨z, hz, rfl⟩
      refine ⟨halfPlaneFold z, ?_, rfl⟩
      show ‖(halfPlaneFold z : ℂ)‖ ≤ 1
      rw [coe_halfPlaneFold hz.2]
      exact mem_closedBall_zero_iff.1 hz.1
    · rintro ⟨w, hw, rfl⟩
      exact ⟨(w : ℂ), ⟨mem_closedBall_zero_iff.2 hw, w.2⟩, congrArg e.symm (hfold w)⟩
  -- a star in the chart is a star in the parametrisation
  have hstar : ∀ (X : Set S) (D : Finset ℂ),
      e '' (X ∩ e.source) = (fun z : halfPlane => (z : ℂ)) ⁻¹' star D ∩ e.target →
      X ∩ (fun z => e.symm (halfPlaneFold z)) '' (closedBall (0 : ℂ) 1 ∩ halfPlane)
        = (fun z => e.symm (halfPlaneFold z)) '' (star D ∩ (closedBall (0 : ℂ) 1 ∩ halfPlane)) := by
    intro X D hX
    ext x
    constructor
    · rintro ⟨hxX, z, hz, rfl⟩
      have h1 : e (e.symm (halfPlaneFold z)) ∈ e '' (X ∩ e.source) :=
        ⟨_, ⟨hxX, hψs z hz⟩, rfl⟩
      rw [hX] at h1
      have h2 : (e (e.symm (halfPlaneFold z)) : ℂ) ∈ star D := h1.1
      rw [heψ z hz] at h2
      exact ⟨z, ⟨h2, hz⟩, rfl⟩
    · rintro ⟨z, ⟨hzD, hz⟩, rfl⟩
      have h1 : e (e.symm (halfPlaneFold z)) ∈
          (fun z : halfPlane => (z : ℂ)) ⁻¹' star D ∩ e.target :=
        ⟨by rw [mem_preimage, heψ z hz]; exact hzD, e.map_source (hψs z hz)⟩
      rw [← hX] at h1
      obtain ⟨y, ⟨hyX, hys⟩, hy⟩ := h1
      rw [e.injOn hys (hψs z hz) hy] at hyX
      exact ⟨hyX, z, hz, rfl⟩
  refine ⟨E, ?_⟩
  refine
    { mem_marked := hm
      disjoint := hdd
      norm_eq := hn
      isCompact := (isCompact_closedBall 0 1).inter_right
        (isClosed_le continuous_const Complex.continuous_im)
      subset_ball := inter_subset_left
      insert_subset := insert_subset h0T fun z hz =>
        ⟨ball_subset_closedBall hz.1, (le_of_lt hz.2 : 0 ≤ z.im)⟩
      smul_mem := fun v hv s hs hs1 => ⟨?_, ?_⟩
      dir_mem := fun v hv => ⟨mem_closedBall_zero_iff.2 (hn v hv).le, (him v hv).le⟩
      continuousOn := e.continuousOn_symm.comp continuous_halfPlaneFold.continuousOn hfoldT
      injOn := hψi
      apply_zero := hψ0
      target_eq := hEt
      symm_apply := fun z _ => hEsymm z
      inside_subset := fun J hJ hJD _ => inside_subset_ball_inter_of_subset_insert hJ hJD
      planar_subset := ?_
      inter_marked := ?_
      inter_left := hstar K dK hK
      inter_right := hstar L dL hL
      exists_eq := ⟨(fun w : halfPlane => (w : ℂ)) '' A, ?_, ?_⟩
      isArc := fun v hv => ?_
      arc_inter := hdisj
      inter_arc := hψT ▸ hL'
      mem_of_mem := fun z hz hzL' => ?_ }
  · rw [mem_ball_zero_iff, norm_mul, hn v hv, mul_one, Complex.norm_real,
      Real.norm_of_nonneg hs.le]
    exact hs1
  · show 0 < ((s : ℂ) * v).im
    rw [Complex.im_ofReal_mul]
    exact mul_pos hs (him v hv)
  · -- planar pieces near `m` lie off the bounding line
    have hopen : IsOpen {w : halfPlane | ‖(w : ℂ)‖ < 1} :=
      isOpen_lt (continuous_norm.comp continuous_subtype_val) continuous_const
    have hsub : {w : halfPlane | ‖(w : ℂ)‖ < 1} ⊆ e.target :=
      fun w (hw : ‖(w : ℂ)‖ < 1) => hball (le_of_lt hw : ‖(w : ℂ)‖ ≤ 1)
    refine ⟨e.symm '' {w : halfPlane | ‖(w : ℂ)‖ < 1},
      (e.isOpen_image_symm_of_subset_target hopen hsub).mem_nhds
        ⟨e m, by show ‖(e m : ℂ)‖ < 1; rw [hm0, norm_zero]; exact one_pos, e.left_inv hme⟩,
      fun g G hG hg hgi hgW _ => ?_⟩
    have hgs : ∀ z ∈ G, g z ∈ e.source ∧ ‖(e (g z) : ℂ)‖ < 1 := fun z hz => by
      obtain ⟨w, hw, hwz⟩ := hgW (mem_image_of_mem g hz)
      rw [← hwz, e.right_inv (hsub hw)]
      exact ⟨e.map_target (hsub hw), hw⟩
    have hc : ContinuousOn (fun z => (e (g z) : ℂ)) G :=
      continuous_subtype_val.comp_continuousOn (e.continuousOn.comp hg fun z hz => (hgs z hz).1)
    have hi : InjOn (fun z => (e (g z) : ℂ)) G := fun z₁ h₁ z₂ h₂ h =>
      hgi h₁ h₂ (e.injOn (hgs z₁ h₁).1 (hgs z₂ h₂).1 (Subtype.ext h))
    have himg := Brouwer.isOpen_image_of_injOn hG hc hi
    rintro _ ⟨z, hz, rfl⟩
    rw [hEs]
    refine ⟨(hgs z hz).1, (hgs z hz).2, lt_of_le_of_ne (e (g z)).2 fun h0 => ?_⟩
    refine not_subset_halfPlane_of_isOpen_of_im_eq_zero himg ⟨z, hz, rfl⟩ h0.symm ?_
    rintro _ ⟨z', -, rfl⟩
    exact (e (g z')).2
  · refine Subset.antisymm ?_ ?_
    · rintro _ ⟨⟨z, hz, rfl⟩, hxM⟩
      exact hM.subset ⟨hψs z hz, hxM⟩
    · rintro x rfl
      exact ⟨⟨0, h0T, hψ0⟩, hm⟩
  · rintro _ ⟨w, hw, rfl⟩
    exact ⟨⟨mem_closedBall_zero_iff.2 (le_of_lt (hA hw)), w.2⟩, mem_ball_zero_iff.2 (hA hw)⟩
  · have himg : (fun z => e.symm (halfPlaneFold z)) '' ((fun w : halfPlane => (w : ℂ)) '' A)
        = e.symm '' A := by
      rw [image_image]
      exact image_congr fun w _ => congrArg e.symm (hfold w)
    rw [himg]
    exact hLA
  · obtain ⟨z, hzv, hz⟩ := harc v hv
    have h : halfPlaneFold v = z := hzv ▸ hfold z
    show Jordan.IsArc (arc v) m (e.symm (halfPlaneFold v))
    rw [h]
    exact hz
  · by_cases hz0 : z = 0
    · exact Or.inl hz0
    · have hzM : e.symm (halfPlaneFold z) ∉ M := fun hzM => by
        have h1 : e.symm (halfPlaneFold z) = m := hM.subset ⟨hψs z hz, hzM⟩
        exact hz0 (hψi hz h0T (h1.trans hψ0.symm))
      have h2 := hL's.im_pos_of_notMem e hzL' (hψs z hz) hzM
      rw [heψ z hz] at h2
      rcases (mem_closedBall_zero_iff.1 hz.1).lt_or_eq with h1 | h1
      · exact Or.inr (Or.inl ⟨mem_ball_zero_iff.2 h1, h2⟩)
      · exact Or.inr (Or.inr h1)

end MarkedSurface
