import Canon.Other.Proofs.Lemmas.Knot.StateSurface.CircleCharts
import Canon.Other.Proofs.Lemmas.Topology.Plane.JordanSchoenflies
import Mathlib.Analysis.Convex.Contractible

/-!
# The discs inside the circles of the all-`A` state

Each circle of the all-`A` state bounds an open disc in the plane, whose closure is an embedded
closed disc. Two circles bound discs with disjoint closures, or one closure lies inside the other
open disc. Near a point of a circle the disc is one side of the line.

## Main definitions

* `Canon.StateSurface.jordanDisc`, `Canon.StateSurface.Crossings.stateDisc`

## Main results

* `Canon.StateSurface.Crossings.stateDisc_trichotomy`
* `Canon.StateSurface.Crossings.exists_sideChart`
-/

noncomputable section

open Set Filter Topology Metric Bornology

namespace Canon.StateSurface

/-- A map of the closed unit disc of `ℂ` onto the closure of the open disc inside a Jordan
curve of the plane. -/
structure IsDiscMap (F : ℂ → ℝ × ℝ) (C : Set (ℝ × ℝ)) : Prop where
  continuousOn : ContinuousOn F (closedBall 0 1)
  injOn : InjOn F (closedBall 0 1)
  image_sphere : F '' sphere 0 1 = C
  isOpen : IsOpen (F '' ball 0 1)
  isBounded : IsBounded (F '' ball 0 1)
  isPreconnected_compl : IsPreconnected (F '' ball 0 1)ᶜ
  frontier_eq : frontier (F '' ball 0 1) = C

open Classical in
/-- The open disc inside a Jordan curve, empty for other sets. -/
def jordanDisc (C : Set (ℝ × ℝ)) : Set (ℝ × ℝ) :=
  if h : ∃ F, IsDiscMap F C then h.choose '' ball 0 1 else ∅

/-- The complex plane as the plane of pairs. -/
abbrev planeHomeomorph : ℂ ≃ₜ ℝ × ℝ := Complex.equivRealProdCLM.toHomeomorph

/-- A bounded set stays bounded in the other coordinates of the plane. -/
lemma isBounded_preimage_planeHomeomorph {s : Set (ℝ × ℝ)} (h : IsBounded s) :
    IsBounded (planeHomeomorph ⁻¹' s) := by
  rw [← Homeomorph.image_symm]
  exact ((h.isCompact_closure.image planeHomeomorph.symm.continuous).isBounded).subset
    (image_mono subset_closure)

/-- A Jordan curve of the plane has a disc map. -/
lemma exists_isDiscMap {γ : Circle → ℝ × ℝ} (hγ : Continuous γ) (hi : Function.Injective γ) :
    ∃ F, IsDiscMap F (range γ) := by
  obtain ⟨F, hFc, hFi, hFS, hFo, hFb, hFcc, hfr⟩ := exists_jordan_disc
    (γ := planeHomeomorph.symm ∘ γ) (planeHomeomorph.symm.continuous.comp hγ)
    (planeHomeomorph.symm.injective.comp hi)
  have hr : planeHomeomorph '' range (planeHomeomorph.symm ∘ γ) = range γ := by
    rw [range_comp, planeHomeomorph.image_symm, planeHomeomorph.image_preimage]
  refine ⟨planeHomeomorph ∘ F, ⟨planeHomeomorph.continuous.comp_continuousOn hFc,
    planeHomeomorph.injective.comp_injOn hFi, ?_, ?_, ?_, ?_, ?_⟩⟩
  · rw [image_comp, hFS, hr]
  · rw [image_comp]; exact planeHomeomorph.isOpenMap _ hFo
  · rw [image_comp]
    exact ((hFb.isCompact_closure.image planeHomeomorph.continuous).isBounded).subset
      (image_mono subset_closure)
  · rw [image_comp, ← planeHomeomorph.image_compl]
    exact hFcc.image _ planeHomeomorph.continuous.continuousOn
  · rw [image_comp, ← planeHomeomorph.image_frontier, hfr, hr]

/-- The disc of a curve with a disc map is the image of one. -/
lemma exists_isDiscMap_jordanDisc {C : Set (ℝ × ℝ)} (h : ∃ F, IsDiscMap F C) :
    ∃ F, IsDiscMap F C ∧ jordanDisc C = F '' ball 0 1 :=
  ⟨h.choose, h.choose_spec, by rw [jordanDisc, dif_pos h]⟩

/-- The closure of the open disc of a disc map is the image of the closed disc. -/
lemma IsDiscMap.closure_eq {F : ℂ → ℝ × ℝ} {C : Set (ℝ × ℝ)} (h : IsDiscMap F C) :
    closure (F '' ball 0 1) = F '' closedBall 0 1 := by
  rw [closure_eq_self_union_frontier, h.frontier_eq, ← h.image_sphere, ← image_union,
    ball_union_sphere]

/-- A set around a boundary point is not inside the closed disc. -/
lemma IsDiscMap.not_subset_closure {F : ℂ → ℝ × ℝ} {C : Set (ℝ × ℝ)} (h : IsDiscMap F C)
    {U : Set (ℝ × ℝ)} (hU : IsOpen U) {z : ℝ × ℝ} (hz : z ∈ U) (hzC : z ∈ C) :
    ¬ U ⊆ closure (F '' ball 0 1) := by
  rw [h.closure_eq]
  intro hsub
  obtain ⟨w, hw, rfl⟩ := h.image_sphere.ge hzC
  set G := Function.invFunOn F (closedBall 0 1)
  have hGm : MapsTo G (F '' closedBall 0 1) (closedBall 0 1) := fun q hq =>
    Function.invFunOn_mem hq
  have hGF : LeftInvOn G F (closedBall 0 1) := h.injOn.leftInvOn_invFunOn
  have hG : ContinuousOn G (F '' closedBall 0 1) := by
    refine continuousOn_iff_isClosed.2 fun t ht => ⟨F '' (t ∩ closedBall 0 1),
      (((isCompact_closedBall _ _).inter_left ht).image_of_continuousOn
        (h.continuousOn.mono inter_subset_right)).isClosed, ?_⟩
    ext q
    constructor
    · rintro ⟨hq, v, hv, rfl⟩
      exact ⟨⟨v, ⟨hGF hv ▸ hq, hv⟩, rfl⟩, v, hv, rfl⟩
    · rintro ⟨⟨v, ⟨hvt, hv⟩, rfl⟩, hq⟩
      exact ⟨show G (F v) ∈ t by rwa [hGF hv], hq⟩
  have hopen : IsOpen ((planeHomeomorph ∘ G) '' U) := by
    refine isOpen_image_of_continuousOn_injOn hU
      (planeHomeomorph.continuous.comp_continuousOn (hG.mono hsub)) fun a ha b hb hab => ?_
    rw [← Function.invFunOn_eq (hsub ha), ← Function.invFunOn_eq (hsub hb)]
    exact congrArg F (planeHomeomorph.injective hab)
  rw [image_comp, planeHomeomorph.isOpen_image] at hopen
  have hin : G '' U ⊆ interior (closedBall (0 : ℂ) 1) :=
    interior_maximal (hGm.mono hsub Subset.rfl).image_subset hopen
  have := hin (mem_image_of_mem G hz)
  rw [hGF (sphere_subset_closedBall hw), interior_closedBall _ one_ne_zero] at this
  exact sphere_disjoint_ball.le_bot ⟨hw, this⟩

namespace Crossings

variable {D : LinkDiagram} {L : Link} (X : Crossings D L)

/-- The open disc inside the circle of a slot. -/
def stateDisc (x : Fin D.numCrossings × Fin 4) : Set (ℝ × ℝ) := jordanDisc (X.stateCircle x)

variable (hfree : ∀ i, ∃ x, X.comp x = i)
include hfree

/-- The disc of a circle is the image of an open disc. -/
theorem exists_isDiscMap_stateDisc (x : Fin D.numCrossings × Fin 4) :
    ∃ F, IsDiscMap F (X.stateCircle x) ∧ X.stateDisc x = F '' ball 0 1 := by
  obtain ⟨γ, hγ, hi, hr⟩ := X.exists_circle_param hfree x
  exact exists_isDiscMap_jordanDisc (hr ▸ exists_isDiscMap hγ hi)

/-- The disc of a circle is open. -/
theorem isOpen_stateDisc (x : Fin D.numCrossings × Fin 4) : IsOpen (X.stateDisc x) := by
  obtain ⟨F, hF, e⟩ := X.exists_isDiscMap_stateDisc hfree x
  exact e ▸ hF.isOpen

/-- The disc of a circle is bounded. -/
theorem isBounded_stateDisc (x : Fin D.numCrossings × Fin 4) : IsBounded (X.stateDisc x) := by
  obtain ⟨F, hF, e⟩ := X.exists_isDiscMap_stateDisc hfree x
  exact e ▸ hF.isBounded

/-- The frontier of the disc of a circle is the circle. -/
theorem frontier_stateDisc (x : Fin D.numCrossings × Fin 4) :
    frontier (X.stateDisc x) = X.stateCircle x := by
  obtain ⟨F, hF, e⟩ := X.exists_isDiscMap_stateDisc hfree x
  exact e ▸ hF.frontier_eq

/-- The disc of a circle is connected. -/
theorem isConnected_stateDisc (x : Fin D.numCrossings × Fin 4) :
    IsConnected (X.stateDisc x) := by
  obtain ⟨F, hF, e⟩ := X.exists_isDiscMap_stateDisc hfree x
  exact e ▸ ((convex_ball (0 : ℂ) 1).isConnected ⟨0, mem_ball_self one_pos⟩).image F
    (hF.continuousOn.mono ball_subset_closedBall)

/-- The closed disc of a circle is compact. -/
theorem isCompact_closure_stateDisc (x : Fin D.numCrossings × Fin 4) :
    IsCompact (closure (X.stateDisc x)) :=
  (X.isBounded_stateDisc hfree x).isCompact_closure

/-- The closed disc of a circle is contractible. -/
theorem contractibleSpace_closure_stateDisc (x : Fin D.numCrossings × Fin 4) :
    ContractibleSpace (closure (X.stateDisc x)) := by
  obtain ⟨F, hF, e⟩ := X.exists_isDiscMap_stateDisc hfree x
  rw [e, hF.closure_eq]
  have : ContractibleSpace (closedBall (0 : ℂ) 1) :=
    (convex_closedBall 0 1).contractibleSpace ⟨0, mem_closedBall_self zero_le_one⟩
  have : CompactSpace (closedBall (0 : ℂ) 1) :=
    isCompact_iff_compactSpace.1 (isCompact_closedBall _ _)
  exact (((hF.continuousOn.domRestrict).codRestrict fun p =>
    mem_image_of_mem F p.2).homeoOfEquivCompactToT2
    (f := hF.injOn.bijOn_image.equiv F)).symm.contractibleSpace

/-- The closure of the disc of a circle is the disc with the circle. -/
theorem closure_stateDisc (x : Fin D.numCrossings × Fin 4) :
    closure (X.stateDisc x) = X.stateDisc x ∪ X.stateCircle x := by
  rw [closure_eq_self_union_frontier, X.frontier_stateDisc hfree]

/-- The disc of a circle misses the circle. -/
theorem disjoint_stateDisc_stateCircle (x : Fin D.numCrossings × Fin 4) :
    Disjoint (X.stateDisc x) (X.stateCircle x) := by
  rw [← X.frontier_stateDisc hfree x, (X.isOpen_stateDisc hfree x).frontier_eq]
  exact disjoint_sdiff_right

/-- A connected set that misses a circle is inside or outside. -/
lemma subset_stateDisc_or_disjoint {x : Fin D.numCrossings × Fin 4} {s : Set (ℝ × ℝ)}
    (hs : IsPreconnected s) (hd : Disjoint s (X.stateCircle x)) :
    s ⊆ X.stateDisc x ∨ Disjoint s (closure (X.stateDisc x)) := by
  rw [← subset_compl_iff_disjoint_right]
  refine hs.subset_or_subset (X.isOpen_stateDisc hfree x) isClosed_closure.isOpen_compl
    (disjoint_compl_right.mono_left subset_closure) fun q hq => ?_
  by_cases hc : q ∈ closure (X.stateDisc x)
  · rw [X.closure_stateDisc hfree] at hc
    exact Or.inl (hc.resolve_right fun h => disjoint_left.1 hd hq h)
  · exact Or.inr hc

/-- A circle inside a disc has its closed disc inside it. -/
lemma closure_stateDisc_subset {x y : Fin D.numCrossings × Fin 4}
    (h : X.stateCircle y ⊆ X.stateDisc x) :
    closure (X.stateDisc y) ⊆ X.stateDisc x := by
  obtain ⟨F, hF, e⟩ := X.exists_isDiscMap_stateDisc hfree x
  have := closure_subset_of_frontier_subset (Ω := planeHomeomorph ⁻¹' X.stateDisc x)
    (Ω' := planeHomeomorph ⁻¹' X.stateDisc y)
    (isBounded_preimage_planeHomeomorph (X.isBounded_stateDisc hfree x))
    (by
      rw [← preimage_compl, ← planeHomeomorph.image_symm]
      exact (e ▸ hF.isPreconnected_compl).image _ planeHomeomorph.symm.continuous.continuousOn)
    ((X.isOpen_stateDisc hfree y).preimage planeHomeomorph.continuous)
    (isBounded_preimage_planeHomeomorph (X.isBounded_stateDisc hfree y))
    (by
      rw [← planeHomeomorph.preimage_frontier, X.frontier_stateDisc hfree]
      exact preimage_mono h)
  rw [← planeHomeomorph.preimage_closure] at this
  exact planeHomeomorph.surjective.preimage_subset_preimage_iff.1 this

/-- Two circles bound discs with disjoint closures, or one closure is inside the other disc. -/
theorem stateDisc_trichotomy {x y : Fin D.numCrossings × Fin 4}
    (h : X.stateCircle x ≠ X.stateCircle y) :
    Disjoint (closure (X.stateDisc x)) (closure (X.stateDisc y)) ∨
      closure (X.stateDisc y) ⊆ X.stateDisc x ∨ closure (X.stateDisc x) ⊆ X.stateDisc y := by
  have hd : Disjoint (X.stateCircle x) (X.stateCircle y) := disjoint_left.2 fun q hqx hqy =>
    h ((connectedComponentIn_eq hqx).trans (connectedComponentIn_eq hqy).symm)
  rcases X.subset_stateDisc_or_disjoint hfree isPreconnected_connectedComponentIn hd.symm
    with hy | hy
  · exact Or.inr (Or.inl (X.closure_stateDisc_subset hfree hy))
  rcases X.subset_stateDisc_or_disjoint hfree isPreconnected_connectedComponentIn hd with hx | hx
  · exact Or.inr (Or.inr (X.closure_stateDisc_subset hfree hx))
  refine Or.inl ?_
  rw [X.closure_stateDisc hfree] at hy hx
  obtain ⟨hy1, -⟩ := disjoint_union_right.1 hy
  obtain ⟨hx1, -⟩ := disjoint_union_right.1 hx
  -- the open disc of `x` meets no point of the closed disc of `y`
  have hxy : Disjoint (X.stateDisc x) (closure (X.stateDisc y)) := by
    refine (X.subset_stateDisc_or_disjoint hfree (X.isConnected_stateDisc hfree x).isPreconnected
      hy1.symm).resolve_left fun hin => ?_
    have hsub : X.stateCircle x ⊆ closure (X.stateDisc y) := by
      rw [← X.frontier_stateDisc hfree x]
      exact frontier_subset_closure.trans (closure_mono hin)
    rw [X.closure_stateDisc hfree] at hsub
    obtain ⟨q, hq⟩ : (X.stateCircle x).Nonempty :=
      ⟨_, mem_connectedComponentIn (X.slotPoint_mem_stateCurves x)⟩
    exact (hsub hq).elim (disjoint_left.1 hx1 hq) (disjoint_left.1 hd hq)
  rw [X.closure_stateDisc hfree x, disjoint_union_left]
  exact ⟨hxy, by rw [X.closure_stateDisc hfree y]; exact disjoint_union_right.2 ⟨hx1, hd⟩⟩

/-- At each point of a circle there is a centred chart of the plane in which the circles are the
second axis and the disc of the circle is the right half. -/
theorem exists_sideChart {x : Fin D.numCrossings × Fin 4} {z : ℝ × ℝ}
    (hz : z ∈ X.stateCircle x) :
    ∃ (e : OpenPartialHomeomorph (ℝ × ℝ) (ℝ × ℝ)) (δ : ℝ), 0 < δ ∧ z ∈ e.source ∧ e z = 0 ∧
      e.target = Ioo (-δ) δ ×ˢ Ioo (-δ) δ ∧
      (∀ q ∈ e.source, q ∈ X.stateCurves ↔ (e q).1 = 0) ∧
      (∀ q ∈ e.source, q ∈ X.stateCircle x ↔ (e q).1 = 0) ∧
      ∀ q ∈ e.source, q ∈ X.stateDisc x ↔ 0 < (e q).1 := by
  obtain ⟨e, δ, hδ, hzs, hz0, ht, hcv, hci⟩ := X.exists_chart_stateCircle hfree hz
  have hhalf : ∀ I : Set ℝ, I ⊆ Ioo (-δ) δ → IsPreconnected I → (0 : ℝ) ∉ I →
      e.symm '' (I ×ˢ Ioo (-δ) δ) ⊆ X.stateDisc x ∨
        Disjoint (e.symm '' (I ×ˢ Ioo (-δ) δ)) (closure (X.stateDisc x)) := fun I hI hIc h0 => by
    have hsub : I ×ˢ Ioo (-δ) δ ⊆ e.target := ht ▸ prod_mono hI subset_rfl
    refine X.subset_stateDisc_or_disjoint hfree
      ((hIc.prod isPreconnected_Ioo).image _ (e.continuousOn_symm.mono hsub))
      (disjoint_left.2 ?_)
    rintro _ ⟨w, hw, rfl⟩ hc
    rw [hci _ (e.map_target (hsub hw)), e.right_inv (hsub hw)] at hc
    exact h0 (hc ▸ hw.1)
  have hside : ∀ q ∈ e.source, (0 < (e q).1 → q ∈ e.symm '' (Ioo 0 δ ×ˢ Ioo (-δ) δ)) ∧
      ((e q).1 < 0 → q ∈ e.symm '' (Ioo (-δ) 0 ×ˢ Ioo (-δ) δ)) := fun q hq => by
    have hm := e.map_source hq
    rw [ht] at hm
    exact ⟨fun h => ⟨e q, ⟨⟨h, hm.1.2⟩, hm.2⟩, e.left_inv hq⟩,
      fun h => ⟨e q, ⟨⟨hm.1.1, h⟩, hm.2⟩, e.left_inv hq⟩⟩
  obtain ⟨F, hF, hΩ⟩ := X.exists_isDiscMap_stateDisc hfree x
  have hdj := disjoint_left.1 (X.disjoint_stateDisc_stateCircle hfree x)
  rcases hhalf (Ioo 0 δ) (Ioo_subset_Ioo (by linarith) le_rfl) isPreconnected_Ioo (by simp),
    hhalf (Ioo (-δ) 0) (Ioo_subset_Ioo le_rfl hδ.le) isPreconnected_Ioo (by simp) with
    ⟨hp | hp, hn | hn⟩
  · refine absurd (fun q hq => ?_) (hF.not_subset_closure e.open_source hzs hz)
    rw [← hΩ, X.closure_stateDisc hfree]
    rcases lt_trichotomy 0 (e q).1 with h | h | h
    · exact Or.inl (hp ((hside q hq).1 h))
    · exact Or.inr ((hci q hq).2 h.symm)
    · exact Or.inl (hn ((hside q hq).2 h))
  · refine ⟨e, δ, hδ, hzs, hz0, ht, hcv, hci, fun q hq => ⟨fun hd => ?_,
      fun h => hp ((hside q hq).1 h)⟩⟩
    rcases lt_trichotomy 0 (e q).1 with h | h | h
    · exact h
    · exact absurd ((hci q hq).2 h.symm) (hdj hd)
    · exact absurd (subset_closure hd) (disjoint_left.1 hn ((hside q hq).2 h))
  · set T : (ℝ × ℝ) ≃ₜ ℝ × ℝ := (Homeomorph.neg ℝ).prodCongr (Homeomorph.refl ℝ)
    refine ⟨e.transHomeomorph T, δ, hδ, by simpa using hzs, by simp [T, hz0, Prod.ext_iff], ?_,
      fun q hq => ?_, fun q hq => ?_, fun q hq => ?_⟩
    · ext w
      simp [T, ht, and_comm, neg_lt]
    · rw [hcv q (by simpa using hq)]
      simp [T]
    · rw [hci q (by simpa using hq)]
      simp [T]
    · replace hq : q ∈ e.source := by simpa using hq
      show q ∈ X.stateDisc x ↔ 0 < -(e q).1
      rw [Left.neg_pos_iff]
      refine ⟨fun hd => ?_, fun h => hn ((hside q hq).2 h)⟩
      rcases lt_trichotomy 0 (e q).1 with h | h | h
      · exact absurd (subset_closure hd) (disjoint_left.1 hp ((hside q hq).1 h))
      · exact absurd ((hci q hq).2 h.symm) (hdj hd)
      · exact h
  · exfalso
    have hzcl : z ∈ closure (X.stateDisc x) := by
      rw [X.closure_stateDisc hfree]
      exact Or.inr hz
    obtain ⟨q, hq, hd⟩ := mem_closure_iff.1 hzcl e.source e.open_source hzs
    rcases lt_trichotomy 0 (e q).1 with h | h | h
    · exact disjoint_left.1 hp ((hside q hq).1 h) (subset_closure hd)
    · exact hdj hd ((hci q hq).2 h.symm)
    · exact disjoint_left.1 hn ((hside q hq).2 h) (subset_closure hd)

end Crossings

end Canon.StateSurface
