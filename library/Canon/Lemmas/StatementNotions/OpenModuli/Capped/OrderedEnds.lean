/-
The classification of simply connected surfaces with ends.
-/
import Canon.Lemmas.Manifold.LocalDiffeomorphOfCompLeft
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.Closing
import Canon.Lemmas.StatementNotions.OpenModuli.Capped.SimplyConnected
import Canon.Lemmas.StatementNotions.OpenModuli.Filling.ArcCapped

/-!
# Simply connected surfaces with ends

Simply connected surfaces with ends are classified by the order of the ends along the boundary.

## Main results

* `StatementNotions.OpenModuli.IsEnds.exists_diffeomorph`: the classification.
* `StatementNotions.OpenModuli.IsEnds.exists_mem_connectedComponentIn`: every part of the boundary of
  a simply connected surface begins at an end.
-/

open Set Filter Function Topology Manifold OpenClosedTFT
open scoped ContDiff unitInterval

noncomputable section

namespace StatementNotions.OpenModuli

section Components

variable {X : Type*} [TopologicalSpace X] {F : Set X} {x y : F}

/-- The points of a connected part of a subset lie in one component of the subset. -/
theorem mk_eq_mk_of_isPreconnected {A : Set X} (hA : IsPreconnected A) (hAF : A ⊆ F)
    (hx : x.1 ∈ A) (hy : y.1 ∈ A) : ConnectedComponents.mk x = ConnectedComponents.mk y := by
  refine ConnectedComponents.coe_eq_coe'.2 (IsPreconnected.subset_connectedComponent
    (IsInducing.subtypeVal.isPreconnected_image.1 ?_) (mem_preimage.2 hy) (mem_preimage.2 hx))
  rwa [Subtype.image_preimage_coe, inter_eq_right.2 hAF]

/-- Two points of a subset that lie in one component. -/
theorem mem_connectedComponentIn_iff :
    y.1 ∈ connectedComponentIn F x.1 ↔ ConnectedComponents.mk x = ConnectedComponents.mk y := by
  rw [connectedComponentIn_eq_image x.2, Subtype.val_injective.mem_set_image, eq_comm]
  exact ConnectedComponents.coe_eq_coe'.symm

end Components

variable {S S' : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [TopologicalSpace S'] [ChartedSpace (EuclideanHalfSpace 2) S'] {ι : Type}

/-- The norm of a point of the edge. -/
theorem norm_edgePoint (u : ℝ) : ‖(edgePoint u).1‖ = |u| := by
  rw [edgePoint_val, norm_smul, PiLp.norm_single, norm_one, mul_one, Real.norm_eq_abs]

namespace CappedSurface

variable {M : CappedSurface ι} {j : S → M.carrier}

/-- A capped surface is simply connected if it is so without the half discs. -/
theorem simplyConnectedSpace [Finite ι] [SimplyConnectedSpace S]
    (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j) (hr : range j = M.opened) :
    SimplyConnectedSpace M.carrier := by
  obtain ⟨e⟩ := M.nonempty_homotopyEquiv_opened (W := univ) fun _ _ _ _ _ _ => mem_univ _
  have h := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding.toHomeomorph
  rw [hr, ← inter_univ M.opened] at h
  exact ((Homeomorph.Set.univ _).symm.toHomotopyEquiv.trans
    (e.symm.trans h.symm.toHomotopyEquiv)).simplyConnectedSpace

variable [IsManifold (𝓡∂ 2) ∞ S] [IsManifold (𝓡∂ 2) ∞ S']

/-- A capped surface and the surface without the half discs have the same parts of the free
boundary. -/
theorem mk_eq_mk_iff [Finite ι] (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j)
    (hji : Injective j) (hr : range j = M.opened) {x y : (𝓡∂ 2).boundary S} {x' y' : M.free}
    (hx : j x = x') (hy : j y = y') : ConnectedComponents.mk x' = ConnectedComponents.mk y' ↔
      ConnectedComponents.mk x = ConnectedComponents.mk y := by
  have hjf := M.mapsTo_free hj hr.le
  have hjc := hj.contMDiff.continuous
  obtain ⟨F, hF0, hFf, hFo, hF1⟩ := M.exists_slide_opened
  have he := (hj.isLocalHomeomorph.isOpenEmbedding_of_injective hji).isEmbedding
  have key : ∀ A : Set M.carrier, IsPreconnected A → A ⊆ M.free → A ⊆ M.opened →
      ∀ x y : (𝓡∂ 2).boundary S, j x ∈ A → j y ∈ A →
        ConnectedComponents.mk x = ConnectedComponents.mk y := by
    intro A hA hAf hAo x y hx hy
    refine mk_eq_mk_of_isPreconnected (A := j ⁻¹' A) (he.isInducing.isPreconnected_image.1 ?_)
      (fun z hz => ?_) hx hy
    · rwa [image_preimage_eq_inter_range, hr, inter_eq_left.2 hAo]
    · rw [← hj.preimage_boundary (by simp)]
      exact (hAf hz).1
  have hmove : ∀ x : (𝓡∂ 2).boundary S, ∃ z : (𝓡∂ 2).boundary S, j z = F (1, j x) ∧
      ConnectedComponents.mk x = ConnectedComponents.mk z := by
    intro x
    obtain ⟨z, hz⟩ := hr.ge (hF1 (j x))
    have hzb : z ∈ (𝓡∂ 2).boundary S := by
      rw [← hj.preimage_boundary (by simp), mem_preimage, hz]
      exact (hFf 1 _ (hjf x.2)).1
    refine ⟨⟨z, hzb⟩, hz, key (range fun t : I => F (t, j x))
      (isPreconnected_range (by fun_prop)) ?_ ?_ _ _ ⟨0, hF0 _⟩ ⟨1, hz.symm⟩⟩
    · rintro _ ⟨t, rfl⟩
      exact hFf t _ (hjf x.2)
    · rintro _ ⟨t, rfl⟩
      exact hFo t _ (hr ▸ mem_range_self _)
  constructor
  · intro h
    obtain ⟨z, hz, hxz⟩ := hmove x
    obtain ⟨w, hw, hyw⟩ := hmove y
    rw [hxz, hyw]
    have h1 := ConnectedComponents.coe_eq_coe'.1 h
    refine key ((fun p : M.free => F (1, p)) '' connectedComponent y')
      (isPreconnected_connectedComponent.image _ (by fun_prop)) ?_ ?_ _ _
        ⟨x', h1, by rw [hz, hx]⟩ ⟨y', mem_connectedComponent, by rw [hw, hy]⟩
    · rintro _ ⟨p, -, rfl⟩
      exact hFf 1 _ p.2
    · rintro _ ⟨p, -, rfl⟩
      exact hF1 _
  · intro h
    have h1 := ConnectedComponents.coe_eq_coe'.1 h
    refine mk_eq_mk_of_isPreconnected (A := (fun p : (𝓡∂ 2).boundary S => j p) ''
      connectedComponent y) (isPreconnected_connectedComponent.image _ (by fun_prop)) ?_
        ⟨x, h1, hx⟩ ⟨y, mem_connectedComponent, hy⟩
    rintro _ ⟨p, -, rfl⟩
    exact hjf p.2

variable {i k : ι} {c : ℝ}

/-- The edge of a half plane chart is free off the segment. -/
theorem edge_mem_free (M : CappedSurface ι) {u : ℝ} (hu : 1 ≤ |u|) :
    M.cap i (edgePoint u) ∈ M.free :=
  M.cap_mem_free.2 ⟨rfl, by rwa [norm_edgePoint]⟩

/-- The points of the edge of a half plane chart on one side of the segment. -/
theorem mk_eq_mk_of_edge {u v : ℝ} {x y : M.free} (hx : x = M.cap i (edgePoint u))
    (hy : y = M.cap i (edgePoint v)) (h : ∀ w ∈ uIcc u v, 1 ≤ |w|) :
    ConnectedComponents.mk x = ConnectedComponents.mk y := by
  refine mk_eq_mk_of_isPreconnected (A := M.cap i '' (edgePoint '' uIcc u v))
    ((isPreconnected_uIcc.image _ continuous_edgePoint.continuousOn).image _
      (M.isLocalDiffeomorph_cap i).contMDiff.continuous.continuousOn) ?_
    ⟨_, ⟨u, left_mem_uIcc, rfl⟩, hx.symm⟩ ⟨_, ⟨v, right_mem_uIcc, rfl⟩, hy.symm⟩
  rintro _ ⟨_, ⟨w, hw, rfl⟩, rfl⟩
  exact M.edge_mem_free (h w hw)

/-- The last point of a segment and the points behind it. -/
theorem mk_arcs_finish [Finite ι] (hc : 1 ≤ c) {x : M.free} (hx : x = M.cap i (edgePoint (-c))) :
    ConnectedComponents.mk (M.arcs.finish i) = ConnectedComponents.mk x :=
  mk_eq_mk_of_edge (M.arcs_finish i) hx fun w hw => by
    rw [uIcc_of_ge (by linarith)] at hw
    exact le_abs.2 (.inr (by linarith [hw.2]))

/-- The successor of a half plane chart, read in the surface without the half discs. -/
theorem succ_eq_iff [Finite ι] (hj : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ j) (hji : Injective j)
    (hr : range j = M.opened) (hc : 1 ≤ c) {x y : S} (hx : j x = M.cap i (edgePoint (-c)))
    (hy : j y = M.cap k (edgePoint c)) :
    M.arcs.succ i = k ↔ y ∈ connectedComponentIn ((𝓡∂ 2).boundary S) x := by
  have hc' : |c| = c := abs_of_pos (one_pos.trans_le hc)
  have hxf : j x ∈ M.free := hx ▸ M.edge_mem_free (by rwa [abs_neg, hc'])
  have hyf : j y ∈ M.free := hy ▸ M.edge_mem_free (by rwa [hc'])
  have hb : ∀ x, j x ∈ M.free → x ∈ (𝓡∂ 2).boundary S := fun x hx =>
    (hj.preimage_boundary (by simp)).le hx.1
  have h1 : ConnectedComponents.mk (M.arcs.start k) =
      ConnectedComponents.mk (⟨j y, hyf⟩ : M.free) :=
    mk_eq_mk_of_edge (M.arcs_start k) hy fun w hw => by
      rw [uIcc_of_le hc] at hw
      exact le_abs.2 (.inl hw.1)
  rw [BoundaryArcs.succ_eq_iff, mk_arcs_finish (x := ⟨j x, hxf⟩) hc hx, h1]
  exact (mk_eq_mk_iff (x := ⟨x, hb x hxf⟩) (y := ⟨y, hb y hyf⟩) hj hji hr rfl rfl).trans
    mem_connectedComponentIn_iff.symm

end CappedSurface

variable [T2Space S] [IsManifold (𝓡∂ 2) ∞ S] [T2Space S'] [IsManifold (𝓡∂ 2) ∞ S'] [Finite ι]
  {R R' c : ℝ} {o : Manifold.Orientation (𝓡∂ 2) S} {o' : Manifold.Orientation (𝓡∂ 2) S'}
  {e : ι → EuclideanHalfSpace 2 → S} {e' : ι → EuclideanHalfSpace 2 → S'}

namespace IsEnds

/-- Every part of the boundary of a simply connected surface begins at an end, if there is one. -/
theorem exists_mem_connectedComponentIn [Nonempty ι] [SimplyConnectedSpace S] (h : IsEnds R o e)
    (hc : 1 < c) (hR : c < R) {x : S} (hx : x ∈ (𝓡∂ 2).boundary S) :
    ∃ i, x ∈ connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) := by
  obtain ⟨M, j, hj, hji, -, hr, hje⟩ := h.exists_cappedSurface hc hR
  have : SimplyConnectedSpace M.carrier := CappedSurface.simplyConnectedSpace hj hji hr
  have hxf := M.mapsTo_free hj hr.le hx
  have := M.isEmpty_window ⟨j x, hxf.1⟩
  obtain ⟨i | w, hi⟩ := M.arcs.componentsEquiv.surjective (.mk ⟨j x, hxf⟩)
  · have h1 : ‖(edgePoint (-c)).1‖ = c := by
      rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
    have h2 : j (e i (edgePoint (-c))) = M.cap i (edgePoint (-c)) :=
      hje i _ (hc.trans_eq h1.symm) h1.le
    have h3 : j (e i (edgePoint (-c))) ∈ M.free := by
      rw [h2]
      exact M.edge_mem_free (norm_edgePoint (-c) ▸ (hc.trans_eq h1.symm).le)
    rw [BoundaryArcs.componentsEquiv_inl,
      CappedSurface.mk_arcs_finish (x := ⟨_, h3⟩) hc.le h2] at hi
    exact ⟨i, (mem_connectedComponentIn_iff (x := ⟨_, (hj.preimage_boundary (by simp)).le h3.1⟩)
      (y := ⟨x, hx⟩)).2 ((CappedSurface.mk_eq_mk_iff hj hji hr rfl rfl).1 hi)⟩
  · exact isEmptyElim w

/-- **Simply connected surfaces with ends** are diffeomorphic rel their ends if the ends follow each
other in the same order along the boundary. -/
theorem exists_diffeomorph [SimplyConnectedSpace S] [SimplyConnectedSpace S'] (h : IsEnds R o e)
    (h' : IsEnds R' o' e') (hS : ((𝓡∂ 2).boundary S).Nonempty)
    (hS' : ((𝓡∂ 2).boundary S').Nonempty) (hc : 1 < c) (hR : c < R) (hR' : c < R')
    (hσ : ∀ i k, e k (edgePoint c) ∈
      connectedComponentIn ((𝓡∂ 2).boundary S) (e i (edgePoint (-c))) →
        e' k (edgePoint c) ∈ connectedComponentIn ((𝓡∂ 2).boundary S') (e' i (edgePoint (-c)))) :
    ∃ Φ : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ S', o.Preserves o' Φ ∧
      ∀ i z, 1 < ‖z.1‖ → ‖z.1‖ ≤ c → Φ (e i z) = e' i z := by
  obtain ⟨M, j, hj, hji, hjo, hr, hje⟩ := h.exists_cappedSurface hc hR
  obtain ⟨M', j', hj', hji', hjo', hr', hje'⟩ := h'.exists_cappedSurface hc hR'
  have hs : M.arcs.succ = M'.arcs.succ := Equiv.ext fun i => by
    have h1 : ‖(edgePoint c).1‖ = c := by
      rw [norm_edgePoint, abs_of_pos (one_pos.trans hc)]
    have h2 : ‖(edgePoint (-c)).1‖ = c := by
      rw [norm_edgePoint, abs_neg, abs_of_pos (one_pos.trans hc)]
    refine ((CappedSurface.succ_eq_iff hj' hji' hr' hc.le (hje' i _ ?_ ?_) (hje' _ _ ?_ ?_)).2
      (hσ i _ ((CappedSurface.succ_eq_iff hj hji hr hc.le (hje i _ ?_ ?_) (hje _ _ ?_ ?_)).1
        rfl))).symm <;>
    simp only [h1, h2, hc, le_refl]
  obtain ⟨x, hx⟩ := hS
  obtain ⟨x', hx'⟩ := hS'
  have : SimplyConnectedSpace M.carrier := CappedSurface.simplyConnectedSpace hj hji hr
  have : SimplyConnectedSpace M'.carrier := CappedSurface.simplyConnectedSpace hj' hji' hr'
  obtain ⟨Φ, hΦ, hΦc⟩ := M.exists_diffeomorph_of_simplyConnectedSpace M'
    ⟨j x, (hj.preimage_boundary (by simp)).ge hx⟩ ⟨j' x', (hj'.preimage_boundary (by simp)).ge hx'⟩
    hs c
  have hopen : ∀ y, Φ y ∈ M'.opened ↔ y ∈ M.opened := fun y => by
    refine not_congr ?_
    simp only [mem_iUnion]
    refine exists_congr fun i => ⟨?_, ?_⟩
    · rintro ⟨z, hz, h⟩
      exact ⟨z, hz, Φ.injective ((hΦc i z (hz.trans hc.le)).trans h)⟩
    · rintro ⟨z, hz, rfl⟩
      exact ⟨z, hz, (hΦc i z (hz.trans hc.le)).symm⟩
  choose φ hφ using fun x => hr'.ge ((hopen (j x)).2 (hr ▸ mem_range_self x))
  have hφj : j' ∘ φ = Φ ∘ j := funext hφ
  have hφc : Continuous φ :=
    (hj'.isLocalHomeomorph.isOpenEmbedding_of_injective hji').isInducing.continuous_iff.2
      (hφj ▸ Φ.continuous.comp hj.contMDiff.continuous)
  have hφl : IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ φ := fun x =>
    .of_comp_left hφc.continuousAt (hj' _)
      (hφj ▸ IsLocalDiffeomorphAt.comp _ _ (hj x) (Φ.isLocalDiffeomorph _))
  have hφb : Bijective φ := by
    refine ⟨fun x y hxy => hji (Φ.injective ((hφ x).symm.trans ((congrArg j' hxy).trans (hφ y)))),
      fun y => ?_⟩
    obtain ⟨x, hx⟩ := hr.ge ((hopen (Φ.symm (j' y))).1 (by
      rw [Φ.apply_symm_apply, ← hr']
      exact mem_range_self y))
    exact ⟨x, hji' ((hφ x).trans (by rw [hx, Φ.apply_symm_apply]))⟩
  refine ⟨hφl.diffeomorphOfBijective hφb, fun x => ?_, fun i z h1 h2 => hji' ((hφ _).trans ?_)⟩
  · refine .of_comp_left (hjo' _) ?_ (hj'.mdifferentiable (by simp) _)
      (hφl.mdifferentiable (by simp) _)
    show o.PreservesAt M'.orientation (j' ∘ φ) x
    rw [hφj]
    exact (hΦ _).comp (hjo x) (Φ.isLocalDiffeomorph.mdifferentiable (by simp) _)
      (hj.mdifferentiable (by simp) _)
  · rw [hje i z h1 h2, hΦc i z h2, hje' i z h1 h2]

end IsEnds

end StatementNotions.OpenModuli
