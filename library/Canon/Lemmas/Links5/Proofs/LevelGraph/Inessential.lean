/-
Arcs that cut discs off a sphere level are inessential.
-/
import Canon.Lemmas.Links5.Proofs.LevelGraph.Component
import Canon.Lemmas.Links5.Proofs.LevelGraph.CutOff
import Canon.Lemmas.Links5.Proofs.LevelGraph.DiscRectangle

/-!
# Arcs that cut off discs

Let two transverse meridional surfaces meet in an arc that cuts a disc off the first one, with
the rest of the boundary of the disc in a boundary circle. Then the arc is parallel into that
boundary circle, through the disc.

## Main results

* `Links5.LevelGraph.exists_isInessential`: an arc that cuts off a disc is inessential.
-/

open Set Topology Metric Function
open Canon.SpherePair (SphereLevel)
open Published5 (IsTube MeridionalSurface)
open Published5.MeridionalSurface (IsTransverse component)

noncomputable section

namespace Links5.LevelGraph

variable {X M : Type*} [TopologicalSpace X] [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] {f : Circle × ℂ → M} {e : X → M} {L : SphereLevel f}
  {P : MeridionalSurface (halfTube f) X} {M' : Type*} [TopologicalSpace M'] {ν : Circle × ℂ → M'}
  {Q : MeridionalSurface ν X}

/-- A disc that an arc cuts off a sphere level is a disc in the meridional surface. -/
theorem exists_disc (hf : IsOpenEmbedding f) (hP : IsPunctured e L P) {A : Set M}
    {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1} (hD : IsCutOff L A D) :
    ∃ d : closedBall (0 : ℂ) 1 → P.surface, Continuous d ∧ Injective d ∧
      ∀ w, e (d w) = L.collar (D w, 0) := by
  have hc : ContinuousOn (fun w => L.collar (D w, 0)) (closedBall 0 1) :=
    L.collar_isOpenEmbedding.continuous.comp_continuousOn
      (hD.continuousOn.prodMk continuousOn_const)
  have hr : MapsTo (fun w => L.collar (D w, 0)) (closedBall 0 1) (range e) := by
    have h1 : IsClosed (range e) := by
      rw [hP.range_eq]
      exact (isTube_halfTube hf).isOpen_openTube.isClosed_compl
    have h2 : MapsTo (fun w => L.collar (D w, 0)) (ball 0 1) (range e) := fun w hw => by
      rw [hP.range_eq]
      intro h
      obtain ⟨z, v, hv, h⟩ := mem_openTube_halfTube.1 h
      have h3 := (hD.mem_tube_iff w (ball_subset_closedBall hw)).1
        ⟨(z, v), ⟨trivial, mem_closedBall_zero_iff.2 hv.le⟩, h⟩
      exact (mem_ball_zero_iff.1 hw).ne h3.1
    have h3 := h2.closure_of_continuousOn (by rwa [closure_ball _ one_ne_zero])
    rwa [closure_ball _ one_ne_zero, h1.closure_eq] at h3
  have h : ∀ w : closedBall (0 : ℂ) 1, ∃ x : P.surface, e x = L.collar (D w, 0) := fun w => by
    obtain ⟨x, hx⟩ := hr w.2
    exact ⟨⟨x, (hP.mem_surface_iff x).2 (hx ▸ L.side_collar _)⟩, hx⟩
  choose d hd using h
  refine ⟨d, ?_, fun w w' h => ?_, hd⟩
  · refine (hP.isEmbedding.comp IsEmbedding.subtypeVal).continuous_iff.2 ?_
    exact (continuousOn_iff_continuous_domRestrict.1 hc).congr fun w => (hd w).symm
  · have h1 := congrArg (fun x : P.surface => e x) h
    simp only [hd] at h1
    exact Subtype.ext (hD.injOn w.2 w'.2
      (Prod.mk.inj (L.collar_isOpenEmbedding.injective h1)).1)

/-- **An arc of a transverse surface that cuts off a disc is inessential.** -/
theorem exists_isInessential (hf : IsOpenEmbedding f) (hP : IsPunctured e L P)
    (hPQ : IsTransverse P Q) {D : ℂ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1}
    (hD : IsCutOff L (e '' Q.surface) D) :
    ∃ x ∈ P.surface ∩ Q.surface ∩ TopManifold.boundary 3 X, P.IsInessential (component P Q x) := by
  obtain ⟨d, hd, hinj, hde⟩ := exists_disc hf hP hD
  have hbd : ∀ w, (d w : X) ∈ TopManifold.boundary 3 X ↔ ‖w.1‖ = 1 ∧ w.1.im ≤ 0 := fun w => by
    rw [hP.mem_boundary_iff, hde, hD.mem_tube_iff w w.2]
  set a : ℝ → closedBall (0 : ℂ) 1 := fun x =>
    ⟨upperPoint x, mem_closedBall_zero_iff.2 (upperPoint x).2.1.le⟩
  have ha : Continuous fun x => (d (a x) : X) := continuous_subtype_val.comp
    (hd.comp ((continuous_subtype_val.comp continuous_upperPoint).subtype_mk _))
  have h1 : (-1 : ℝ) < 1 := by norm_num
  have hQ : MapsTo (fun x => (d (a x) : X)) (Icc (-1) 1) Q.surface := by
    have h2 : MapsTo (fun x => (d (a x) : X)) (Ioo (-1) 1) Q.surface := fun x hx => by
      have h3 : 0 < (upperPoint x).1.im := by
        rw [im_upperPoint (Ioo_subset_Icc_self hx)]
        exact Real.sqrt_pos.2 (by nlinarith [hx.1, hx.2])
      obtain ⟨y, hy, hyx⟩ := hD.upper _ (upperPoint x).2.1 h3
      have h4 : y = d (a x) := hP.isEmbedding.injective (hyx.trans (hde (a x)).symm)
      show (d (a x) : X) ∈ Q.surface
      rwa [← h4]
    have h3 := h2.closure ha
    have h4 : IsClosed Q.surface := Q.isProperSubmanifold.2.1
    rwa [closure_Ioo h1.ne, h4.closure_eq] at h3
  have hend : ∀ x : ℝ, x = -1 ∨ x = 1 → (d (a x) : X) ∈ TopManifold.boundary 3 X := fun x hx => by
    refine (hbd _).2 ⟨(upperPoint x).2.1, ?_⟩
    show (upperPoint x).1.im ≤ 0
    rcases hx with rfl | rfl <;> rw [im_upperPoint (by simp)] <;> simp
  have hc := component_eq_image hPQ ha h1 (fun x hx y hy h => ?_) (fun x hx => ⟨(d (a x)).2, hQ hx⟩)
    (hend _ (Or.inl rfl)) (hend _ (Or.inr rfl))
  · refine ⟨_, ⟨⟨(d (a (-1))).2, hQ (left_mem_Icc.2 h1.le)⟩, hend _ (Or.inl rfl)⟩, ?_⟩
    obtain ⟨-, j, hj⟩ := P.isPlanar
    have : T2Space P.surface := hj.t2Space
    have h2 := isBoundaryParallelRel_range
      (B := {x : P.surface | (x : X) ∈ TopManifold.boundary 3 X}) hd hinj hbd
    rw [MeridionalSurface.IsInessential, hc]
    convert h2 using 1
    ext x
    constructor
    · rintro ⟨y, -, hy⟩
      exact ⟨upperPoint y, Subtype.ext hy⟩
    · rintro ⟨s, rfl⟩
      obtain ⟨y, hy, rfl⟩ := exists_upperPoint_eq s
      exact ⟨y, hy, rfl⟩
  · have h2 := congrArg (fun w : closedBall (0 : ℂ) 1 => w.1.re) (hinj (Subtype.ext h))
    exact (re_upperPoint hx).symm.trans (h2.trans (re_upperPoint hy))

end Links5.LevelGraph

end
