/-
An arc that returns to its side of an ideal triangle.
-/
import Canon.Lemmas.Skein.SLnTriangle.ArcPush
import Canon.Lemmas.Surface.IdealTriangulation.SideHalfPlane

/-!
# A returning arc with its class

In a surface cut into ideal triangles none of whose sides are glued, every side carries an arc
from the side to itself, vertically framed and with injective projection, which is the image of
the trivial arc of the half-plane; so its class is the constant of that arc or zero.

## Main result

* `Skein.exists_returnArc`: the arc and its class.
-/

open scoped Manifold ContDiff
open Set Function Surface Surface.IdealTriangulation

noncomputable section

namespace Skein

open WebPicture SLnTriangle

/-- The projection of the trivial arc of the half-plane is injective. -/
theorem injOn_capEdge_fst : InjOn (fun r => (capEdge r).proj.1) (Icc 0 1) := by
  intro r hr r' hr' e
  have e' := congrArg (fun p : EuclideanHalfSpace 2 => p.1 1) e
  simp only [capEdge_proj] at e'
  rw [coe_halfPoint (by nlinarith [hr.1, hr.2]), coe_halfPoint (by nlinarith [hr'.1, hr'.2])] at e'
  simpa using e'

variable {D : Type*} [TopologicalSpace D] [ChartedSpace (EuclideanHalfSpace 2) D]
  [IsManifold (𝓡∂ 2) ∞ D] {oD : Manifold.Orientation (𝓡∂ 2) D} {F E' : Type*}
  {τ : IdealTriangulation D F E'}

/-- **An arc returning to the side `a` of the face `f`**, with any states at its two ends, whose
class is the constant of a trivial arc if the states are conjugate and zero otherwise. -/
theorem exists_returnArc (hτ : τ.IsSmooth (𝓡∂ 2) oD)
    (hsep : Injective fun p : F × Fin 3 => τ.side p.1 p.2) (f : F) (a : Fin 3) {n : ℕ}
    (i j : Fin n) (R : Type*) [CommRing R] (v : Rˣ) :
    ∃ (W : FramedWeb (𝓡∂ 2) D n) (γ : ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (D × ℝ)),
      IsWebParam n (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        W.frames = webFrames (Fin.elim0 : Fin 0 → _) (fun _ : Fin 1 => γ) ∧
        W.vertices = webVertices (fun _ : Fin 1 => γ) ∧
        W.states = webStates (fun _ : Fin 1 => γ) (fun _ b => bif b then j else i) ∧
        (γ 0).proj.1 ∈ τ.edgeSet (τ.side f a) ∧ (γ 1).proj.1 ∈ τ.edgeSet (τ.side f a) ∧
        InjOn (fun r => (γ r).proj.1) (Icc 0 1) ∧
        (∀ r ∈ Icc (0 : ℝ) 1, ∃ c : ℝ, 0 < c ∧
          (γ r).2 = ((0, c) : EuclideanSpace ℝ (Fin 2) × ℝ)) ∧
        StatedSLnSkein.mk oD R v W =
          if i = Fin.rev j then (FramedWeb.arcConstant n v i : R) • 1 else 0 := by
  obtain ⟨ψ, χ, hψ, ho, hinj, hbd, -, hχ⟩ := hτ.exists_sideModel hsep f a
  have hP := isPushMap_prodMap_halfPlane hψ hinj ho hbd
  -- one point of the side, so that the boundary line goes into the side
  obtain ⟨x, hx⟩ : ∃ x : idealTriangle, x.1 (a + 2) = 0 :=
    ⟨⟨sideAt a (1 / 2), sideAt_mem a (by norm_num) (by norm_num)⟩, sideAt_add_two a _⟩
  have hxe : τ.faceMap f x ∈ τ.edgeSet (τ.side f a) := τ.faceMap_mem_edgeSet hx
  obtain ⟨hs, -⟩ := hχ _ (mem_range_self x) fun _ => hxe
  have hedge : ∀ p : EuclideanHalfSpace 2, p.1 0 = 0 → ψ p ∈ τ.edgeSet (τ.side f a) := by
    intro p hp
    have he : τ.IsBoundaryEdge (τ.side f a) := isBoundaryEdge_of_injective hsep _
    have hxb : ψ (χ (τ.faceMap f x)) ∈ τ.edgeSet (τ.side f a) := by rwa [hs]
    have hb := (hbd _).1 (edgeSet_subset_boundary he hxb)
    have hsub : ψ '' ((𝓡∂ 2).boundary (EuclideanHalfSpace 2)) ⊆ (𝓡∂ 2).boundary D := by
      rintro _ ⟨q, hq, rfl⟩
      exact (hbd q).2 ((mem_boundary_halfPlane q).1 hq)
    rw [← connectedComponentIn_boundary_eq he hxb]
    exact (isPreconnected_boundary_halfPlane.image _ hψ.continuous.continuousOn)
      |>.subset_connectedComponentIn (mem_image_of_mem _ ((mem_boundary_halfPlane _).2 hb)) hsub
      (mem_image_of_mem _ ((mem_boundary_halfPlane _).2 hp))
  have hc : (fun k : Fin 0 => IsPushMap.pushCurve (I' := 𝓡∂ 2) (Prod.map ψ (id : ℝ → ℝ))
      ((Fin.elim0 : Fin 0 → ℝ → TangentBundle ((𝓡∂ 2).prod 𝓘(ℝ, ℝ))
        (EuclideanHalfSpace 2 × ℝ)) k)) = Fin.elim0 := funext fun k => k.elim0
  have hp := hP.isWebParam (isWebParam_capEdge n)
  rw [hc] at hp
  refine ⟨hP.pushWeb (capWeb i j), IsPushMap.pushCurve (Prod.map ψ id) capEdge, hp, ?_,
    (hP.webVertices_push _).symm, (hP.webStates_push (fun _ : Fin 1 => capEdge)
      fun _ b => bif b then j else i).symm, hedge _ ?_, hedge _ ?_,
    fun r hr r' hr' e => injOn_capEdge_fst hr hr' (hinj e), fun r _ => ⟨1, one_pos, ?_⟩,
    StatedSLnSkein.mk_pushWeb_capAtWall hψ ho hP (frames_capWeb i j) (vertices_capWeb i j)
      (states_capWeb i j)⟩
  · have h := hP.webFrames_push (isWebParam_capEdge n)
    rw [hc] at h
    exact h.symm
  · show (capEdge 0).proj.1.1 0 = 0
    rw [capEdge_proj, coe_halfPoint (by norm_num)]
    simp
  · show (capEdge 1).proj.1.1 0 = 0
    rw [capEdge_proj, coe_halfPoint (by norm_num)]
    simp
  · show mfderiv ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) ((𝓡∂ 2).prod 𝓘(ℝ, ℝ)) (Prod.map ψ id) (capEdge r).proj
      ((0, 1) : EuclideanSpace ℝ (Fin 2) × ℝ) = _
    rw [mfderiv_prodMap (hψ.mdifferentiableAt (by simp)) mdifferentiableAt_id, mfderiv_id]
    exact Prod.ext (map_zero (mfderiv (𝓡∂ 2) (𝓡∂ 2) ψ _)) rfl

end Skein

end
