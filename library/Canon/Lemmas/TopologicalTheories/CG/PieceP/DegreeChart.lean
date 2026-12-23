/-
A flat chart of the sphere in the trace at the centre of the core of the handle.
-/
import Canon.Lemmas.TopologicalTheories.CG.PieceP.DegreePieces
import Canon.Lemmas.FoxMilnor.Meridian

/-!
# The chart at the centre of the core

The open handle is an open piece of the trace that meets the sphere in its core, so the handle
coordinates give a flat chart whose meridians are the circles round the core.

## Main results

* `FarTopology.CG.exists_coreChart`: the chart.
-/

open Set Metric Topology Function TopManifold TopManifold.SolidTorusGluing
open scoped Manifold

noncomputable section

namespace FarTopology.CG

open Knot
open Knot.CappedTube (Sphere₃)

variable {L : Link (𝓡 3) Sphere₃ 1} {T : Tube L} {Q : Type} [TopologicalSpace Q]
  {e : C(Sphere₃, Q)} {D : Set Q}

/-- **The chart at the centre of the core.**  In it the normal disc at the centre is the meridian
disc of the handle. -/
theorem exists_coreChart (hQ : IsTopologicalManifold 4 Q) (he : IsEmbedding e)
    (heb : range e = boundary 4 Q) (hD : IsSliceDisc D (e '' L.carrier)) :
    ∃ Φ : OpenPartialHomeomorph (Glued (e ∘ T.circleTubeMap) handleTorus)
        (EuclideanSpace ℝ (Fin 4)),
      Φ '' (Φ.source ∩ traceSphere T e D) = Φ.target ∩ coordPlane 4 2 ∧
      ∀ z : ℂ, ‖z‖ < 1 → FoxMilnor.flatCoord 2 (0, z) ∈ Φ.target ∧
        ∀ h : ((z, 0) : ℂ × ℂ) ∈ closedBall (0 : ℂ × ℂ) 1,
          Φ.symm (FoxMilnor.flatCoord 2 (0, z)) = inrMap _ _ ⟨(z, 0), h⟩ := by
  have := hQ.t2Space
  have hj : IsEmbedding (e ∘ T.circleTubeMap) :=
    he.comp T.isOpenEmbedding_circleTubeMap.isEmbedding
  set l := inlMap (e ∘ T.circleTubeMap) handleTorus
  set r := inrMap (e ∘ T.circleTubeMap) handleTorus
  have hl : IsClosedEmbedding l :=
    isClosedEmbedding_inlMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  have hr : IsClosedEmbedding r :=
    isClosedEmbedding_inrMap hQ hj isTopologicalManifold_handle isEmbedding_handleTorus
  let E := EuclideanSpace ℝ (Fin 2)
  let O : Set (E × ℂ) := ball 0 1 ×ˢ ball 0 1
  have hO : IsOpen O := isOpen_ball.prod isOpen_ball
  have : Nonempty ↥O := ⟨⟨(0, 0), by simp [O]⟩⟩
  let ψ : E × ℂ ≃ₜ ℂ × ℂ := (Homeomorph.prodComm E ℂ).trans
    ((Homeomorph.refl ℂ).prodCongr Complex.orthonormalBasisOneI.repr.toHomeomorph.symm)
  have hψ : ∀ y, ψ y = (y.2, Complex.orthonormalBasisOneI.repr.symm y.1) := fun y => rfl
  have hmem : ∀ y : ↥O, ψ y ∈ closedBall (0 : ℂ × ℂ) 1 := fun y => by
    rw [mem_closedBall_zero_iff, hψ, Prod.norm_mk, LinearIsometryEquiv.norm_map]
    exact max_le (mem_ball_zero_iff.1 y.2.2).le (mem_ball_zero_iff.1 y.2.1).le
  let j : ↥O → Handle := fun y => ⟨ψ y, hmem y⟩
  have hje : IsEmbedding j := (ψ.isEmbedding.comp IsEmbedding.subtypeVal).codRestrict _ hmem
  let W : Set Handle := {p | ‖p.1.1‖ < 1 ∧ ‖p.1.2‖ < 1}
  have hjr : range j = W := by
    refine Subset.antisymm ?_ fun p hp => ?_
    · rintro _ ⟨y, rfl⟩
      exact ⟨mem_ball_zero_iff.1 y.2.2,
        (LinearIsometryEquiv.norm_map Complex.orthonormalBasisOneI.repr.symm _).trans_lt
          (mem_ball_zero_iff.1 y.2.1)⟩
    · refine ⟨⟨(Complex.orthonormalBasisOneI.repr p.1.2, p.1.1), mem_ball_zero_iff.2 ?_,
        mem_ball_zero_iff.2 hp.1⟩, Subtype.ext ?_⟩
      · exact (LinearIsometryEquiv.norm_map _ _).trans_lt hp.2
      · rw [show (j _).1 = ψ _ from rfl, hψ, LinearIsometryEquiv.symm_apply_apply]
  have hWo : IsOpen (r '' W) := by
    obtain ⟨U, hU, hUW⟩ := hr.isInducing.isOpen_iff.1
      (show IsOpen W from
        (isOpen_lt (by fun_prop : Continuous fun p : Handle => ‖p.1.1‖) continuous_const).inter
          (isOpen_lt (by fun_prop : Continuous fun p : Handle => ‖p.1.2‖) continuous_const))
    convert hU.inter hl.isClosed_range.isOpen_compl using 1
    ext x
    constructor
    · rintro ⟨p, hp, rfl⟩
      refine ⟨(Set.ext_iff.1 hUW p).2 hp, ?_⟩
      rintro ⟨y, hy⟩
      obtain ⟨q, hq, -, rfl⟩ :=
        (inlMap_eq_inrMap_iff hj.injective isEmbedding_handleTorus.injective).1 hy
      simp [W, handleTorus_of_norm_le hq, Circle.norm_coe] at hp
    · rintro ⟨hxU, hxl⟩
      rcases GluedSpace.exists_inl_or_inr x with ⟨y, rfl⟩ | ⟨p, rfl⟩
      · exact absurd ⟨y, rfl⟩ hxl
      · exact ⟨p, (Set.ext_iff.1 hUW p).1 hxU, rfl⟩
  have hι : IsOpenEmbedding (r ∘ j) :=
    ⟨hr.isEmbedding.comp hje, by rw [range_comp, hjr]; exact hWo⟩
  have hκ : IsOpenEmbedding fun y : ↥O => FoxMilnor.flatCoord 2 y :=
    (FoxMilnor.flatCoord 2).isOpenEmbedding.comp hO.isOpenEmbedding_subtypeVal
  let Φ := (hι.toOpenPartialHomeomorph _).symm.trans (hκ.toOpenPartialHomeomorph _)
  have hΦ : ∀ y, Φ (r (j y)) = FoxMilnor.flatCoord 2 y := fun y => by
    show FoxMilnor.flatCoord 2 ((hι.toOpenPartialHomeomorph _).symm ((r ∘ j) y) : E × ℂ) = _
    rw [hι.toOpenPartialHomeomorph_left_inv]
  have hs : Φ.source = range (r ∘ j) := by simp [Φ]
  have hmemT : ∀ y : ↥O, FoxMilnor.flatCoord 2 y ∈ Φ.target := fun y => by
    rw [← hΦ]
    exact Φ.map_source (hs ▸ mem_range_self _)
  have hS : ∀ y : ↥O, r (j y) ∈ traceSphere T e D ↔ (y : E × ℂ).2 = 0 := fun y =>
    (inrMap_mem_traceSphere_iff hQ he heb hD (j y)).trans (by simp [j, hψ])
  refine ⟨Φ, Subset.antisymm ?_ ?_, fun z hz => ?_⟩
  · rintro _ ⟨x, ⟨hx, hxS⟩, rfl⟩
    refine ⟨Φ.map_source hx, ?_⟩
    obtain ⟨y, rfl⟩ := hs ▸ hx
    rw [Function.comp_apply, hΦ]
    exact FoxMilnor.flatCoord_mem_coordPlane.2 ((hS y).1 hxS)
  · rintro v ⟨hv, hvp⟩
    obtain ⟨y, hy⟩ : ∃ y, r (j y) = Φ.symm v := (hs ▸ Φ.map_target hv :)
    have hv' : FoxMilnor.flatCoord 2 y = v := by rw [← hΦ, hy, Φ.right_inv hv]
    refine ⟨r (j y), ⟨hs ▸ mem_range_self (f := r ∘ j) y, (hS y).2 ?_⟩, by rw [hy, Φ.right_inv hv]⟩
    exact FoxMilnor.flatCoord_mem_coordPlane.1 (hv'.symm ▸ hvp :)
  · let y : ↥O := ⟨(0, z), by simp [O, hz]⟩
    refine ⟨hmemT y, fun h => ?_⟩
    rw [← hΦ y, Φ.left_inv (hs ▸ mem_range_self (f := r ∘ j) y)]
    exact congrArg r (Subtype.ext (by simp [j, y, hψ]))

end FarTopology.CG
