/-
Stated tangles and stated skein algebras under diffeomorphisms of surfaces.
-/
import Canon.Lemmas.Links5.Proofs.StatedTangle.Algebra
import Canon.Other.Proofs.Lemmas.Skein.Stated.SkeinMap
import Canon.Published5.StatedSkeinMap

/-!
# Stated tangles under diffeomorphisms of surfaces

An orientation-preserving diffeomorphism of surfaces carries stated tangles to stated tangles,
those given by bands and those given by framed curves. So it acts on both kinds of isotopy classes
and on both kinds of stated skein algebras, and the two actions agree.

## Main results

* `Links5.isMarkedEmbedding_diffeomorph`: such a diffeomorphism is an embedding of surfaces that
  are marked along their whole boundary.
* `Links5.Thickens.map`: images of thickenings are thickenings.
* `Links5.tangleClassEquiv_image`: the actions on isotopy classes agree.
* `Links5.statedSkeinEquiv_image`: the actions on stated skein algebras agree.
* `Links5.statedSkeinEquiv_statedSkeinMap`: so the map of stated skein algebras induced by the
  diffeomorphism as an embedding is the one induced by it as a diffeomorphism.
-/

noncomputable section

open Set Function Skein
open Canon (curveVelocity)
open Canon.Skein (FramedPoint SameBoundaryEdge arcVelocity thickMap thickeningModel)
open scoped Manifold ContDiff

namespace Links5

/-- Injective linear maps keep vectors beside one another. -/
theorem IsBeside.map {u v w u' v' w' : EuclideanSpace ℝ (Fin 2) × ℝ} (h : IsBeside u v w)
    {L : EuclideanSpace ℝ (Fin 2) × ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) × ℝ} (hL : Injective L)
    (hu : u' = L u) (hv : v' = L v) (hw : w' = L w) : IsBeside u' v' w' := fun θ hθ => by
  subst hu hv hw
  rw [show ![L u, (1 - θ) • L v + θ • L w] = L.toLinearMap ∘ ![u, (1 - θ) • v + θ • w] from
    funext fun i => by fin_cases i <;> simp]
  exact (L.toLinearMap.linearIndependent_iff_of_injOn hL.injOn).2 (h θ hθ)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  {F' : Type*} [TopologicalSpace F'] [ChartedSpace (EuclideanHalfSpace 2) F']
  {ψ : F ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ F'}

/-- The velocity of the image of a curve. -/
theorem curveVelocity_thickMap {γ : ℝ → F × ℝ} {t : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ) thickeningModel γ t) :
    curveVelocity thickeningModel (thickMap ψ ∘ γ) t =
      mfderiv thickeningModel thickeningModel (thickMap ψ) (γ t)
        (curveVelocity thickeningModel γ t) :=
  DFunLike.congr_fun (mfderiv_comp t
    ((Canon.Skein.contMDiff_thickMap ψ).mdifferentiableAt (by simp)) hγ) (1 : ℝ)

variable [IsManifold (𝓡∂ 2) ∞ F] [IsManifold (𝓡∂ 2) ∞ F']
  {o : Manifold.Orientation (𝓡∂ 2) F} {o' : Manifold.Orientation (𝓡∂ 2) F'}

/-- An orientation-preserving diffeomorphism is an embedding of surfaces that are marked along
their whole boundary. -/
theorem isMarkedEmbedding_diffeomorph (h : o.Preserves o' ψ) :
    IsMarkedEmbedding o o' ((𝓡∂ 2).boundary F) ((𝓡∂ 2).boundary F') ψ := by
  have hb : ∀ x ∈ (𝓡∂ 2).boundary F, ψ x ∈ (𝓡∂ 2).boundary F' := fun x hx =>
    (Canon.Skein.isBoundaryPoint_diffeomorph ψ x).2 hx
  refine ⟨ψ.contMDiff, ψ.injective, h, hb, hb, fun x hx y hy e => ?_⟩
  have hs : SameBoundaryEdge (ψ x) (ψ y) := by
    show ψ y ∈ connectedComponentIn _ (ψ x)
    rw [e]
    exact mem_connectedComponentIn ((Canon.Skein.isBoundaryPoint_diffeomorph ψ y).2 hy)
  have hs' := hs.map ψ.symm
  rw [ψ.symm_apply_apply, ψ.symm_apply_apply] at hs'
  exact connectedComponentIn_eq hs'

/-- Images of thickenings are thickenings. -/
theorem Thickens.map (h : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary F) ((𝓡∂ 2).boundary F') ψ)
    {α : Canon.Skein.StatedTangle F} {T : StatedSurfaceTangle (𝓡∂ 2) F} (hT : Thickens α T) :
    Thickens (α.map ψ) (T.mapEmbedding h) := by
  obtain ⟨c, a, hp, hal, e⟩ := hT
  have hb := α.isTangleBand
  have hinj := Canon.Skein.injective_mfderiv_thickMap ψ
  refine ⟨fun i => thickMap ψ ∘ c i, fun j => thickMap ψ ∘ a j, h.isTangleParam hp,
    ⟨fun i t => congrArg (thickMap ψ) (hal.loop_core i t),
      fun j t ht => congrArg (thickMap ψ) (hal.arc_core j t ht), fun i t => ?_,
      fun j t ht => ?_⟩, StatedTangle.mapEmbedding_eq_of_eq h e⟩
  · have hc : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => c i (t, s)) 0 :=
      ((hp.1.1.1 i).comp (f := fun s : ℝ => (t, s))
        (contDiff_const.prodMk contDiff_id).contMDiff).mdifferentiableAt (by simp)
    have hl : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun u => (α.loop i u).proj) t :=
      ((Bundle.contMDiff_proj _).comp (hb.loops.smooth i)).mdifferentiableAt (n := ∞) (by simp)
    refine (hal.loop_side i t).map (hinj (α.loop i t).proj) (curveVelocity_thickMap hl) rfl ?_
    rw [← hal.loop_core i t]
    exact curveVelocity_thickMap hc
  · have hc : MDifferentiableAt 𝓘(ℝ) thickeningModel (fun s => a j (t, s)) 0 :=
      (((hp.1.2.1 j).comp (f := fun s : ℝ => (t, s)) (s := Icc (-1) 1)
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun s hs => ⟨ht, hs⟩).contMDiffAt
          (Icc_mem_nhds (by norm_num) one_pos)).mdifferentiableAt (by simp)
    have hl : MDifferentiableWithinAt 𝓘(ℝ) thickeningModel (fun u => (α.arc j u).proj)
        (Icc 0 1) t :=
      ((Bundle.contMDiff_proj _).comp_contMDiffOn (hb.smooth j)).mdifferentiableOn (n := ∞)
        (by simp) t ht
    refine (hal.arc_side j t ht).map (hinj (α.arc j t).proj)
      (Canon.Skein.arcVelocity_thickMap ψ hl ht) rfl ?_
    rw [← hal.arc_core j t ht]
    exact curveVelocity_thickMap hc

variable [T2Space F] [T2Space F']

/-- **The actions on the isotopy classes of stated tangles agree.** -/
theorem tangleClassEquiv_image
    (h : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary F) ((𝓡∂ 2).boundary F') ψ)
    (T : StatedSurfaceTangle (𝓡∂ 2) F) :
    tangleClassEquiv o' (Quot.mk _ (T.mapEmbedding h)) =
      Canon.Skein.TangleClass.mapHom ψ (tangleClassEquiv o (Quot.mk _ T)) := by
  obtain ⟨α, T', hT', hi⟩ := exists_thickens_isotopicB T
  have hi' : (T.mapEmbedding h).IsotopicB (T'.mapEmbedding h) := hi.mapEmbedding h
  rw [Quot.sound hi, Quot.sound hi', tangleClassEquiv_mk o hT', tangleClassEquiv_mk o' (hT'.map h)]
  rfl

/-- **The actions on the stated skein algebras agree.** -/
theorem statedSkeinEquiv_image {R : Type*} [CommRing R] {r : Rˣ}
    (h : IsMarkedEmbedding o o' ((𝓡∂ 2).boundary F) ((𝓡∂ 2).boundary F') ψ)
    (hψ : Canon.IsOrientationPreserving o.toOther o'.toOther ψ) (hr : HasSameRelations o r)
    (hr' : HasSameRelations o' r) {f : StatedSkein o R r →ₗ[R] StatedSkein o' R r}
    (hf : ∀ T, f (.mk o R r T) = .mk o' R r (T.mapEmbedding h)) (x : StatedSkein o R r) :
    statedSkeinEquiv hr' (f x) =
      Canon.Skein.StatedSkeinAlgebra.mapHom hψ r (statedSkeinEquiv hr x) := by
  induction x using StatedSkein.induction_on with
  | hmk T =>
    obtain ⟨α, T', hT', hi⟩ := exists_thickens_isotopicB T
    rw [StatedSkein.mk_eq_of_isotopic hi, hf, statedSkeinEquiv_mk hr hT',
      statedSkeinEquiv_mk hr' (hT'.map h), Canon.Skein.StatedSkeinAlgebra.mapHom_mk]
  | hzero => simp
  | hadd x y hx hy => simp only [map_add, hx, hy]
  | hsmul c x hx => simp only [map_smul, hx]

/-- **The induced maps of stated skein algebras agree.** The linear map that an
orientation-preserving diffeomorphism induces as an embedding of surfaces is the isomorphism of
stated skein algebras that it induces as a diffeomorphism. -/
theorem statedSkeinEquiv_statedSkeinMap [SecondCountableTopology F] [SecondCountableTopology F']
    {R : Type*} [CommRing R] {r : Rˣ} (h : Published5.IsEdgeEmbedding o o' ψ)
    (hψ : Canon.IsOrientationPreserving o.toOther o'.toOther ψ) (hr : HasSameRelations o r)
    (hr' : HasSameRelations o' r) (x : StatedSkein o R r) :
    statedSkeinEquiv hr' (Published5.statedSkeinMap h R r x) =
      Canon.Skein.StatedSkeinAlgebra.mapHom hψ r (statedSkeinEquiv hr x) :=
  statedSkeinEquiv_image (isMarkedEmbedding_diffeomorph h.2.2.1) hψ hr hr'
    (fun T => Published5.statedSkeinMap_mk h R r (Published5.isOrderedImage_mapEmbedding _ T)) x

end Links5
