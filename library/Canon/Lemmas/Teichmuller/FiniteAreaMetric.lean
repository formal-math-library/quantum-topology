/-
The complete hyperbolic metrics of finite area on a surface are its coverings by the upper
half-plane.
-/
import Canon.Lemmas.Hyperbolic.Rigidity.DevelopingCoverComplete
import Canon.Lemmas.Hyperbolic.Rigidity.LocalIsometryCover
import Canon.Lemmas.Teichmuller.HyperbolicArea
import Canon.Lemmas.Teichmuller.HyperbolicDeck
import Canon.Lemmas.Teichmuller.LocalIsometry
import Canon.Lemmas.Teichmuller.SmoothStructure

/-!
# Hyperbolic metrics of finite area and their coverings

A hyperbolic metric of finite area on a surface is given by its covering by the upper half-plane.
This file compares these coverings with the complete Riemannian metrics of curvature `-1` and finite
area.

* `Teichmuller.isFiniteAreaUniformization_iff_exists_metric`: a local diffeomorphism from the upper
  half-plane is such a covering if and only if it pulls such a metric back to the hyperbolic metric.
* `Teichmuller.exists_isFiniteAreaUniformization_forall_iff`: every such metric has such a covering,
  unique up to an isometry of the upper half-plane.
* `Teichmuller.isFiniteAreaUniformization_iff_exists_surface`: a topological space with such a
  covering is a smooth surface with such a metric.
-/

open UpperHalfPlane Filter
open scoped Manifold ContDiff Topology MatrixGroups

noncomputable section

namespace Teichmuller

open Hyperbolic

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) S]
  [IsManifold (𝓡 2) ∞ S]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
    (fun x : S => TangentSpace (𝓡 2) x)} {p : ℍ → S}

/-- A developing cover in the coordinates of the hyperboloid is a local diffeomorphism on the upper
half-plane. -/
theorem isLocalDiffeomorph_of_isDevelopingCover
    (hp : IsDevelopingCover isModel_coordFun g (p ∘ planeCoord.symm)) :
    IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p := fun z => by
  have h := (planeCoord.isLocalDiffeomorph z).comp (K := 𝓡 2) (P := S)
    (hg := hp.isLocalDiffeomorph (planeCoord z))
  rwa [show (p ∘ planeCoord.symm) ∘ planeCoord = p from
    funext fun z => congrArg p (planeCoord.symm_apply_apply z)] at h

/-- **A developing cover of finite area** is the covering of an orientable surface by the upper
half-plane that carries its metric. -/
theorem isFiniteAreaUniformization_of_isDevelopingCover [T2Space S]
    (hS : Manifold.IsOrientableB (𝓡 2) S) (hv : Riemannian.volume g < ⊤)
    (hp : IsDevelopingCover isModel_coordFun g (p ∘ planeCoord.symm)) :
    IsFiniteAreaUniformization p := by
  have hl := isLocalDiffeomorph_of_isDevelopingCover hp
  have hs : Function.Surjective p := fun x => by
    obtain ⟨v, hv⟩ := hp.surjective x
    exact ⟨planeCoord.symm v, hv⟩
  have hpc : ∀ z : ℍ, (p ∘ planeCoord.symm) (coordFun z) = p z := fun z =>
    congrArg p (planeCoord.symm_apply_apply z)
  refine ⟨exists_isUniformization_of_deck hS hl hs fun z w h => ?_,
    (volume_lt_top_iff_exists_hyperbolicArea hl.isLocalHomeomorph hs hl.contMDiff
      ((inner_mfderiv_eq_iff_metric hl.contMDiff).2 hp.metric_eq)).1 hv⟩
  obtain ⟨γ, hγ, hγp⟩ := hp.exists_deck z w (by rwa [hpc, hpc])
  exact ⟨γ, hγ, fun u => by rw [← hpc, hγp, hpc]⟩

/-- A local diffeomorphism that presents a surface as the quotient of the upper half-plane by a
discrete group is a developing cover for some metric. -/
theorem exists_isDevelopingCover_of_isUniformization {Δ : Subgroup SL(2, ℝ)}
    (hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) (hp : IsUniformization Δ p) :
    ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
      (fun x : S => TangentSpace (𝓡 2) x),
      IsDevelopingCover isModel_coordFun g (p ∘ planeCoord.symm) := by
  obtain ⟨-, hq, hloc, hfib⟩ := hp
  have hpc : ∀ z : ℍ, (p ∘ planeCoord.symm) (coordFun z) = p z := fun z =>
    congrArg p (planeCoord.symm_apply_apply z)
  refine exists_isDevelopingCover_of_deck isModel_coordFun (fun v =>
    (planeCoord.symm.isLocalDiffeomorph v).comp (K := 𝓡 2) (P := S) (hg := hl _))
    ((isCoveringMap_of_orbits Δ p hq hloc hfib).comp_homeomorph planeCoord.symm.toHomeomorph)
    (hq.surjective.comp planeCoord.symm.surjective) fun z w h => ?_
  rw [hpc, hpc] at h
  obtain ⟨A, hA, hAz⟩ := (hfib z w).1 h
  exact ⟨IsometryEquiv.constSMul A, hAz, fun x => by
    rw [hpc, hpc]
    exact ((hfib x (A • x)).2 ⟨A, hA, rfl⟩).symm⟩

/-- **The complete hyperbolic metrics of finite area.**  A local diffeomorphism `p` from the upper
half-plane to a connected orientable surface is a uniformisation of finite area if and only if the
surface has a complete Riemannian metric of curvature `-1` and finite area that `p` pulls back to
the hyperbolic metric `(dx² + dy²) / y²`. -/
theorem isFiniteAreaUniformization_iff_exists_metric [T2Space S] [ConnectedSpace S]
    (hS : Manifold.IsOrientableB (𝓡 2) S) (hl : IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p) :
    IsFiniteAreaUniformization p ↔
      ∃ g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
          (fun x : S => TangentSpace (𝓡 2) x),
        Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) ∧
        Riemannian.volume g < ⊤ ∧ ∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2 := by
  constructor
  · rintro ⟨⟨Δ, hp⟩, hD⟩
    obtain ⟨g, hg⟩ := exists_isDevelopingCover_of_isUniformization hl hp
    have hm := (inner_mfderiv_eq_iff_metric hl.contMDiff).2 hg.metric_eq
    exact ⟨g, hg.isComplete, hg.hasConstantCurvature, (volume_lt_top_iff_exists_hyperbolicArea
      hl.isLocalHomeomorph hp.2.1.surjective hl.contMDiff hm).2 hD, hm⟩
  · rintro ⟨g, hgc, hg, hv, hm⟩
    obtain ⟨Ψ, hΨ⟩ := exists_isDevelopingCover isModel_coordFun g hgc hg
    exact isFiniteAreaUniformization_of_isDevelopingCover hS hv (hΨ.of_metric_eq
      (contMDiff_comp_planeCoord_symm.2 hl.contMDiff)
      ((inner_mfderiv_eq_iff_metric hl.contMDiff).1 hm))

/-- **Every complete hyperbolic metric of finite area** on a connected orientable surface is carried
by a uniformisation, and the maps from the upper half-plane that pull it back to the hyperbolic
metric are exactly this map after the isometries of the upper half-plane. -/
theorem exists_isFiniteAreaUniformization_forall_iff [T2Space S] [ConnectedSpace S]
    (hS : Manifold.IsOrientableB (𝓡 2) S) (hgc : Riemannian.IsComplete g)
    (hg : Riemannian.HasConstantCurvature g (-1)) (hv : Riemannian.volume g < ⊤) :
    ∃ p : ℍ → S, IsFiniteAreaUniformization p ∧ ∀ q : ℍ → S,
      (ContMDiff 𝓘(ℝ, ℂ) (𝓡 2) ∞ q ∧ ∀ (z : ℍ) (u : ℂ),
        g.inner (q z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q z u) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) q z u) =
          ‖u‖ ^ 2 / z.im ^ 2) ↔ ∃ γ : ℍ ≃ᵢ ℍ, q = p ∘ γ := by
  obtain ⟨Φ, hΦ⟩ := exists_isDevelopingCover isModel_coordFun g hgc hg
  have hΦp : (Φ ∘ planeCoord) ∘ planeCoord.symm = Φ := funext fun v =>
    congrArg Φ (planeCoord.apply_symm_apply v)
  refine ⟨Φ ∘ planeCoord, isFiniteAreaUniformization_of_isDevelopingCover hS hv (by rwa [hΦp]),
    fun q => ⟨fun ⟨hq, hm⟩ => ?_, ?_⟩⟩
  · obtain ⟨γ, hγ⟩ := hΦ.exists_isometryEquiv_comp_eq (contMDiff_comp_planeCoord_symm.2 hq)
      ((inner_mfderiv_eq_iff_metric hq).1 hm)
    exact ⟨γ, funext fun z => (congrArg q (planeCoord.symm_apply_apply z)).symm.trans (hγ z)⟩
  · rintro ⟨γ, rfl⟩
    have h : IsDevelopingCover isModel_coordFun g (((Φ ∘ planeCoord) ∘ γ) ∘ planeCoord.symm) :=
      hΦ.of_isometryEquiv (γ := γ) fun z =>
        congrArg (fun w => Φ (planeCoord (γ w))) (planeCoord.symm_apply_apply z)
    have hq := contMDiff_comp_planeCoord_symm.1 h.contMDiff
    exact ⟨hq, (inner_mfderiv_eq_iff_metric hq).2 h.metric_eq⟩

/-- **The coverings of finite area of a topological space.**  A map from the upper half-plane to a
topological space is a uniformisation of finite area if and only if the space is a connected
orientable smooth surface with a complete Riemannian metric of curvature `-1` and finite area that
the map, a local diffeomorphism, pulls back to the hyperbolic metric. -/
theorem isFiniteAreaUniformization_iff_exists_surface {S : Type*} [TopologicalSpace S]
    {p : ℍ → S} :
    IsFiniteAreaUniformization p ↔ T2Space S ∧ ConnectedSpace S ∧
      ∃ (_ : ChartedSpace (EuclideanSpace ℝ (Fin 2)) S) (_ : IsManifold (𝓡 2) ∞ S)
        (g : Bundle.ContMDiffRiemannianMetric (𝓡 2) ∞ (EuclideanSpace ℝ (Fin 2))
          (fun x : S => TangentSpace (𝓡 2) x)),
        Manifold.IsOrientableB (𝓡 2) S ∧ IsLocalDiffeomorph 𝓘(ℝ, ℂ) (𝓡 2) ∞ p ∧
        Riemannian.IsComplete g ∧ Riemannian.HasConstantCurvature g (-1) ∧
        Riemannian.volume g < ⊤ ∧ ∀ (z : ℍ) (u : ℂ), g.inner (p z) (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u)
          (mfderiv 𝓘(ℝ, ℂ) (𝓡 2) p z u) = ‖u‖ ^ 2 / z.im ^ 2 := by
  constructor
  · intro h
    obtain ⟨Δ, hp⟩ := h.1
    have := hp.t2Space
    have : ConnectedSpace S := hp.2.1.surjective.connectedSpace hp.2.1.continuous
    obtain ⟨_, _, hl, hS⟩ := hp.exists_isLocalDiffeomorph
    obtain ⟨g, hg⟩ := (isFiniteAreaUniformization_iff_exists_metric hS hl).1 h
    exact ⟨inferInstance, inferInstance, _, _, g, hS, hl, hg⟩
  · rintro ⟨_, _, _, _, g, hS, hl, hg⟩
    exact (isFiniteAreaUniformization_iff_exists_metric hS hl).2 ⟨g, hg⟩

end Teichmuller
