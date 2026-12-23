/-
Admissible branes and reparametrised curves.
-/
import Canon.Homfly.FramedAnnulus.SkeinCount.AdmissibleBrane
import Canon.Lemmas.FurtherProofs.SkeinCount.BoundaryLoop
import Canon.Lemmas.FurtherProofs.SkeinCount.HolomorphicMaps
import Canon.Lemmas.SkeinCount.Shift.Film
import Canon.Lemmas.SkeinCount.Stability.Transfer

/-!
# Admissible branes and reparametrised curves

Transversality of a curve to an admissible brane and its linking number with it do not depend on the
parametrisation of the curve.

## Main results

* `SkeinCount.AdmissibleBrane.IsTransverse.comp`: transversality in another parametrisation.
* `SkeinCount.AdmissibleBrane.IsTransverse.linkingNumber_comp`: the linking number in another
  parametrisation.
-/

open Set SkeinsOnBranes
open BorderedRiemannSurface (IsBiholomorphism)
open scoped Manifold ContDiff

noncomputable section

namespace SkeinCount

variable {S T : Type} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [BorderedRiemannSurface S] [TopologicalSpace T] [ChartedSpace (EuclideanHalfSpace 2) T]
  [BorderedRiemannSurface T] {e : S ≃ₘ^∞⟮𝓡∂ 2, 𝓡∂ 2⟯ T}

/-- A biholomorphism takes a curve that runs along the boundary with the surface on its left to
another such curve. -/
theorem boundarySpeed_comp_pos (he : IsBiholomorphism e) {γ : ℝ → S}
    (hγ : ContMDiff 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ) {t : ℝ} (ht : γ t ∈ (𝓡∂ 2).boundary S)
    (h : 0 < BorderedRiemannSurface.boundarySpeed γ univ t) :
    0 < BorderedRiemannSurface.boundarySpeed (e ∘ γ) univ t := by
  obtain ⟨c, hc, h1⟩ := exists_surfaceDeriv_single_one he ht
  have hγ' := hγ.mdifferentiable (by simp) t
  have he' := e.mdifferentiable (by simp) (γ t)
  have h2 := mfderiv_eq_boundarySpeed_smul (he'.comp t hγ')
    ((BorderedRiemannSurface.apply_mem_boundary_iff e _).2 ht)
  rw [mfderiv_comp t he' hγ'] at h2
  have h3 : BorderedRiemannSurface.boundarySpeed γ univ t • EuclideanSpace.single 1 c =
      BorderedRiemannSurface.boundarySpeed (e ∘ γ) univ t •
        EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    refine Eq.trans ?_ h2
    rw [← h1, ← map_smul]
    exact congrArg (surfaceDeriv e (γ t)) (mfderiv_eq_boundarySpeed_smul hγ' ht).symm
  refine (mul_pos h hc).trans_eq ?_
  simpa using congrArg (fun v : EuclideanSpace ℝ (Fin 2) => v 1) h3

namespace AdmissibleBrane

variable [CompactSpace S] [CompactSpace T]
  {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {J : ∀ x : X, TangentSpace 𝓘(ℝ, E) x →L[ℝ] TangentSpace 𝓘(ℝ, E) x}
  {i : M → X} {o : Manifold.Orientation IM M} {ξ : ∀ m : M, TangentSpace IM m}
  {B : AdmissibleBrane J i o ξ} {u : T → X}

omit [CompactSpace S] [CompactSpace T] [FiniteDimensional ℝ E] [IsManifold 𝓘(ℝ, E) ∞ X] in
/-- Along the boundary a biholomorphism multiplies the derivatives of a map by positive numbers. -/
theorem exists_curveDeriv_comp (he : IsBiholomorphism e) {p : S} (hp : p ∈ (𝓡∂ 2).boundary S) :
    ∃ c : ℝ, 0 < c ∧ ∀ k : Fin 2, curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single k 1) =
      c • curveDeriv (E := E) u (e p) (EuclideanSpace.single k 1) := by
  obtain ⟨c, hc, h6⟩ := exists_surfaceDeriv_single_one he hp
  have ht : turn (EuclideanSpace.single 1 1) = EuclideanSpace.single 0 1 := by simp [turn]
  have hc1 : (EuclideanSpace.single 1 c : EuclideanSpace ℝ (Fin 2)) =
      c • EuclideanSpace.single 1 1 := by
    ext k
    fin_cases k <;> simp
  refine ⟨c, hc, fun k => ?_⟩
  fin_cases k
  · change curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single 0 1) =
      c • curveDeriv (E := E) u (e p) (EuclideanSpace.single 0 1)
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, ← ht, surfaceDeriv_turn he, h6, hc1,
      map_smul, map_smul]
  · change curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single 1 1) =
      c • curveDeriv (E := E) u (e p) (EuclideanSpace.single 1 1)
    rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, h6, hc1, map_smul]

/-- Transversality does not depend on the parametrisation. -/
theorem IsTransverse.comp (h : B.IsTransverse u) (he : IsBiholomorphism e) :
    B.IsTransverse (u ∘ e) := by
  obtain ⟨hu, h1, h2, h3⟩ := h
  refine ⟨hu.comp e.contMDiff, fun (p : S) hp => h1
    ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp), fun (p : S) hp => ?_,
    fun (p : S) hp => ?_⟩
  · obtain ⟨h4, h5⟩ := h2 (e p) ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    obtain ⟨c, hc, h6⟩ := exists_curveDeriv_comp (E := E) (u := u) he hp
    have h7 := h6 1
    have h8 := h6 0
    refine ⟨?_, fun m hm => ⟨?_, (h5 m hm).2⟩⟩
    · have h9 : (B.form.toFun (u (e p)) : E [⋀^Fin 2]→L[ℝ] ℝ)
          ![curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single 1 1),
            curveDeriv (E := E) (u ∘ e) p (EuclideanSpace.single 0 1)] =
          c * (c * (B.form.toFun (u (e p)) : E [⋀^Fin 2]→L[ℝ] ℝ)
            ![curveDeriv (E := E) u (e p) (EuclideanSpace.single 1 1),
              curveDeriv (E := E) u (e p) (EuclideanSpace.single 0 1)]) := by
        have h10 := (B.form.toFun (u (e p)) : E [⋀^Fin 2]→L[ℝ] ℝ).map_smul_univ (fun _ => c)
          ![curveDeriv (E := E) u (e p) (EuclideanSpace.single 1 1),
            curveDeriv (E := E) u (e p) (EuclideanSpace.single 0 1)]
        rw [Fin.prod_univ_two, smul_eq_mul, mul_assoc] at h10
        rw [h7, h8, ← h10]
        congr 1
        ext k
        fin_cases k <;> rfl
      exact (mul_pos hc (mul_pos hc h4)).trans_eq h9.symm
    · have h9 := (h5 m hm).1
      rw [LinearIndependent.pair_iff] at h9 ⊢
      intro a b hab
      have h10 : (a * c) • curveDeriv (E := E) u (e p) (EuclideanSpace.single 1 1) +
          b • (show E from mfderiv IM 𝓘(ℝ, E) (B.brane.map ()) m (B.brane.vectorField () m)) =
            0 := by
        rw [mul_smul, ← h7]
        exact hab
      exact ⟨(mul_eq_zero.1 (h9 _ _ h10).1).resolve_right hc.ne', (h9 _ _ h10).2⟩
  · obtain ⟨h4, h5⟩ := h3 (e p) ((BorderedRiemannSurface.apply_mem_interior_iff e p).2 hp)
    refine ⟨h4, fun w hw y => ?_⟩
    obtain ⟨⟨a, b⟩, hab⟩ := h5 w hw y
    refine ⟨(surfaceDeriv e.symm (e p) a, b), Eq.trans ?_ hab⟩
    have h6 : surfaceDeriv e p (surfaceDeriv e.symm (e p) a) = a := by
      have h := DFunLike.congr_fun (surfaceDeriv_symm_comp e.symm (e p)) a
      rwa [e.symm_apply_apply] at h
    have h7 : curveDeriv (E := E) (u ∘ e) p (surfaceDeriv e.symm (e p) a) =
        curveDeriv (E := E) u (e p) a := by
      rw [curveDeriv_comp, ContinuousLinearMap.comp_apply, h6]
    exact (Manifold.sumDeriv_apply ..).trans ((congrArg (· + _) h7).trans
      (Manifold.sumDeriv_apply ..).symm)

/-- A closed curve in another parametrisation has the same intersection numbers with the film. -/
theorem isBoundaryNumber_comp (he : IsBiholomorphism e) (hu : ContMDiff (𝓡∂ 2) 𝓘(ℝ, E) ∞ u)
    {N : ConnectedComponents M →₀ ℤ} (h : B.film.IsBoundaryNumber () (nodalMap u hu) N) :
    B.film.IsBoundaryNumber () (nodalMap (u ∘ e) (hu.comp e.contMDiff)) N := by
  obtain ⟨n, c, g, h1, h2, h3, h4⟩ := h
  refine ⟨n, fun k t => e.symm (c k t), g, fun k => ⟨e.symm.contMDiff.comp (h1 k).1, fun θ =>
    ⟨congrArg e.symm ((h1 k).2 θ).1, (BorderedRiemannSurface.apply_mem_boundary_iff e.symm _).2
      ((h1 k).2 θ).2.1, ?_⟩⟩, fun (p : S) hp => ?_, fun k => ⟨(h3 k).1, (h3 k).2.1, fun θ =>
      ⟨((h3 k).2.2 θ).1.trans (congrArg u (e.apply_symm_apply _).symm), ((h3 k).2.2 θ).2⟩⟩, h4⟩
  · exact boundarySpeed_comp_pos he.symm (h1 k).1 ((h1 k).2 θ).2.1 ((h1 k).2 θ).2.2
  · obtain ⟨q, hq, hu'⟩ := h2 (e p) ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp)
    refine ⟨q, ⟨hq.1, ?_⟩, fun q' hq' => hu' q' ⟨hq'.1, ?_⟩⟩
    · exact (congrArg e.symm hq.2).trans (e.symm_apply_apply p)
    · exact (e.apply_symm_apply _).symm.trans (congrArg e hq'.2)

/-- The linking number of a transverse curve that is holomorphic along its boundary does not depend on
the parametrisation. -/
theorem IsTransverse.linkingNumber_comp [T2Space X] (h : B.IsTransverse u)
    (hJ : IsAlmostComplexStructure J) (he : IsBiholomorphism e) (hol : ∀ p ∈ (𝓡∂ 2).boundary T,
      curveDeriv (E := E) u p (EuclideanSpace.single 0 1) =
        J (u p) (curveDeriv (E := E) u p (EuclideanSpace.single 1 1))) :
    B.linkingNumber hJ (u ∘ e) = B.linkingNumber hJ u := by
  classical
  have he' : (u ∘ e) ∘ e.symm = u := funext fun q => congrArg u (e.apply_symm_apply q)
  obtain ⟨hue, ht'⟩ := h.comp he
  obtain ⟨hu, ht⟩ := h
  have hol' : (nodalMap (u ∘ e) hue).IsHolomorphicOn J ((𝓡∂ 2).boundary S) := fun p hp => by
    obtain ⟨c, -, h6⟩ := exists_curveDeriv_comp (E := E) (u := u) he hp
    refine (h6 0).trans ((congrArg (c • ·) (hol _
      ((BorderedRiemannSurface.apply_mem_boundary_iff e p).2 hp))).trans ?_)
    exact ((J (u (e p))).map_smul c _).symm.trans (congrArg (J (u (e p))) (h6 1).symm)
  have h1 : B.film.IsBoundaryNumber () (nodalMap (u ∘ e) hue) =
      B.film.IsBoundaryNumber () (nodalMap u hu) := by
    refine funext fun N => propext ⟨fun h => ?_, isBoundaryNumber_comp he hu⟩
    have h2 := isBoundaryNumber_comp he.symm hue h
    simpa only [he'] using h2
  rw [linkingNumber, linkingNumber, dif_pos hue, dif_pos hu]
  refine congrArg Finsupp.degree (congrArg₂ (· + ·)
    (((ht'.leavesChain B.isCompatible hol').shiftNumber_eq _).trans
      (Eq.trans ?_ ((ht.leavesChain B.isCompatible hol).shiftNumber_eq _).symm)) (by simp only [h1]))
  let f (q : T × B.brane.Chain) : ConnectedComponents M →₀ ℤ :=
    if q.1 ∈ (𝓡∂ 2).interior T then Finsupp.single (B.film.chainComponent q.2)
      (B.brane.chainWeight q.2 * Manifold.intersectionSign (BorderedRiemannSurface.orientation T)
        B.brane.chainOrientation B.brane.ambientOrientation u (B.brane.chainMap ()) q.1 q.2)
    else 0
  have h2 : ∑ᶠ q : S × B.brane.Chain, f (e q.1, q.2) = ∑ᶠ q, f q :=
    finsum_comp_equiv (e.toEquiv.prodCongr (Equiv.refl B.brane.Chain))
  refine Eq.trans (finsum_congr fun (q : S × B.brane.Chain) => ?_) h2
  refine if_congr (BorderedRiemannSurface.apply_mem_interior_iff e q.1).symm ?_ rfl
  exact congrArg (fun k => Finsupp.single (B.film.chainComponent q.2)
    (B.brane.chainWeight q.2 * k)) (Manifold.intersectionSign_comp_of_preservesAt
      (e.mdifferentiable (by simp) _) (hu.mdifferentiable (by simp) _)
      (preserves_orientation he _))

end AdmissibleBrane

end SkeinCount
