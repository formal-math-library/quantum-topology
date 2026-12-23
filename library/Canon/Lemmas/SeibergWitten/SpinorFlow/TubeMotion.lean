/-
The flow of the second field of a frame translates linear tubes.
-/
import Canon.Lemmas.EmbeddedContact.Index.IntersectionFrame
import Canon.Lemmas.SeibergWitten.VortexSurface.TubeFlow
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Translations of linear tubes

## Main results

* `SeibergWitten.SpinorFlow.exists_tubeMotion`: a motion that translates all linear tubes.
* `SeibergWitten.SpinorFlow.hasRelativeIntersection_of_eq`: relative intersection numbers depend on
  the trivialisation over the orbits alone.
-/

open EmbeddedContact Filter Manifold Manifold3 Set Topology
open InstantonFloer.Closed (OrientedFrame)
open SeibergWitten.VortexLine (LinearTube)
open scoped ContDiff Manifold

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [CompactSpace Y] [T2Space Y] {o : Manifold.Orientation (𝓡 3) Y}

/-- **A motion that translates all linear tubes.** -/
theorem exists_tubeMotion {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) :
    ∃ P : ℝ → Y → Y, IsMotion P (e 1) ∧ ∀ (T : LinearTube e) (t : ℝ) (z : ℂ) (ε : ℝ),
      ‖z‖ + |ε| < T.radius → P ε (T (t, z)) = T (t, z + ε) := by
  obtain ⟨P, hP, hP0, hPc, -, -, -, hPu⟩ := Manifold.exists_contMDiff_flow
    (contMDiffOn_univ.1 (he.contMDiffOn 1)) (K := univ) isCompact_univ
    (fun _ _ => BoundarylessManifold.isInteriorPoint) fun x hx => absurd (mem_univ x) hx
  refine ⟨P, ⟨hP, hP0, fun x => ?_⟩, fun T t z ε hε => ?_⟩
  · have h1 : HasMFDerivAt 𝓘(ℝ, ℝ) (𝓡 3) (fun t => P t x) 0 ((ContinuousLinearMap.id ℝ ℝ).smulRight
      (show EuclideanSpace ℝ (Fin 3) from e 1 (P 0 x))) := hPc x 0
    rwa [hP0] at h1
  · set δ := T.radius - ‖z‖
    have hδ : 0 < δ := (abs_nonneg ε).trans_lt (lt_sub_iff_add_lt'.2 hε)
    have h1 : IsMIntegralCurveOn (fun κ : ℝ => T (t, z + κ)) (e 1) (Ioo (-δ) δ) := fun κ hκ => by
      have h2 : ‖((t, z + κ) : ℝ × ℂ).2‖ < T.radius := by
        refine (norm_add_le _ _).trans_lt ?_
        rw [Complex.norm_real, Real.norm_eq_abs]
        exact lt_sub_iff_add_lt'.1 (abs_lt.2 hκ)
      have h3 : HasMFDerivAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) T (t, z + κ) _ :=
        ((LinearTube.contMDiffAt (p := (t, z + κ)) h2).mdifferentiableAt (by simp)).hasMFDerivAt
      have h4 : HasDerivAt (fun κ : ℝ => ((t, z + κ) : ℝ × ℂ)) (0, 1) κ :=
        (hasDerivAt_const κ t).prodMk (by simpa using (hasDerivAt_id κ).ofReal_comp.const_add z)
      refine ((HasMFDerivAt.comp κ h3 h4.hasFDerivAt.hasMFDerivAt).congr_mfderiv
        (ContinuousLinearMap.ext_ring ?_)).hasMFDerivWithinAt
      refine Eq.trans (congrArg (Ends.modelDeriv T (t, z + κ)) (one_smul ℝ _)) ?_
      exact (T.mfderiv_one (t, z + κ) h2).trans (one_smul ℝ _).symm
    have h2 := hPu _ (-δ) δ ⟨neg_lt_zero.2 hδ, hδ⟩ h1 ε (abs_lt.1 (lt_sub_iff_add_lt'.2 hε))
    simpa using h2.symm

variable {α : (y : Y) → TangentSpace (𝓡 3) y [⋀^Fin 1]→L[ℝ] ℝ}
  {J : (y : Y) → TangentSpace (𝓡 3) y →L[ℝ] TangentSpace (𝓡 3) y}
  {ψ ψ' : (y : Y) → TangentSpace (𝓡 3) y} {u v : Parametrisation Y}

omit [CompactSpace Y] [T2Space Y] in
/-- A frame does not turn against itself. -/
theorem frameCoord_self (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J) {y : Y}
    (hψ : α y (fun _ => ψ y) = 0) (h0 : ψ y ≠ 0) : frameCoord α J ψ y (ψ y) = 1 := by
  obtain ⟨A, R, hA, h⟩ := exists_isComplexPlane hα hJ y
  exact (frameCoord_eq ψ y _).trans (h.planeCoord_self ((hA _).symm.trans hψ) h0)

omit [CompactSpace Y] [T2Space Y] in
/-- Whether a surface is framed depends on the trivialisation over the orbits alone. -/
theorem isFramedSurface_of_eq
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ' y⟩ : TangentBundle (𝓡 3) Y))
    (hu : IsFramedSurface α ψ u) {𝒞 : Set (Set Y)}
    (h𝒞 : ∀ C ∈ 𝒞, IsFrameOn α ψ C ∧ ∀ y ∈ C, ψ' y = ψ y)
    (hue : ∀ p ∈ u.punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, u.IsEnd α p σ C m) : IsFramedSurface α ψ' u := by
  refine ⟨hu.1, hu.2.1, hu.2.2.1, hu.2.2.2.1, fun p hp => ?_⟩
  obtain ⟨σ, C, hC, m, hm⟩ := hue p hp
  refine ⟨σ, C, m, hm, fun y hy => ?_, fun y _ => (hψ' y).continuousAt⟩
  rw [(h𝒞 C hC).2 y hy]
  exact (h𝒞 C hC).1 y hy

/-- **Relative intersection numbers** depend on the trivialisation over the orbits alone. -/
theorem hasRelativeIntersection_of_eq (hα : IsContactForm o α) (hJ : IsCompatibleStructure α J)
    {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
    (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (hψ' : ContMDiff (𝓡 3) (𝓡 3).tangent ∞ fun y => (⟨y, ψ' y⟩ : TangentBundle (𝓡 3) Y)) {q : ℤ}
    (h : HasRelativeIntersection α ψ u v q) {𝒞 : Set (Set Y)}
    (h𝒞 : ∀ C ∈ 𝒞, IsFrameOn α ψ C ∧ ∀ y ∈ C, ψ' y = ψ y)
    (hu : ∀ p ∈ u.punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, u.IsEnd α p σ C m)
    (hv : ∀ p ∈ v.punctures, ∃ σ, ∃ C ∈ 𝒞, ∃ m, v.IsEnd α p σ C m) :
    HasRelativeIntersection α ψ' u v q := by
  obtain ⟨q', hq'⟩ := exists_hasRelativeIntersection hα he hψ'
    (isFramedSurface_of_eq hψ' h.1 h𝒞 hu) (isFramedSurface_of_eq hψ' h.2.1 h𝒞 hv)
  choose! σ C hC m hm using hu
  choose! σ' C' hC' m' hm' using hv
  have h1 := h.eq_add hα hJ he hq' ⟨σ, C, m, hm, rfl, rfl⟩ ⟨σ', C', m', hm', rfl, rfl⟩ (d := 0)
    fun B hB => by
      have h2 (τ : ℤˣ) (hB : B ∈ (∑ p ∈ u.punctures with σ p = τ,
          Finsupp.single (C p) (m p)).support) : ∃ p ∈ u.punctures, C p = B := by
        obtain ⟨p, hp, hpB⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hB)
        exact ⟨p, (Finset.mem_filter.1 hp).1,
          (Finset.mem_singleton.1 (Finsupp.support_single_subset hpB)).symm⟩
      obtain ⟨p, hp, rfl⟩ : ∃ p ∈ u.punctures, C p = B :=
        (Finset.mem_union.1 (Finset.mem_inter.1 hB).1).elim (h2 1) (h2 (-1))
      obtain ⟨-, γ, T, -, hγ, hγC, -⟩ := hm p hp
      refine ⟨γ, T, 0, hγ, hγC, continuous_const, fun t => ?_, by simp⟩
      have h4 := h𝒞 _ (hC p hp)
      have h3 : γ t ∈ C p := hγC ▸ mem_range_self t
      have h5 : frameCoord α J ψ (γ t) (ψ' (γ t)) = 1 :=
        (congrArg (frameCoord α J ψ (γ t)) (h4.2 _ h3)).trans
          (frameCoord_self hα hJ (h4.1 _ h3).1 (h4.1 _ h3).2)
      exact h5.trans (by simp [h5])
  simp only [Pi.zero_apply, mul_zero, Finset.sum_const_zero, add_zero] at h1
  exact h1 ▸ hq'

end SeibergWitten.SpinorFlow
