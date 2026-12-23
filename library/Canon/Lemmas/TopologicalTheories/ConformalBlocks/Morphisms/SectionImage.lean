/-
Images of covariantly constant sections under morphisms.
-/
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Composition
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.ImagePath
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.IsotopyInvariance
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Rauch.FrameExponent
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Periods.Family
import Canon.Lemmas.FurtherNotions.Ghost.Horizontal
import Canon.Lemmas.TopologicalTheories.ConformalBlocks.Morphisms.Laws

/-!
# Images of sections

A morphism carries a covariantly constant section to the push-forwards of its values at preimages
times the scalars of the morphism.  By Rauch's formula the scalar varies along a motion by `c / 12`
times the residues of the difference of the two projective connections, so the result is
covariantly constant; it is the only image, and it does not depend on the diffeomorphism within
its class.

## Main results

* `FarTopology.ConformalBlocks.existsUnique_isSectionImage`: the image exists and is unique.
* `FarTopology.ConformalBlocks.existsUnique_isSectionImage_of_families`: the same, given smooth
  families of forms with unit periods.
-/

open Set Filter BordismB BordismB.MarkedSurface CFT LieAlgebra CategoryTheory AlgebraicTopology
open scoped Manifold ContDiff Topology

noncomputable section

namespace FarTopology.ConformalBlocks

/-- An extension of a curve has the same matrices of periods. -/
theorem IsExtension.isFrameExponent {S : MarkedSurface} {m m' : ℕ} {j : Fin m ↪ Fin m'}
    {c : PointedCurve S m} {c' : PointedCurve S m'} (h : IsExtension j c c')
    {L L' : Submodule ℤ (singularCohomologyB ℤ S.surface.carrier ℤ 1)} {Λ : ℂ}
    (hΛ : letI := c.complexStructure.chartedSpace; IsFrameExponent S.surface L L' Λ) :
    letI := c'.complexStructure.chartedSpace
    IsFrameExponent S.surface L L' Λ := by
  obtain ⟨-, hL, hL', n, R, ⟨a, b, γ, δ, η, hal, ha, hbl, hb, hloop, hη, hper⟩, hΛ⟩ := hΛ
  exact ⟨⟨c'.complexStructure, rfl⟩, hL, hL', n, R, ⟨a, b, γ, δ, η, hal, ha, hbl, hb, hloop,
    fun j => h.isHolomorphicFormOn_iff.1 (hη j), hper⟩, hΛ⟩

variable {N : ℕ} {hN : 2 ≤ N} {K : ℕ} {X Y : MarkedSurface.Labeled (LevelLabel hN K)}

/-- **Images of sections exist and are unique**: where smooth families of holomorphic forms with
unit periods exist along smooth paths. -/
theorem existsUnique_isSectionImage_of_families
    (hfam : ∀ {m : ℕ} {c : ℝ → PointedCurve Y.toMarkedSurface m}, PointedCurve.IsSmoothPath c →
      ∀ (t : ℝ) {L : Submodule ℤ (singularCohomologyB ℤ Y.toMarkedSurface.surface.carrier ℤ 1)},
      Y.toMarkedSurface.surface.IsCupLagrangian L →
      ∀ (n : ℕ) (a : Fin n → singularCohomologyB ℤ Y.toMarkedSurface.surface.carrier ℤ 1)
        (γ : Fin n → ℝ → Y.toMarkedSurface.surface.carrier), LinearIndependent ℤ a →
      Submodule.span ℤ (range a) = L →
      (∀ i, IsDualLoop Y.toMarkedSurface.surface (a i) (γ i)) →
      ∃ Ω : Fin n → ℝ → CovectorField Y.toMarkedSurface.surface.carrier,
        (∀ j, IsSmoothFormFamilyAt (Ω j) t) ∧
        (∀ j, ∀ᶠ τ in 𝓝 t,
          letI := (c τ).complexStructure.chartedSpace
          Ω j τ ∈ holomorphicForms Y.toMarkedSurface.surface.carrier) ∧
        ∀ i j, ∀ᶠ τ in 𝓝 t, pathIntegral (Ω j τ) (γ i) = if i = j then 1 else 0)
    (f : X ⟶ Y) (Φ : sectionSpace X) : ∃! Ψ, IsSectionImage f Φ Ψ := by
  obtain ⟨φ, hφ⟩ := Quot.exists_rep f.toMorphism.isotopyClass
  have hl : ∀ p : X.toMarkedSurface.points,
      labelWeight Y ⟨φ.1 p, (φ.2.apply_mem_points_iff p).2 p.2⟩ = labelWeight X p :=
    fun p => congrArg LevelLabel.weight (f.preservesLabels φ hφ p)
  set ψ : Morphism.MarkedDiffeo Y.toMarkedSurface X.toMarkedSurface := ⟨φ.1.symm, φ.2.symm⟩
  have hback : ∀ {m : ℕ} (c' : PointedCurve Y.toMarkedSurface m),
      PointedCurve.IsImage φ (c'.image ψ) c' := fun c' => (c'.isImage_image ψ).symm
  have hidx : ∀ m, (indexEquiv ψ m).symm = indexEquiv φ m := fun m => by
    ext (p | k) <;> rfl
  have hL : Y.toMarkedSurface.surface.IsCupLagrangian
      (Morphism.push f.toMorphism.isotopyClass X.toMarkedSurface.lagrangian) :=
    isCupLagrangian_push _ X.toMarkedSurface.isIntegralLagrangian
  let z := fun (m : ℕ) (c' : PointedCurve Y.toMarkedSurface m) =>
    ghostFactor (centralCharge N K / 2) f.toMorphism c'
  let Λ := fun (m : ℕ) (c' : PointedCurve Y.toMarkedSurface m) =>
    frameLogarithm c' ⟨_, hL⟩ ⟨_, Y.toMarkedSurface.isIntegralLagrangian⟩
  have hΛ := fun (m : ℕ) (c' : PointedCurve Y.toMarkedSurface m) =>
    isFrameExponent_frameLogarithm c' ⟨_, hL⟩ ⟨_, Y.toMarkedSurface.isIntegralLagrangian⟩
  have hzΛ (m c') : z m c' = Complex.exp (centralCharge N K / 2 *
      (Λ m c' - Real.pi * Complex.I / 2 * f.toMorphism.weight)) := rfl
  let Ψ : FormFamily hN (labelWeight Y) := fun m c' =>
    pushForm hN φ (labelWeight X) (labelWeight Y) hl (z m c' • Φ.1 m (c'.image ψ))
  have hmem : Ψ ∈ sectionSpace Y := by
    refine ⟨fun m c' => ?_, fun m m' j c' d' h => ?_, fun m c' hc' =>
      (isHorizontal_iff hc' Y.toMarkedSurface.isIntegralLagrangian).2 fun t V ℓ σ' hV hσ' u => ?_⟩
    · exact pushForm_mem_vacua hl (hback c') (Submodule.smul_mem _ _ (Φ.2.1 m _))
    · have hw : z m c' = z m' d' := by
        rw [hzΛ, hzΛ, show Λ m c' = Λ m' d' from (h.isFrameExponent (hΛ m c')).unique (hΛ m' d')]
      refine IsPropagation.pushForm hl fun v v' h₁ h₂ h₃ => ?_
      show z m' d' * _ = z m c' * _
      rw [hw, Φ.2.2.1 m m' j _ _ ((c'.isImage_image ψ).isExtension (d'.isImage_image ψ) h) v v'
        h₁ h₂ h₃]
    · obtain ⟨σ, hσ⟩ := exists_isNormalisedConnectionAt ((c' t).image ψ)
      have hV' := hV.image ψ
      have hΦ := hasDerivAt_of_mem_flatSections X.toMarkedSurface.isIntegralLagrangian Φ.2
        (hc'.image ψ) hV' hσ
        (pullTensor hN φ (labelWeight X) (labelWeight Y) hl u)
      -- the connection of the carried subgroup at the points of `c' t`
      set e := indexEquiv φ m
      set σ₁ : PointIndex Y.toMarkedSurface m → LaurentSeries ℂ := fun k => σ (e.symm k)
      have hσ₁ : ∀ k,
          letI := (c' t).complexStructure.chartedSpace
          IsProjectiveConnectionSeries Y.toMarkedSurface.surface
            (Morphism.push f.toMorphism.isotopyClass X.toMarkedSurface.lagrangian)
            ((c' t).point k) ((c' t).insertion.coord k) (σ₁ k) := by
        intro k
        obtain ⟨i, rfl⟩ := e.surjective k
        rw [← hφ, show σ₁ (e i) = σ i from congrArg σ (e.symm_apply_apply i)]
        exact (hback (c' t)).isProjectiveConnectionSeries i (hσ i)
      have hd : HasDerivAt (fun τ => z m (c' τ))
          (z m (c' t) * (centralCharge N K / 12 *
            ∑ k, ((σ' k - σ₁ k) * ℓ k).coeff (-1))) t := by
        simp only [hzΛ]
        have hΛ' := hasDerivAt_of_isFrameExponent (Λ := fun τ => Λ m (c' τ)) hc' hV hL
          Y.toMarkedSurface.isIntegralLagrangian (fun τ => hΛ m (c' τ))
          (fun n a γ => hfam hc' t hL n a γ) hσ₁ hσ'
        refine ((hΛ'.sub_const _).const_mul (centralCharge N K / 2)).cexp.congr_deriv ?_
        ring
      refine (hd.mul hΦ).congr_deriv ?_
      show _ = z m (c' t) * Φ.1 m ((c' t).image ψ)
        (pullTensor hN φ (labelWeight X) (labelWeight Y) hl
          (connectionOperator hN (labelWeight Y) ℓ σ' u))
      have hop : connectionOperator hN (labelWeight Y) ℓ σ' u =
          connectionOperator hN (labelWeight Y) ℓ σ₁ u +
            (centralCharge N K / 12 * ∑ k, ((σ' k - σ₁ k) * ℓ k).coeff (-1)) • u := by
        simp only [connectionOperator, LinearMap.add_apply, LinearMap.smul_apply,
          LinearMap.id_apply, sub_mul, HahnSeries.coeff_sub, Finset.sum_sub_distrib, mul_sub,
          sub_smul]
        abel
      rw [hop, map_add, map_smul, pullTensor_connectionOperator, map_add, map_smul, smul_eq_mul]
      simp only [hidx, σ₁, e, Equiv.symm_apply_apply]
      ring!
  refine ⟨⟨Ψ, hmem⟩, ?_, fun Ψ' hΨ' => Subtype.ext (funext fun m => funext fun c' => ?_)⟩
  · intro φ' hφ' m c c' hc
    have hl' : ∀ p : X.toMarkedSurface.points,
        labelWeight Y ⟨φ'.1 p, (φ'.2.apply_mem_points_iff p).2 p.2⟩ = labelWeight X p :=
      fun p => congrArg LevelLabel.weight (f.preservesLabels φ' hφ' p)
    refine (isPushforward_iff hl').2 ?_
    show pushForm hN φ _ _ hl _ = _
    rw [map_smul, map_smul, pushForm_flatSection_eq_of_isotopic
      (isotopic_of_mk_eq (hφ.trans hφ'.symm)) hl hl' (hback c') hc Φ]
  · exact (isPushforward_iff hl).1 (hΨ' φ hφ m _ c' (hback c'))

/-- **Images of sections exist and are unique.** -/
theorem existsUnique_isSectionImage (f : X ⟶ Y) (Φ : sectionSpace X) :
    ∃! Ψ, IsSectionImage f Φ Ψ :=
  existsUnique_isSectionImage_of_families
    (fun hc t _ hL => exists_isSmoothFormFamilyAt_unit_periods hc t hL) f Φ

end FarTopology.ConformalBlocks

end
