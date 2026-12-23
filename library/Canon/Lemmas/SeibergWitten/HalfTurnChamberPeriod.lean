/-
The positive chambers of the pillowcase field of the half-turn manifold, by periods.
-/
import Canon.Lemmas.SeibergWitten.HalfTurnPillowWallPoint
import Canon.Lemmas.SeibergWitten.HalfTurnWallClass

/-!
# The positive chambers of the half-turn manifold, by periods

On the half-turn manifold, a closed three-manifold with first Betti number one, take the
spin-c structure of the pillowcase field, any positively oriented frame and any smooth field
of the class.  The wall is the hyperplane of the closed two-forms whose period, the integral of
`η (e 1, e 2)` for the twisted frame `e`, is the integral `a` of the Jacobian of the direction
of the pillowcase field.

* `SeibergWitten.frameTwoForm_axisConst_mem_closedTwoForms_halfTurn`: the forms `r θ¹ ∧ θ²` are
  closed two-forms of every Sobolev class.
* `SeibergWitten.isPeriodDual_zsmul_iff`: a form is dual to `r` times `m • c` exactly when it is
  dual to `r * m` times `c`.
* `SeibergWitten.mem_chamber_one_halfTurn_iff_of_isPeriodDual_windingHom`: the component of the
  restricted perturbations which contains `η₀ + μ`, for a form `μ` dual to `r` times a class
  `c`, is not empty only if `η₀` is a closed form of period `a` and `μ` is closed, and then it
  is the half-space of the closed forms `ζ` with `0 < r * α c * (period ζ - a)`, where `α` is
  the class of the function `exp (4 π i x)`.
* `SeibergWitten.exists_mem_chamber_one_halfTurn_iff`: the union of these components over all
  `η₀` and all `μ` dual to `r` times the multiple `m` of the axis loop.
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory Manifold Module AlgebraicTopology

noncomputable section

universe u

namespace SeibergWitten

/-- A form is Poincaré dual to `r` times the multiple `m • c` of a homology class exactly when
it is Poincaré dual to `r * m` times `c`. -/
theorem isPeriodDual_zsmul_iff {H : Type*} [TopologicalSpace H]
    {I : ModelWithCorners ℝ (EuclideanSpace ℝ (Fin 3)) H} {M : Type u} [TopologicalSpace M]
    [T2Space M] [SigmaCompactSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
    (o : Manifold.Orientation I M)
    (η : (x : M) → TangentSpace I x [⋀^Fin 2]→L[ℝ] ℝ) (r : ℝ) (m : ℤ)
    (c : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) :
    Manifold.IsPeriodDual I o η r (m • c) ↔ Manifold.IsPeriodDual I o η (r * m) c := by
  unfold Manifold.IsPeriodDual
  simp only [map_zsmul, smul_eq_mul, Int.cast_mul, mul_assoc]

/-- On the half-turn manifold the forms `r θ¹ ∧ θ²`, whose only component in the twisted frame
`e` is the constant `r`, on the fields `e 1, e 2`, are closed two-forms of every Sobolev
class. -/
theorem frameTwoForm_axisConst_mem_closedTwoForms_halfTurn
    (hframe : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ HalfTurn.frame univ) (k : ℕ)
    (r : ℝ) :
    frameTwoForm hframe (fun _ i => if i = 0 then r else 0) ∈ closedTwoForms hframe k := by
  have hsm : ∀ m : Fin 3, ContMDiff (𝓡 3) 𝓘(ℝ) ∞
      fun _ : HalfTurn => if m = 0 then r else 0 := fun m => contMDiff_const
  have hz : ∀ (i : Fin 3) (c : ℝ) (Q : HalfTurn),
      frameDeriv HalfTurn.frame i (fun _ : HalfTurn => c) Q = 0 := by
    intro i c Q
    unfold frameDeriv
    rw [mfderiv_const]
    rfl
  refine ⟨fun i l => memFrameL2Sobolev_frameTwoForm hframe
    (fun m => memFrameL2Sobolev_of_contMDiff hframe k (hsm m)) i l, fun w hw hcs => ?_⟩
  simp only [frameTwoForm_apply_succ]
  obtain ⟨h1, h2⟩ := integral_sum_frameDeriv_mul_eq_neg hframe
    (c := fun _ i => if i = 0 then r else 0)
    (fun m => (hsm m).of_le (by simp)) hw hcs
  refine ⟨h1, ?_⟩
  rw [h2]
  have h3 : ∀ Q : HalfTurn, ∑ i : Fin 3,
      (frameDeriv HalfTurn.frame i (fun _ => if i = 0 then r else 0) Q +
        frameDivergence hframe i Q * if i = 0 then r else 0) = 0 := by
    intro Q
    have hd : frameDivergence hframe 0 Q = 0 := HalfTurn.frameDivergence_frame 0 Q
    simp [hz, hd]
  simp only [h3, mul_zero, integral_zero, neg_zero]

/-- **The positive chamber of the class of the pillowcase field, for an orienting form dual to
any class.**  On the half-turn manifold with its standard orientation, let `e'` be a smooth
frame, positively oriented at every point, `u` a smooth vector field without zeros homologous
to the pillowcase field, `α` the class of the function `exp (4 π i x)`, and `μ` a two-form
which is Poincaré dual to `r` times a homology class `c`.  A two-form `ζ` lies in the component
of the restricted perturbations which contains `η₀ + μ`, the positive chamber for the point
`η₀` of the wall and the form `μ`, if and only if `η₀` is a closed two-form whose period, the
integral of `η₀ (e 1, e 2)` for the twisted frame `e`, is the integral `a` of the Jacobian of
the direction of the pillowcase field, `μ` and `ζ` are closed two-forms of the Sobolev class,
and `r * α c * (period ζ - a)` is positive. -/
theorem mem_chamber_one_halfTurn_iff_of_isPeriodDual_windingHom
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ)
    {α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)) →+ ℤ}
    (hα : IsWindingHom HalfTurn.axisPhase α)
    {η₀ μ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ} {r : ℝ}
    {c : ((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of HalfTurn)}
    (hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation μ r c)
    (ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    ζ ∈ chamber he' u k μ η₀ 1 ↔
      (η₀ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) ∧
      μ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
      ζ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
      0 < r * α c *
        ((∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  have hcl : closedTwoForms he' k = closedTwoForms hframe k :=
    closedTwoForms_eq_of_frames he' hframe k
  have hP : ∀ ξ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ,
      ξ ∈ restrictedPerturbations he' u k ↔ ξ ∈ closedTwoForms hframe k ∧
        ∫ Q, ξ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame ≠
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame := by
    intro ξ
    rw [restrictedPerturbations_halfTurn_eq_of_homologous he' ho' hu hu0
      contMDiff_halfTurnPillowField halfTurnPillowField_ne_zero h k,
      mem_restrictedPerturbations_halfTurnPillowField_iff]
  have hμp : μ ∈ closedTwoForms hframe k →
      ∫ Q, μ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
        r * α c / 2 := fun hμ => by
    have h2 := two_mul_integral_eq_of_isPeriodDual_halfTurn hframe hμ hα hd
    linarith
  have hadd : η₀ ∈ closedTwoForms hframe k → μ ∈ closedTwoForms hframe k →
      ∫ Q, (η₀ + μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
      (∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) +
        r * α c / 2 := fun hη₀ hμ => by
    rw [← hμp hμ]
    exact integral_add (integrable_apply_halfTurn hη₀ 1 2) (integrable_apply_halfTurn hμ 1 2)
  have haddmem : η₀ ∈ closedTwoForms hframe k → μ ∈ closedTwoForms hframe k →
      η₀ + μ ∈ closedTwoForms hframe k := fun hη₀ hμ => by
    have h1 := smul_add_smul_mem_closedTwoForms (1 : ℝ) 1 hη₀ hμ
    rwa [one_smul, one_smul] at h1
  change (η₀ ∈ closedTwoForms he' k ∧ η₀ ∉ restrictedPerturbations he' u k ∧
    η₀ + μ ∈ restrictedPerturbations he' u k ∧ ζ ∈ restrictedPerturbations he' u k ∧
    (chamber.SameComponent he' u k (η₀ + μ) ζ ↔ (1 : ℤˣ) = 1)) ↔ _
  rw [hcl, sameComponent_halfTurn_iff_of_homologous_pillowField he' ho' hu hu0 h k]
  constructor
  · rintro ⟨hη₀, hη₀', hηm, -, hiff⟩
    have h₀ : ∫ Q, η₀ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame =
        ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame :=
      not_not.mp fun hne => hη₀' ((hP η₀).2 ⟨hη₀, hne⟩)
    have hμ : μ ∈ closedTwoForms hframe k := by
      have h1 := sub_mem_closedTwoForms ((hP _).1 hηm).1 hη₀
      rwa [add_sub_cancel_left] at h1
    obtain ⟨-, hζ, hpos⟩ := hiff.2 rfl
    refine ⟨⟨hη₀, h₀⟩, hμ, hζ, ?_⟩
    rw [hadd hη₀ hμ, h₀, add_sub_cancel_left] at hpos
    linarith
  · rintro ⟨⟨hη₀, h₀⟩, hμ, hζ, hpos⟩
    have hne : r * α c ≠ 0 := fun h0 => by
      rw [h0, zero_mul] at hpos
      exact lt_irrefl 0 hpos
    have hpos' : 0 < ((∫ Q, (η₀ + μ) Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q]
        ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) *
        ((∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
          ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
      rw [hadd hη₀ hμ, h₀, add_sub_cancel_left]
      linarith
    refine ⟨hη₀, fun hmem => ((hP η₀).1 hmem).2 h₀, (hP _).2 ⟨haddmem hη₀ hμ, ?_⟩,
      (hP ζ).2 ⟨hζ, fun h0 => ?_⟩, iff_of_true ⟨haddmem hη₀ hμ, hζ, hpos'⟩ rfl⟩
    · rw [hadd hη₀ hμ, h₀]
      intro h0
      exact hne (by linarith)
    · rw [h0, sub_self, mul_zero] at hpos
      exact lt_irrefl 0 hpos

/-- **The positive chamber of a multiple of the axis loop is a half-space.**  On the half-turn
manifold with its standard orientation, let `e'` be a smooth frame, positively oriented at
every point, and `u` a smooth vector field without zeros homologous to the pillowcase field.
A two-form `ζ` lies in the component of the restricted perturbations which contains `η₀ + μ`,
for some point `η₀` and some two-form `μ` which is Poincaré dual to `r` times the multiple `m`
of the class of the axis loop, if and only if `ζ` is a closed two-form of the Sobolev class and
`r * m * (period ζ - a)` is positive, for the period of `ζ`, the integral of `ζ (e 1, e 2)` for
the twisted frame `e`, and the integral `a` of the Jacobian of the direction of the pillowcase
field. -/
theorem exists_mem_chamber_one_halfTurn_iff
    {e' : Fin 3 → (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (he' : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e' univ)
    (ho' : ∀ Q, ((he'.toBasisAt (mem_univ Q)).reindex
      (finCongr finrank_euclideanSpace_fin.symm)).orientation = HalfTurn.orientation.toFun Q)
    {u : (Q : HalfTurn) → TangentSpace (𝓡 3) Q}
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun Q => (⟨Q, u Q⟩ : TangentBundle (𝓡 3) HalfTurn))) (hu0 : ∀ Q, u Q ≠ 0)
    (h : SmoothEulerStructure.Homologous (𝓡 3) u halfTurnPillowField) (k : ℕ) (r : ℝ) (m : ℤ)
    (ζ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ) :
    (∃ μ η₀ : (Q : HalfTurn) → TangentSpace (𝓡 3) Q [⋀^Fin 2]→L[ℝ] ℝ,
      Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation μ r (m • HalfTurn.axisClass) ∧
        ζ ∈ chamber he' u k μ η₀ 1) ↔
      ζ ∈ closedTwoForms HalfTurn.isLocalFrameOn_frame k ∧
        0 < r * m *
          ((∫ Q, ζ Q ![HalfTurn.frame 1 Q, HalfTurn.frame 2 Q] ∂frameVolume HalfTurn.frame) -
            ∫ Q, halfTurnPillowJacobian Q ∂frameVolume HalfTurn.frame) := by
  have hframe := HalfTurn.isLocalFrameOn_frame
  obtain ⟨α, hα⟩ := HalfTurn.exists_windingHom_axisPhase
  have hαm : ((α (m • HalfTurn.axisClass) : ℤ) : ℝ) = m := by
    rw [map_zsmul, HalfTurn.windingHom_axisPhase_axisClass hα, smul_eq_mul, mul_one]
  constructor
  · rintro ⟨μ, η₀, hd, hζ⟩
    obtain ⟨-, -, hζc, hpos⟩ :=
      (mem_chamber_one_halfTurn_iff_of_isPeriodDual_windingHom he' ho' hu hu0 h k hα hd ζ).1 hζ
    rw [hαm] at hpos
    exact ⟨hζc, hpos⟩
  · rintro ⟨hζc, hpos⟩
    have hd : Manifold.IsPeriodDual (𝓡 3) HalfTurn.orientation
        (frameTwoForm hframe (fun _ i => if i = 0 then r * m else 0)) r
        (m • HalfTurn.axisClass) :=
      (isPeriodDual_zsmul_iff HalfTurn.orientation _ r m HalfTurn.axisClass).2
        (isPeriodDual_frameTwoForm_halfTurn hframe (r * m))
    refine ⟨_, frameTwoForm hframe (fun Q i => if i = 0 then halfTurnPillowJacobian Q else 0),
      hd, (mem_chamber_one_halfTurn_iff_of_isPeriodDual_windingHom he' ho' hu hu0 h k hα hd
        ζ).2 ⟨⟨frameTwoForm_halfTurnPillowJacobian_mem_closedTwoForms hframe k, ?_⟩,
          frameTwoForm_axisConst_mem_closedTwoForms_halfTurn hframe k (r * m), hζc, ?_⟩⟩
    · refine integral_congr_ae (ae_of_all _ fun Q => ?_)
      simpa using frameTwoForm_halfTurnPillowJacobian_apply_succ hframe Q 0
    · rw [hαm]
      exact hpos

end SeibergWitten
