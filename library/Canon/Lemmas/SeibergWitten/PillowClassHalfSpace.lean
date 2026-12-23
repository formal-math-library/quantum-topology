/-
The class `c₁(det S) / 2` of the pillowcase field on the flat three-torus charted over the
half-space.
-/
import Canon.Lemmas.SeibergWitten.PillowClass
import Canon.Lemmas.SeibergWitten.PillowFieldHalfSpace
import Canon.Lemmas.Manifold.Integral.TorusHalfSpace
import Canon.Lemmas.Manifold.PeriodDual
import Canon.Lemmas.Manifold.WindingHomCircle

/-!
# The class `c₁(det S) / 2` of the pillowcase field on a closed three-manifold

Closed three-manifolds are charted over the half-space.  This file carries the pillowcase field
of the flat three-torus, its form `n^* (area form) / 4π` and the third coordinate circle to the
flat three-torus charted over the half-space, along the identity map `Φ`, and shows that twice
the circle is dual to the form of `c₁(det S) / 2` for the spin-c structure `S` of the field.

## Main results

* `Manifold.pullback_angularForm_of_mdifferentiableAt`: the pull-back of the angular form of a
  function `F` along a map `f` is the angular form of `F ∘ f`.
* `Manifold.coeff_pushFrame`, `SeibergWitten.direction_pushFrame`: the coordinates and the
  direction of the image of a vector field under a diffeomorphism, in the image of a frame.
* `SeibergWitten.pullback_detChernForm_pushFrame`,
  `SeibergWitten.pullback_halfChernForm_pushFrame`: the forms of `c₁(det S)` and of
  `c₁(det S) / 2` of the image field pull back to those of the field.
* `SeibergWitten.halfSpaceCircle`: the third coordinate circle on the torus charted over the
  half-space; the pillowcase field there is `SeibergWitten.halfSpacePillowField` of
  `Canon/Lemmas/SeibergWitten/PillowFieldHalfSpace.lean`.
* `SeibergWitten.isPeriodDual_halfChernForm_halfSpacePillowField`: twice the circle is dual to
  the form of `c₁(det S) / 2`.
* `SeibergWitten.exists_hasPeriods_halfSpaceCircle`: a closed one-form with integral periods
  whose period on the circle is one; the circle is not a torsion class.
-/

open scoped Manifold ContDiff Real
open Set MeasureTheory AlgebraicTopology CategoryTheory Manifold Manifold.FlatTorus

noncomputable section

namespace Manifold

section General

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']

omit [IsManifold I ∞ M] [IsManifold I' ∞ M'] in
/-- The pull-back of the angular form of a function `F` along a map `f` is the angular form of
`F ∘ f`, where both are differentiable. -/
theorem pullback_angularForm_of_mdifferentiableAt {f : M → M'} {F : M' → ℂ} {x : M}
    (hf : MDifferentiableAt I I' f x) (hF : MDifferentiableAt I' 𝓘(ℝ, ℂ) F (f x)) :
    pullback I I' f (angularForm I' F) x = angularForm I (F ∘ f) x := by
  have hc : mfderiv I 𝓘(ℝ, ℂ) (F ∘ f) x =
      (mfderiv I' 𝓘(ℝ, ℂ) F (f x)).comp (mfderiv I I' f x) := mfderiv_comp x hF hf
  ext v
  rw [pullback_apply]
  unfold angularForm
  rw [hc]
  rfl

/-- The coordinates of the image of a tangent vector under a diffeomorphism, in the image of a
frame, are the coordinates of the vector in the frame. -/
theorem coeff_pushFrame {ι : Type*} [Fintype ι] [DecidableEq ι] (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    {e : ι → (x : M) → TangentSpace I x}
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I' E' ∞ (pushFrame Φ e) univ)
    (j : ι) (x : M) (v : TangentSpace I x) :
    he'.coeff j (Φ x) (mfderiv I I' Φ x v) = he.coeff j x v := by
  have hv : v = ∑ i, he.coeff i x v • e i x := he.coeff_sum_eq (fun _ => v) (mem_univ x)
  have h1 : mfderiv I I' Φ x v = ∑ i, he.coeff i x v • pushFrame Φ e i (Φ x) := by
    conv_lhs => rw [hv]
    rw [map_sum]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [map_smul, pushFrame_apply]
  rw [h1, map_sum]
  simp only [map_smul, he'.coeff_self (mem_univ (Φ x)), smul_eq_mul]
  simp

end General

end Manifold

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

section Push

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {I' : ModelWithCorners ℝ E' H'}
  {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M'] [IsManifold I' ∞ M']
  {e : Fin 3 → (x : M) → TangentSpace I x}

/-- The direction of the image of a vector field under a diffeomorphism, in the image of a
frame, is the direction of the field in the frame. -/
theorem direction_pushFrame (Φ : M ≃ₘ^∞⟮I, I'⟯ M') (he : IsLocalFrameOn I E ∞ e univ)
    (he' : IsLocalFrameOn I' E' ∞ (pushFrame Φ e) univ) (u : (x : M) → TangentSpace I x)
    (x : M) :
    direction he' (pushFrame Φ (fun _ : Unit => u) ()) (Φ x) = direction he u x := by
  have h : ∀ j, he'.coeff j (Φ x) (pushFrame Φ (fun _ : Unit => u) () (Φ x)) =
      he.coeff j x (u x) := fun j => by
    rw [pushFrame_apply]
    exact coeff_pushFrame Φ he he' j x (u x)
  unfold direction
  simp only [h]

/-- The form `n^* (area form) / 2π` of the image of a vector field under a diffeomorphism, in
the image of a frame, pulls back to the form of the field in the frame, when the direction of
the field is differentiable. -/
theorem pullback_detChernForm_pushFrame (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I' E' ∞ (pushFrame Φ e) univ)
    (u : (x : M) → TangentSpace I x)
    (hn : ∀ x i, MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y i) x) :
    Manifold.pullback I I' Φ (detChernForm he' (pushFrame Φ (fun _ : Unit => u) ())) =
      detChernForm he u := by
  funext x
  ext v
  obtain ⟨v0, v1, rfl⟩ : ∃ v0 v1 : E, v = ![v0, v1] :=
    ⟨v 0, v 1, by funext i; fin_cases i <;> rfl⟩
  set u' := pushFrame Φ (fun _ : Unit => u) () with hu'
  have hvec : (fun i => mfderiv I I' Φ x ((![v0, v1] : Fin 2 → E) i)) =
      ![mfderiv I I' Φ x v0, mfderiv I I' Φ x v1] := by
    funext i
    fin_cases i <;> rfl
  show detChernForm he' u' (Φ x) (fun i => mfderiv I I' Φ x ((![v0, v1] : Fin 2 → E) i)) =
    detChernForm he u x ![v0, v1]
  rw [hvec]
  have hdir : ∀ k, (fun y => direction he' u' y k) ∘ Φ = fun y => direction he u y k :=
    fun k => funext fun y => congrFun (direction_pushFrame Φ he he' u y) k
  have hd : ∀ (k : Fin 3) (w : E),
      mfderiv I' 𝓘(ℝ) (fun y => direction he' u' y k) (Φ x) (mfderiv I I' Φ x w) =
        mfderiv I 𝓘(ℝ) (fun y => direction he u y k) x w := by
    intro k w
    have h1 : (fun y => direction he' u' y k) = (fun y => direction he u y k) ∘ Φ.symm := by
      funext y
      have h3 := congrFun (direction_pushFrame Φ he he' u (Φ.symm y)) k
      rw [Φ.apply_symm_apply] at h3
      exact h3
    have hdiff' : MDifferentiableAt I' 𝓘(ℝ) (fun y => direction he' u' y k) (Φ x) := by
      rw [h1]
      refine MDifferentiableAt.comp (Φ x) ?_ (Φ.symm.mdifferentiable (by simp) (Φ x))
      rw [Φ.symm_apply_apply]
      exact hn x k
    have h2 := mfderiv_comp x hdiff' (Φ.mdifferentiable (by simp) x)
    rw [hdir k] at h2
    rw [h2]
    rfl
  refine (Manifold.smul_sum_smul_wedgeOneAt_apply (E := E') (2 * π)⁻¹ (direction he' u' (Φ x))
    (fun l => mfderiv I' 𝓘(ℝ) (fun y => direction he' u' y (l + 1)) (Φ x))
    (fun l => mfderiv I' 𝓘(ℝ) (fun y => direction he' u' y (l + 2)) (Φ x))
    (mfderiv I I' Φ x v0) (mfderiv I I' Φ x v1)).trans ?_
  refine Eq.trans ?_ (Manifold.smul_sum_smul_wedgeOneAt_apply (E := E) (2 * π)⁻¹
    (direction he u x)
    (fun l => mfderiv I 𝓘(ℝ) (fun y => direction he u y (l + 1)) x)
    (fun l => mfderiv I 𝓘(ℝ) (fun y => direction he u y (l + 2)) x) v0 v1).symm
  have a0 := direction_pushFrame Φ he he' u x
  refine congrArg (fun t : ℝ => (2 * π)⁻¹ * t) (Finset.sum_congr rfl fun i _ => ?_)
  exact congr (congrArg HMul.hMul (congrFun a0 i))
    (congr (congrArg HSub.hSub (congr (congrArg HMul.hMul (hd (i + 1) v0)) (hd (i + 2) v1)))
      (congr (congrArg HMul.hMul (hd (i + 1) v1)) (hd (i + 2) v0)))

/-- The form of `c₁(det S) / 2` of the image of a vector field under a diffeomorphism, in the
image of a frame, pulls back to the form of the field in the frame, when the direction of the
field is differentiable. -/
theorem pullback_halfChernForm_pushFrame (Φ : M ≃ₘ^∞⟮I, I'⟯ M')
    (he : IsLocalFrameOn I E ∞ e univ) (he' : IsLocalFrameOn I' E' ∞ (pushFrame Φ e) univ)
    (u : (x : M) → TangentSpace I x)
    (hn : ∀ x i, MDifferentiableAt I 𝓘(ℝ) (fun y => direction he u y i) x) :
    Manifold.pullback I I' Φ (halfChernForm he' (pushFrame Φ (fun _ : Unit => u) ())) =
      halfChernForm he u := by
  have h := pullback_detChernForm_pushFrame Φ he he' u hn
  funext x
  have hx := congrFun h x
  ext v
  have hxv := congrArg (fun ζ : E [⋀^Fin 2]→L[ℝ] ℝ => ζ v) hx
  exact congrArg (fun t : ℝ => (2 : ℝ)⁻¹ * t) hxv

end Push

end SeibergWitten

namespace SeibergWitten

open IsHalfChernClass (halfChernForm)

section PillowHalfSpace

/-- The third coordinate circle of the flat three-torus charted over the half-space, as a
singular one-simplex: the image of `Manifold.FlatTorus.coordSimplex 2 0` under the identity
map. -/
def halfSpaceCircle : C(stdSimplex ℝ (Fin 2), OverHalfSpace 3 (FlatTorus 3)) :=
  (⟨OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞,
    (OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞).continuous⟩ :
      C(FlatTorus 3, OverHalfSpace 3 (FlatTorus 3))).comp (coordSimplex 2 0)

/-- **The class `c₁(det S) / 2` of the pillowcase field, as a Poincaré dual.**  On the flat
three-torus charted over the half-space, with the orientation that corresponds to the standard
one, twice the class of the third coordinate circle is Poincaré dual to the class of the form
`n^* (area form) / 4π` of the pillowcase field in the coordinate frame. -/
theorem isPeriodDual_halfChernForm_halfSpacePillowField :
    Manifold.IsPeriodDual (𝓡∂ 3) (OverHalfSpace.orientation 3 (FlatTorus.orientation 3))
      (halfChernForm (isLocalFrameOn_halfSpaceFrame 3) halfSpacePillowField) 1
      ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
        (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) := by
  refine ⟨inferInstance, inferInstance, finrank_euclideanSpace_fin.symm, ?_⟩
  intro F α hF _ hα
  set Φ := OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞ with hΦ
  have he := isLocalFrameOn_torusFrame (d := 3)
  let Φc : C(FlatTorus 3, OverHalfSpace 3 (FlatTorus 3)) := ⟨Φ, Φ.continuous⟩
  -- the function and its class on the flat torus
  have hα₀ : IsWindingHom (fun q => F (Φc q))
      (α.comp (HomologicalComplex.homologyMap (singularChainMap ℤ Φc) 1).hom.toAddMonoidHom) :=
    hα.comp_continuousMap Φc
  have hF₀ : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ (F ∘ Φ) := hF.comp Φ.contMDiff
  have hFd : ContDiff ℝ 1 ((F ∘ Φ) ∘ proj) :=
    ((contMDiff_iff_contDiff_comp_proj _).1 hF₀).of_le (by simp)
  -- the pull-back of the form to the flat torus
  have hpb : Manifold.pullback (𝓡 3) (𝓡∂ 3) Φ
      (wedgeOne (𝓡∂ 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡∂ 3) F)
        (halfChernForm (isLocalFrameOn_halfSpaceFrame 3) halfSpacePillowField)) =
      wedgeOne (𝓡 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡 3) (F ∘ Φ))
        (halfChernForm he pillowField) := by
    rw [Manifold.pullback_wedgeOne]
    have h1 : Manifold.pullback (𝓡 3) (𝓡∂ 3) Φ (angularForm (𝓡∂ 3) F) =
        angularForm (𝓡 3) (F ∘ Φ) :=
      funext fun x => pullback_angularForm_of_mdifferentiableAt
        (Φ.mdifferentiable (by simp) x) (hF.mdifferentiableAt (by simp))
    have h2 : Manifold.pullback (𝓡 3) (𝓡∂ 3) Φ
        (halfChernForm (isLocalFrameOn_halfSpaceFrame 3) halfSpacePillowField) =
        halfChernForm he pillowField :=
      pullback_halfChernForm_pushFrame Φ he (isLocalFrameOn_halfSpaceFrame 3) pillowField
        fun x i => ((contMDiff_iff_contDiff_comp_proj _).2
          (contDiff_direction_pillowField he i)).mdifferentiableAt (by simp)
    rw [h1, h2]
  have hc : Continuous (FlatTorus.pullback (Manifold.pullback (𝓡 3) (𝓡∂ 3) Φ
      (wedgeOne (𝓡∂ 3) (ContinuousLinearMap.mul ℝ ℝ) (angularForm (𝓡∂ 3) F)
        (halfChernForm (isLocalFrameOn_halfSpaceFrame 3) halfSpacePillowField)))) := by
    rw [hpb]
    exact Gauge.continuous_wedgeOneAt _ (continuous_pullback_angularForm hFd)
      (continuous_pullback_halfChernForm he pillowField fun i =>
        (contDiff_direction_pillowField he i).of_le (by simp))
  rw [integral_overHalfSpace_flatTorus 3 hc, hpb,
    integral_wedgeOne_angularForm_halfChernForm_pillowField he hFd hα₀, integral_pillowJacobian]
  -- the classes
  have hcyc := isCycle_ofSimplex_one ℤ (coordSimplex 2 (0 : EuclideanSpace ℝ (Fin 3)))
    (coordSimplex_vertex 2 0).symm
  have h3 : (α.comp (HomologicalComplex.homologyMap (singularChainMap ℤ Φc) 1).hom.toAddMonoidHom)
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0))) =
      α (cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
        (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) := by
    show α ((HomologicalComplex.homologyMap (singularChainMap ℤ Φc) 1).hom
      (cycleClass ℤ (singularChainComplexB ℤ (FlatTorus 3)) 1
        (singularChainComplexB.ofSimplex ℤ 1 (coordSimplex 2 0)))) = _
    rw [homologyMap_cycleClass ℤ _ 1 _ hcyc, singularChainComplexB.map_ofSimplex]
    rfl
  have h4 : α ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
      (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) =
      2 * α (cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
        (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) :=
    (map_zsmul α (2 : ℤ) _).trans (smul_eq_mul _ _)
  have h2 : (4 * π)⁻¹ * (8 * π) = 2 := by
    have hpi : π ≠ 0 := Real.pi_ne_zero
    field_simp
    norm_num
  have h5 := congrArg (fun n : ℤ => (n : ℝ)) h3
  have h6 : ((α ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
      (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) : ℤ) : ℝ) =
      2 * (α (cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
        (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) : ℝ) := by
    exact_mod_cast congrArg (fun n : ℤ => (n : ℝ)) h4
  exact (congrArg₂ (· * ·) h2 h5).trans ((one_mul _).trans h6).symm

/-- The third coordinate circle of the flat three-torus charted over the half-space is not a
torsion class: there is a closed one-form with integral periods whose period on the circle is
one, the form `dq₂` carried along the identity map. -/
theorem exists_hasPeriods_halfSpaceCircle :
    ∃ (η : (x : OverHalfSpace 3 (FlatTorus 3)) → TangentSpace (𝓡∂ 3) x [⋀^Fin 1]→L[ℝ] ℝ)
      (α : (((singularHomologyFunctor (ModuleCat.{0} ℤ) 1).obj
        (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of (OverHalfSpace 3 (FlatTorus 3)))) →+ ℤ),
      Manifold.HasPeriods (𝓡∂ 3) η α ∧
        α (cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
          (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) = 1 := by
  obtain ⟨α₀, hα₀, h1⟩ := exists_windingHom_torusPhase_single (2 : Fin 3)
  set Φ := OverHalfSpace.diffeomorph 3 (FlatTorus 3) ∞ with hΦ
  let Ψc : C(OverHalfSpace 3 (FlatTorus 3), FlatTorus 3) := ⟨Φ.symm, Φ.symm.continuous⟩
  have hα := hα₀.comp_continuousMap Ψc
  have hsm : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℂ) ∞
      (fun y : OverHalfSpace 3 (FlatTorus 3) => torusPhase (Pi.single 2 1 : Fin 3 → ℤ) (Ψc y)) :=
    ((contMDiff_iff_contDiff_comp_proj _).2 (contDiff_torusPhase _)).comp Φ.symm.contMDiff
  refine ⟨_, _, ⟨_, hsm, hα, rfl⟩, ?_⟩
  have hcyc := isCycle_ofSimplex_one ℤ halfSpaceCircle
    (congrArg Φ (coordSimplex_vertex 2 (0 : EuclideanSpace ℝ (Fin 3)))).symm
  show α₀ ((HomologicalComplex.homologyMap (singularChainMap ℤ Ψc) 1).hom
    (cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
      (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle))) = 1
  rw [homologyMap_cycleClass ℤ _ 1 _ hcyc, singularChainComplexB.map_ofSimplex]
  have h2 : Ψc.comp halfSpaceCircle = coordSimplex 2 0 := by
    ext s
    exact Φ.symm_apply_apply _
  rw [h2]
  exact h1

/-- On the flat three-torus charted over the half-space the zero homology class is not Poincaré
dual to the class of the form `n^* (area form) / 4π` of the pillowcase field. -/
theorem not_isPeriodDual_halfChernForm_halfSpacePillowField_zero :
    ¬ Manifold.IsPeriodDual (𝓡∂ 3) (OverHalfSpace.orientation 3 (FlatTorus.orientation 3))
      (halfChernForm (isLocalFrameOn_halfSpaceFrame 3) halfSpacePillowField) 1 0 := by
  intro h0
  obtain ⟨η, α, hηα, h1⟩ := exists_hasPeriods_halfSpaceCircle
  have h2 := isPeriodDual_halfChernForm_halfSpacePillowField.integral_eq hηα
  rw [h0.integral_eq hηα, map_zero] at h2
  have h4 : α ((2 : ℤ) • cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
      (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) =
      2 * α (cycleClass ℤ (singularChainComplexB ℤ (OverHalfSpace 3 (FlatTorus 3))) 1
        (singularChainComplexB.ofSimplex ℤ 1 halfSpaceCircle)) :=
    (map_zsmul α (2 : ℤ) _).trans (smul_eq_mul _ _)
  rw [h4, h1] at h2
  norm_num at h2

end PillowHalfSpace

end SeibergWitten
