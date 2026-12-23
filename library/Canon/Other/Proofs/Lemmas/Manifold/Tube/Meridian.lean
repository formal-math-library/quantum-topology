import Canon.Other.Proofs.Lemmas.Manifold.Meridian.Chart
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.FramedExistence
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.SeifertTubeExists
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.DehnFilling
import Canon.Other.Proofs.Lemmas.Manifold.Tube.Orientation
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# Meridians of the core of an oriented tube

In a three-manifold with any model, boundary allowed, the circle of a disc of an oriented tube is
a meridian of the core in every set that meets the tube in its core alone, and every meridian of
the core there is homologous to it.

## Main results

* `Canon.IsOrientedTube.exists_meridianChart`
* `Canon.IsOrientedTube.loopHomologyClass_meridian_eq`
-/

noncomputable section

open Set Function Topology Real
open scoped Manifold ContDiff

attribute [local instance] finrank_real_complex_fact'

namespace Canon

private abbrev E3 := EuclideanSpace ℝ (Fin 3)

open Link (tubeCover)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {J : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold J ∞ M]
  {o : ManifoldOrientation J M} {K C : Set M} {τ : Circle × ℂ → M}

/-- Space wound into a slab of the tube about the angle `c`, its axis along the core. -/
private def slabMap (c : ℝ) (x : E3) : E3 := !₂[c + arctan (x 2), x 0, x 1]

private theorem contDiff_slabMap (c : ℝ) : ContDiff ℝ ∞ (slabMap c) :=
  PiLp.contDiff_toLp.comp (contDiff_pi.2 fun i => by
    have h : ∀ j, ContDiff ℝ ∞ fun x : E3 => x j := fun j =>
      (EuclideanSpace.proj j : E3 →L[ℝ] ℝ).contDiff
    fin_cases i
    exacts [contDiff_const.add (contDiff_arctan.comp (h 2)), h 0, h 1])

private theorem slabMap_injective (c : ℝ) : Injective (slabMap c) := fun x y e => by
  have h0 := congrArg (fun v : E3 => v 0) e
  have h1 := congrArg (fun v : E3 => v 1) e
  have h2 := congrArg (fun v : E3 => v 2) e
  simp [slabMap] at h0 h1 h2
  ext i
  fin_cases i <;> assumption

private theorem det_fderiv_slabMap (c : ℝ) (x : E3) :
    0 < LinearMap.det (fderiv ℝ (slabMap c) x).toLinearMap := by
  have hd : ∀ i j, fderiv ℝ (slabMap c) x (EuclideanSpace.single j 1) i =
      fderiv ℝ (fun y => slabMap c y i) x (EuclideanSpace.single j 1) := fun i j => by
    rw [show (fun y => slabMap c y i) = (EuclideanSpace.proj i : E3 →L[ℝ] ℝ) ∘ slabMap c from rfl,
      fderiv_comp x (ContinuousLinearMap.differentiableAt _)
        ((contDiff_slabMap c).differentiable (by simp) x), ContinuousLinearMap.fderiv]
    rfl
  have h0 : fderiv ℝ (fun y : E3 => slabMap c y 0) x =
      (1 / (1 + x 2 ^ 2)) • (EuclideanSpace.proj 2 : E3 →L[ℝ] ℝ) := by
    have h := ((EuclideanSpace.proj (2 : Fin 3) : E3 →L[ℝ] ℝ).hasFDerivAt (x := x)).arctan
    exact (h.const_add c).fderiv
  have h1 : fderiv ℝ (fun y : E3 => slabMap c y 1) x = (EuclideanSpace.proj 0 : E3 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (0 : Fin 3) : E3 →L[ℝ] ℝ).fderiv
  have h2 : fderiv ℝ (fun y : E3 => slabMap c y 2) x = (EuclideanSpace.proj 1 : E3 →L[ℝ] ℝ) :=
    (EuclideanSpace.proj (1 : Fin 3) : E3 →L[ℝ] ℝ).fderiv
  rw [← LinearMap.det_toMatrix (EuclideanSpace.basisFun (Fin 3) ℝ).toBasis, Matrix.det_fin_three]
  simp only [LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis,
    OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_apply,
    EuclideanSpace.basisFun_repr, ContinuousLinearMap.coe_coe, hd, h0, h1, h2]
  simp
  positivity

private theorem isLocalDiffeomorph_slabMap (c : ℝ) :
    IsLocalDiffeomorph (𝓡 3) (𝓡 3) ∞ (slabMap c) := fun x => by
  refine isLocalDiffeomorphAt_of_injOn isOpen_univ (contDiff_slabMap c).contMDiff.contMDiffOn
    (slabMap_injective c).injOn (fun y _ => ?_) (mem_univ x)
  rw [mfderiv_eq_fderiv]
  exact (LinearMap.equivOfDetNeZero _ (det_fderiv_slabMap c y).ne').bijective

/-- The core of a tube as a curve of period one. -/
theorem IsOrientedTube.core_eq_imp (hτ : IsOrientedTube o K τ) (t t' : ℝ)
    (e : τ (tubeCover (t, 0)) = τ (tubeCover (t', 0))) : ∃ k : ℤ, t' = t + k := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst (hτ.isOpenEmbedding.injective e))
  refine ⟨-m, ?_⟩
  push_cast
  have : 2 * π * t = 2 * π * t' + m * (2 * π) := hm
  nlinarith [Real.pi_pos]

/-- About each point of the core a copy of space lies in the tube with the core as axis and a
disc of the tube as horizontal plane. -/
theorem IsOrientedTube.exists_meridianChart (hτ : IsOrientedTube o K τ)
    (hC : ∀ q : Circle × ℂ, τ q ∈ C ↔ q.2 = 0) (t : ℝ) :
    ∃ φ s, IsMeridianChart o C (fun u => τ (tubeCover (u, 0))) φ s ∧ s 0 = t ∧
      ∀ w : Circle, φ !₂[(w : ℂ).re, (w : ℂ).im, 0] = τ (tubeCover (t, (w : ℂ))) := by
  have hs : IsLocalDiffeomorph (𝓡 3) J ∞ (τ ∘ solidTorusCoord) := fun v =>
    (TubeGluing.isLocalDiffeomorph_solidTorusCoord v).comp _ _ (hτ.isLocalDiffeomorph _)
  refine ⟨(τ ∘ solidTorusCoord) ∘ slabMap (2 * π * t), fun z => t + arctan z / (2 * π),
    ⟨fun x => (isLocalDiffeomorph_slabMap _ x).comp _ _ (hs _), fun x y e => ?_, fun x => ?_,
      fun x => ?_, fun z z' h => ?_, by fun_prop, fun z => ?_⟩, by simp, fun w => ?_⟩
  · have e' := hτ.isOpenEmbedding.injective e
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst e')
    have h1 := congrArg (fun q : Circle × ℂ => q.2.re) e'
    have h2 := congrArg (fun q : Circle × ℂ => q.2.im) e'
    simp [solidTorusCoord, slabMap] at h1 h2 hm
    have hb := neg_pi_div_two_lt_arctan (x 2)
    have hb' := arctan_lt_pi_div_two (x 2)
    have hc := neg_pi_div_two_lt_arctan (y 2)
    have hc' := arctan_lt_pi_div_two (y 2)
    have hm0 : m = 0 := by
      by_contra hne
      rcases Int.lt_or_lt_of_ne hne with hlt | hlt
      · have : (m : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt hlt
        nlinarith [pi_pos]
      · have : (1 : ℝ) ≤ m := by exact_mod_cast hlt
        nlinarith [pi_pos]
    subst hm0
    have h0 : x 2 = y 2 := arctan_injective (by simpa using hm)
    ext i
    fin_cases i <;> assumption
  · refine PreservesOrientationAt.comp (hτ.preservesOrientationAt_coord _) ?_
      ((hs _).mdifferentiableAt (by simp))
      ((isLocalDiffeomorph_slabMap _ x).mdifferentiableAt (by simp))
    refine (preservesOrientation_self_iff_det_pos _ _).2 ?_
    rw [differential, mfderiv_eq_fderiv]
    exact det_fderiv_slabMap _ x
  · show τ _ ∈ C ↔ _
    rw [hC]
    simp [solidTorusCoord, slabMap, Complex.ext_iff]
  · exact add_lt_add_right (div_lt_div_of_pos_right (arctan_strictMono h) two_pi_pos) _
  · show τ _ = τ _
    refine congrArg τ (Prod.ext (congrArg Circle.exp ?_) (by simp [slabMap, solidTorusCoord,
      Link.tubeCover, Complex.ext_iff]))
    simp [slabMap]
    field_simp
  · show τ _ = τ _
    refine congrArg τ (Prod.ext (congrArg Circle.exp ?_) (Complex.ext ?_ ?_)) <;>
      simp [slabMap, solidTorusCoord, Link.tubeCover]

/-- A meridian of the core of a tube is homologous to the circle of any of its discs. -/
theorem IsOrientedTube.loopHomologyClass_meridian_eq (hτ : IsOrientedTube o K τ)
    (hC : ∀ q : Circle × ℂ, τ q ∈ C ↔ q.2 = 0) {t : ℝ} {γ δ : C(Circle, ↥Cᶜ)}
    (hγ : IsMeridianLoop o C (fun u => τ (tubeCover (u, 0))) univ γ)
    (hδ : ∀ w : Circle, (δ w : M) = τ (tubeCover (t, (w : ℂ)))) :
    loopHomologyClass γ = loopHomologyClass δ := by
  obtain ⟨φ, s, hφ, -, hw⟩ := hτ.exists_meridianChart hC t
  refine IsMeridianLoop.loopHomologyClass_eq hτ.core_eq_imp (fun u => ?_) hγ
    (isMeridianLoop_univ_iff.2 ⟨φ, s, hφ, fun w => (hδ w).trans (hw w).symm⟩)
  obtain ⟨φ', s', hφ', h0, -⟩ := hτ.exists_meridianChart hC u
  exact ⟨φ', s', hφ', h0⟩

end Canon

end
