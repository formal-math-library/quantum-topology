import Mathlib.LinearAlgebra.Basis.Fin
import Canon.Lemmas.Port.Notions.Manifold.StandardOrientation
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Geometry.Manifold.Instances.Sphere
import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace
import Mathlib.RingTheory.Coprime.Lemmas
import Canon.Lemmas.Port.Notions.Manifold.SolidTorus
import Canon.Lemmas.Port.Notions.Skein.Curves

/-!
# The orientation of the torus

The torus is oriented by its angle coordinates, longitude first and meridian second, and the
punctured torus carries the restricted orientation.
-/

noncomputable section
open scoped Manifold ContDiff Topology
open Real Filter Module

namespace Port.Skein.Torus

/-- The plane, read as angle coordinates `(longitude, meridian)`, with the standard basis
positive. -/
def planeOrientation : Orientation ℝ (ℝ × ℝ) (Fin (finrank ℝ (ℝ × ℝ))) :=
  ((Basis.finTwoProd ℝ).reindex (finCongr (by simp))).orientation

/-- The constant orientation of the plane as a manifold. -/
def planeManifoldOrientation : ManifoldOrientation 𝓘(ℝ, ℝ × ℝ) (ℝ × ℝ) :=
  ManifoldOrientation.ofVectorSpace planeOrientation

/-- Angle coordinates centred at the point `z` of the torus. -/
def angleMap (z : Torus) (v : ℝ × ℝ) : Torus := (z.1 * Circle.exp v.1, z.2 * Circle.exp v.2)

lemma contMDiff_angleMap (z : Torus) : ContMDiff 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) ∞ (angleMap z) :=
  (contMDiff_mul_left.comp (contMDiff_circleExp.comp contDiff_fst.contMDiff)).prodMk
    (contMDiff_mul_left.comp (contMDiff_circleExp.comp contDiff_snd.contMDiff))

lemma differential_angleMap_injective (z : Torus) :
    Function.Injective (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap z) 0) := by
  rw [injective_iff_map_eq_zero]
  intro v hv
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := ⟨Complex.finrank_real_complex⟩
  have key : ∀ f : Torus → ℂ, ContMDiff ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) ∞ f →
      fderiv ℝ (f ∘ angleMap z) 0 v = 0 := fun f hf => by
    have hc : mfderiv 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℂ) (f ∘ angleMap z) 0 v = 0 := by
      rw [mfderiv_comp (0 : ℝ × ℝ) (hf.mdifferentiableAt (by simp))
        ((contMDiff_angleMap z).mdifferentiableAt (by simp))]
      exact (congrArg (fun w => mfderiv ((𝓡 1).prod (𝓡 1)) 𝓘(ℝ, ℂ) f (angleMap z 0) w) hv).trans
        (ContinuousLinearMap.map_zero _)
    rw [mfderiv_eq_fderiv] at hc
    exact hc
  have h₁ := key (fun w => (w.1 : ℂ)) (contMDiff_coe_sphere.comp contMDiff_fst)
  have h₂ := key (fun w => (w.2 : ℂ)) (contMDiff_coe_sphere.comp contMDiff_snd)
  have aux : ∀ (c : Circle) (π' : (ℝ × ℝ) →L[ℝ] ℝ),
      fderiv ℝ (fun w : ℝ × ℝ => ((c * Circle.exp (π' w) : Circle) : ℂ)) 0 v = 0 → π' v = 0 := by
    intro c π' h
    have hd := (((Complex.ofRealCLM.comp π').hasFDerivAt (x := (0 : ℝ × ℝ))).mul_const
      Complex.I).cexp.const_mul (c : ℂ)
    simp only [Circle.coe_mul, Circle.coe_exp] at h
    have e := hd.fderiv
    simp only [ContinuousLinearMap.comp_apply, Complex.ofRealCLM_apply] at e
    rw [e] at h
    simpa using h
  ext
  · exact aux z.1 (ContinuousLinearMap.fst ℝ ℝ ℝ) h₁
  · exact aux z.2 (ContinuousLinearMap.snd ℝ ℝ ℝ) h₂

lemma finrank_model :
    finrank ℝ (ℝ × ℝ) = finrank ℝ (EuclideanSpace ℝ (Fin 1) × EuclideanSpace ℝ (Fin 1)) := by
  simp

lemma differential_angleMap_bijective (z : Torus) :
    Function.Bijective (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap z) 0) :=
  ⟨differential_angleMap_injective z,
    ((differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap z) 0).toLinearMap
      |>.injective_iff_surjective_of_finrank_eq_finrank finrank_model).1
      (differential_angleMap_injective z)⟩

lemma differential_angleMap_eq (y : ℝ × ℝ) :
    differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) y =
      differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap (angleMap 1 y)) 0 := by
  have h : angleMap (angleMap 1 y) = angleMap 1 ∘ fun v => y + v := by
    funext v; simp [angleMap, Circle.exp_add]
  unfold differential
  have hs : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun v : ℝ × ℝ => y + v :=
    (contDiff_const.add contDiff_id).contMDiff
  rw [h, mfderiv_comp_of_eq (x := (0 : ℝ × ℝ)) (y := y)
    ((contMDiff_angleMap 1).mdifferentiableAt (by simp)) (hs.mdifferentiableAt (by simp))
    (add_zero y)]
  rw [mfderiv_eq_fderiv, show fderiv ℝ (fun v : ℝ × ℝ => y + v) 0 = ContinuousLinearMap.id ℝ _ by
    rw [fderiv_const_add]; exact fderiv_id]
  have key : ∀ w, w = y → mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) y =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap 1) w).comp
          (ContinuousLinearMap.id ℝ (ℝ × ℝ)) := by
    rintro w rfl; exact (ContinuousLinearMap.comp_id _).symm
  exact key _ (add_zero y)

lemma nhds_le_map_angleMap (y : ℝ × ℝ) : 𝓝 (angleMap 1 y) ≤ map (angleMap 1) (𝓝 y) := by
  have h : IsOpenMap (angleMap 1) := by
    have := Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap
    rw [show angleMap 1 = Prod.map Circle.exp Circle.exp from
      funext fun v => by simp [angleMap, Prod.map]]
    exact this.prodMap this
  exact h.nhds_le y

/-- The standard orientation of the torus: the velocity of the longitude, then that of the
meridian, is a positive frame.

-/
def orientation : ManifoldOrientation ((𝓡 1).prod (𝓡 1)) Torus :=
  ManifoldOrientation.ofMap (M := ℝ × ℝ) (I := 𝓘(ℝ, ℝ × ℝ))
    (fun z => pushOrientation (LinearEquiv.ofBijective
      (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap z) 0).toLinearMap
      (differential_angleMap_bijective z)) planeOrientation)
    fun z => ⟨planeManifoldOrientation, angleMap 1, (Complex.arg z.1, Complex.arg z.2),
      Prod.ext (by simp [angleMap, Circle.exp_arg]) (by simp [angleMap, Circle.exp_arg]),
      ((contMDiff_angleMap 1).of_le (by simp)).contMDiffAt, nhds_le_map_angleMap _,
      Eventually.of_forall fun y => by
        rw [differential_angleMap_eq]
        exact preservesOrientation_push (LinearEquiv.ofBijective
          (differential 𝓘(ℝ, ℝ × ℝ) ((𝓡 1).prod (𝓡 1)) (angleMap (angleMap 1 y)) 0).toLinearMap
          (differential_angleMap_bijective _)) planeOrientation⟩

end Port.Skein.Torus
