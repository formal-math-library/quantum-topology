import Canon.Lemmas.Port.Manifold.ClosedBall
import Canon.Lemmas.Port.Notions.Manifold.FirstHomology
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Manifold.TopologicalOrientability
import Canon.Lemmas.Port.Notions.Manifold.Surface
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The annulus as a surface

The annulus `S¹ × [0, 1]` is a surface of type `(0, 2)`.
-/

noncomputable section

open Set Metric Topology
open scoped unitInterval Manifold

namespace Port

namespace Annulus

/-- The open part of the annulus in the plane. -/
def shell : Set ℂ := {w | 1 < ‖w‖ ∧ ‖w‖ < 2}

/-- The open annulus as a subset of the plane. -/
def interiorEquiv :
    {p : Circle × I // 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} ≃ₜ shell where
  toFun p := ⟨(1 + (p.1.2 : ℝ)) * (p.1.1 : ℂ), by
    have h : ‖(1 + (p.1.2 : ℝ) : ℂ) * (p.1.1 : ℂ)‖ = 1 + p.1.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.1])]
    show 1 < _ ∧ _ < 2
    rw [h]
    constructor <;> linarith [p.2.1, p.2.2]⟩
  invFun w := ⟨(⟨(w : ℂ) / ‖(w : ℂ)‖, mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self]
      linarith [w.2.1])⟩, ⟨‖(w : ℂ)‖ - 1, by constructor <;> linarith [w.2.1, w.2.2]⟩),
    by constructor <;> simp <;> linarith [w.2.1, w.2.2]⟩
  left_inv p := by
    have h : ‖(1 + (p.1.2 : ℝ) : ℂ) * (p.1.1 : ℂ)‖ = 1 + p.1.2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, ← Complex.ofReal_one, ← Complex.ofReal_add,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos (by linarith [p.2.1])]
    refine Subtype.ext (Prod.ext (Subtype.ext ?_) (Subtype.ext ?_))
    · simp only [h]
      push_cast
      exact mul_div_cancel_left₀ _ (by exact_mod_cast (by linarith [p.2.1] : (1 + (p.1.2 : ℝ)) ≠ 0))
    · simp only [h]
      ring
  right_inv w := by
    refine Subtype.ext ?_
    show (1 + ((‖(w : ℂ)‖ - 1 : ℝ) : ℂ)) * ((w : ℂ) / ‖(w : ℂ)‖) = w
    have : (‖(w : ℂ)‖ : ℂ) ≠ 0 := by
      exact_mod_cast (by linarith [w.2.1] : ‖(w : ℂ)‖ ≠ 0)
    push_cast
    rw [add_sub_cancel, mul_div_cancel₀ _ this]
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine Continuous.subtype_mk (Continuous.prodMk (Continuous.subtype_mk ?_ _)
      (Continuous.subtype_mk (by fun_prop) _)) _
    refine Continuous.div (by fun_prop) (by fun_prop) fun w => ?_
    exact_mod_cast (by linarith [w.2.1] : ‖(w : ℂ)‖ ≠ 0)

lemma isOpen_inner : IsOpen {p : Circle × I | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} :=
  have h : Continuous fun p : Circle × I => (p.2 : ℝ) := by fun_prop
  (isOpen_lt continuous_const h).inter (isOpen_lt h continuous_const)

lemma exists_interior_chart : ∃ e : OpenPartialHomeomorph (Circle × I) (EuclideanSpace ℝ (Fin 2)),
    e.source = {p | 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1} := by
  let U : TopologicalSpace.Opens (Circle × I) := ⟨_, isOpen_inner⟩
  have hU : Nonempty U := ⟨⟨(1, ⟨1 / 2, by norm_num⟩), by
    show 0 < (1 / 2 : ℝ) ∧ (1 / 2 : ℝ) < 1
    norm_num⟩⟩
  have hs : IsOpen shell :=
    (isOpen_lt continuous_const continuous_norm).inter (isOpen_lt continuous_norm continuous_const)
  let j : U → EuclideanSpace ℝ (Fin 2) := fun p =>
    Complex.orthonormalBasisOneI.repr (interiorEquiv p).1
  have hj : IsOpenEmbedding j :=
    Complex.orthonormalBasisOneI.repr.toHomeomorph.isOpenEmbedding.comp
      (hs.isOpenEmbedding_subtypeVal.comp interiorEquiv.isOpenEmbedding)
  exact ⟨(U.openPartialHomeomorphSubtypeCoe hU).symm.trans (hj.toOpenPartialHomeomorph j),
    by simp [U]⟩

/-- The vector of the half-plane with coordinates `a ≥ 0` and `b`. -/
def halfPoint (a b : ℝ) : EuclideanHalfSpace 2 :=
  ⟨!₂[max a 0, b], by simp⟩

/-- A chart at the lower boundary, away from the angle `π`. -/
def lowerChart : OpenPartialHomeomorph (Circle × I) (EuclideanHalfSpace 2) where
  toFun p := halfPoint p.2 (Complex.arg p.1)
  invFun v := (Circle.exp (v.1 1), Set.projIcc 0 1 zero_le_one (v.1 0))
  source := {p | (p.1 : ℂ) ∈ Complex.slitPlane ∧ (p.2 : ℝ) < 1}
  target := {v | v.1 0 < 1 ∧ -Real.pi < v.1 1 ∧ v.1 1 < Real.pi}
  map_source' p hp := by
    refine ⟨by simp [halfPoint, max_eq_left p.2.2.1, hp.2], ?_, ?_⟩
    · simp [halfPoint, Complex.neg_pi_lt_arg]
    · simp only [halfPoint]
      simpa using lt_of_le_of_ne (Complex.arg_le_pi _) (Complex.slitPlane_arg_ne_pi hp.1)
  map_target' v hv := by
    refine ⟨?_, ?_⟩
    · rw [Complex.mem_slitPlane_iff_arg]
      exact ⟨by rw [Circle.arg_exp hv.2.1 hv.2.2.le]; exact hv.2.2.ne, Circle.coe_ne_zero _⟩
    · rw [Set.projIcc_of_mem _ ⟨v.2, hv.1.le⟩]
      exact hv.1
  left_inv' p hp := by
    refine Prod.ext ?_ ?_
    · simp [halfPoint, Circle.exp_arg]
    · simp [halfPoint, max_eq_left p.2.2.1]
  right_inv' v hv := by
    refine Subtype.ext ?_
    ext i
    fin_cases i
    · simp [halfPoint, Set.projIcc_of_mem _ ⟨v.2, hv.1.le⟩, v.2]
    · show Complex.arg (Circle.exp (v.1 1)) = v.1 1
      exact Circle.arg_exp hv.2.1 hv.2.2.le
  open_source :=
    (Complex.isOpen_slitPlane.preimage (f := fun p : Circle × I => (p.1 : ℂ)) (by fun_prop)).inter
      (isOpen_lt (f := fun p : Circle × I => (p.2 : ℝ)) (by fun_prop) continuous_const)
  open_target :=
    have h0 : Continuous fun v : EuclideanHalfSpace 2 => v.1 0 := by fun_prop
    have h1 : Continuous fun v : EuclideanHalfSpace 2 => v.1 1 := by fun_prop
    (isOpen_lt h0 continuous_const).inter
      ((isOpen_lt continuous_const h1).inter (isOpen_lt h1 continuous_const))
  continuousOn_toFun := by
    have hF : Continuous fun q : ℝ × ℝ => halfPoint q.1 q.2 := by
      unfold halfPoint
      fun_prop
    refine hF.comp_continuousOn (((by fun_prop : Continuous fun p : Circle × I => (p.2 : ℝ))
      ).continuousOn.prodMk fun p hp => ContinuousAt.continuousWithinAt ?_)
    exact (Complex.continuousAt_arg hp.1).comp (f := fun q : Circle × I => (q.1 : ℂ))
      (by fun_prop)
  continuousOn_invFun := Continuous.continuousOn
    ((Circle.exp.continuous.comp (by fun_prop)).prodMk (continuous_projIcc.comp (by fun_prop)))

lemma exists_boundary_chart (p : Circle × I) (hp : (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1) :
    ∃ e : OpenPartialHomeomorph (Circle × I) (EuclideanHalfSpace 2),
      p ∈ e.source ∧ (e p).val 0 = 0 := by
  obtain ⟨h, hh⟩ : ∃ h : Circle × I ≃ₜ Circle × I, h p = (1, 0) := by
    rcases hp with h | h
    · exact ⟨(Homeomorph.mulLeft p.1⁻¹).prodCongr (Homeomorph.refl I),
        Prod.ext (inv_mul_cancel p.1) (Subtype.ext h)⟩
    · exact ⟨(Homeomorph.mulLeft p.1⁻¹).prodCongr unitInterval.symmHomeomorph,
        Prod.ext (inv_mul_cancel p.1) (Subtype.ext (by simp [unitInterval.symm, h]))⟩
  refine ⟨h.toOpenPartialHomeomorph.trans lowerChart, ?_, ?_⟩
  · show p ∈ (univ : Set (Circle × I)) ∩ h ⁻¹' lowerChart.source
    refine ⟨trivial, ?_⟩
    show ((h p).1 : ℂ) ∈ Complex.slitPlane ∧ ((h p).2 : ℝ) < 1
    rw [hh]
    simp [Complex.slitPlane]
  · show (halfPoint (h p).2 (Complex.arg (h p).1)).val 0 = 0
    rw [hh]
    simp [halfPoint]

lemma manifold : IsTopologicalManifoldWithBoundary 2 (Circle × I) := by
  refine ⟨inferInstance, inferInstance, fun p => ?_⟩
  obtain ⟨e, he⟩ := exists_interior_chart
  by_cases h : 0 < (p.2 : ℝ) ∧ (p.2 : ℝ) < 1
  · exact exists_halfSpace_chart_of_mem_manifoldInterior ⟨e, he ▸ h⟩
  · refine (exists_boundary_chart p ?_).imp fun _ he => he.1
    rcases p.2.2.1.eq_or_lt with h0 | h0
    · exact Or.inl h0.symm
    · exact Or.inr (le_antisymm p.2.2.2 (not_lt.1 fun h1 => h ⟨h0, h1⟩))

lemma mem_boundary_iff (p : Circle × I) :
    p ∈ manifoldBoundary 2 (Circle × I) ↔ (p.2 : ℝ) = 0 ∨ (p.2 : ℝ) = 1 := by
  refine ⟨fun hp => ?_, fun h => manifold.mem_manifoldBoundary_iff.2 (exists_boundary_chart p h)⟩
  by_contra hne
  push Not at hne
  obtain ⟨e, he⟩ := exists_interior_chart
  exact hp ⟨e, he ▸ ⟨lt_of_le_of_ne p.2.2.1 hne.1.symm, lt_of_le_of_ne p.2.2.2 hne.2⟩⟩

end Annulus

end Port

end
