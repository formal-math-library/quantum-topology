import Canon.Lemmas.Port.Skein.FramedLinkIsotopy
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.LocallyConvex.SeparatingDual
import Mathlib.Analysis.Normed.Module.HahnBanach
import Mathlib.Geometry.Manifold.MFDeriv.Atlas
import Mathlib.Topology.Covering.AddCircle
import Mathlib.Topology.Homotopy.Lifting
import Mathlib.Topology.Instances.AddCircle.Real
import Mathlib.Topology.Instances.Real.Lemmas
import Mathlib.Analysis.Convex.Contractible
import Canon.Lemmas.Port.Notions.Skein.Curves
import Canon.Lemmas.Port.Manifold.LocalDiffeomorph
import Canon.Lemmas.Port.Notions.Skein.Interval
import Canon.Lemmas.Port.Notions.Skein.FramedLink
import Mathlib.Geometry.Manifold.ContMDiffMFDeriv
import Mathlib.Geometry.Manifold.ContMDiff.Constructions
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.Geometry.Manifold.Algebra.Structures
import Mathlib.Geometry.Manifold.Diffeomorph

/-!
# Isotopy of simple closed curves is an equivalence relation

Two simple closed curves with the same points in a Hausdorff manifold differ by a smooth change of
parameter of degree `±1`. So the isotopies of `SimpleClosedCurve.IsIsotopic`, which fix the first
curve with its parameter and the last one only as a set, can be reversed and composed.
-/

noncomputable section

open scoped Manifold ContDiff Topology

namespace Port.SimpleClosedCurve

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- A change of parameter of degree `±1`. -/
structure IsParameterChange (u : ℝ → ℝ) : Prop where
  contDiff : ContDiff ℝ ∞ u
  deriv_ne_zero : ∀ t, deriv u t ≠ 0
  exists_shift : ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ t, u (t + 1) = u t + d

namespace IsParameterChange

variable {u : ℝ → ℝ}

lemma injective (hu : IsParameterChange u) : Function.Injective u := fun a b hab => by
  by_contra hne
  rcases lt_or_gt_of_ne hne with h | h
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h hu.contDiff.continuous.continuousOn hab
    exact hu.deriv_ne_zero c hc
  · obtain ⟨c, -, hc⟩ := exists_deriv_eq_zero h hu.contDiff.continuous.continuousOn hab.symm
    exact hu.deriv_ne_zero c hc

lemma apply_add_int (hu : IsParameterChange u) :
    ∃ d : ℤ, (d = 1 ∨ d = -1) ∧ ∀ t (k : ℤ), u (t + k) = u t + (k * d : ℤ) := by
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  refine ⟨d, hd, fun t k => ?_⟩
  induction k using Int.induction_on with
  | zero => simp
  | succ q ih => push_cast at ih ⊢; rw [← add_assoc, hud, ih]; ring
  | pred q ih =>
    push_cast at ih ⊢
    have := hud (t + (-(q : ℝ) - 1))
    rw [show t + (-(q : ℝ) - 1) + 1 = t + -(q : ℝ) by ring, ih] at this
    linear_combination -this

/-- A change of parameter reaches every parameter up to an integer. -/
lemma exists_eq_add_int (hu : IsParameterChange u) (w : ℝ) :
    ∃ t, ∃ n : ℤ, w = u t + n := by
  obtain ⟨d, hd, hud⟩ := hu.exists_shift
  have h1 := hud 0
  rw [zero_add] at h1
  refine (intermediate_value_uIcc hu.contDiff.continuous.continuousOn
    (show u 0 + Int.fract (w - u 0) * d ∈ Set.uIcc (u 0) (u 1) from ?_)).elim fun t ht => ?_
  · have h0 := Int.fract_nonneg (w - u 0)
    have h2 := (Int.fract_lt_one (w - u 0)).le
    rcases hd with rfl | rfl <;> rw [h1] <;> push_cast
    · exact Set.mem_uIcc_of_le (by linarith) (by linarith)
    · exact Set.mem_uIcc_of_ge (by linarith) (by linarith)
  · rcases hd with rfl | rfl
    · exact ⟨t, ⌊w - u 0⌋, by rw [ht.2, Int.fract]; push_cast; ring⟩
    · obtain ⟨t', ht'⟩ : ∃ t', u t' = u 0 + (Int.fract (w - u 0) - 1) := by
        refine (intermediate_value_uIcc hu.contDiff.continuous.continuousOn
          (show u 0 + (Int.fract (w - u 0) - 1) ∈ Set.uIcc (u 0) (u 1) from ?_)).elim
            fun s hs => ⟨s, hs.2⟩
        have h0 := Int.fract_nonneg (w - u 0)
        have h2 := (Int.fract_lt_one (w - u 0)).le
        rw [h1]; push_cast
        exact Set.mem_uIcc_of_ge (by linarith) (by linarith)
      exact ⟨t', ⌊w - u 0⌋ + 1, by rw [ht', Int.fract]; push_cast; ring⟩

end IsParameterChange

/-- The curve with its parameter changed. -/
def reparam (γ : SimpleClosedCurve I F) (u : ℝ → ℝ) (hu : IsParameterChange u) :
    SimpleClosedCurve I F where
  toFun t := γ (u t)
  contMDiff_toFun := γ.contMDiff_toFun.comp hu.contDiff.contMDiff
  periodic t := by
    obtain ⟨d, hd, hud⟩ := hu.exists_shift
    show γ.toFun (u (t + 1)) = γ.toFun (u t)
    rw [hud t]
    simpa using γ.periodic.int_mul d (u t)
  injective_mod s t h := by
    obtain ⟨k, hk⟩ := γ.injective_mod _ _ h
    obtain ⟨d, hd, hint⟩ := hu.apply_add_int
    refine ⟨k * d, hu.injective ?_⟩
    rw [hint, hk]
    rcases hd with rfl | rfl <;> push_cast <;> ring
  immersion t h := by
    have hv := curveVelocity_comp (I := I) (γ := γ.toFun) (h := u) (t := t)
      (γ.contMDiff_toFun.mdifferentiableAt (by simp)) (hu.contDiff.differentiable (by simp) t)
    have h' : curveVelocity I (γ.toFun ∘ u) t = 0 := h
    rw [h'] at hv
    exact γ.immersion (u t) ((smul_eq_zero.1 hv.symm).resolve_left (hu.deriv_ne_zero t))

lemma range_reparam (γ : SimpleClosedCurve I F) {u : ℝ → ℝ} (hu : IsParameterChange u) :
    (γ.reparam u hu).range = γ.range := by
  refine subset_antisymm (Set.range_subset_iff.2 fun t => ⟨u t, rfl⟩) ?_
  rintro _ ⟨w, rfl⟩
  obtain ⟨t, n, rfl⟩ := hu.exists_eq_add_int w
  exact ⟨t, by simpa [reparam] using (γ.periodic.int_mul n (u t)).symm⟩

variable [IsManifold I ∞ F] [T2Space F]

/-- One isotopy followed by another, with a pause in between: `Ψ 0`, with its parameter changed
by `u`, is `Φ 1`. -/
def IsIsotopic.concat (Φ Ψ : ℝ → SimpleClosedCurve I F) {u : ℝ → ℝ} (hu : IsParameterChange u)
    (s : ℝ) : SimpleClosedCurve I F :=
  if s ≤ 1 / 2 then Φ (Real.smoothTransition (3 * s))
  else (Ψ (Real.smoothTransition (3 * s - 2))).reparam u hu

end Port.SimpleClosedCurve
