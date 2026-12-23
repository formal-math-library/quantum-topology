/-
Path classes of a connected space in one group.
-/
import Canon.Lemmas.Topology.BruschlinskyPairing
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# A gauge for path classes

Chosen paths from a base point turn every class of paths of a path connected space into an element
of the fundamental group at that point, multiplicatively and without loss between given ends. So
equations between runs and routes with various ends are equations in one group, and the winding of
a map to the circle along a loop is read there.

## Main results

* `Manifold3.SeifertIsotopy.exists_pathGauge`
-/

open Set Function Topology
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X : Type*} [TopologicalSpace X]

/-- The winding along a loop seen from another point by a path. -/
theorem loopDegree_conj_path (u : C(X, Circle)) {x₀ x : X} (p : Path x₀ x) (l : Path x x) :
    Bruschlinsky.loopDegree x₀ u (FundamentalGroup.fromPath
        (Path.Homotopic.Quotient.mk ((p.trans l).trans p.symm))) =
      Bruschlinsky.loopDegree x u (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)) := by
  have hcov := Circle.isCoveringMap_exp
  have hlift : ∀ {y z : X} (q : Path y z) (r : ℝ), Circle.exp r = u y →
      ∃ ℓ : C(I, ℝ), ℓ 0 = r ∧ ∀ s, Circle.exp (ℓ s) = u (q s) := fun {y z} q r hr =>
    ⟨hcov.liftPath (u.comp q.toContinuousMap) r (by simp [hr]), hcov.liftPath_zero ..,
      congrFun (hcov.liftPath_lifts (u.comp q.toContinuousMap) r (by simp [hr]))⟩
  obtain ⟨r, hr⟩ := Circle.exp_surjective (u x₀)
  obtain ⟨f, hf0, hf⟩ := hlift p r hr
  obtain ⟨g, hg0, hg⟩ := hlift l (f 1) (by rw [hf, p.target])
  obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1
    (show Circle.exp (g 1) = Circle.exp (f 1) by rw [hg, hf, l.target, p.target])
  simp only [Bruschlinsky.loopDegree_apply]
  refine Eq.trans (b := Multiplicative.ofAdd k) ?_ ?_
  · let A : Path r (g 1) :=
      ((⟨f, hf0, rfl⟩ : Path r (f 1)).trans (⟨g, hg0, rfl⟩ : Path (f 1) (g 1)))
    let F : Path r (r + k * (2 * π)) := A.trans
      ⟨⟨fun s => f (unitInterval.symm s) + k * (2 * π), by fun_prop⟩, by simp [hk],
        by simp [hf0]⟩
    refine (Circle.fundamentalGroupEquiv_apply_eq_iff (((p.trans l).trans p.symm).map u.continuous)
      F.toContinuousMap (fun t => ?_) k).2 (by simp)
    simp only [F, A, Path.coe_toContinuousMap, Path.map_coe, comp_apply, Path.trans_apply]
    split_ifs
    · exact hf _
    · exact hg _
    · show Circle.exp (f (unitInterval.symm _) + k * (2 * π)) = _
      rw [Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one, hf]
      rfl
  · exact ((Circle.fundamentalGroupEquiv_apply_eq_iff (l.map u.continuous) g hg k).2
      (by rw [hg0, hk])).symm

/-- **A gauge for the path classes.** Every class has a value in the fundamental group at the
base point, multiplicative, one to one between given ends, and with the winding of every loop
reversed. -/
theorem exists_pathGauge [PathConnectedSpace X] (x₀ : X) :
    ∃ V : ∀ {x y : X}, Path.Homotopic.Quotient x y → FundamentalGroup X x₀,
      (∀ {x y z : X} (p : Path.Homotopic.Quotient x y) (p' : Path.Homotopic.Quotient y z),
        V (p.trans p') = V p * V p') ∧
      (∀ x : X, V (Path.Homotopic.Quotient.refl x) = 1) ∧
      (∀ {x y : X} (p : Path.Homotopic.Quotient x y), V p.symm = (V p)⁻¹) ∧
      (∀ {x y : X} (p p' : Path.Homotopic.Quotient x y), V p = V p' → p = p') ∧
      ∀ (u : C(X, Circle)) {x : X} (l : Path x x),
        Bruschlinsky.loopDegree x₀ u (V (Path.Homotopic.Quotient.mk l)) =
          (Bruschlinsky.loopDegree x u
            (FundamentalGroup.fromPath (Path.Homotopic.Quotient.mk l)))⁻¹ := by
  let τ : ∀ x : X, Path.Homotopic.Quotient x₀ x := fun x =>
    Path.Homotopic.Quotient.mk (PathConnectedSpace.somePath x₀ x)
  let V : ∀ {x y : X}, Path.Homotopic.Quotient x y → FundamentalGroup X x₀ := fun {x y} p =>
    (FundamentalGroup.fromPath (((τ x).trans p).trans (τ y).symm))⁻¹
  have hmul : ∀ {x y z : X} (p : Path.Homotopic.Quotient x y)
      (p' : Path.Homotopic.Quotient y z), V (p.trans p') = V p * V p' := by
    intro x y z p p'
    simp only [V]
    rw [← mul_inv_rev, FundamentalGroup.mul_def]
    congr 2
    simp [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm _)]
  have hone : ∀ x : X, V (Path.Homotopic.Quotient.refl x) = 1 := fun x => by
    have h := hmul (Path.Homotopic.Quotient.refl x) (Path.Homotopic.Quotient.refl x)
    rw [Path.Homotopic.Quotient.refl_trans] at h
    exact mul_eq_left.1 h.symm
  refine ⟨V, hmul, hone, fun p => ?_, fun {x y} p p' h => ?_, fun u x l => ?_⟩
  · refine eq_inv_of_mul_eq_one_left ?_
    rw [← hmul, Path.Homotopic.Quotient.symm_trans, hone]
  · simp only [V, inv_inj] at h
    have h' : ((τ x).trans p).trans (τ y).symm = ((τ x).trans p').trans (τ y).symm := h
    have h'' := congrArg (fun q => ((τ x).symm.trans q).trans (τ y)) h'
    simpa [Path.Homotopic.Quotient.trans_assoc, ← Path.Homotopic.Quotient.trans_assoc
      (Path.Homotopic.Quotient.symm _)] using h''
  · simp only [V, τ, map_inv, inv_inj]
    rw [← Path.Homotopic.Quotient.mk_trans, ← Path.Homotopic.Quotient.mk_symm,
      ← Path.Homotopic.Quotient.mk_trans]
    exact loopDegree_conj_path u _ l

end Manifold3.SeifertIsotopy

end
