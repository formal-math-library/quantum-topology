/-
The displacements of the curves of a manifold with torus boundary.
-/
import Canon.BorderedFloer.TorusBoundary
import Canon.Lemmas.BorderedFloer.CurveExistence.Reduction
import Canon.Lemmas.BorderedFloer.GenericStructure
import Canon.Lemmas.Supplements.BorderedFloer.GradedCurves
import Canon.Lemmas.Supplements.BorderedFloer.GradedDiagram

/-!
# The homology classes of the curves of a manifold

The curves that represent the type D invariant of a three-manifold with torus boundary are, in the
homology of the manifold, of finite order: every map of the manifold to the circle has degree zero
along them.

## Main results

* `Supplements.TypeDGrading.displacement_of_isTorusCFD`: the degree along a curve.
-/

open Set BorderedFloer BorderedFloer.TorusPart BorderedFloer.GeneratorCount
open BorderedFloer.PointedMatchedCircle BorderedFloer.PuncturedTorus CurveExistence
open BorderedFloer.AnalyticDiagramTest (torusCircle)
open scoped Manifold ContDiff Real

namespace Supplements.TypeDGrading

variable {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {φ : ℝ × ℝ → M} {G : Type*} [Fintype G] [DecidableEq G] {N : TypeD G}

/-- **The degrees along the curves of a manifold vanish.**  If the type D invariant of a manifold
with torus boundary is that of a collection of curves, a map of the manifold to the circle with the
degrees `a` along `α` and `b` along `β` satisfies `p b + q a = 0` for the displacement `(p, q)` of
every curve. -/
theorem displacement_of_isTorusCFD (hN : IsTorusCFD φ N) (f : C(M, Circle)) {α β : C(Circle, M)}
    (hα : ∀ t : ℝ, α (Circle.exp (2 * π * t)) = φ (0, t))
    (hβ : ∀ t : ℝ, β (Circle.exp (2 * π * t)) = φ (t, 0)) {r : ℕ} {C : Fin r → DecoratedCurve}
    (hC : IsTypeDOfCurves N C (Homeomorph.refl (ℝ × ℝ))) (c : Fin r) {p : ℤ × ℤ}
    (hp : ∀ t, (C c).curve (t + 1) = (C c).curve t + latticePoint p) :
    p.1 * Circle.degree (f.comp β) + p.2 * Circle.degree (f.comp α) = 0 := by
  obtain ⟨-, o, ψ, D, X, -, hψ, ⟨H, hrep, -, hgen⟩, hX, e⟩ := hN
  obtain ⟨V, -, -, -, J, -, D', hD', e'⟩ := exists_of_holdsForGenericStructure H hgen
  obtain ⟨F, A, B, κ, hL, hκ⟩ := SurfaceLogs.exists_isLog hrep f
  obtain ⟨h, hh⟩ := exists_isGrading hD' hL
  -- the invariant is the graded structure
  have hpart : (typeDPart D).IsHomotopyEquivalent X := by
    refine typeDPart_isHomotopyEquivalent (Equiv.refl _) (fun x => ?_) (fun x => ?_) fun x y =>
      Subtype.ext (Matrix.ext fun i j => ?_)
    · rw [(hX x).1]
      split_ifs <;> rfl
    · have key : ∀ a : ZMod 2,
          a = if (if a = 0 then {1} else {0} : Finset (Fin 2)) = {1} then 0 else 1 := by decide
      rw [(hX x).1]
      exact key _
    · rw [algebraPart_apply]
      split_ifs with hij
      · exact (hX x).2 y i j
      · exact (X.δ x y).2.1 i j (not_le.1 hij)
  have hC' : IsTypeDOfCurves (typeDPart D') C (Homeomorph.refl (ℝ × ℝ)) := by
    obtain ⟨hH, k, w, P, hw, hi, hδ, hP⟩ := hC
    exact ⟨hH, k, w, P, hw, hi, hδ, isHomotopyEquivalent_trans (isHomotopyEquivalent_symm
      (isHomotopyEquivalent_trans e (isHomotopyEquivalent_trans (isHomotopyEquivalent_symm hpart)
        (isHomotopyEquivalent_typeDPart e')))) hP⟩
  -- the closed cores
  have hturn : pointTurn (0 : Fin (4 * 1)) = 1 / 8 ∧ pointTurn (1 : Fin (4 * 1)) = 3 / 8 ∧
      pointTurn (2 : Fin (4 * 1)) = 5 / 8 ∧ pointTurn (3 : Fin (4 * 1)) = 7 / 8 := by
    norm_num [pointTurn]
  have h0 : κ 2 = κ 0 + Circle.degree (f.comp (α.comp ⟨fun z => z⁻¹, continuous_inv⟩)) := by
    refine hκ 0 _ fun r hr => ⟨?_, ?_⟩
    · rw [hturn.1, (hψ r hr).1, ← hα]
      exact congrArg α ((Circle.exp_neg _).symm.trans (congrArg _ (by ring)))
    · refine Eq.trans ?_ (congrArg (fun t => ψ (Surface.polar torusCircle r t)) hturn.2.2.1.symm)
      rw [(hψ r hr).2.2.1, ← hα]
      exact congrArg α ((Circle.exp_neg _).symm.trans (congrArg _ (by ring)))
  have h1 : κ 3 = κ 1 + Circle.degree (f.comp β) := by
    refine hκ 1 _ fun r hr => ⟨?_, ?_⟩
    · rw [hturn.2.1, (hψ r hr).2.1, ← hβ]
      exact congrArg β (congrArg _ (by ring))
    · refine Eq.trans ?_ (congrArg (fun t => ψ (Surface.polar torusCircle r t)) hturn.2.2.2.symm)
      rw [(hψ r hr).2.2.2, ← hβ]
      exact congrArg β (congrArg _ (by ring))
  have hinv : Circle.degree (f.comp (α.comp ⟨fun z => z⁻¹, continuous_inv⟩)) =
      -Circle.degree (f.comp α) := by
    have h2 := Circle.degree_zpow (-1)
    simp only [zpow_neg, zpow_one] at h2
    rw [← ContinuousMap.comp_assoc, Circle.degree_comp, h2, mul_neg_one]
  have key := displacement_relation hh hC' c hp
  have key : p.1 * (κ 1 - κ 3) + p.2 * (κ 2 - κ 0) = 0 := key
  rw [h0, h1, hinv] at key
  linarith

end Supplements.TypeDGrading
