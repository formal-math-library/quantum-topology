import Canon.Other.Proofs.CharacterVariety.BoundaryClass
import Canon.Other.Proofs.Lemmas.Knot.TorusClass
import Canon.Other.Proofs.Lemmas.Manifold.BasePointPath
import Canon.Other.Proofs.Lemmas.Manifold.Isotopy
import Canon.Other.Proofs.Lemmas.Manifold.Slope
import Canon.Other.Proofs.Lemmas.Topology.CircleWinding

/-!
# Classes of simple closed curves on the torus

A curve isotopic to `p μ + q λ` has its class, and a curve inside `p' μ + q' λ` can have the
class of `p μ + q λ` only for proportional pairs.
-/

noncomputable section

open Topology Set

namespace Canon.CharacterVariety

/-- A curve of the slope `p / q` has the class of `p μ + q λ` up to sign. -/
theorem hasClassUpToSign_of_isRepresentedBy {p q : ℤ} (h : IsCoprime p q) {C : Set Torus}
    (hC : (Slope.ofCoprime p q h).IsRepresentedBy C) :
    HasClassUpToSign C (torusBaseClass p q) := by
  obtain ⟨_, e⟩ := hC
  obtain ⟨φ, hφ, hφC⟩ : AreAmbientIsotopic C (range (torusCurve p q)) := Quotient.exact e
  have hcont : Continuous (torusCurve p q) := (torusCurve p q).continuous
  let c : C(Circle, Torus) := (⟨φ.symm, φ.symm.continuous⟩ : C(Torus, Torus)).comp (torusCurve p q)
  have hc : IsEmbedding c := φ.symm.isEmbedding.comp
    (hcont.isClosedEmbedding (torusCurve_injective h)).isEmbedding
  have hr : range c = C := by
    rw [ContinuousMap.coe_comp, range_comp, ← hφC, ← image_comp]
    exact (image_congr fun x _ => φ.symm_apply_apply x).trans (image_id _)
  have hhom : (torusCurve p q).Homotopic c := by
    have h2 := ((AreIsotopic.symm_congr hφ).homotopic_comp (ContinuousMap.id Torus)).comp
      (ContinuousMap.Homotopic.refl (torusCurve p q))
    exact h2
  obtain ⟨γ, hγ⟩ := exists_mulEquiv_of_homotopic hhom (x := (1 : Circle))
    (show torusCurve p q 1 = (1 : Torus) by simp [torusCurve, Prod.ext_iff]) rfl
  refine ⟨c, hc, hr, γ, Or.inl ((MulEquiv.symm_apply_eq _).2 ?_)⟩
  refine Eq.trans ?_ (hγ (FundamentalGroup.fromPath ⟦circlePath⟧)).symm
  rw [FundamentalGroup.mapOfEq_apply]
  exact (Path.Homotopic.Quotient.cast_rfl_rfl _).symm

/-- The character `(z, w) ↦ z ^ a * w ^ b` takes `p μ + q λ` to the loop of winding number
`q a + p b`. -/
theorem mapOfEq_character (a b p q : ℤ)
    (h : (⟨fun x => x.1 ^ a * x.2 ^ b, by fun_prop⟩ : C(Torus, Circle)) 1 = 1) :
    FundamentalGroup.mapOfEq _ h (torusBaseClass p q) =
      FundamentalGroup.fromPath (.mk (Circle.powerLoop (q * a + p * b))) := by
  refine (mapOfEq_comp _ (torusCurve p q) _ h (by simp [torusCurve]) _).trans ?_
  refine (FundamentalGroup.mapOfEq_apply _ _ _).trans ?_
  refine congrArg Path.Homotopic.Quotient.mk (Path.ext (funext fun t => ?_))
  show (Circle.exp (2 * Real.pi * t) ^ q) ^ a * (Circle.exp (2 * Real.pi * t) ^ p) ^ b =
    Circle.exp _
  rw [← zpow_mul, ← zpow_mul, ← zpow_add, ← Circle.exp_zsmul, zsmul_eq_mul]
  congr 1
  ring

/-- Only `0 μ + 0 λ` has the trivial class. -/
theorem torusBaseClass_eq_one_iff {p q : ℤ} : torusBaseClass p q = 1 ↔ p = 0 ∧ q = 0 := by
  refine ⟨fun h => ?_, fun ⟨hp, hq⟩ => by rw [hp, hq, torusBaseClass_zero]⟩
  have key : ∀ a b : ℤ, q * a + p * b = 0 := fun a b => Circle.powerLoop_eq_one_iff.1 <| by
    rw [← mapOfEq_character a b p q (by simp), h, map_one]
  exact ⟨by simpa using key 0 1, by simpa using key 1 0⟩

end Canon.CharacterVariety
