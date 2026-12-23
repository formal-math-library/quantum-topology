import Canon.Lemmas.Port.Notions.Knot.SurgeryCoefficient
import Canon.Lemmas.Port.Manifold.Topological
import Mathlib.AlgebraicTopology.FundamentalGroupoid.Basic
import Canon.Lemmas.Port.Notions.Manifold.ThreeManifold.Incompressible
import Canon.Lemmas.Port.Manifold.Surface.Transport

/-!
# Boundary slopes under changes of the tube

A homeomorphism of exteriors that, on the boundary tori, keeps a slope carries a surface with
that boundary slope to another one.
-/

noncomputable section

open Set Topology Metric
open scoped unitInterval

namespace Port

/-- An isotopy of the torus keeps the slopes of curves. -/
theorem Slope.IsRepresentedBy.image {s : Slope} {C : Set Torus} (h : s.IsRepresentedBy C)
    {ψ : Torus ≃ₜ Torus} (hψ : AreIsotopic (Homeomorph.refl Torus) ψ) :
    s.IsRepresentedBy (ψ '' C) := by
  obtain ⟨hC, rfl⟩ := h
  obtain ⟨c, hc, hr, hn⟩ := id hC
  refine ⟨⟨(ψ : C(Torus, Torus)).comp c, ψ.isEmbedding.comp hc, ?_, fun hnull => hn ?_⟩,
    (Quotient.sound (show AreAmbientIsotopic C (ψ '' C) from ⟨ψ, hψ, rfl⟩)).symm⟩
  · rw [ContinuousMap.coe_comp, range_comp, hr]
    rfl
  · have := hnull.comp_right (ψ.symm : C(Torus, Torus))
    rwa [show (ψ.symm : C(Torus, Torus)).comp ((ψ : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => ψ.symm_apply_apply _] at this

/-- The reversal of both factors of the torus keeps every slope `p / q`. -/
theorem Slope.IsRepresentedBy.inv {r : OnePoint ℚ} {C : Set Torus}
    (h : (Slope.ofRat r).IsRepresentedBy C) :
    (Slope.ofRat r).IsRepresentedBy (Homeomorph.inv Torus '' C) := by
  obtain ⟨p, q, hpq, hr⟩ : ∃ p q, ∃ hpq : IsCoprime p q, Slope.ofRat r = Slope.ofCoprime p q hpq := by
    cases r with
    | infty => exact ⟨1, 0, isCoprime_one_left, rfl⟩
    | coe r => exact ⟨r.num, r.den, Rat.isCoprime_num_den r, rfl⟩
  rw [hr] at h ⊢
  obtain ⟨hC, e⟩ := h
  obtain ⟨c, hc, hcr, hn⟩ := id hC
  obtain ⟨φ, ⟨F, hF, hF0, hF1⟩, hφC⟩ :
      AreAmbientIsotopic C (range (torusCurve p q)) := Quotient.exact e
  let i := Homeomorph.inv Torus
  have hrange : i '' range (torusCurve p q) = range (torusCurve p q) := by
    rw [← range_comp, show i ∘ torusCurve p q = torusCurve p q ∘ fun z : Circle => z⁻¹ from
      funext fun z => by simp [i, torusCurve, inv_zpow], inv_surjective.range_comp]
  have hiso : AreAmbientIsotopic (i '' C) (range (torusCurve p q)) := by
    refine ⟨(i.trans φ).trans i, ⟨(((Homeomorph.refl I).prodCongr i).trans F).trans
      ((Homeomorph.refl I).prodCongr i), fun x => hF _, fun x => ?_, fun x => ?_⟩, ?_⟩
    · simp [hF0, i]
    · simp [hF1, i]
    · rw [← hrange, ← hφC, ← image_comp, ← image_comp]
      exact image_congr fun x _ => by simp [i]
  refine ⟨⟨(i : C(Torus, Torus)).comp c, i.isEmbedding.comp hc, ?_, fun hnull => hn ?_⟩,
    Quotient.sound hiso⟩
  · rw [ContinuousMap.coe_comp, range_comp, hcr]
    rfl
  · have := hnull.comp_right (i.symm : C(Torus, Torus))
    rwa [show (i.symm : C(Torus, Torus)).comp ((i : C(Torus, Torus)).comp c) = c from
      ContinuousMap.ext fun z => i.symm_apply_apply _] at this

end Port

end
