/-
The value of two triangles at a lower neck, with one sign for all corners.
-/
import Canon.Lemmas.FloerTheory.RectangleSigns.ClassSums.EndSigns.RotatedValue
import Canon.Lemmas.RefinedNotions.SignedNaturality.Associativity.TurnSign

/-!
# Two triangles at the lower neck

At the lower neck of a rectangle the second triangle is read rotated twice in the turned frames.
The two signs multiply to those of the two triangles, next to minus the sign of the turn and one
sign of the parity of the third corner (Ozsváth and Szabó, *Holomorphic disks and topological
invariants for closed three-manifolds*, proof of Theorem 8.16, with signs).

## Main results

* `RefinedNotions.SignedNaturality.IsNormalisedSystem.lowerNeckValue_eq`: the value of the triangles.
-/

open Set Metric HeegaardFloer FloerAnalysis.Orientation
open FloerAnalysis (EndomorphismFamily TriangleClass puncturedTriangle triangleModuli rotateClass
  rotateFamily turnedUpperTriangle)
open FloerTheory.RectangleSigns
open FarFloer.Signs
open FarFloer.ContactIndependence (triangleStrip IsOverTriangle triangleOperator frameStructure
  triangleSections triangleTargets triangleForms TriangleOrientation IsTriangleLinearization)
open scoped Manifold ContDiff ENNReal

noncomputable section

namespace RefinedNotions.SignedNaturality.IsNormalisedSystem

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [Fact ((1 : ℝ≥0∞) ≤ 4)] [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X]
  {Ta Tb Tc Td : Set X}
  {s : (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {t : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) → SignFunction d}
  {sgn : (Fin 4 → Fin d → ℝ) → ∀ H : ℝ, ∀ hH : 1 / 5 ≤ H,
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → RectangleBorder d hH → ℤ}
  {𝒥ab 𝒥bc 𝒥cd 𝒥bd 𝒥bd' 𝒥ad : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X)}
  {oab : CoherentOrientation 𝒥ab Ta Tb} {obc : CoherentOrientation 𝒥bc Tb Tc}
  {ocd : CoherentOrientation 𝒥cd Tc Td} {obd : CoherentOrientation 𝒥bd Tb Td}
  {obd' : CoherentOrientation 𝒥bd' Tb Td} {oad : CoherentOrientation 𝒥ad Ta Td}
  {Jab Jbc Jcd Jbd Jbd' Jad : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) X}
  {𝒦₃ 𝒦₄ : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X)} {G₃ : Set ↥(Tb ∩ Tc)} {G₄ : Set ↥(Ta ∩ Tb)}

/-- **The value of two triangles at the lower neck**, the second read rotated twice in the turned
frames: minus the sign of the turn times the sign of the neck times the two signs. -/
theorem lowerNeckValue_eq (h : IsNormalisedSystem s t sgn) (hins : IsNormalised s)
    {μ : ℤ} (hμ : IsLowerNeckSign t sgn μ)
    {F : FramedQuadruple (d := d) Ta Tb Tc Td} (hF : F.ExtendsLocally)
    {K₃ K₄ : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} (hK₃ : IsTamedTriangleFamily Tb Tc Td K₃)
    (hK₄ : IsTamedTriangleFamily Ta Tb Td K₄)
    (hsq : ∀ z ∈ puncturedTriangle, ∀ q w, K₄ z q (K₄ z q w) = -w)
    (o₃ : TriangleOrientation obc ocd obd Jbc Jcd Jbd 𝒦₃ G₃)
    (o₄ : TriangleOrientation oab obd' oad Jab Jbd' Jad 𝒦₄ G₄) (hk₄ : K₄ ∈ 𝒦₄)
    {x : ↥(Ta ∩ Tb)} {y : ↥(Tb ∩ Tc)} {z : ↥(Tc ∩ Td)} {w : ↥(Tb ∩ Td)} {v : ↥(Ta ∩ Td)}
    (ψ₃ : TriangleClass Tb Tc Td (y : X) z w) {ψ₄ : TriangleClass Ta Tb Td (x : X) w v}
    (ho₄ : ∀ q g, o₄.sign ψ₄ K₄ q g = triangleOrientationSign t F.abd x.1 w.1 v.1 K₄ q g)
    (u : C(closedBall (0 : ℂ) 1, X)) {U : C(closedBall (0 : ℂ) 1, X)}
    (hU : U ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K₄ ψ₄) {r : StripRep d X}
    (hSc : IsTriangleFredholmFamily
      (triangleScalingOperator r (rotateFamily (rotateFamily K₄))) (Icc 0 1))
    (hr : IsOverTriangle r (rotateFamily (rotateFamily K₄)) (rotateClass (rotateClass ψ₄)))
    (hA : HasStructureEnds (frameStructure r (rotateFamily (rotateFamily K₄))))
    (hmap : ∀ p ∈ triangleStrip, r.map p = diskExtension (turnedUpperTriangle U) (stripPoint p))
    (hlin : IsTriangleLinearization r (rotateFamily (rotateFamily K₄)))
    (hb : (noBorder d).IsFraming (triangleOperator r (rotateFamily (rotateFamily K₄)))
      (triangleSections d) (triangleTargets d) (triangleForms d)) :
    o₃.triangleSign K₃ ψ₃ u * triangleOrientationSign t F.turned.acd w.1 v.1 x.1
        (rotateFamily (rotateFamily K₄)) r (noBorder d) =
      -turnSign F sgn x y z v * (μ * (-1) ^ (d * endParity (F.acd.bc.angle z)).val *
        (o₃.triangleSign K₃ ψ₃ u * o₄.triangleSign K₄ ψ₄ U)) := by
  obtain ⟨ρ, hρu, hρ⟩ := exists_isRotatedTriangleSign h.triangle.isModelSign
    (F.abd.ab.isGeneric _ x.2) (F.abd.bc.isGeneric _ w.2) (F.abd.ac.isGeneric _ v.2)
  rw [turnedUpper_sign_eq F hF o₄ hk₄ ho₄ h.strip hins h.triangle hK₄ hsq hU hρ hρu hSc hr hA hmap
    hlin hb]
  by_cases h₃ : o₃.triangleSign K₃ ψ₃ u = 0
  · simp [h₃]
  obtain ⟨r₃, b₃, hr₃, hb₃, he₃⟩ := exists_evenFraming_of_triangleSign o₃ h₃
  have hp := triangleParity_eq_of_framing h.triangle
    (I := fun a b c => endParity a + endParity b + endParity c + d)
    (fun a b c ha hb hc S f hS hf => triangleParity_eq ha hb hc hS hf) hF.bcd hK₃ hr₃ hb₃
  rw [ZMod.natCast_eq_zero_iff_even.2 he₃] at hp
  have e := hμ.2 _ _ _ _ _ (F.abc.ab.isGeneric _ x.2) (F.abc.bc.isGeneric _ y.2)
    (F.acd.bc.isGeneric _ z.2) (F.acd.ac.isGeneric _ v.2) (F.bd.isGeneric _ w.2) hp _ ρ
    (h.isTurnAt_turnSign x.2 y.2 z.2 v.2) hρ
  have e₂ := turnSign_mul_self (F := F) (sgn := sgn) x.1 y.1 z.1 v.1
  rw [← e]
  linear_combination -(ρ * (o₃.triangleSign K₃ ψ₃ u * o₄.triangleSign K₄ ψ₄ U)) * e₂

end RefinedNotions.SignedNaturality.IsNormalisedSystem

end
