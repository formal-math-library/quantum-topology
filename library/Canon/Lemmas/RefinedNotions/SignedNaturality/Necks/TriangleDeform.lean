/-
The orientation of the operators on the triangle along deformations of tamed families.
-/
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Reframe
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.ScaledZero
import Canon.Lemmas.FloerApplications.Signs.Triangle.Gauge.FamilyTransport
import Canon.Lemmas.FloerApplications.Signs.Triangle.Tamed.Families

/-!
# Orientations on the triangle along deformations

A continuous family of representatives of tamed families over one class transports their
orientations, also when the families are continuous in the charts only.  At the family `i` the
orientation is the one read in a gauge.

## Main results

* `RefinedNotions.SignedNecks.triangleOrientationSign_deform`: the law for deformations.
* `RefinedNotions.SignedNecks.triangleOrientationSign_complex`: the orientation at the family `i`.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer HeegaardFloer.PathCoefficients SingularInstanton FarFloer.Signs
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (gaugePotential transportSign_of_framing)
open FarFloer.ContactIndependence (IsOverTriangle IsContinuousTriangleFamily triangleOperator
  triangleSections triangleTargets triangleForms triangleStrip)

noncomputable section

namespace RefinedNotions.SignedNecks

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin d → ℂ) ω X] {Tα Tβ Tγ : Set X}
  {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v} {F : FramedTriple (d := d) Tα Tβ Tγ}
  {sgn : (Fin d → ℝ) → (Fin d → ℝ) → (Fin d → ℝ) →
    (ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)) → StripBorder d → ℤ} {b b' f : StripBorder d}

/-- **Deformations transport the orientation.** -/
theorem triangleOrientationSign_deform (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn)
    {r : ℝ → StripRep d X} {K : ℝ → EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X}
    (hr : ∀ τ ∈ Icc (0 : ℝ) 1,
      IsTamedTriangleFamily Tα Tβ Tγ (K τ) ∧ IsOverTriangle (r τ) (K τ) ψ)
    (hKc : ∀ x₀ : X, ContinuousOn (fun a : ℝ × ((ℝ × ℝ) × (Fin d → ℂ)) =>
      coefficients (fun _ => K a.1 (stripPoint a.2.1)) x₀ (0, a.2.2))
      (Icc 0 1 ×ˢ (triangleStrip ×ˢ (extChartAt 𝓘(ℝ, Fin d → ℂ) x₀).target)))
    (hc : IsContinuousTriangleFamily r K x y v)
    (hb : b.IsFraming (triangleOperator (r 0) (K 0)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    (hb' : b'.IsFraming (triangleOperator (r 1) (K 1)) (triangleSections d) (triangleTargets d)
      (triangleForms d))
    {σ : ℤ} (hσ : TransportSign (fun τ => triangleOperator (r τ) (K τ)) (triangleSections d)
      (triangleTargets d) (triangleForms d) b b' σ) :
    triangleOrientationSign sgn F x y v (K 1) (r 1) b' =
      σ * triangleOrientationSign sgn F x y v (K 0) (r 0) b := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hI : ∀ τ, scaledFamily 0 (K τ) = scaledFamily 0 (K 0) := fun τ => scaledFamily_zero_eq _ _
  have hL := isTriangleFredholmFamily_scaled hr hKc hc hF
  refine triangleOrientationSign_transport hF hsgn
    (fun τ hτ => (hr τ hτ).1.isOverTriangle_scaled (hr τ hτ).2 m0)
    (fun τ hτ => (hr τ hτ).1.triangleOperator_scaled_one (hr τ hτ).2) hL ?_ hb hb' hσ
  -- the transport at the family `i`
  intro k₀ k₁ G₀ G₁ f g ς hG₀ hG₁ hf hg hς
  have hop : ∀ τ, triangleScalingOperator (r τ) (K τ) 0 =
      triangleOperator (scaledTriangleRep (r τ) (K τ) 0) (scaledFamily 0 (K 0)) := fun τ => by
    rw [← hI τ]
  have hbot := hL.comp (γ := fun τ => (τ, (0 : ℝ)))
    (continuousOn_id.prodMk continuousOn_const) fun t ht => ⟨ht, m0⟩
  simp only [hop] at hf hg hς hbot
  exact triangleGaugeSign_transport hF hsgn (isComplexFamily_scaledFamily_zero _)
    (fun τ hτ => hI τ ▸ (hr τ hτ).1.isOverTriangle_scaled (hr τ hτ).2 m0)
    (isContinuousTriangleFamily_scaled_zero hr hKc hc) hbot hG₀ hG₁ hf hg hς

/-- **At the family `i`** the orientation is the one read in a gauge. -/
theorem triangleOrientationSign_complex (hF : F.ExtendsLocally) (hsgn : IsTriangleModelSigns sgn)
    {r : StripRep d X} {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {k : ℤ}
    {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)} (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hI : IsComplexFamily K) (hr : IsOverTriangle r K ψ) (hG : IsTriangleGauge F r x y v k G)
    (hf : f.IsFraming (triangleOperator r K) (triangleSections d) (triangleTargets d)
      (triangleForms d)) :
    triangleOrientationSign sgn F x y v K r f = triangleGaugeSign sgn F r x y v k G f := by
  have m0 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have h0 := hK.isOverTriangle_scaled hr m0
  have hL : IsTriangleFredholmFamily (triangleScalingOperator r K) (Icc 0 1) :=
    (isTriangleFredholmFamily_scaled (r := fun _ => r) (K := fun _ => K) (fun _ _ => ⟨hK, hr⟩)
      (fun x₀ => (hK.contDiffOn x₀).continuousOn.comp continuous_snd.continuousOn
        fun a ha => ha.2) (hK.isContinuousTriangleFamily_const hr) hF).comp
      (γ := fun t => ((0 : ℝ), t)) (continuousOn_const.prodMk continuousOn_id)
      fun t ht => ⟨m0, ht⟩
  -- scaling changes nothing
  have hsame : ∀ t, ∀ p ∈ triangleStrip, FarFloer.ContactIndependence.frameStructure r
      (scaledFamily t K) p = FarFloer.ContactIndependence.frameStructure r K p := fun t p hp => by
    refine congrArg (fun J : (Fin d → ℂ) →L[ℝ] (Fin d → ℂ) =>
      (r.coframe p).comp (J.comp (r.frame p))) ?_
    have e : FloerAnalysis.Scaling.modelMap (K (stripPoint p) (r.map p)) =
        FloerAnalysis.Scaling.mulI (Fin d → ℂ) := ContinuousLinearMap.ext (hI p hp _)
    exact (congrArg _ e).trans ((FloerAnalysis.Scaling.scaleToI_mulI t).trans e.symm)
  have hsq : ∀ p ∈ triangleStrip, FarFloer.ContactIndependence.frameStructure r K p *
      FarFloer.ContactIndependence.frameStructure r K p = -1 := fun p hp =>
    hK.frameStructure_mul_self hr hp
  have hconst : ∀ t, triangleScalingOperator r K t = triangleOperator r K := fun t =>
    triangleScalingOperator_of_eq (hsame t) hsq
  have hff : TransportSign (triangleScalingOperator r K) (triangleSections d)
      (triangleTargets d) (triangleForms d) f f 1 := by
    obtain ⟨L, hLc, hLz⟩ := hL
    exact transportSign_of_framing (triangleSpaces d) (fun t ht => (hLz t ht).1)
      (fun t ht => (hLz t ht).2) hLc fun t _ => by rw [hconst t]; exact hf
  have hG' : IsTriangleGauge F (scaledTriangleRep r K 0) x y v k G :=
    ⟨hG.contDiffOn, hG.bijective, hG.map_smul_I, hG.edge_one, hG.edge_lower, hG.edge_upper,
      hG.left, hG.corner, hG.right⟩
  rw [triangleOrientationSign_eq h0 hL hsgn hG' (by rw [hconst 0]; exact hf) hff, one_mul]
  obtain ⟨ha, hb, hc⟩ := isGeneric_corners (F := F) hr k
  refine (hsgn _ _ _ ha hb hc).congr ha hb hc (hG.isTrianglePotential hr hI) (fun p hp => ?_)
    (hG.isTriangleFraming hr hI hf)
  simp only [gaugePotential, scaledTriangleRep_potential_of_eq (hsame 0 p hp) (hsq p hp)]
  rfl

end RefinedNotions.SignedNecks

end
