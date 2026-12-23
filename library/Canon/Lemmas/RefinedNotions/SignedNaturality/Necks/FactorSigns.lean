/-
The signs of split triangles with a fixed triangle as second factor.
-/
import Canon.Lemmas.FloerApplications.ContactIndependence.LinearizationFrameChange
import Canon.Lemmas.FloerApplications.Signs.Triangle.Assembly.Reframe
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.CornerSigns
import Canon.Lemmas.RefinedNotions.SignedNaturality.Necks.SplitSign

/-!
# A fixed second factor

Representatives along one map have gauges with one potential.  So a rigid triangle of a complex
family changes the signs of the joined normal forms by one sign and the signs of the three corners,
in whatever representative it is read.

## Main results

* `RefinedNotions.SignedNecks.exists_gauge_eqOn`: gauges with one potential.
* `RefinedNotions.SignedNecks.exists_factorSign`: the sign of a fixed factor.
-/

open scoped Manifold ContDiff
open Set HeegaardFloer SingularInstanton FarFloer.Signs RefinedNotions.SignedNaturality
open FloerAnalysis (EndomorphismFamily TriangleClass)
open FloerAnalysis.Orientation (IsGeneric gaugePotential shiftEnd frameChange)
open FarFloer.ContactIndependence (IsOverTriangle triangleStrip triangleOperator triangleSections
  triangleTargets IsTriangleLinearization triangleOperator_reframe)
open Supplements.ContactIndependence (withAngle)

noncomputable section

namespace RefinedNotions.SignedNecks

section Gauge

variable {d : ℕ} {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin d → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ X] {Tα Tβ Tγ : Set X} {x y v : X} {ψ : TriangleClass Tα Tβ Tγ x y v}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) X} {r q : StripRep d X}
  {F : FramedTriple (d := d) Tα Tβ Tγ} {k : ℤ} {G : ℝ × ℝ → (Fin d → ℂ) →L[ℝ] (Fin d → ℂ)}

/-- **Representatives along one map** for a complex family have gauges with one potential. -/
theorem exists_gauge_eqOn (hI : IsComplexFamily K) (hK : IsTamedTriangleFamily Tα Tβ Tγ K)
    (hr : IsOverTriangle r K ψ) (hl : IsTriangleLinearization r K) (hq : IsOverTriangle q K ψ)
    (hl' : IsTriangleLinearization q K) (hm : ∀ p ∈ triangleStrip, q.map p = r.map p)
    (hG : IsTriangleGauge F r x y v k G) :
    ∃ G', IsTriangleGauge F q x y v k G' ∧
      EqOn (gaugePotential r G) (gaugePotential q G') triangleStrip := by
  refine ⟨_, hG.reframe hr hq hm, fun p hp => (hG.gaugePotential_reframe hr hq hm hp ?_).symm⟩
  have h := potential_eq_of_reframe hK hr hq hm
    (fun ξ hξ p hp => triangleOperator_reframe hr hq hm hl hl' hξ hp) hp
  rw [frameStructure_eq_mulI hI hp] at h
  exact h

end Gauge

variable {d : ℕ} [NeZero d] {X : Type*} [TopologicalSpace X] [ChartedSpace (Fin 1 → ℂ) X]
  [IsManifold 𝓘(ℝ, Fin 1 → ℂ) ∞ X] [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] {Tα Tβ Tγ : Set X} {x y v : X}
  {ψ : TriangleClass Tα Tβ Tγ x y v} {K : EndomorphismFamily 𝓘(ℝ, Fin 1 → ℂ) X} {r : StripRep 1 X}
  {F : FramedTriple (d := 1) Tα Tβ Tγ}

variable (d F x y v) in
/-- The signs of the three corners when a triangle with the corners `x`, `y`, `v` is added, in the
frames of `F`. -/
def factorSign (a b c : Fin d → ℝ) : ℤˣ :=
  cornerSign d (F.ab.angle x 0) a *
    (cornerSign d (F.bc.angle y 0) b * paritySign (F.ab.angle x 0) b) *
      cornerSign d (F.ac.angle v 0) c

omit [IsManifold 𝓘(ℂ, Fin 1 → ℂ) ω X] in
/-- Whole turns of the last corner keep these signs. -/
theorem factorSign_shiftEnd (hv : v ∈ Tα ∩ Tγ) (a b : Fin d → ℝ) {c : Fin d → ℝ} (hc : IsGeneric c)
    (k : ℤ) : factorSign d x y v F a b (shiftEnd k c) = factorSign d x y v F a b c := by
  have e : (fun _ : Fin 1 => F.ac.angle v 0) = F.ac.angle v :=
    funext fun i => congrArg _ (Subsingleton.elim _ _)
  rw [factorSign, factorSign,
    (isSystemSign_cornerSign d (by rw [e]; exact F.ac.isGeneric v hv)).1 k c hc]

/-- **The sign of a fixed factor.** -/
theorem exists_factorSign (hF : F.ExtendsLocally) (hI : IsComplexFamily K)
    (hK : IsTamedTriangleFamily Tα Tβ Tγ K) (hr : IsOverTriangle r K ψ)
    (hl : IsTriangleLinearization r K)
    (hb : BijOn (triangleOperator r K) (triangleSections 1) (triangleTargets 1))
    (h0 : ∀ k G, IsTriangleGauge F r x y v k G → k = 0) :
    ∃ κ : ℤˣ, ∀ q, IsOverTriangle q K ψ → IsTriangleLinearization q K →
      (∀ p ∈ triangleStrip, q.map p = r.map p) → ∃ G, IsTriangleGauge F q x y v 0 G ∧
        ∀ a b c, IsGeneric a → IsGeneric b → IsGeneric c → ∀ S g,
          IsTrianglePotential a b c S → IsTriangleFraming g S →
            triangleSigns (d + 1) (withAngle (F.ab.angle x 0) a) (withAngle (F.bc.angle y 0) b)
                (withAngle (F.ac.angle v 0) c) (joinPotential S (gaugePotential q G))
                (liftBorder (lastSplitting d) g) =
              κ * factorSign d x y v F a b c * triangleSigns d a b c S g := by
  obtain ⟨k, G, hG, -⟩ := exists_triangle_gauge (Jab := fun _ => K 0) (Jbc := fun _ => K 0)
    (Jac := fun _ => K 0) hF hr hI
  obtain rfl := h0 k G hG
  have e₁ : ∀ c : Fin 1 → ℝ, (fun _ => c 0) = c := fun c =>
    funext fun i => congrArg c (Subsingleton.elim _ _)
  obtain ⟨ga, gb, gc⟩ := isGeneric_corners (F := F) hr 0
  have hP := hG.isTrianglePotential hr hI
  rw [FloerAnalysis.Orientation.shiftEnd_zero] at gc hP
  rw [← e₁ (F.ab.angle x), ← e₁ (F.bc.angle y), ← e₁ (F.ac.angle v)] at hP
  rw [← e₁ (F.ab.angle x)] at ga
  rw [← e₁ (F.bc.angle y)] at gb
  rw [← e₁ (F.ac.angle v)] at gc
  have hb' := bijOn_triangleModelOperator hr hI hG hb
  obtain ⟨κ, hκ⟩ := exists_triangleSigns_join d ga gb gc hP hb'
  refine ⟨κ, fun q hq hl' hm => ?_⟩
  obtain ⟨G', hG', he⟩ := exists_gauge_eqOn hI hK hr hl hq hl' hm hG
  refine ⟨G', hG', fun a b c ha hb hc S g hS hg => ?_⟩
  have g₁ := Supplements.ContactIndependence.isGeneric_withAngle ga ha
  have g₂ := Supplements.ContactIndependence.isGeneric_withAngle gb hb
  have g₃ := Supplements.ContactIndependence.isGeneric_withAngle gc hc
  refine (((isTriangleSignSystem_triangleSigns (d + 1)).isModelSign _ _ _ g₁ g₂ g₃).congr g₁ g₂ g₃
    (isTrianglePotential_join hS hP) (fun p hp => ?_) (isTriangleFraming_join hb' hg)).trans
      ((hκ a b c ha hb hc S g hS hg).trans ?_)
  · simp only [joinPotential, he hp]
  · simp only [factorSign]
    push_cast
    ring

end RefinedNotions.SignedNecks

end
