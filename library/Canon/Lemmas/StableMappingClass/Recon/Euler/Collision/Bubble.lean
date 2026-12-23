/-
A sphere with two marks glued at a mark of a smooth curve.
-/
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.SmoothCurves
import Canon.Lemmas.StableMappingClass.Moduli.Assembly.ThreePoints
import Canon.Lemmas.RiemannSurface.SphereCharts
import Canon.Lemmas.RiemannSurface.SphereGenus
import Canon.Lemmas.StableMappingClass.Recon.Cotangent.Discharge.SectionCommutes

/-!
# The sphere bubble at a mark

The section at a mark glues a three-pointed sphere there, the mark going to the sphere with the
new one.  For a smooth curve the result is presented by the disjoint union of the curve and the
Riemann sphere, the mark paired with infinity, the mark and the new one at `0` and `1`.

## Main definitions

* `StableMappingClass.Recon.bubbleMark i p`: the marks on the disjoint union.

## Main results

* `StableMappingClass.Recon.exists_presented_bubble`: the presentation of the section.
-/

open Set Function StableMappingClass.Moduli Canon.Models.RiemannSphereOnePoint
open scoped Manifold

noncomputable section

namespace StableMappingClass.Recon

attribute [local instance] sphereChartedSpace sphere_riemannSurface

variable {g m : ℕ}

/-- The marks on the curve and the sphere: the mark `i` at `0` and the new mark at `1`. -/
def bubbleMark {X : Type} (i : Fin (m + 1)) (p : Fin (m + 1) → X) :
    Fin (m + 2) → X ⊕ OnePoint ℂ :=
  Fin.snoc (fun k => if k = i then Sum.inr ((0 : ℂ) : OnePoint ℂ) else Sum.inl (p k))
    (Sum.inr ((1 : ℂ) : OnePoint ℂ))

/-- **The presentation of a sphere glued at a mark of a smooth curve.** -/
theorem exists_presented_bubble {C : StableNodalCurve g (m + 1)} (hC : C.nodes = 0)
    (i : Fin (m + 1)) (pt : StableNodalCurve.Moduli 0 3) :
    ∃ D, moduliSection g i pt (.mk C) = .mk D ∧ IsPresented D
      (range fun _ : Unit => s((Sum.inl (C.mark i) : C.carrier ⊕ OnePoint ℂ),
        Sum.inr OnePoint.infty)) (bubbleMark i C.mark) := by
  have hinj : Injective ![((0 : ℂ) : OnePoint ℂ), ((1 : ℂ) : OnePoint ℂ), OnePoint.infty] := by
    intro a b h
    fin_cases a <;> fin_cases b <;> simp_all
  obtain ⟨B, e₀, hB₀, hm₀⟩ := exists_smooth_of_connected (n := 3) (X := OnePoint ℂ)
    (genus_eq_zero_of_homeomorph (Homeomorph.refl _)) (by norm_num) _ hinj
  have hB : IsPresented B (∅ : Set (Sym2 (OnePoint ℂ))) _ :=
    ⟨e₀, (image_empty _).trans (range_eq_empty_iff.2 ⟨fun k => (Fin.cast hB₀ k).elim0⟩).symm,
      hm₀⟩
  have hP : C.nodePairs = ∅ := range_eq_empty_iff.2 ⟨fun k => (Fin.cast hC k).elim0⟩
  have := subsingleton_moduli_zero_three
  obtain ⟨D, hD, e, he, hme⟩ :=
    exists_presented_moduliSection (hP ▸ isPresented_self C) hB i
  refine ⟨D, by rw [Subsingleton.elim pt (.mk B), hD], e, ?_, fun j => (hme j).trans
    (congrArg e.toEquiv ?_)⟩
  · rw [← he]
    simp [range_const]
  · induction j using Fin.lastCases with
    | last => simp [bubbleMark, update_of_ne (Fin.castSucc_lt_last i).ne']
    | cast k =>
      rcases eq_or_ne k i with rfl | hki
      · simp [bubbleMark]
      · simp [bubbleMark, hki]

end StableMappingClass.Recon
