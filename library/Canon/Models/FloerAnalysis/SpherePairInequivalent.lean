/-
The hat complex of the sphere diagram with two basepoints, and two inequivalent filtrations of it.
-/
import Canon.Lemmas.FloerAnalysis.Diagram.SpherePairComplex
import Canon.Models.FloerAnalysis.SpherePairGrading

/-!
# Two inequivalent filtrations of the hat complex of the sphere diagram

For the complex structure of `Sym¹` of the sphere the two bigons without basepoints cancel, so
the differential of the hat complex of `SpherePair.diagram` is zero.  With a point in each of
these bigons the two generators have different levels, and without points the same; so the two
filtered complexes are not equivalent, although the unfiltered complexes are one.

## Main results

* `FloerAnalysis.SpherePair.hatDifferential_eq_zero`: the differential vanishes.
* `FloerAnalysis.SpherePair.not_areEquivalent_bigonPoints_empty`: the two filtrations differ.
-/

open Set Topology OnePoint HeegaardFloer HeegaardFloer.SphereMaslov
open Canon.Models.RiemannSphereOnePoint
open scoped Manifold ContDiff

noncomputable section

namespace FloerAnalysis.SpherePair

attribute [local instance] sphereChartedSpace sphere_isManifold sphere_riemannSurface powerCharted
  power_isManifold power_isManifold_real

/-- The complex structure of the first symmetric product, as a constant path. -/
def standardPath : ℝ → ∀ x : SymmetricProductSpace diagram.Surface diagram.d,
    TangentSpace 𝓘(ℝ, Fin diagram.d → ℂ) x →L[ℝ] TangentSpace 𝓘(ℝ, Fin diagram.d → ℂ) x :=
  fun _ _ => (Complex.I • ContinuousLinearMap.id ℂ (Fin diagram.d → ℂ)).restrictScalars ℝ

/-- The differential of the hat complex vanishes for the complex structure of the first
symmetric product. -/
theorem hatDifferential_eq_zero : diagram.hatDifferential standardPath = 0 :=
  hatFloerDifferential_eq_zero

/-- A level for no points is equal at the two generators. -/
theorem eq_of_isLevel_empty {L : diagram.Generator → ℤ} (hL : diagram.IsLevel ∅ L) :
    L plus = L minus := by
  obtain ⟨φ, -, hn⟩ := exists_bigonClass curves_eq.1 curves_eq.2
  have hw : ∀ i, HasClassMultiplicity SymmetricProductSpace.mk (Set.range ∘ diagram.lower)
      (Set.range ∘ diagram.upper) (diagram.w i) φ 0 := by
    intro i
    have h : ∀ m : Fin 2, (if (![0, 3] m : Fin 4) = 1 then (1 : ℤ) else 0) = 0 := by
      intro m; fin_cases m <;> rfl
    have h' := hn (![0, 3] i)
    rw [h i] at h'
    exact h'
  have h := hL plus minus φ 0 (fun _ => 0) hw (fun p hp => absurd hp (Finset.notMem_empty p))
  simp at h
  omega

/-- For a path with vanishing differential the filtration by a point in each bigon and the
trivial one give complexes that are not equivalent. -/
theorem not_areEquivalent_bigonPoints_empty :
    ¬ AreEquivalent diagram standardPath bigonPoints diagram standardPath ∅ := by
  rintro ⟨-, -, L, L', hL, hL', -, -, f, g, h, h', R, hf, hg, -, -, -, -, -, hgf, -⟩
  have hsub := sub_eq_one_of_isLevel hL
  have hconst := eq_of_isLevel_empty hL'
  have hgf' : g ∘ₗ f = LinearMap.id := by
    rw [hatDifferential_eq_zero, LinearMap.zero_comp, LinearMap.comp_zero, add_zero] at hgf
    exact sub_eq_zero.1 hgf.symm
  have hc : ∀ x', L' x' = L' plus := fun x' => by
    rcases generator_cases x' with rfl | rfl
    · rfl
    · exact hconst.symm
  have hlow : ∀ x, L' plus ≤ L x := fun x => by
    have hne : f (Finsupp.single x 1) ≠ 0 := fun h0 => by
      have h1 := LinearMap.congr_fun hgf' (Finsupp.single x 1)
      rw [LinearMap.comp_apply, h0, map_zero, LinearMap.id_apply] at h1
      exact one_ne_zero (Finsupp.single_eq_zero.1 h1.symm)
    obtain ⟨x', hx'⟩ := Finsupp.support_nonempty_iff.2 hne
    exact hc x' ▸ (hf x x' hx').2
  have hhigh : L plus ≤ L' plus := by
    obtain ⟨x', hx'⟩ : ∃ x', plus ∈ (g (Finsupp.single x' 1)).support := by
      by_contra hno
      have h0 : ∀ v, g v plus = 0 := fun v => by
        induction v using Finsupp.induction_linear with
        | zero => simp
        | add v₁ v₂ e₁ e₂ => simp [e₁, e₂]
        | single x' r =>
          have e : g (Finsupp.single x' 1) plus = 0 :=
            Finsupp.notMem_support_iff.1 fun h => hno ⟨x', h⟩
          rw [← mul_one r, ← smul_eq_mul, ← Finsupp.smul_single, map_smul, Finsupp.smul_apply, e,
            smul_zero]
      have h1 := congrArg (· plus) (LinearMap.congr_fun hgf' (Finsupp.single plus 1))
      simp [h0] at h1
    exact hc x' ▸ (hg x' plus hx').2
  have := hlow minus
  omega

end FloerAnalysis.SpherePair
