/-
Morse knots that carry the logarithm of the Kontsevich integral of a knot of the 3-sphere.
-/
import Canon.Knot.SphereConnectedSum
import Canon.StatementNotions.SphereLogIntegral
import Canon.Lemmas.Kontsevich.OpenLogIntegralSum
import Canon.Lemmas.StatementNotions.LoopExpansion.AnyPosition

/-!
# Representatives in `ℝ³` for the logarithm of the Kontsevich integral

A knot of the 3-sphere is isotopic to the image of a knot of `ℝ³`, which can be put into Morse
position.  All these knots of `ℝ³` are isotopic, so each of them computes the series
`StatementNotions.sphereLogIntegral`.

## Main results

* `StatementNotions.sphereLogIntegral_eq_openLogIntegral`: any representative computes the series.
* `StatementNotions.exists_isMorse_sphereLogIntegral_eq`: a representative in Morse position exists.
* `StatementNotions.sphereLogIntegral_eq_add_of_isSphereConnectedSum`: connected sums go to sums.
-/

open scoped Manifold

noncomputable section

namespace StatementNotions

variable {K K₁ K₂ : Knot.Link (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 1}

/-- Any knot of `ℝ³` that represents `K` computes the series of `K`. -/
theorem sphereLogIntegral_eq_openLogIntegral
    {k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1} (hk : K.IsotopicB k.toSphere) :
    sphereLogIntegral K = Kontsevich.openLogIntegral k :=
  Kontsevich.openLogIntegral_congr
    (Knot.Link.isotopic_of_isotopic_toSphere_both K.exists_isotopic_toSphere.choose_spec hk)

variable (K) in
/-- A knot of the sphere has a representative in Morse position, which computes its series. -/
theorem exists_isMorse_sphereLogIntegral_eq :
    ∃ k : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) 1, k.IsMorse ∧ K.IsotopicB k.toSphere ∧
      sphereLogIntegral K = Kontsevich.openLogIntegral k := by
  obtain ⟨r, hr⟩ := K.exists_isotopic_toSphere
  obtain ⟨k, hrk, hk⟩ := r.exists_isotopic_isMorse
  have h := hr.trans hrk.toSphere
  exact ⟨k, hk, h, sphereLogIntegral_eq_openLogIntegral h⟩

/-- The series of a connected sum is the sum of the two series. -/
theorem sphereLogIntegral_eq_add_of_isSphereConnectedSum
    (h : Knot.IsSphereConnectedSum K₁ K₂ K) :
    sphereLogIntegral K = sphereLogIntegral K₁ + sphereLogIntegral K₂ := by
  obtain ⟨k₁, k₂, k, h₁, h₂, h₃, hk⟩ := h
  simp only [sphereLogIntegral_eq_openLogIntegral h₁, sphereLogIntegral_eq_openLogIntegral h₂,
    sphereLogIntegral_eq_openLogIntegral h₃, Kontsevich.openLogIntegral_add_of_isConnectedSum hk]

end StatementNotions

end
