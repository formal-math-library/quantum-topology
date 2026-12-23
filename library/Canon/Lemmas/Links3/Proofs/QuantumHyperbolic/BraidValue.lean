import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Bijective
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.LinkImage
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Positivity
import Canon.Lemmas.QuantumHyperbolic.BraidComplex.Proofs.Assembly

/-!
# The contraction of the complex of a braid

`QuantumHyperbolic.BraidComplex.value w N a` contracts the dilogarithms of the tetrahedra that a
braid word `w` puts around its crossings, for real parameters `a` of the vertices. For distinct
parameters it is the official state sum `QuantumHyperbolic.stateSum` of a D-triangulation of the
3-sphere with trivial character, whose link is the closed braid. The orientation of the sphere is
the one that is not outward first, in which the signs of the tetrahedra are read.
-/

noncomputable section

open QuantumHyperbolic QuantumHyperbolic.BraidComplex SpineCalculus SpineCalculus.DoubledSphere
open scoped Manifold

namespace Published3.Links.BraidValue

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {a : ℕ → ℝ} {N : ℕ} [NeZero N]
  {μ : TopManifold.ROrientation ℤ 3 S3}

/-- **Agreement.** The official state sum of the complex of a braid word in which every generator
occurs, glued onto the 3-sphere, is its contraction. -/
theorem stateSum_eq_braidValue (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    (ha : IsGeneric w a) (hN : Odd N) (hμ : ¬IsOutwardFirstOrientation μ) (x₀ : S3) :
    stateSum (dTriangulation w (sphereHomeo w hn hgen) hn hgen ha x₀) N μ = value w N a :=
  stateSum_dTriangulation w _ hn hgen ha x₀ N hN μ fun t =>
    isPositive_dTriangulation_iff hgen hn ha _ rfl x₀ hμ t

/-- If moreover the first generator occurs twice, the contraction is the official state sum of a
D-triangulation of the 3-sphere whose link is the closed braid. -/
theorem exists_stateSum_eq_braidValue (hn : 2 ≤ n) (hgen : ∀ k, k + 1 < n → ∃ c, gen w c = k)
    (h2 : ∃ c c' : Fin w.length, c ≠ c' ∧ gen w c = 0 ∧ gen w c' = 0) (ha : IsGeneric w a)
    (hN : Odd N) (hμ : ¬IsOutwardFirstOrientation μ) {m : ℕ}
    {L : Knot.Link (𝓡 3) (EuclideanSpace ℝ (Fin 3)) m} (hL : Braid.IsClosedBraid w L) (x₀ : S3) :
    ∃ T : DTriangulation S3 L.toSphere.carrier (1 : FundamentalGroup S3 x₀ →* PSL2),
      stateSum T N μ = value w N a := by
  obtain ⟨f, hf, himage⟩ :=
    exists_homeomorph_toSphere_carrier hgen hn (sphereHomeo w hn hgen) rfl hL h2
  obtain ⟨T, hT⟩ := exists_dTriangulation_image f himage (hf μ)
    (dTriangulation w (sphereHomeo w hn hgen) hn hgen ha (f.symm x₀)) N
  exact ⟨T, hT.trans (stateSum_eq_braidValue hn hgen ha hN hμ _)⟩

end Published3.Links.BraidValue
