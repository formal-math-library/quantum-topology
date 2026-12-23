import Canon.Lemmas.Port.Manifold.InverseFunction
import Canon.Lemmas.Port.Manifold.Surface.DehnTwist.Band
import Canon.Lemmas.Port.Topology.LocalCocycle
import Mathlib.AlgebraicTopology.FundamentalGroupoid.FundamentalGroup
import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
import Mathlib.Analysis.Convex.Contractible

/-!
# Displacement tracks along a band

A map that moves the points of a band along it by a height-dependent amount changes the value of a
character of paths by the increments of the values of the tracks of the points.
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff
open Path.Homotopic (Quotient)
open Path.Homotopic.Quotient (mk)

namespace Port.Band

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {Q : Set M} {e : ℝ × ℝ → M}

/-- The point of a band, in a set containing the band. -/
def point (hQ : range e ⊆ Q) (q : ℝ × ℝ) : Q :=
  ⟨e q, hQ (mem_range_self q)⟩

variable {G : Type*} [CommGroup G] {Φ : ∀ {a b : Q}, Quotient a b → G}

variable [FiniteDimensional ℝ E] [I.Boundaryless] [IsManifold I ∞ M]

/-- A band is an open map. -/
lemma isOpenMap_band (he : IsAnnularBand I e) : IsOpenMap e :=
  IsLocalDiffeomorph.isOpenMap (I := 𝓘(ℝ, ℝ × ℝ)) (J := I) (n := ∞) fun q =>
    isLocalDiffeomorphAt_of_injOn (U := Ioo (q.1 - 1 / 4) (q.1 + 1 / 4) ×ˢ (univ : Set ℝ))
      (isOpen_Ioo.prod isOpen_univ) he.contMDiff.contMDiffOn
      (fun p hp p' hp' h => by
        obtain ⟨h₂, m, h₁⟩ := he.injective_mod p p' h
        have hp1 := hp.1
        have hp1' := hp'.1
        simp only [mem_Ioo] at hp1 hp1'
        have h3 : -1 < (m : ℝ) := by linarith
        have h4 : (m : ℝ) < 1 := by linarith
        have h5 : (-1 : ℤ) < m := by exact_mod_cast h3
        have h6 : m < (1 : ℤ) := by exact_mod_cast h4
        obtain rfl : m = 0 := by omega
        exact Prod.ext (by simpa using h₁.symm) h₂)
      (fun y _ => he.bijective_mfderiv y) ⟨⟨by linarith, by linarith⟩, trivial⟩

end Port.Band

end
