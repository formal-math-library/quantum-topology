/-
The signed count of one holomorphic triangle.
-/
import Canon.StatementNotions.SignedTriangleMap

/-!
# The signed count of one triangle

When three corners have one holomorphic triangle in all classes together, which is counted modulo
two at level difference zero and has a sign, the signed count is this sign at level difference
zero and zero at all others.

## Main results

* `StatementNotions.exists_levelCount_eq`: the signed count.
-/

open scoped Manifold ContDiff
open FarFloer.ContactIndependence FloerAnalysis HeegaardFloer Set

noncomputable section

namespace StatementNotions

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] [RiemannSurface S] [Nonempty S]
  {d : ℕ} {a b c : Fin d → Set S} [IsManifold 𝓘(ℝ, Fin d → ℂ) ∞ (SymmetricProductSpace S d)]
  {𝒥ab 𝒥bc 𝒥ac : Set (EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {oab : CoherentOrientation 𝒥ab (torus a) (torus b)}
  {obc : CoherentOrientation 𝒥bc (torus b) (torus c)}
  {oac : CoherentOrientation 𝒥ac (torus a) (torus c)}
  {Jab Jbc Jac : EndomorphismPath 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}
  {𝒦 : Set (EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d))}
  {G : Set ↥(torus a ∩ torus b)} (τ : TriangleOrientation oab obc oac Jab Jbc Jac 𝒦 G) {z : S}
  {K : EndomorphismFamily 𝓘(ℝ, Fin d → ℂ) (SymmetricProductSpace S d)}

/-- **The signed count of one triangle.** -/
theorem exists_levelCount_eq {x : ↥(torus a ∩ torus b)} {y : ↥(torus b ∩ torus c)}
    {v : ↥(torus a ∩ torus c)} (h1 : triangleLevelCount a b c z K x.1 y.1 v.1 0 = 1)
    (huniq : ∀ (ψ ψ' : TriangleClass (torus a) (torus b) (torus c)
      (x : SymmetricProductSpace S d) y v), ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
        ∀ u' ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ', u = u')
    (hs : ∀ ψ : TriangleClass (torus a) (torus b) (torus c) (x : SymmetricProductSpace S d) y v,
      ∀ u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ,
        τ.triangleSign K ψ u = 1 ∨ τ.triangleSign K ψ u = -1) :
    ∃ ε : ℤˣ, ∀ n, τ.levelCount z K x y v n = if n = 0 then (ε : ℤ) else 0 := by
  obtain ⟨u₀, ψ₀, hμ, hm, hu₀⟩ : {u | ∃ ψ : TriangleClass (torus a) (torus b) (torus c) x.1 y.1 v.1,
      (∀ μ, IsTriangleIndex a b c ψ μ ↔ μ = 0) ∧ (∀ m, IsTriangleMultiplicity z ψ m ↔ m = 0) ∧
        u ∈ triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ}.Nonempty := by
    by_contra h
    unfold triangleLevelCount at h1
    rw [not_nonempty_iff_eq_empty.1 h, ncard_empty] at h1
    exact zero_ne_one h1
  have hψ : ∀ ψ, ψ ≠ ψ₀ → triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ = ∅ := fun ψ hne =>
    eq_empty_of_forall_notMem fun u hu => hne (by
      obtain rfl := huniq _ _ _ hu _ hu₀
      exact hu.2.1.symm.trans hu₀.2.1)
  have hmod : triangleModuli 𝓘(ℝ, Fin d → ℂ) K ψ₀ = {u₀} :=
    eq_singleton_iff_unique_mem.2 ⟨hu₀, fun u hu => huniq _ _ _ hu _ hu₀⟩
  have hε : ∃ ε : ℤˣ, (ε : ℤ) = τ.triangleSign K ψ₀ u₀ := by
    rcases hs ψ₀ u₀ hu₀ with h | h
    exacts [⟨1, h.symm⟩, ⟨-1, h.symm⟩]
  obtain ⟨ε, hε⟩ := hε
  refine ⟨ε, fun n => ?_⟩
  unfold TriangleOrientation.levelCount TriangleOrientation.signedCount
  rw [finsum_eq_single _ ψ₀ fun ψ hne => by rw [hψ ψ hne, finsum_mem_empty, ite_self], hmod,
    finsum_mem_singleton, hε]
  rcases eq_or_ne n 0 with rfl | hn
  · exact (if_pos ⟨hμ, hm⟩).trans (if_pos rfl).symm
  · exact (if_neg fun h => hn ((h.2 0).1 ((hm 0).2 rfl)).symm).trans (if_neg hn).symm

end StatementNotions

end
