/-
Turaev's theorem for first Betti number at least two from the series of the invariants.
-/
import Canon.Bridge.Proofs.EulerStructure.TorsionIndependence.Integrality
import Canon.Lemmas.GroupRing.ConeSeries.SurgeryMatch
import Canon.Lemmas.SeibergWitten.TorsionSide.StretchedCount

/-!
# The invariant as a coefficient of the torsion, from a surgery presentation

Let `δ` identify the smooth Euler structures with `H₁(M)` so that the torsion of `S` is `δ S`
times that of `S₀`.  Suppose that the series of the invariants, times `∏ (gᵢ - 1)`, is a
translate of the push-forward of the series of a piece, that the latter times `∏ (hⱼ - 1)` is a
polynomial `z`, and that the torsion of `S₀` times the negated factors is `z` read at the
negated translates.  Then both solve one equation with no zero divisor on the series which are
finite below, so the invariant is, up to one sign, the coefficient of `1` in the torsion.

* `SeibergWitten.TorsionSide.isInvariant_iff_eq_coeff_of_surgery`: the three clauses.
-/

universe u

open scoped Manifold ContDiff
open AlgebraicTopology CategoryTheory GroupRing

namespace SeibergWitten.TorsionSide

variable {M : Type u} [TopologicalSpace M] [T2Space M] [SecondCountableTopology M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M]
  [CompactSpace M] [BoundarylessManifold (𝓡∂ 3) M] [ConnectedSpace M]
  [MeasurableSpace M] [BorelSpace M] {o : Manifold.Orientation (𝓡∂ 3) M}

omit [SecondCountableTopology M] in
/-- **Turaev's theorem for `b₁ ≥ 2` from a surgery presentation.**  The invariants `SW` are the
coefficients of a series on `H₁(M)` through `δ`; `hJ` is the equation of the series of the
piece, `hfill` the filling equation of the series of `M` and `hsurg` the surgery formula for the
torsion of `S₀`. -/
theorem isInvariant_iff_eq_coeff_of_surgery (hb : 2 ≤ bettiNumber 1 M)
    (w : HomologyOrientation M) (S₀ : SmoothEulerStructure (𝓡∂ 3) M)
    (δ : SmoothEulerStructure (𝓡∂ 3) M ≃ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (hδ : ∀ S q q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S w q →
      SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
        q = algebraMap _ _ (MonoidAlgebra.of ℤ _ (Multiplicative.ofAdd (δ S))) * q₀)
    (SW : SmoothEulerStructure (𝓡∂ 3) M → ℤ) (hinv : ∀ S, IsInvariant o S (SW S))
    {G' ι κ : Type*} [AddCommGroup G'] [Fintype ι] [Fintype κ]
    (incl : G' →+ ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))
    (ψ : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M) →+ ℤ)
    (g : ι → ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (hg : ∀ i, ψ (g i) ≠ 0)
    (h : κ → G') (hh : ∀ j, ψ (incl (h j)) ≠ 0)
    (a : ((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
      (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M)) (ν ν' : ℤˣ)
    (z : AddMonoidAlgebra ℤ G') {J : G' → ℤ} (hJfin : IsFiniteBelow (ψ.comp incl) J)
    (hJ : seriesAction (∏ j, (AddMonoidAlgebra.single (h j) 1 - 1)) J = ⇑z.coeff)
    (hfin : IsFiniteBelow ψ fun c => SW (δ.symm c))
    (hfill : seriesAction (∏ i, (AddMonoidAlgebra.single (g i) 1 - 1)) (fun c => SW (δ.symm c)) =
      seriesAction (AddMonoidAlgebra.single a (ν : ℤ)) (mapSeries incl J))
    (hsurg : ∀ q₀, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) S₀ w q₀ →
      q₀ * algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          (∏ k : ι ⊕ κ, (AddMonoidAlgebra.single (-(Sum.elim g (incl ∘ h) k)) 1 - 1))) =
        algebraMap _ _ (AddMonoidAlgebra.toMultiplicative ℤ _
          ((ν' : ℤ) • AddMonoidAlgebra.mapDomain (fun c => -(a + incl c)) z))) :
    (∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        ∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
    (∃ ε : ℤˣ, ∀ e : SmoothEulerStructure (𝓡∂ 3) M,
      ∃ x : MonoidAlgebra ℤ (Multiplicative (((singularHomologyFunctor (ModuleCat.{u} ℤ) 1).obj
          (ModuleCat.of ℤ (ULift.{u} ℤ))).obj (TopCat.of M))),
        (∀ q, SmoothEulerStructure.IsMaximalAbelianTorsion (𝓡∂ 3) e w q ↔
          q = algebraMap _ _ x) ∧
        ∀ n : ℤ, IsInvariant o e n ↔ n = ε * x.coeff 1) ∧
    {e : SmoothEulerStructure (𝓡∂ 3) M | ∃ n : ℤ, n ≠ 0 ∧ IsInvariant o e n}.Finite := by
  choose x hx using fun e : SmoothEulerStructure (𝓡∂ 3) M =>
    e.exists_groupRing_eq_maximalAbelianTorsion o hb w
  -- the surgery formula in the group ring
  obtain ⟨y, hy⟩ := (AddMonoidAlgebra.toMultiplicative ℤ _).surjective (x S₀)
  have h₁ := hsurg _ ((hx S₀ _).2 rfl)
  rw [← hy, ← map_mul, ← map_mul, mul_comm] at h₁
  have hval : ∀ S, SW S = ((ν * ν' : ℤˣ) : ℤ) * y.coeff (-δ S) := fun S => by
    simpa using apply_neg_eq_mul_coeff_of_surgery incl ψ g hg h hh a ν ν' z hJfin hJ hfin hfill
      ((AddMonoidAlgebra.toMultiplicative ℤ _).injective (IsFractionRing.injective _ _ h₁))
      (-δ S)
  -- the coefficient
  have hcoeff : ∀ S, SW S = ((ν * ν' : ℤˣ) : ℤ) * (x S).coeff 1 := fun S => by
    have h₂ := hδ S _ _ ((hx S _).2 rfl) ((hx S₀ _).2 rfl)
    rw [← map_mul] at h₂
    rw [hval, IsFractionRing.injective _ _ h₂, MonoidAlgebra.of_apply,
      MonoidAlgebra.coeff_single_mul_apply, one_mul, mul_one, ← hy]
    simp [AddMonoidAlgebra.toMultiplicative]
  have huniq : ∀ S n, IsInvariant o S n ↔ n = SW S := fun S => by
    obtain ⟨-, -, η, f, e, he, v, hv, hf, ho, -, hS, hη, hn⟩ := hinv S
    exact isInvariant_iff_eq_of_count hb f hv hf ho hS hη hn
  refine ⟨fun e => ⟨x e, hx e⟩, ⟨ν * ν', fun e => ⟨x e, hx e, fun n => ?_⟩⟩, ?_⟩
  · rw [huniq, hcoeff]
  · refine ((y.coeff.support.finite_toSet).image fun c => δ.symm (-c)).subset ?_
    rintro S ⟨n, hn, hSn⟩
    refine ⟨-δ S, Finsupp.mem_support_iff.2 fun h0 => hn ?_, by simp⟩
    rw [(huniq S n).1 hSn, hval, h0, mul_zero]

end SeibergWitten.TorsionSide
