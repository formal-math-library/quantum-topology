import Canon.Lemmas.StatementNotions.GenusOne.CommutingFractions
import Canon.Lemmas.StatementNotions.GenusOne.FormalPoints
import Canon.Lemmas.StatementNotions.GenusOne.PrimesOfPoints
import Canon.Lemmas.StatementNotions.GenusOne.RegularNormaliser
import Canon.Lemmas.StatementNotions.GenusOne.TorusCosets
import Canon.Lemmas.StatementNotions.SurfaceRelations.Dimension

/-!
# Components of the commuting pairs with regular first members

The commuting pairs of points of a connected reductive group are the zeros of the relation ideal.
Those whose first member is regular are conjugate to pairs of a regular point of a maximal torus and
a point of its normaliser, in one of finitely many cosets.  So a property of the components that
contain such pairs follows from finitely many families for each coset.

## Main results

* `StatementNotions.GenusOne.exists_eq_framedLift`: the zeros of the relation ideal.
* `StatementNotions.GenusOne.of_mem_minimalPrimes`: properties of the components.
-/

noncomputable section

open AffineGroup ChainFactorization.ClassicalCharacterVariety SatakeCategory
open StatementNotions.CommutingPairs
open HopfAlgebra hiding Points

namespace StatementNotions.GenusOne

section Pairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] {A : Type*} [CommRing A] [Algebra ℂ A]

/-- The functions in the relation ideal vanish at commuting pairs. -/
theorem framedLift_eq_zero_of_commute {y z : Points ℂ H A} (h : Commute y z) {f : FramedRing H 1}
    (hf : f ∈ relationIdeal H 1) : framedLift (Sum.elim (fun _ => y) fun _ => z) f = 0 :=
  relationIdeal_le_ker _
    (by simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using h) hf

/-- The zeros of the relation ideal are the commuting pairs. -/
theorem exists_eq_framedLift {x : FramedRing H 1 →ₐ[ℂ] A} (h : ∀ f ∈ relationIdeal H 1, x f = 0) :
    ∃ y z : Points ℂ H A, Commute y z ∧ x = framedLift (Sum.elim (fun _ => y) fun _ => z) := by
  let ρ (i : Loops 1) : Points ℂ H A := Points.map x (universalPoint H 1 i)
  have h1 : commutatorProduct ρ = 1 := by
    let π : RepRing H 1 →ₐ[ℂ] A := Ideal.Quotient.liftₐ (relationIdeal H 1) x h
    have h2 := congrArg (Points.map π) (commutatorProduct_repPoint (H := H) (g := 1))
    rwa [map_one, map_commutatorProduct] at h2
  have h2 : ρ = Sum.elim (fun _ => ρ (.inl 0)) fun _ => ρ (.inr 0) := by
    ext i
    obtain i | i := i <;> rw [Subsingleton.elim i 0] <;> rfl
  refine ⟨ρ (.inl 0), ρ (.inr 0), ?_, framedRing_algHom_ext fun i => ?_⟩
  · rw [h2] at h1
    simpa [commutatorProduct, commutatorElement_eq_one_iff_commute] using h1
  · rw [← h2, map_framedLift_universalPoint]

end Pairs

variable {H : Type} [CommRing H] [HopfAlgebra ℂ H] [Algebra.FiniteType ℂ H]
  [ConnectedSpace (PrimeSpectrum H)] {Λ Y ι : Type} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Y] [Finite ι] {R : RootDatum ι Λ Y} [R.IsReduced]
  {φ₀ : H →ₐc[ℂ] AddMonoidAlgebra ℂ Λ}

/-- **Components of the commuting pairs with regular first members**: a property `P` of their ideals
holds if for every coset of the torus in its normaliser finitely many irreducible closed sets with
this property contain the pairs with second member in the coset. -/
theorem of_mem_minimalPrimes (F : RootDecomposition φ₀ R) {Δ : H} (hΔ : Δ ∈ classFunctions ℂ H)
    (hΔτ : ∀ τ, (torusPoints φ₀ τ).hom Δ ≠ 0 ↔ ∀ i, characterValue (R.root i) τ ≠ 1)
    (hΔx : ∀ x : Points ℂ H ℂ, x.hom Δ ≠ 0 → ∃ g τ, x = g * torusPoints φ₀ τ * g⁻¹)
    {P : Ideal (FramedRing H 1) → Prop}
    (hP : ∀ m ∈ torusNormaliser φ₀, ∃ (κ : Type) (_ : Finite κ) (K : κ → Ideal (FramedRing H 1)),
      (∀ i, (K i).IsPrime ∧ relationIdeal H 1 ≤ K i ∧ P (K i)) ∧
        ∀ σ w, (∀ i, characterValue (R.root i) σ ≠ 1) →
          Commute (torusPoints φ₀ σ) (m * torusPoints φ₀ w) → ∃ i, ∀ f ∈ K i, ∀ g,
            framedLift (Sum.elim (fun _ => g * torusPoints φ₀ σ * g⁻¹)
              fun _ => g * (m * torusPoints φ₀ w) * g⁻¹) f = 0)
    {p : Ideal (FramedRing H 1)} (hp : p ∈ (relationIdeal H 1).minimalPrimes)
    (hpΔ : (universalPoint H 1 (.inl 0)).hom Δ ∉ p) : P p := by
  have := SurfaceRelations.smooth_framedRing (H := H) 1
  obtain ⟨S, hS, hS'⟩ := exists_finset_torusNormaliser F
  choose κ hκ K hK hcov using fun m : S => hP m (hS m.2)
  obtain ⟨i, rfl⟩ := exists_eq_of_forall_point hp hpΔ (K := fun i : Σ m, κ m => K i.1 i.2)
    (fun i => (hK i.1 i.2).1) (fun i => (hK i.1 i.2).2.1) fun x hx hxΔ => by
    obtain ⟨y, z, hyz, rfl⟩ := exists_eq_framedLift hx
    have hyΔ : y.hom Δ ≠ 0 := fun h0 => hxΔ ((DFunLike.congr_fun (congrArg Points.hom
      (map_framedLift_universalPoint (Sum.elim (fun _ => y) fun _ => z) (.inl 0))) Δ).trans h0)
    obtain ⟨g, σ, rfl⟩ := hΔx y hyΔ
    have hσ := (hΔτ σ).1 (by rwa [hom_conj_of_mem_classFunctions hΔ] at hyΔ)
    obtain ⟨n, rfl⟩ : ∃ n, z = g * n * g⁻¹ := ⟨g⁻¹ * z * g, by group⟩
    have hn : Commute (torusPoints φ₀ σ) n := (Commute.conj_iff g).1 hyz
    obtain ⟨m, ⟨hm, w, rfl⟩, -⟩ :=
      hS' n (mem_torusNormaliser F hσ (mul_inv_eq_of_eq_mul hn.symm.eq))
    obtain ⟨i, hi⟩ := hcov ⟨m, hm⟩ σ w hσ hn
    exact ⟨⟨⟨m, hm⟩, i⟩, fun f hf => hi f hf g⟩
  exact (hK i.1 i.2).2.2

end StatementNotions.GenusOne

end
