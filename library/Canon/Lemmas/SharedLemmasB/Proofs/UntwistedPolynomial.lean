/-
The Alexander polynomials of a space are its twisted Alexander polynomials of degree one for the
trivial representation.
-/
import Canon.Lemmas.TwistedAlexander.Space
import Canon.Topology.ThreeManifold.TwistedAlexander
import Canon.TwistedAlexander.Basic.Witnesses.Group

/-!
# Alexander polynomials without a twist

`Alexander.IsAlexanderPolynomial` takes the order of the abelianised commutator subgroup of the
fundamental group, `TwistedAlexander.IsPolynomial` that of the homology of the universal cover
with coefficients in a representation.  For the trivial representation on the integers, degree
one and a class that identifies the first homology with `ℤ`, the two are the same.

## Main results

* `SharedLemmasB.isPolynomial_trivial_iff`: for the trivial representation the twisted polynomials
  of degree one are the orders of the Alexander module.
* `SharedLemmasB.isAlexanderPolynomial_iff_exists_isPolynomial`: a Laurent polynomial is an
  Alexander polynomial of a space exactly when it is a twisted Alexander polynomial of degree one
  for the trivial representation and such a class.
-/

open TwistedAlexanderB
open scoped LaurentPolynomial

namespace SharedLemmasB

/-- Let `ψ` be a class on the loops with the product of concatenation and `φ` the class with the
same values on the fundamental group of Mathlib.  The kernel of one is the commutator subgroup
exactly when that of the other is. -/
theorem ker_eq_commutator_iff {N : Type} [TopologicalSpace N] {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ}
    {ψ : FundamentalGroup.Concat N x₀ →* Multiplicative ℤ} (h : ∀ g, ψ g = φ g.unop) :
    ψ.ker = commutator (FundamentalGroup.Concat N x₀) ↔
      φ.ker = commutator (FundamentalGroup N x₀) := by
  have hker : φ.ker.map (TwistedAlexander.concatEquiv N x₀).toMonoidHom = ψ.ker := by
    ext g
    rw [Subgroup.mem_map_equiv, MonoidHom.mem_ker, MonoidHom.mem_ker, h]
    change φ (g.unop)⁻¹ = 1 ↔ _
    rw [map_inv, inv_eq_one]
  rw [← hker, commutator_def (FundamentalGroup.Concat N x₀),
    ← Subgroup.map_top_of_surjective (TwistedAlexander.concatEquiv N x₀).toMonoidHom
      (TwistedAlexander.concatEquiv N x₀).surjective, ← Subgroup.map_commutator]
  exact (Subgroup.map_injective (TwistedAlexander.concatEquiv N x₀).injective).eq_iff

/-- For the trivial representation the twisted Alexander polynomials of degree one are the orders of
the Alexander module of the fundamental group of Mathlib, for the class with the same values on
loops. -/
theorem isPolynomial_trivial_iff {N : Type} [TopologicalSpace N] {x₀ : N}
    {φ : FundamentalGroup N x₀ →* Multiplicative ℤ} (hφ : Function.Surjective φ)
    {ψ : FundamentalGroup.Concat N x₀ →* Multiplicative ℤ} (h : ∀ g, ψ g = φ g.unop)
    (Δ : ℤ[T;T⁻¹]) :
    TwistedAlexander.IsPolynomial N x₀ (Representation.trivial ℤ _ ℤ) ψ 1 Δ ↔
      Module.IsOrderB ℤ[T;T⁻¹] (Alexander.Module φ hφ) Δ := by
  have hψ : ψ.comp (TwistedAlexander.concatEquiv N x₀).toMonoidHom = φ⁻¹ :=
    MonoidHom.ext fun g => (h _).trans (map_inv φ g)
  have hiff : TwistedAlexander.IsPolynomial N x₀ (Representation.trivial ℤ _ ℤ) ψ 1 Δ ↔
      IsModuleOrder φ⁻¹ (Representation.trivial ℤ _ ℤ) 1 Δ := by
    rw [← hψ]
    exact Iff.rfl
  rw [hiff, isModuleOrder_iff_isGroupPolynomial _ _ le_rfl,
    isGroupPolynomial_one_iff_isOrder_alexanderModule_inv φ⁻¹ (Alexander.surjective_inv hφ)]
  exact Alexander.isOrder_congr _ _ _ _ (MulEquiv.refl _)
    (MonoidHom.ext fun g => (inv_inv (φ g)).symm) Δ

/-- **The Alexander polynomials are the twisted ones for the trivial representation.**  A Laurent
polynomial is an Alexander polynomial of the space `C` exactly when `C` is path connected and the
polynomial is a twisted Alexander polynomial of `C` of degree one, for the trivial representation
on the integers and a class `ψ` that identifies the first homology of `C` with `ℤ`. -/
theorem isAlexanderPolynomial_iff_exists_isPolynomial (C : Type) [TopologicalSpace C]
    (Δ : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial C Δ ↔ PathConnectedSpace C ∧
      ∃ (x : C) (ψ : FundamentalGroup.Concat C x →* Multiplicative ℤ), Function.Surjective ψ ∧
        ψ.ker = commutator (FundamentalGroup.Concat C x) ∧
          TwistedAlexander.IsPolynomial C x (Representation.trivial ℤ _ ℤ) ψ 1 Δ := by
  refine and_congr_right fun _ => exists_congr fun x => ⟨?_, ?_⟩
  · rintro ⟨φ, hφ, hker, hΔ⟩
    let ψ : FundamentalGroup.Concat C x →* Multiplicative ℤ :=
      φ.fromOpposite fun _ _ => Commute.all _ _
    exact ⟨ψ, fun n => (hφ n).imp' MulOpposite.op fun _ h => h,
      (ker_eq_commutator_iff fun _ => rfl).mpr hker,
      (isPolynomial_trivial_iff hφ (ψ := ψ) (fun _ => rfl) Δ).mpr hΔ⟩
  · rintro ⟨ψ, hψ, hker, hΔ⟩
    let φ : FundamentalGroup C x →* Multiplicative ℤ :=
      MonoidHom.unop (ψ.toOpposite fun _ _ => Commute.all _ _)
    have hφ : Function.Surjective φ := fun n => (hψ n).imp' MulOpposite.unop fun _ h => h
    exact ⟨φ, hφ, (ker_eq_commutator_iff fun _ => rfl).mp hker,
      (isPolynomial_trivial_iff hφ (fun _ => rfl) Δ).mp hΔ⟩

end SharedLemmasB
