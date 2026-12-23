/-
The trace of the exponential of a series of commuting operators.
-/
import Canon.Lemmas.Checks.QuantumAffine.Transfer.CartanSeries
import Canon.Lemmas.Published5.QCharacterTrace.BlockTrace

/-!
# The trace of the exponential of a series of commuting operators

Let `H` be a commutative algebra and `B` an algebra over `H` that receives the operators of a
finite-dimensional space `V`, with an `H`-linear functional `τ` that extends the trace. On a
subspace of `V` on which the operators of a commutative algebra have one generalised eigenvalue
each, the trace of an exponential of combinations of such operators with coefficients in `H` is
the dimension times the exponential of the combinations of their eigenvalues.

## Main definitions

* `Published5.QCharacterTrace.blockPairs`: the operators with their eigenvalues on a subspace.

## Main results

* `Published5.QCharacterTrace.trace_expCoeff_mul`.
-/

open Module QuantumGroup.QuantumAffine TensorProduct
open Checks.QuantumAffine (eigenPairs)

namespace Published5.QCharacterTrace

variable {V : Type*} [AddCommGroup V] [Module ℂ V]

/-- The pairs of an operator of a commutative algebra and its only generalised eigenvalue on a
subspace. -/
def blockPairs (S : Subalgebra ℂ (End ℂ V)) (hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g)
    (W : Submodule ℂ V) : Subalgebra ℂ (End ℂ V × ℂ) :=
  ⨅ v : W, eigenPairs S hS v

/-- Membership in `blockPairs`. -/
theorem mem_blockPairs {S : Subalgebra ℂ (End ℂ V)} {hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g}
    {W : Submodule ℂ V} {p : End ℂ V × ℂ} :
    p ∈ blockPairs S hS W ↔ p.1 ∈ S ∧ W ≤ p.1.maxGenEigenspace p.2 := by
  rw [blockPairs, Algebra.mem_iInf]
  exact ⟨fun h => ⟨(h 0).1, fun v hv => (h ⟨v, hv⟩).2⟩, fun h v => ⟨h.1, h.2 v.2⟩⟩

/-- The trace of an operator that preserves `W`, composed with a projection onto `W`. -/
theorem trace_comp_projection [FiniteDimensional ℂ V] {f : End ℂ V} {W : Submodule ℂ V}
    (hf : Set.MapsTo f W W) {p : V →ₗ[ℂ] W} (hp : p ∘ₗ W.subtype = LinearMap.id) :
    LinearMap.trace ℂ V (f * (W.subtype ∘ₗ p)) = LinearMap.trace ℂ W (f.restrict hf) := by
  have h : f * (W.subtype ∘ₗ p) = (W.subtype ∘ₗ f.restrict hf) ∘ₗ p := rfl
  rw [h, LinearMap.trace_comp_comm', ← LinearMap.comp_assoc, hp, LinearMap.id_comp]

variable {H B : Type*} [CommRing H] [Algebra ℂ H] [Ring B] [Algebra ℂ B] [Algebra H B]
  [IsScalarTower ℂ H B]

/-- **The trace of an exponential** over a subspace `W` on which the operators involved have one
generalised eigenvalue each. -/
theorem trace_expCoeff_mul [FiniteDimensional ℂ V] (j : End ℂ V →ₐ[ℂ] B) {τ : B →ₗ[H] H}
    (hτ : ∀ f, τ (j f) = algebraMap ℂ H (LinearMap.trace ℂ V f))
    {S : Subalgebra ℂ (End ℂ V)} {hS : ∀ f ∈ S, ∀ g ∈ S, Commute f g} {W : Submodule ℂ V}
    (hW : ∀ f ∈ S, Set.MapsTo f W W) {p : V →ₗ[ℂ] W} (hp : p ∘ₗ W.subtype = LinearMap.id)
    {κ : Type*} (s : Finset κ) (a : ℕ → κ → H) {x : ℕ → κ → End ℂ V} {c : ℕ → κ → ℂ}
    (h : ∀ m k, (x m k, c m k) ∈ blockPairs S hS W) (n : ℕ) :
    τ (expCoeff (fun m => ∑ k ∈ s, a m k • j (x m k)) n * j (W.subtype ∘ₗ p)) =
      (finrank ℂ W : H) * expCoeff (fun m => ∑ k ∈ s, a m k * algebraMap ℂ H (c m k)) n := by
  set E := blockPairs S hS W
  let Φ : H ⊗[ℂ] E →ₐ[ℂ] B := Algebra.TensorProduct.lift (IsScalarTower.toAlgHom ℂ H B)
    ((j.comp (AlgHom.fst ℂ (End ℂ V) ℂ)).comp E.val) fun _ _ => Algebra.commutes _ _
  let Ψ : H ⊗[ℂ] E →ₐ[ℂ] H := Algebra.TensorProduct.lift (AlgHom.id ℂ H)
    ((Algebra.ofId ℂ H).comp ((AlgHom.snd ℂ (End ℂ V) ℂ).comp E.val)) fun _ _ => Commute.all _ _
  have hΦ : ∀ (b : H) (e : E), Φ (b ⊗ₜ e) = b • j (e : End ℂ V × ℂ).1 := fun b e =>
    (Algebra.TensorProduct.lift_tmul ..).trans (Algebra.smul_def _ _).symm
  have hΨ : ∀ (b : H) (e : E), Ψ (b ⊗ₜ e) = b * algebraMap ℂ H (e : End ℂ V × ℂ).2 := fun b e =>
    Algebra.TensorProduct.lift_tmul ..
  have key : ∀ X, τ (Φ X * j (W.subtype ∘ₗ p)) = (finrank ℂ W : H) * Ψ X := fun X => by
    induction X using TensorProduct.induction_on with
    | zero => simp
    | tmul b e =>
      obtain ⟨hS', he⟩ := mem_blockPairs.1 e.2
      rw [hΦ, hΨ, smul_mul_assoc, ← map_mul, map_smul, hτ, trace_comp_projection (hW _ hS') hp,
        trace_restrict_eq (hW _ hS') he, map_mul, map_natCast, smul_eq_mul]
      ring
    | add X Y hX hY => rw [map_add, add_mul, map_add, hX, hY, map_add, mul_add]
  have := key (expCoeff (fun m => ∑ k ∈ s, a m k ⊗ₜ ⟨_, h m k⟩) n)
  simpa only [map_expCoeff, map_sum, hΦ, hΨ] using this

end Published5.QCharacterTrace
