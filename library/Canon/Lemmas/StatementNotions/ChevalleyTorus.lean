/-
Chevalley involutions of connected reductive groups invert maximal tori.
-/
import Canon.Lemmas.FurtherTheory.GinzburgKazhdan.Group.MaximalTorus
import Canon.Lemmas.StatementNotions.CartanTorus
import Canon.StatementNotions.ChevalleyTwist

/-!
# Chevalley involutions and maximal tori

## Main results

* `StatementNotions.isChevalleyInvolution_iff_forall_pointInv`: the Chevalley involutions of a
  connected reductive group are the involutions that invert every point of some maximal torus.
-/

noncomputable section

open HopfAlgebra

universe u

namespace StatementNotions

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]

/-- The ideal of a maximal torus is the kernel of a map onto the functions of a torus. -/
theorem exists_ker_eq_of_minimal_isTorus {T : Ideal H}
    (hT : Minimal (IsOppositeBorelPair.IsTorus k) T) :
    ∃ (X : Type u) (_ : AddCommGroup X) (_ : Module.Free ℤ X) (_ : Module.Finite ℤ X)
      (φ : H →ₐc[k] AddMonoidAlgebra k X), Function.Surjective φ ∧
      RingHom.ker (φ : H →ₐ[k] AddMonoidAlgebra k X) = T := by
  have : T.IsHopfIdeal k := hT.1.1.1
  have : ConnectedSpace (PrimeSpectrum (H ⧸ T)) := hT.1.1.2.2
  obtain ⟨X, _, h₁, h₂, φ, hφ, hmax, hle⟩ := (isToral_idealLie hT.1).exists_minimal_isTorus_ker
  exact ⟨X, _, h₁, h₂, φ, hφ, (hT.eq_of_ge hmax.1
    ((ker_le_generatedIdeal φ hle).trans (eq_generatedIdeal_idealLie (k := k) T).ge)).symm⟩

omit [CharZero k] [IsAlgClosed k] [Algebra.FiniteType k H] in
/-- The points of a closed subgroup are the points of the group at which its ideal vanishes. -/
theorem exists_comp_eq_of_forall_ker {B : Type*} [CommRing B] [Algebra k B] {φ : H →ₐ[k] B}
    (hφ : Function.Surjective φ) {g : H →ₐ[k] k} (hg : ∀ f ∈ RingHom.ker φ, g f = 0) :
    ∃ t : B →ₐ[k] k, t.comp φ = g :=
  ⟨(Ideal.Quotient.liftₐ _ g hg).comp (Ideal.quotientKerAlgEquivOfSurjective hφ).symm,
    AlgHom.ext fun f => congrArg (Ideal.Quotient.liftₐ _ g hg)
      ((Ideal.quotientKerAlgEquivOfSurjective hφ).symm_apply_eq.2 rfl :
        _ = Ideal.Quotient.mk (RingHom.ker φ) f)⟩

/-- **A Chevalley involution inverts a maximal torus.**  On a connected reductive group the
Chevalley involutions are the involutions that send every point of some maximal torus to its
inverse. -/
theorem isChevalleyInvolution_iff_forall_pointInv {G : ComplexAlgebraicGroup}
    [ConnectedSpace (PrimeSpectrum G.functions)] (hG : IsReductive ℂ G.functions)
    {θ : G.functions →ₐc[ℂ] G.functions} :
    IsChevalleyInvolution θ ↔ Function.Involutive θ ∧ ∃ T : Ideal G.functions,
      Minimal (IsOppositeBorelPair.IsTorus ℂ) T ∧ ∀ g : G.Point, (∀ f ∈ T, g f = 0) →
        g.comp (θ : G.functions →ₐ[ℂ] G.functions) = pointInv g := by
  refine ⟨fun h => ⟨h.involutive, ?_⟩, fun ⟨hθ, T, hT, h⟩ => ⟨hθ, ?_⟩⟩
  · obtain ⟨C, _, hC⟩ := h.exists_cartan
    obtain ⟨X, _, _, _, φ, hφ, hmax, rfl⟩ := exists_maximalTorus_range_map_eq hG C
    refine ⟨_, hmax, fun g hg => ?_⟩
    obtain ⟨t, rfl⟩ := exists_comp_eq_of_forall_ker hφ hg
    exact forall_comp_eq_pointInv_iff.2 hC t
  · obtain ⟨X, _, _, _, φ, hφ, rfl⟩ := exists_ker_eq_of_minimal_isTorus hT
    exact ⟨_, isCartanSubalgebra_range_map hG hφ hT, forall_comp_eq_pointInv_iff.1 fun t =>
      h _ fun f hf => (congrArg t hf).trans (map_zero t)⟩

end StatementNotions
