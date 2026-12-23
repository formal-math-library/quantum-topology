/-
The invariant of a framed link given by a ribbon functor is the trace of a braid word.
-/
import Canon.Lemmas.QuantumInvariant.ClosedTangleLink
import Canon.Lemmas.QuantumInvariant.KillingFunctorExists
import Canon.Lemmas.QuantumInvariant.KillingLinkValueExists
import Canon.QuantumInvariant.KillingLinkValue

/-!
# The invariant `τ_{g,ρ}` as a trace

The values on a framed link of the ribbon functors of a representation of a simple Lie algebra are
the traces of the braid words that close to the link. So the invariant exists and is that trace.

## Main results

* `QuantumInvariant.isKillingLinkValue_iff_isKillingWordValue`.
* `QuantumInvariant.IsKillingLinkValue.existsUnique`.
-/

open CategoryTheory MonoidalCategory PowerSeries TangleB
open scoped Manifold

noncomputable section

namespace QuantumInvariant

open QuantumGroup

attribute [local instance 100] LieRing.ofAssociativeRing

variable {g : Type} [LieRing g] [LieAlgebra ℂ g] [FiniteDimensional ℂ g]
  [LieAlgebra.IsSimple ℂ g] {V : Type} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]
  {ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V} {m : ℕ}
  {L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m}

section Data

variable {r : ℕ} {𝔥 : LieSubalgebra ℂ g} {b : LieAlgebra.Basis (Fin r) 𝔥} {C : CartanDatum (Fin r)}
  {hb : ∀ i j, b.A i j = C.cartan j i} {hC : C.IsFiniteType} {hC' : C.IsIndecomposable}
  {w₀ : List (Fin r)} {hw₀ : C.IsLongestWord w₀} {i : Fin r}

/-- The value on a framed link of a functor of the representation is the trace of a braid word that
closes to the link. -/
theorem IsKillingLinkValue.IsFunctorValue.isKillingWordValue {f : FT.of [] ⟶ FT.of []} {x : ℂ⟦X⟧}
    (h : IsFunctorValue (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2 ρ f x)
    (hf : IsMorphismOf f L) : IsKillingWordValue ρ L x := by
  obtain ⟨M, B, F, hF, ψ, hMB, hv, hψ, hX, hx⟩ := h
  obtain ⟨T, K, hf, hK, hs, hL⟩ := hf
  rw [FramedTangleB.toLink_eq_circleLink3 hK] at hL
  exact .of_functor hMB hv hψ hX hf
    (fun j => (FramedTangleB.isSelfLinkingNumber_component_iff hK j _).1 (hs j)) hL hx

variable (b hb hC hC' hw₀ i ρ L) in
/-- Every framed link has a value of a functor of the representation. -/
theorem IsKillingLinkValue.exists_isFunctorValue : ∃ f x, IsMorphismOf f L ∧
    IsFunctorValue (UhB.drinfeldJimboRibbon b C hb hC hC' w₀ hw₀ i).2 ρ f x := by
  obtain ⟨M, B, F, hF, ψ, hMB, hv, hψ, hX, hx⟩ :=
    IsKillingWordValue.exists_functor ρ b C hb hC hC' w₀ hw₀ i
  obtain ⟨f, T, hf, hs, hL⟩ := (existsUnique_closedClass L).exists
  obtain ⟨K, hK⟩ := T.exists_framedLink
  obtain ⟨x, -, hx⟩ := hx L hf hs hL
  refine ⟨f, x, ⟨T, K, hf, hK, fun j => (FramedTangleB.isSelfLinkingNumber_component_iff hK j _).2
    (hs j), ?_⟩, M, B, F, hF, ψ, hMB, hv, hψ, hX, hx⟩
  rwa [FramedTangleB.toLink_eq_circleLink3 hK]

end Data

/-- **The invariant `τ_{g,ρ}` of a framed link is the trace of a braid word** that closes to the
link. -/
theorem isKillingLinkValue_iff_isKillingWordValue {x : ℂ⟦X⟧} :
    IsKillingLinkValue ρ L x ↔ IsKillingWordValue ρ L x := by
  refine ⟨fun h => ?_, fun hx => Set.eq_singleton_iff_unique_mem.2 ⟨?_, ?_⟩⟩
  · obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, f, hf, hx⟩ :=
      (Set.eq_singleton_iff_unique_mem.1 h).1
    exact hx.isKillingWordValue hf
  · obtain ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, -⟩ := id hx
    obtain ⟨f, y, hf, hy⟩ := IsKillingLinkValue.exists_isFunctorValue ρ L b hb hC hC' hw₀ i
    exact ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, f, hf,
      hx.unique (hy.isKillingWordValue hf) ▸ hy⟩
  · rintro y ⟨r, 𝔥, b, C, hb, hC, hC', w₀, hw₀, i, f, hf, hy⟩
    exact (hy.isKillingWordValue hf).unique hx

/-- Every framed link has exactly one value of the invariant. -/
theorem IsKillingLinkValue.existsUnique (ρ : g →ₗ⁅ℂ⁆ Module.End ℂ V)
    (L : Knot.IntFramedLink (𝓡 3) (Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) m) :
    ∃! x, IsKillingLinkValue ρ L x := by
  obtain ⟨x, hx⟩ := IsKillingWordValue.exists_of_isSimple ρ L
  exact ⟨x, isKillingLinkValue_iff_isKillingWordValue.2 hx, fun y hy =>
    (isKillingLinkValue_iff_isKillingWordValue.1 hy).unique hx⟩

end QuantumInvariant

end
