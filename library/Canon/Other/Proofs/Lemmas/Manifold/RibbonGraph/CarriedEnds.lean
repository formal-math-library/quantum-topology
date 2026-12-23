import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried

/-!
# Free ends of carried ribbon graphs

A map that carries one ribbon graph onto another and is injective on it takes free ends to free
ends.

## Main results

* `Canon.EmbeddedRibbonGraph.IsCarriedBy.exists_endEquiv`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon.EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}

/-- A map that carries a graph onto one with as many free ends and is injective on it matches
the free ends, keeping the arcs, their colours and their directions. -/
theorem IsCarriedBy.exists_endEquiv {f : M → N} (h : IsCarriedBy f T T')
    (hinj : InjOn f T.image) (hn : T.numEnds = T'.numEnds) :
    ∃ (eE : Fin T.numEdges ≃ Fin T'.numEdges) (eN : Fin T.numEnds ≃ Fin T'.numEnds),
      (∀ i, T'.edgeColour (eE i) = T.edgeColour i) ∧
      (∀ i b e, T.endpoint (i, b) = Sum.inr e → T'.endpoint (eE i, b) = Sum.inr (eN e)) ∧
      ∀ i, ∃ (ρ : IntervalReparam) (F : ℝ × ℝ → TangentBundle J N),
        CarriesStrand f T T' (Sum.inr i) (Sum.inr (eE i)) ρ.toFun {0, 1} F := by
  obtain ⟨-, eE, eC, -, hE, hC, hcp, -, he⟩ := h
  have hfree : ∀ i b e, T.endpoint (i, b) = Sum.inr e →
      ∃ e', T'.endpoint (eE i, b) = Sum.inr e' := fun i b e hie => by
    rcases hq : T'.endpoint (eE i, b) with ⟨c', p⟩ | e'
    · exfalso
      obtain ⟨-, -, hat, -⟩ := T'.attached (eE i) b c' p hq
      obtain ⟨c, rfl⟩ := eC.surjective c'
      obtain ⟨ρ, -, hρ, -, hp⟩ := hcp c
      obtain ⟨q, hq', hρq⟩ := hρ.surjOn (CouponLabel.portPoint_mem _ p)
      have hb : ((b : ℕ) : ℝ) ∈ Icc (0 : ℝ) 1 := by fin_cases b <;> simp
      obtain ⟨g, F, hc, -⟩ := he i
      have hfix : g.toFun ((b : ℕ) : ℝ) = ((b : ℕ) : ℝ) := by
        fin_cases b <;> simp [g.map_zero, g.map_one]
      refine T.end_notMem_coupon i b e hie c ⟨q, hq', hinj
        (.inr (mem_iUnion.2 ⟨c, q, hq', rfl⟩))
        (.inl (mem_iUnion.2 ⟨.inr i, _, hb, rfl⟩)) ?_⟩
      rw [hp q hq', hρq, ← hat]
      exact ((hc _ hb).trans (congrArg (T'.curve (.inr (eE i))) hfix)).symm
    · exact ⟨e', rfl⟩
  choose f' hf' using fun e => hfree (T.endpoint.symm (.inr e)).1 (T.endpoint.symm (.inr e)).2 e
    (T.endpoint.apply_symm_apply _)
  have hfi : Injective f' := fun e e' hee => by
    have := T'.endpoint.injective ((hf' e).trans ((congrArg Sum.inr hee).trans (hf' e').symm))
    rw [Prod.ext_iff, eE.injective.eq_iff, ← Prod.ext_iff] at this
    exact Sum.inr_injective (T.endpoint.symm.injective this)
  have hfb : Bijective f' :=
    (Fintype.bijective_iff_injective_and_card _).2 ⟨hfi, by simp [hn]⟩
  refine ⟨eE, Equiv.ofBijective f' hfb, hE, fun i b e hie => ?_, he⟩
  have he' := hf' e
  rw [← hie, T.endpoint.symm_apply_apply] at he'
  exact he'

end Canon.EmbeddedRibbonGraph

end
