import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.RibbonGraph.Carried
import Canon.Other.Proofs.Manifold.EmbeddedRibbonGraph
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Meridians along open embeddings and strands along carried graphs

An injective local diffeomorphism that preserves orientations takes meridians to meridians, the
piece being followed up to an increasing change of parameter. A map that carries one ribbon graph
onto another takes each strand to a strand of the same colour, up to such a change.

## Main results

* `Canon.IsMeridianLoop.map_isLocalDiffeomorph`
* `Canon.EmbeddedRibbonGraph.IsCarriedBy.exists_strand`
-/

noncomputable section

open Set Function
open scoped Manifold ContDiff

namespace Canon

section Meridian

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {o : ManifoldOrientation I M} {o' : ManifoldOrientation J N}

/-- An injective orientation-preserving local diffeomorphism takes meridians to meridians. -/
theorem IsMeridianLoop.map_isLocalDiffeomorph {f : M → N} (hf : IsLocalDiffeomorph I J ∞ f)
    (hi : Injective f) (ho : IsOrientationPreserving o o' f) {K : Set M} {a : ℝ → M} {D : Set ℝ}
    {γ : C(Circle, ↥Kᶜ)} (h : IsMeridianLoop o K a D γ) {K' : Set N}
    (hK : ∀ x, f x ∈ K' ↔ x ∈ K) {a' : ℝ → N} {D' : Set ℝ} {ρ : ℝ → ℝ} (hρ : StrictMono ρ)
    (hρc : Continuous ρ) (hD : MapsTo ρ D D') (ha : ∀ t ∈ D, f (a t) = a' (ρ t))
    {γ' : C(Circle, ↥K'ᶜ)} (hγ : ∀ w, (γ' w : N) = f (γ w)) :
    IsMeridianLoop o' K' a' D' γ' := by
  obtain ⟨φ, hφ, hinj, ho₁, haxis, ⟨s, hs, hsc, hsa⟩, hw⟩ := h
  refine ⟨f ∘ φ, fun x ↦ (hφ x).comp (K := J) (P := N) (hf _), hi.comp hinj,
    IsOrientationPreserving.comp ho ho₁ (hf.mdifferentiable (by simp))
      fun x ↦ (hφ x).mdifferentiableAt (by simp),
    fun x ↦ (hK _).trans (haxis x),
    ⟨ρ ∘ s, hρ.comp hs, hρc.comp hsc, fun z ↦ ⟨hD (hsa z).1, ?_⟩⟩, fun w ↦ ?_⟩
  · exact (congrArg f (hsa z).2).trans (ha _ (hsa z).1)
  · rw [hγ, hw]
    rfl

end Meridian

namespace EmbeddedRibbonGraph

universe u v

variable {κ : Type u} {Coupon : List (TangleEnd κ) → List (TangleEnd κ) → Type v}
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
  {H' : Type*} [TopologicalSpace H'] {J : ModelWithCorners ℝ E' H'}
  {N : Type*} [TopologicalSpace N] [ChartedSpace H' N] [IsManifold J ∞ N]
  {T : EmbeddedRibbonGraph κ Coupon I M} {T' : EmbeddedRibbonGraph κ Coupon J N}

omit [FiniteDimensional ℝ E] [FiniteDimensional ℝ E'] in
/-- Each strand of a carried graph goes onto one of the same colour, its parameter changed
increasingly. -/
theorem IsCarriedBy.exists_strand {f : M → N} (h : IsCarriedBy f T T') (e : T.Strand) :
    ∃ (e' : T'.Strand) (ρ : ℝ → ℝ), StrictMono ρ ∧ Continuous ρ ∧
      MapsTo ρ (T.domain e) (T'.domain e') ∧ T'.strandColour e' = T.strandColour e ∧
      ∀ t ∈ T.domain e, f (T.curve e t) = T'.curve e' (ρ t) := by
  obtain ⟨eL, eE, eC, hL, hE, -, -, hl, he⟩ := h
  rcases e with i | i
  · obtain ⟨ρ, F, ⟨hc, -⟩, -⟩ := hl i
    exact ⟨.inl (eL i), ρ.toFun, ρ.strictMono, ρ.smooth.continuous, fun _ _ ↦ trivial, hL i, hc⟩
  · obtain ⟨ρ, F, hc, -⟩ := he i
    exact ⟨.inr (eE i), ρ.toFun, strictMono_of_deriv_pos ρ.deriv_pos, ρ.smooth.continuous,
      fun _ ht ↦ ρ.mem_Icc ht, hE i, hc⟩

end EmbeddedRibbonGraph

end Canon

end
