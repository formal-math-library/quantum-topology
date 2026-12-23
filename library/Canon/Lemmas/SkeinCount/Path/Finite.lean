/-
Lemmas only: finitely many topological types occur if the numbers of components are bounded.
-/
import Canon.Geometry.SkeinCount.Scheme
import Canon.Lemmas.SkeinCount.Path.Types

/-!
# Numbers of components and finiteness

If the maps near each parameter have at most some number of components, then over a compact set of
parameters finitely many topological types have an Euler characteristic above any given number.  At
a regular parameter then even finitely many maps have one.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace SkeinsOnBranes.PerturbationScheme

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {X : Type} [TopologicalSpace X] [ChartedSpace E X] [IsManifold 𝓘(ℝ, E) ∞ X]
  {F : Type} [NormedAddCommGroup F] [NormedSpace ℝ F] [FiniteDimensional ℝ F]
  {HM : Type} [TopologicalSpace HM] {IM : ModelWithCorners ℝ F HM}
  {M : Type} [TopologicalSpace M] [ChartedSpace HM M] [IsManifold IM ∞ M]
  {σ : ℝ → SymplecticForm 𝓘(ℝ, E) X} {B : BraneFamily σ IM M} {A : B.RelativeClass}
  {S : PerturbationScheme B A}

/-- **Finitely many topological types** with Euler characteristic above any given number occur over
a compact set of parameters, if the numbers of components are locally bounded. -/
theorem finite_topologicalType
    (hN : ∀ l₀, ∃ N : ℕ, ∀ᶠ l in 𝓝 l₀, ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N) {K : Set S.Param}
    (hK : IsCompact K) (n : ℤ) :
    ((fun c => (S.curve c).topologicalType) ''
      {c | (∃ l ∈ K, c ∈ S.moduli l) ∧ n ≤ (S.curve c).smoothedEuler}).Finite := by
  obtain ⟨N, h⟩ : ∃ N : ℕ, ∀ l ∈ K, ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N := by
    refine hK.induction_on (p := fun K' => ∃ N : ℕ, ∀ l ∈ K', ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N) ⟨0, fun l hl => hl.elim⟩
      (fun K₁ K₂ h ⟨N, h'⟩ => ⟨N, fun l hl => h' l (h hl)⟩)
      (fun K₁ K₂ ⟨N₁, h₁⟩ ⟨N₂, h₂⟩ => ⟨max N₁ N₂, ?_⟩) fun l _ => ?_
    · rintro l (hl | hl) u hu
      exacts [(h₁ l hl u hu).trans (le_max_left _ _), (h₂ l hl u hu).trans (le_max_right _ _)]
    · obtain ⟨N, h⟩ := hN l
      exact ⟨_, mem_nhdsWithin_of_mem_nhds h, N, fun l hl => hl⟩
  refine ((Set.finite_Icc n (2 * N)).prod (finite_Iic (3 * (2 * (N : ℤ) - n)).toNat)).subset ?_
  rintro _ ⟨c, ⟨⟨l, hl, hc⟩, hn⟩, rfl⟩
  exact (S.curve c).topologicalType_mem hn (h l hl c hc)

/-- The Euler characteristics of the maps of a parameter are bounded above, if the numbers of
components are locally bounded. -/
theorem bddAbove_smoothedEuler
    (hN : ∀ l₀, ∃ N : ℕ, ∀ᶠ l in 𝓝 l₀, ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N) (l : S.Param) :
    BddAbove ((fun c => (S.curve c).smoothedEuler) '' S.moduli l) := by
  obtain ⟨N, hN⟩ :=
    ((finite_topologicalType hN (isCompact_singleton (x := l)) 0).image Prod.fst).bddAbove
  refine ⟨max N 0, ?_⟩
  rintro _ ⟨c, hc, rfl⟩
  rcases le_total 0 (S.curve c).smoothedEuler with h | h
  · exact (hN ⟨_, ⟨c, ⟨⟨l, rfl, hc⟩, h⟩, rfl⟩, rfl⟩).trans (le_max_left _ _)
  · exact h.trans (le_max_right _ _)

/-- At a regular parameter **finitely many maps** have an Euler characteristic above any given
number, if the numbers of components are locally bounded. -/
theorem IsAdequate.finite {w : S.Param → S.Point → ℤ} {P : Set S.Param} (hS : S.IsAdequate P w)
    (hN : ∀ l₀, ∃ N : ℕ, ∀ᶠ l in 𝓝 l₀, ∀ u ∈ S.moduli l,
      Nat.card (ConnectedComponents (S.curve u).carrier) ≤ N) {l : S.Param} (hl : l ∈ P) (n : ℤ) :
    {u ∈ S.moduli l | n ≤ (S.curve u).smoothedEuler}.Finite := by
  refine ((finite_topologicalType hN (isCompact_singleton (x := l)) n).biUnion fun p _ =>
    (hS.isCompact l hl p).finite ((hS.isDiscrete l hl).mono fun c hc => hc.1)).subset
      fun c hc => mem_biUnion ⟨c, ⟨⟨l, rfl, hc.1⟩, hc.2⟩, rfl⟩ ⟨hc.1, rfl⟩

end SkeinsOnBranes.PerturbationScheme
