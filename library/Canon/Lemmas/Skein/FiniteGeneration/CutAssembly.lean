/-
Finite generation of the skein algebra of a surface with a cut system.
-/
import Canon.Lemmas.Skein.FiniteGeneration.Assembly
import Canon.Lemmas.Skein.FiniteGeneration.EdgeTransverse

/-!
# Finite generation of the skein algebra of a surface with a cut system

Let `cs` be a cut system of the oriented surface `F` (`Skein.CutSystem`).  The induction of
`Skein.SkeinAlgebra.finiteType_of_complexity` is run for the core systems in general position
with respect to `cs` (`Skein.CutSystem.IsGood`) and their complexity, the number of their points
over the edges (`Skein.CutSystem.complexity`).

A single curve in general position which has more than twice as many points over the edges as
there are edges crosses some edge twice in the same direction: this is the pigeonhole principle
for the pairs of an edge and a direction.

## Main results

* `Skein.CutSystem.IsGood.exists_same_direction`: the pigeonhole principle.
* `Skein.CutSystem.finiteType_of_forall`: finite generation of the skein algebra, from the
  finiteness of the classes of the short curves and the exchange of two crossings of an edge in
  the same direction.
-/

open scoped Manifold ContDiff Topology
open Set Function

noncomputable section

namespace Skein.CutSystem

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F]
  [ChartedSpace H F] [IsManifold I ∞ F] {cs : CutSystem I F} {o : Manifold.Orientation I F}

/-- **The pigeonhole principle for the crossings of the edges.**  A single curve in general
position with respect to a cut system which has more than twice as many points over the edges as
the cut system has edges crosses some edge at two different points in the same direction: the
derivatives of the coordinate across the edge at the two parameters have the same sign. -/
theorem IsGood.exists_same_direction {K : Fin 1 → ℝ → F × ℝ} (h : cs.IsGood o K)
    (hfin : (cs.hits K).Finite) (hl : 2 * Nat.card cs.Edge < cs.complexity K) :
    ∃ (a : cs.Edge) (s₁ s₂ : ℝ), (¬ ∃ k : ℤ, s₂ = s₁ + k) ∧ (K 0 s₁).1 ∈ cs.edgeSet a ∧
      (K 0 s₂).1 ∈ cs.edgeSet a ∧
      0 < deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₁ *
        deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₂ := by
  classical
  -- a parameter and an edge for every point over the edges
  have hex : ∀ x ∈ cs.hits K, ∃ (s : ℝ) (a : cs.Edge), K 0 s = x ∧ (K 0 s).1 ∈ cs.edgeSet a := by
    rintro x ⟨⟨i, s, rfl⟩, hx⟩
    obtain ⟨a, ha⟩ := cs.mem_graph_iff.1 hx
    have hi : i = 0 := Subsingleton.elim i 0
    subst hi
    exact ⟨s, a, rfl, ha⟩
  have hne : Nonempty cs.Edge := by
    have hpos : 0 < (cs.hits K).ncard := (Nat.zero_le _).trans_lt hl
    obtain ⟨x, hx⟩ := (ncard_pos hfin).1 hpos
    exact ⟨(hex x hx).choose_spec.choose⟩
  choose! σ α hσ hα using hex
  set φ : F × ℝ → cs.Edge × Bool := fun x =>
    (α x, decide (0 < deriv (fun t => (planeCoord (cs.edge (α x)) (K 0 t).1).2) (σ x))) with hφ
  have hcard : (univ : Set (cs.Edge × Bool)).ncard < (cs.hits K).ncard := by
    rw [ncard_univ, Nat.card_prod, Nat.card_eq_fintype_card (α := Bool), Fintype.card_bool,
      mul_comm]
    exact hl
  obtain ⟨x, hx, y, hy, hxy, hφxy⟩ :=
    exists_ne_map_eq_of_ncard_lt_of_maps_to hcard (f := φ) (fun x _ => mem_univ _) finite_univ
  have hα' : α x = α y := congrArg Prod.fst hφxy
  have hdec : decide (0 < deriv (fun t => (planeCoord (cs.edge (α x)) (K 0 t).1).2) (σ x)) =
      decide (0 < deriv (fun t => (planeCoord (cs.edge (α y)) (K 0 t).1).2) (σ y)) :=
    congrArg Prod.snd hφxy
  have hx1 := h.deriv_ne_zero (α x) 0 (σ x) (hα x hx)
  have hy1 := h.deriv_ne_zero (α y) 0 (σ y) (hα y hy)
  rw [← hα'] at hy1 hdec
  refine ⟨α x, σ x, σ y, ?_, hα x hx, hα' ▸ hα y hy, ?_⟩
  · rintro ⟨k, hk⟩
    refine hxy ?_
    rw [← hσ x hx, ← hσ y hy, hk, h.isCoreSystem.apply_add_intCast]
  · rcases lt_or_gt_of_ne hx1 with hneg | hpos
    · have hneg' : ¬ 0 < deriv (fun t => (planeCoord (cs.edge (α x)) (K 0 t).1).2) (σ y) := by
        intro h0
        have := (decide_eq_decide.1 hdec).2 h0
        exact lt_asymm hneg this
      exact mul_pos_of_neg_of_neg hneg (lt_of_le_of_ne (not_lt.1 hneg') hy1)
    · exact mul_pos hpos ((decide_eq_decide.1 hdec).1 hpos)

/-- **Finite generation of the skein algebra of a surface with a cut system, from its two
geometric inputs.**  Let `cs` be a cut system of the oriented surface `F`, and suppose that

* `hshort`: the spans of the single curves in general position without crossings which have at
  most `2 |Edge|` points over the edges lie in the span of a finite set;
* `hswap`: the span of a single curve in general position without crossings which crosses an
  edge twice in the same direction lies in the product of the spans of two core systems in
  general position plus the span of a third, all three with fewer points over the edges.

Then the skein algebra of `F` is finitely generated. -/
theorem finiteType_of_forall [T2Space F] (hE : Module.finrank ℝ E = 2) (cs : CutSystem I F)
    (o : Manifold.Orientation I F) (R : Type*) [CommRing R] (A : Rˣ)
    (hshort : ∃ S₀ : Set (SkeinAlgebra o R A), S₀.Finite ∧ ∀ K : Fin 1 → ℝ → F × ℝ,
      cs.IsGood o K → crossingSet Prod.fst K = ∅ → cs.complexity K ≤ 2 * Nat.card cs.Edge →
      coreSpan (thickenedOrientation o) R A K ≤ Submodule.span R S₀)
    (hswap : ∀ K : Fin 1 → ℝ → F × ℝ, cs.IsGood o K → crossingSet Prod.fst K = ∅ →
      ∀ (a : cs.Edge) (s₁ s₂ : ℝ), (¬ ∃ k : ℤ, s₂ = s₁ + k) → (K 0 s₁).1 ∈ cs.edgeSet a →
      (K 0 s₂).1 ∈ cs.edgeSet a →
      0 < deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₁ *
        deriv (fun t => (planeCoord (cs.edge a) (K 0 t).1).2) s₂ →
      ∃ (n₁ : ℕ) (K₁ : Fin n₁ → ℝ → F × ℝ) (n₂ : ℕ) (K₂ : Fin n₂ → ℝ → F × ℝ) (n₃ : ℕ)
        (K₃ : Fin n₃ → ℝ → F × ℝ), cs.IsGood o K₁ ∧ cs.IsGood o K₂ ∧ cs.IsGood o K₃ ∧
        cs.complexity K₁ < cs.complexity K ∧ cs.complexity K₂ < cs.complexity K ∧
        cs.complexity K₃ < cs.complexity K ∧
        coreSpan (thickenedOrientation o) R A K ≤
          coreSpan (thickenedOrientation o) R A K₁ * coreSpan (thickenedOrientation o) R A K₂ ⊔
            coreSpan (thickenedOrientation o) R A K₃) :
    Algebra.FiniteType R (SkeinAlgebra o R A) := by
  obtain ⟨S₀, hS₀, hshort'⟩ := hshort
  refine SkeinAlgebra.finiteType_of_complexity hE o R A (Algebra.adjoin R S₀)
    ⟨hS₀.toFinset, by rw [Finite.coe_toFinset]⟩ (fun n c => cs.IsGood o c)
    (fun n c => cs.complexity c) (fun n c h => h.isCoreSystem) (fun n c hc => ?_)
    (fun n c h T hT => ?_) (fun n c h _ i => ?_) (fun K hK hcr => ?_)
  · obtain ⟨c', hc', he⟩ := cs.exists_isGood hE o R A hc
    exact ⟨n, c', hc', he.ge⟩
  · refine h.coreSpan_le_of_forall hE R A T fun n' c' hc' hcr hh => hT n' c' hc' hcr ?_
    exact (congrArg Set.ncard hh).le
  · exact ⟨h.single i, ncard_le_ncard (cs.hits_reindex_subset c _) (h.finite_hits hE)⟩
  · by_cases hl : cs.complexity K ≤ 2 * Nat.card cs.Edge
    · exact Or.inl ((hshort' K hK hcr hl).trans (Algebra.span_le_adjoin R S₀))
    · obtain ⟨a, s₁, s₂, h12, h₁, h₂, hsign⟩ :=
        hK.exists_same_direction (hK.finite_hits hE) (not_le.1 hl)
      exact Or.inr (hswap K hK hcr a s₁ s₂ h12 h₁ h₂ hsign)

end Skein.CutSystem
