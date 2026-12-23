/-
Flips of tagged triangulations act by mutation.
-/
import Canon.MarkedSurface.TaggedArc.Associated.Statements
import Canon.Lemmas.MarkedSurface.TaggedArc.EnoughEdges
import Canon.MarkedSurface.TaggedArc.Proofs.IdealFlip
import Canon.MarkedSurface.TaggedArc.Proofs.PositiveLift
import Canon.Lemmas.MarkedSurface.TaggedArc.TaggedDictionary

/-!
# Tagged flips and matrix mutation

The proof that tagged flips change the signed adjacency matrix by matrix mutation.
-/

open Set Function
open scoped Manifold ContDiff

namespace MarkedSurface

universe u

variable {S : Type u} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)]

section Update

omit [IsManifold (𝓡∂ 2) ∞ S] [T2Space S] [CompactSpace S] [ConnectedSpace S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] in
/-- Labels stay injective under a flip. -/
theorem injective_update_of_isTaggedTriangulation {M : Finset S} {ι : Type*} [DecidableEq ι]
    {T : ι → TaggedArc (𝓡∂ 2) M} (hinj : Injective T) (hT : IsTaggedTriangulation (range T))
    {k : ι} {γ : TaggedArc (𝓡∂ 2) M} (hγ : γ ≠ T k)
    (hT' : IsTaggedTriangulation (range (update T k γ))) : Injective (update T k γ) := by
  intro i j e
  by_contra hij
  wlog hi : i = k generalizing i j with H
  · by_cases hj : j = k
    · exact H e.symm (Ne.symm hij) hj
    · rw [update_of_ne hi, update_of_ne hj] at e
      exact hij (hinj e)
  subst hi
  rw [update_self, update_of_ne (Ne.symm hij)] at e
  -- otherwise the flipped set is one tagged arc short of `T`
  obtain ⟨l, hl⟩ := hT'.2 (T i) fun β ⟨m, hm⟩ => by
    subst hm
    by_cases hm : m = i
    · rw [hm, update_self, e]
      exact hT.1 ⟨i, rfl⟩ ⟨j, rfl⟩ fun h => hij (hinj h)
    · rw [update_of_ne hm]
      exact hT.1 ⟨i, rfl⟩ ⟨m, rfl⟩ fun h => hm (hinj h).symm
  by_cases hli : l = i
  · rw [hli, update_self] at hl
    exact hγ hl
  · rw [update_of_ne hli] at hl
    exact hli (hinj hl)

end Update

section Lift

variable {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} {G C E κ ι : Type*}
  [Group G] [CircularOrder C] [MulAction G C] [FareySet.IsFareyAction G C] [TopologicalSpace E]
  [MulAction G E] [SimplyConnectedSpace E] {p : E → {x : S // x ∉ (↑M : Set S)}}
  {cusp : C → Filter E} {L : FareySet.IdealTriangulation G p cusp κ}

omit [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] [ConnectedSpace S] in
/-- A labelled tagged triangulation has finitely many labels and exactly one associated ideal
triangulation, which is one. -/
theorem IsPositiveLift.exists_associated (hL : IsPositiveLift o L) (hι : L.HasEnoughEdges)
    {T : ι → TaggedArc (𝓡∂ 2) M} (hinj : Injective T) (hT : IsTaggedTriangulation (range T)) :
    Finite ι ∧ ∃ A, IsAssociatedIdealTriangulation T A ∧ Injective A ∧
      IsIdealTriangulation (range A) ∧ ∀ A', IsAssociatedIdealTriangulation T A' → A' = A := by
  have hX : (L.arcSystem hι).IsTaggedTriangulation (range (taggedOrbit L hι ∘ T)) := by
    rw [range_comp]
    exact (isTaggedTriangulation_taggedOrbit_iff L hι _).2 hT
  obtain ⟨X₀, hass, hi₀, htri, huniq⟩ :=
    ArcSystem.exists_isAssociated ((taggedOrbit_bijective L hι).1.comp hinj) hX
  choose A hA using fun i => arcOrbit_surjective L (X₀ i)
  obtain rfl : (fun i => arcOrbit L (A i)) = X₀ := funext hA
  have hiA : Injective A := fun i j e => hi₀ (congrArg (arcOrbit L) e)
  have hideal : IsIdealTriangulation (range A) :=
    (isTriangulation_arcOrbit_iff L hι _).1 (by rwa [← range_comp])
  refine ⟨?_, A, (isAssociatedIdealTriangulation_iff L hι T A).2 hass, hiA, hideal,
    fun A' hA' => funext fun i => arcOrbit_injective L
      (congrFun (huniq _ ((isAssociatedIdealTriangulation_iff L hι T A').1 hA')) i)⟩
  have := (hL.finite_and_ncard_eq hideal hideal).1.to_subtype
  exact Finite.of_injective_finite_range hiA

end Lift

/-- **Tagged flips act by matrix mutation.**

Route: Lemma 9.7 of Fomin, Shapiro and Thurston. The closed stratum containing both tagged
triangulations is `MarkedSurface.ArcSystem.HasFlips.exists_flip_presentation`, a common change of
tags under which they come from ideal triangulations related by a flip; Proposition 4.8 there is
`FareySet.IdealTriangulation.isArcMatrix_flip`, and the matrix does not see the exchange of a loop
with the arc it encloses by `FareySet.IdealTriangulation.isArcMatrix_pair`. As a departure, arcs,
loops and punctures are read on the Farey set of the universal cover
(`isAssociatedIdealTriangulation_iff`), an enclosing loop being recognised by lifting its
punctured monogon. -/
theorem taggedFlip_signedAdjacency_eq_matrixMutation_proved
    {o : Manifold.Orientation (𝓡∂ 2) S} {M : Finset S} (hS : IsBordered o M) {ι : Type*}
    [DecidableEq ι] (T : ι → TaggedArc (𝓡∂ 2) M) (hinj : Injective T)
    (hT : IsTaggedTriangulation (range T)) (k : ι) :
    (Finite ι ∧ ∀ T' : Set (TaggedArc (𝓡∂ 2) M), IsTaggedTriangulation T' →
      T'.Finite ∧ T'.ncard = Nat.card ι) ∧
    (∃! B, IsTaggedSignedAdjacencyMatrix o T B) ∧
      (∃! γ, γ ≠ T k ∧ IsTaggedTriangulation (range (update T k γ))) ∧
      ∀ γ B B', γ ≠ T k → IsTaggedTriangulation (range (update T k γ)) →
        IsTaggedSignedAdjacencyMatrix o T B →
        IsTaggedSignedAdjacencyMatrix o (update T k γ) B' →
        B' = Cluster.matrixMutation id B k := by
  classical
  obtain ⟨G, C, _, _, _, E, _, _, _, p, cusp, κ, L, hL⟩ := hS.exists_isPositiveLift
  have := L.isFareyAction
  have hι := hS.hasEnoughEdges L
  obtain ⟨hfin, A, hA, hiA, hideal, hAuniq⟩ := hL.exists_associated hι hinj hT
  let τ := taggedOrbit L hι
  have hτ := taggedOrbit_bijective L hι
  have hX : (L.arcSystem hι).IsTaggedTriangulation (range (τ ∘ T)) := by
    rw [range_comp]
    exact (isTaggedTriangulation_taggedOrbit_iff L hι _).2 hT
  have hXγ : ∀ γ, (L.arcSystem hι).IsTaggedTriangulation (range (update (τ ∘ T) k (τ γ))) ↔
      IsTaggedTriangulation (range (update T k γ)) := fun γ => by
    rw [← comp_update, range_comp]
    exact isTaggedTriangulation_taggedOrbit_iff L hι _
  refine ⟨⟨hfin, fun T' hT' => ?_⟩, ?_, ?_, fun γ B B' hγ hT' hB hB' => ?_⟩
  · have hT'r : IsTaggedTriangulation (range ((↑) : T' → TaggedArc (𝓡∂ 2) M)) := by
      rwa [Subtype.range_coe]
    obtain ⟨hfin', A', -, hiA', hideal', -⟩ := hL.exists_associated hι Subtype.val_injective hT'r
    refine ⟨toFinite T', ?_⟩
    rw [← Nat.card_coe_set_eq, ← Nat.card_range_of_injective hiA',
      ← Nat.card_range_of_injective hiA, Nat.card_coe_set_eq, Nat.card_coe_set_eq]
    exact (hL.finite_and_ncard_eq hideal' hideal).2
  · obtain ⟨B, hB, huniq⟩ := hL.existsUnique_isSignedAdjacencyMatrix hiA hideal
    exact ⟨B, ⟨A, hA, hB⟩, fun B' ⟨A', hA', hB'⟩ => huniq B' (hAuniq A' hA' ▸ hB')⟩
  · obtain ⟨x, ⟨hne, htri⟩, huniq⟩ := (L.hasFlips_arcSystem hι).existsUnique_taggedFlip
      (hτ.1.comp hinj) hX k
    obtain ⟨γ, rfl⟩ := hτ.2 x
    exact ⟨γ, ⟨fun e => hne (congrArg τ e), (hXγ γ).1 htri⟩,
      fun γ' ⟨h1, h2⟩ => hτ.1 (huniq _ ⟨fun e => h1 (hτ.1 e), (hXγ γ').2 h2⟩)⟩
  · obtain ⟨A₁, hA₁, hB₁⟩ := hB
    obtain ⟨A₂, hA₂, hB₂⟩ := hB'
    obtain rfl := hAuniq A₁ hA₁
    have hinj' := injective_update_of_isTaggedTriangulation hinj hT hγ hT'
    obtain ⟨-, A', hA', hiA', hideal', huniq'⟩ := hL.exists_associated hι hinj' hT'
    obtain rfl := huniq' A₂ hA₂
    refine L.isArcMatrix_taggedFlip hι (hτ.1.comp hinj) hX (γ := τ γ) (fun e => hγ (hτ.1 e))
      ((hXγ γ).2 hT') ((isAssociatedIdealTriangulation_iff L hι T A₁).1 hA₁) ?_
      ((hL.isSignedAdjacencyMatrix_iff hiA hideal B).1 hB₁)
      ((hL.isSignedAdjacencyMatrix_iff hiA' hideal' B').1 hB₂)
    rw [← comp_update]
    exact (isAssociatedIdealTriangulation_iff L hι _ A₂).1 hA₂

end MarkedSurface
