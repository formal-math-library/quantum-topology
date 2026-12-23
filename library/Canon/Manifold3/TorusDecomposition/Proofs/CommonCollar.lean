/-
Collars made thin, joined and restricted.
-/
import Canon.Manifold3.TorusDecomposition.Proofs.Setup
import Canon.Lemmas.NormalSurfaces.TorusFamily.Interface
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# A common collar of two families of tori

Open product neighbourhoods of compact sets can be made as thin as wanted, joined when the sets
are disjoint and restricted to a part that is open in the set.  So two decompositions with
pairwise disjoint tori have a common collar.

## Main results

* `NormalSurfaces.TorusUniqueness.exists_collar_range_subset`: a thin collar.
* `NormalSurfaces.TorusUniqueness.isOpenEmbedding_collar_restrict`,
  `NormalSurfaces.TorusUniqueness.exists_collar_union`: restricting and joining collars.
* `NormalSurfaces.TorusUniqueness.exists_common_collar`: the collar of two families.
-/

noncomputable section

open Set Function Topology Filter Manifold3
open scoped Manifold ContDiff

namespace NormalSurfaces.TorusUniqueness

section Topological

variable {X : Type*} [TopologicalSpace X]

/-- A collar of a compact set can be chosen inside any neighbourhood of the set. -/
theorem exists_collar_range_subset {S : Set X} (hS : IsCompact S) {c : ↥S × ℝ → X}
    (hc : IsOpenEmbedding c) (h0 : ∀ x, c (x, 0) = x) {U : Set X} (hU : IsOpen U) (hSU : S ⊆ U) :
    ∃ c' : ↥S × ℝ → X, IsOpenEmbedding c' ∧ (∀ x, c' (x, 0) = x) ∧ range c' ⊆ U := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS
  obtain ⟨u, v, -, hv, hu, h0v, huv⟩ := generalized_tube_lemma (isCompact_univ (X := S))
    (isCompact_singleton (x := (0 : ℝ))) (hU.preimage hc.continuous)
    (by rintro ⟨x, t⟩ ⟨-, rfl⟩; exact (show c (x, 0) ∈ U from (h0 x).symm ▸ hSU x.2))
  obtain ⟨ε, hε, hεv⟩ := Metric.isOpen_iff.1 hv 0 (h0v rfl)
  have hne : ε / 2 ≠ 0 := (half_pos hε).ne'
  let h : ℝ → ℝ := fun t => ε / 2 * Real.arctan t
  have harc : IsOpenEmbedding Real.arctan :=
    isOpen_Ioo.isOpenEmbedding_subtypeVal.comp Real.tanOrderIso.symm.toHomeomorph.isOpenEmbedding
  have hh : IsOpenEmbedding h := (Homeomorph.mulLeft₀ _ hne).isOpenEmbedding.comp harc
  refine ⟨fun p => c (p.1, h p.2), hc.comp (IsOpenEmbedding.id.prodMap hh),
    fun x => by simp [h, h0], range_subset_iff.2 fun p => huv ⟨hu (mem_univ _), hεv ?_⟩⟩
  have h2 : |Real.arctan p.2| < 2 := (abs_lt.2 ⟨Real.neg_pi_div_two_lt_arctan p.2,
    Real.arctan_lt_pi_div_two p.2⟩).trans_le (by linarith [Real.pi_le_four])
  rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_mul, abs_of_pos (half_pos hε)]
  nlinarith [abs_nonneg (Real.arctan p.2)]

/-- A collar restricts to a part that is open in the set. -/
theorem isOpenEmbedding_collar_restrict {S S' : Set X} {c : ↥S × ℝ → X} (hc : IsOpenEmbedding c)
    (hsub : S' ⊆ S) (ho : IsOpen (((↑) : S → X) ⁻¹' S')) :
    IsOpenEmbedding fun p : ↥S' × ℝ => c (inclusion hsub p.1, p.2) :=
  hc.comp ((IsOpenEmbedding.prodMap ⟨IsEmbedding.inclusion hsub, by rwa [range_inclusion]⟩
    IsOpenEmbedding.id))

/-- Collars of two closed sets with disjoint ranges join. -/
theorem exists_collar_union {S₁ S₂ : Set X} (h₁ : IsClosed S₁) (h₂ : IsClosed S₂)
    {c₁ : ↥S₁ × ℝ → X} {c₂ : ↥S₂ × ℝ → X} (hc₁ : IsOpenEmbedding c₁) (hc₂ : IsOpenEmbedding c₂)
    (h₁0 : ∀ x, c₁ (x, 0) = x) (h₂0 : ∀ x, c₂ (x, 0) = x)
    (hd : Disjoint (range c₁) (range c₂)) :
    ∃ c : ↥(S₁ ∪ S₂) × ℝ → X, IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      range c = range c₁ ∪ range c₂ := by
  classical
  have hS : Disjoint S₁ S₂ := disjoint_left.2 fun x h h' =>
    disjoint_left.1 hd ⟨(⟨x, h⟩, 0), h₁0 _⟩ ⟨(⟨x, h'⟩, 0), h₂0 _⟩
  have hor : ∀ x : ↥(S₁ ∪ S₂), (x : X) ∉ S₁ → (x : X) ∈ S₂ := fun x h => x.2.resolve_left h
  let c : ↥(S₁ ∪ S₂) × ℝ → X := fun p =>
    if h : (p.1 : X) ∈ S₁ then c₁ (⟨p.1, h⟩, p.2) else c₂ (⟨p.1, hor p.1 h⟩, p.2)
  let j₁ : ↥S₁ × ℝ → ↥(S₁ ∪ S₂) × ℝ := Prod.map (inclusion subset_union_left) id
  let j₂ : ↥S₂ × ℝ → ↥(S₁ ∪ S₂) × ℝ := Prod.map (inclusion subset_union_right) id
  have hj₁ : IsOpenEmbedding j₁ := by
    refine IsOpenEmbedding.prodMap ⟨IsEmbedding.inclusion _, ?_⟩ IsOpenEmbedding.id
    rw [range_inclusion]
    convert (h₂.preimage (continuous_subtype_val (p := (· ∈ S₁ ∪ S₂)))).isOpen_compl using 1
    ext x
    exact ⟨fun h h' => disjoint_left.1 hS h h', fun h => x.2.resolve_right h⟩
  have hj₂ : IsOpenEmbedding j₂ := by
    refine IsOpenEmbedding.prodMap ⟨IsEmbedding.inclusion _, ?_⟩ IsOpenEmbedding.id
    rw [range_inclusion]
    convert (h₁.preimage (continuous_subtype_val (p := (· ∈ S₁ ∪ S₂)))).isOpen_compl using 1
    ext x
    exact ⟨fun h h' => disjoint_left.1 hS h' h, hor x⟩
  have e₁ : ∀ p, c (j₁ p) = c₁ p := fun p => dif_pos p.1.2
  have e₂ : ∀ p, c (j₂ p) = c₂ p := fun p =>
    dif_neg fun h => disjoint_left.1 hS h p.1.2
  have hcov : ∀ p, p ∈ range j₁ ∨ p ∈ range j₂ := fun p => by
    by_cases h : (p.1 : X) ∈ S₁
    · exact .inl ⟨(⟨p.1, h⟩, p.2), rfl⟩
    · exact .inr ⟨(⟨p.1, hor p.1 h⟩, p.2), rfl⟩
  have hcont : Continuous c := continuous_iff_continuousAt.2 fun p => by
    rcases hcov p with ⟨q, rfl⟩ | ⟨q, rfl⟩
    · rw [← hj₁.continuousAt_iff, show c ∘ j₁ = c₁ from funext e₁]
      exact hc₁.continuous.continuousAt
    · rw [← hj₂.continuousAt_iff, show c ∘ j₂ = c₂ from funext e₂]
      exact hc₂.continuous.continuousAt
  have hinj : Injective c := fun p q e => by
    rcases hcov p with ⟨a, rfl⟩ | ⟨a, rfl⟩ <;> rcases hcov q with ⟨b, rfl⟩ | ⟨b, rfl⟩ <;>
      simp only [e₁, e₂] at e
    · rw [hc₁.injective e]
    · exact (disjoint_left.1 hd ⟨a, rfl⟩ ⟨b, e.symm⟩).elim
    · exact (disjoint_left.1 hd ⟨b, rfl⟩ ⟨a, e⟩).elim
    · rw [hc₂.injective e]
  refine ⟨c, .of_continuous_injective_isOpenMap hcont hinj fun V hV => ?_, fun x => ?_, ?_⟩
  · convert (hc₁.isOpenMap _ (hV.preimage hj₁.continuous)).union
      (hc₂.isOpenMap _ (hV.preimage hj₂.continuous)) using 1
    refine Subset.antisymm ?_ (union_subset ?_ ?_)
    · rintro _ ⟨p, hp, rfl⟩
      rcases hcov p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      · exact .inl ⟨q, hp, (e₁ q).symm⟩
      · exact .inr ⟨q, hp, (e₂ q).symm⟩
    · exact image_subset_iff.2 fun q hq => ⟨j₁ q, hq, e₁ q⟩
    · exact image_subset_iff.2 fun q hq => ⟨j₂ q, hq, e₂ q⟩
  · rcases hcov (x, 0) with ⟨⟨a, t⟩, ha⟩ | ⟨⟨a, t⟩, ha⟩
    all_goals
      obtain ⟨hax, ht⟩ := Prod.ext_iff.1 ha
      obtain rfl : t = 0 := ht
      have hx : (a : X) = x := congrArg (Subtype.val) hax
      rw [← ha]
    exacts [((e₁ (a, 0)).trans (h₁0 a)).trans hx, ((e₂ (a, 0)).trans (h₂0 a)).trans hx]
  · refine Subset.antisymm (range_subset_iff.2 fun p => ?_) (union_subset ?_ ?_)
    · rcases hcov p with ⟨q, rfl⟩ | ⟨q, rfl⟩
      exacts [.inl ⟨q, (e₁ q).symm⟩, .inr ⟨q, (e₂ q).symm⟩]
    · exact range_subset_iff.2 fun q => ⟨_, e₁ q⟩
    · exact range_subset_iff.2 fun q => ⟨_, e₂ q⟩

end Topological

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M]

/-- The union of some of the tori of a family is open in the union of all of them. -/
theorem isOpen_preimage_sUnion_subfamily {𝒮 𝒮' : Set (Set M)} (hfin : 𝒮.Finite)
    (hd : 𝒮.PairwiseDisjoint id) (hc : ∀ T ∈ 𝒮, IsCompact T) (hsub : 𝒮' ⊆ 𝒮) :
    IsOpen (((↑) : ↥(⋃₀ 𝒮) → M) ⁻¹' ⋃₀ 𝒮') := by
  convert ((hfin.sdiff.isCompact_sUnion fun T hT => hc T hT.1).isClosed.preimage
    (continuous_subtype_val (p := (· ∈ ⋃₀ 𝒮)))).isOpen_compl (X := ↥(⋃₀ 𝒮)) using 1
  swap
  · exact 𝒮'
  ext ⟨x, T, hT, hxT⟩
  constructor
  · rintro ⟨T', hT', hxT'⟩ ⟨R, hR, hxR⟩
    exact disjoint_left.1 (hd hR.1 (hsub hT') fun e => hR.2 (e ▸ hT')) hxR hxT'
  · exact fun hno => by_contra fun h => hno ⟨T, ⟨hT, fun hT' => h ⟨T, hT', hxT⟩⟩, hxT⟩

/-- **A common collar**: two decompositions with pairwise disjoint tori have a collar of all
their tori in the interior. -/
theorem exists_common_collar {M : Type*} [TopologicalSpace M] [T2Space M]
    [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {𝒯 𝒯' : Set (Set M)}
    (h : IsTorusDecomposition (𝓡∂ 3) 𝒯) (h' : IsTorusDecomposition (𝓡∂ 3) 𝒯')
    (hd : (𝒯 ∪ 𝒯').PairwiseDisjoint id) :
    ∃ c : ↥(⋃₀ (𝒯 ∪ 𝒯')) × ℝ → M, IsOpenEmbedding c ∧ (∀ x, c (x, 0) = x) ∧
      range c ⊆ (𝓡∂ 3).interior M := by
  obtain ⟨a, ha, ha0, -⟩ := TorusFamily.exists_collar h
  obtain ⟨b, hb, hb0, -⟩ := TorusFamily.exists_collar h'
  have hc' : ∀ T ∈ 𝒯', IsCompact T := fun T hT =>
    TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h' hT)
  have hS₁ : IsCompact (⋃₀ 𝒯) := (TorusFamily.finite h).isCompact_sUnion fun T hT =>
    TorusFamily.isCompact (TorusFamily.isIncompressibleTorus_of_mem h hT)
  have hS₂ : IsCompact (⋃₀ (𝒯' \ 𝒯)) :=
    (TorusFamily.finite h').sdiff.isCompact_sUnion fun T hT => hc' T hT.1
  have hdis : Disjoint (⋃₀ 𝒯) (⋃₀ (𝒯' \ 𝒯)) := disjoint_left.2 <| by
    rintro x ⟨T, hT, hxT⟩ ⟨R, hR, hxR⟩
    exact disjoint_left.1 (hd (.inl hT) (.inr hR.1) fun e => hR.2 (e ▸ hT)) hxT hxR
  obtain ⟨U₁, U₂, hU₁, hU₂, hSU₁, hSU₂, hU⟩ :=
    SeparatedNhds.of_isCompact_isCompact hS₁ hS₂ hdis
  have hio : IsOpen ((𝓡∂ 3).interior M) :=
    (𝓡∂ 3).isOpen_interior (n := ∞) (by simp)
  have hint : ∀ {𝒮 : Set (Set M)}, IsTorusDecomposition (𝓡∂ 3) 𝒮 →
      ⋃₀ 𝒮 ⊆ (𝓡∂ 3).interior M :=
    fun {𝒮} h𝒮 => sUnion_subset fun T hT =>
      TorusFamily.subset_interior_of_mem h𝒮 hT
  obtain ⟨c₁, hc₁, hc₁0, hr₁⟩ :=
    exists_collar_range_subset hS₁ ha ha0 (hU₁.inter hio) (subset_inter hSU₁ (hint h))
  obtain ⟨c₂, hc₂, hc₂0, hr₂⟩ := exists_collar_range_subset hS₂
    (isOpenEmbedding_collar_restrict hb (sUnion_mono sdiff_subset)
      (isOpen_preimage_sUnion_subfamily (TorusFamily.finite h')
        (TorusFamily.pairwiseDisjoint h') hc' sdiff_subset))
    (fun x => hb0 _) (hU₂.inter hio)
    (subset_inter hSU₂ ((sUnion_mono sdiff_subset).trans (hint h')))
  obtain ⟨c, hc, hc0, hcr⟩ := exists_collar_union hS₁.isClosed hS₂.isClosed hc₁ hc₂ hc₁0 hc₂0
    (hU.mono (hr₁.trans inter_subset_left) (hr₂.trans inter_subset_left))
  rw [show ⋃₀ (𝒯 ∪ 𝒯') = ⋃₀ 𝒯 ∪ ⋃₀ (𝒯' \ 𝒯) by rw [← sUnion_union, union_sdiff_self]]
  exact ⟨c, hc, hc0, hcr ▸ union_subset (hr₁.trans inter_subset_right)
    (hr₂.trans inter_subset_right)⟩

end NormalSurfaces.TorusUniqueness

end
