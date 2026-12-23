/-
The locally finite fundamental cycles of a manifold are one class of locally finite homology.
-/
import Canon.Lemmas.SingularHomology.ClassAlongCompact
import Canon.Lemmas.TopManifold.CircleCycle
import Canon.Lemmas.TopManifold.ModelWithCorners
import Canon.Manifold3.GromovNorm.Proofs.OpenVolume.Exhaustion

/-!
# The locally finite fundamental class

A manifold `M` without boundary, compact or not, with an orientation has a locally finite
fundamental cycle, and the others are those which differ from it by the boundary of a locally
finite chain.  So the locally finite fundamental cycles are the cycles of one class in the locally
finite homology of `M`.

Route: the chains over the members of an exhaustion by compact sets are corrected by boundaries,
one after the other, until they are stable over each compact set; this needs that the homology
along a compact set vanishes above the dimension, and is detected by the points in the dimension
(Hatcher, Lemma 3.27).

## Main results

* `TopManifold.exists_isLocallyFiniteFundamentalCycle_iff`: the class of the fundamental cycles.
-/

noncomputable section

open AlgebraicTopology Set SingularSubdivision
open Manifold3.GromovThurston Manifold3.OpenVolume

universe u

namespace TopManifold

variable {M : Type u} [TopologicalSpace M] {k n : ℕ}

/-- **The limit of finite chains.**  Finite chains whose successive differences are boundaries over
the members of an exhaustion have a limit, after boundaries are added to them: a function on the
simplices which is one of the chains over each member. -/
theorem exists_limit_chain (K : CompactExhaustion M)
    (D : ℕ → (singularChainComplexB ℝ (univ : Set M)).X k)
    (hD : ∀ N, ∃ G, D (N + 1) - D N -
      ((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom G ∈ chainsOn (K N)ᶜ k) :
    ∃ (c : C(Splx k, M) → ℝ) (E : ℕ → (singularChainComplexB ℝ (univ : Set M)).X (k + 1)),
      ∀ N (σ : C(Splx k, M)), (range σ ∩ K N).Nonempty → chainCoefficient k
        (D N + ((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom (E N)) σ = c σ := by
  classical
  choose G hG using hD
  let E : ℕ → (singularChainComplexB ℝ (univ : Set M)).X (k + 1) := fun N =>
    -∑ j ∈ Finset.range N, G j
  let D' : ℕ → (singularChainComplexB ℝ (univ : Set M)).X k := fun N =>
    D N + ((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom (E N)
  have hD' : ∀ N, D' (N + 1) - D' N ∈ chainsOn (K N)ᶜ k := fun N => by
    convert hG N using 1
    simp only [D', E]
    rw [Finset.sum_range_succ, neg_add, map_add, map_neg (_ : _ →ₗ[ℝ] _) (G N)]
    abel
  have hex : ∀ σ : C(Splx k, M), ∃ N, (range σ ∩ K N).Nonempty := fun σ => by
    obtain ⟨N, hN⟩ := K.exists_mem (σ (stdSimplex.vertex 0))
    exact ⟨N, _, mem_range_self _, hN⟩
  refine ⟨fun σ => chainCoefficient k (D' (Nat.find (hex σ))) σ, E, fun N σ hσ => ?_⟩
  have hN := Nat.find_min' (hex σ) hσ
  clear hσ
  induction N, hN using Nat.le_induction with
  | base => rfl
  | succ N hN ih =>
    rw [← ih]
    by_contra hne
    have h0 : chainCoefficient k (D' (N + 1) - D' N) σ ≠ 0 := by
      simpa [chainCoefficient, sub_eq_zero, D'] using hne
    obtain ⟨y, hy, hyK⟩ := (Nat.find_spec (hex σ)).mono
      (inter_subset_inter_right _ (K.subset hN))
    exact range_subset_of_mem (hD' N) h0 hy hyK

/-- The part of a locally finite chain over a compact set is a finite chain. -/
theorem exists_chain_over {c : C(Splx k, M) → ℝ} {K : Set M}
    (hc : {σ | c σ ≠ 0 ∧ (range σ ∩ K).Nonempty}.Finite) :
    ∃ C : (singularChainComplexB ℝ (univ : Set M)).X k, ∀ σ : C(Splx k, M),
      (range σ ∩ K).Nonempty → chainCoefficient k C σ = c σ := by
  classical
  refine ⟨_, fun σ hσ => (congrFun (chainCoefficient_finsum k
    (fun σ => if (range σ ∩ K).Nonempty then c σ else 0) (hc.subset fun σ hσ => ?_)) σ).trans
      (if_pos hσ)⟩
  by_cases h : (range σ ∩ K).Nonempty
  · exact ⟨fun h0 => hσ (by simp [h0]), h⟩
  · exact (hσ (if_neg h)).elim

/-- Chains with the same coefficients on the simplices that meet a set differ by a chain of its
complement. -/
theorem sub_mem_chainsOn {K : Set M} {C C' : (singularChainComplexB ℝ (univ : Set M)).X k}
    (h : ∀ σ : C(Splx k, M), (range σ ∩ K).Nonempty →
      chainCoefficient k C σ = chainCoefficient k C' σ) : C - C' ∈ chainsOn Kᶜ k := by
  refine mem_chainsOn fun σ hσ y hy hyK => hσ ?_
  have := h σ ⟨y, hy, hyK⟩
  simpa [chainCoefficient, sub_eq_zero] using this

/-- A cycle modulo a subset with class zero is a boundary up to a chain of the subset. -/
theorem exists_sub_d_mem {B : Set M} {C : (singularChainComplexB ℝ (univ : Set M)).X k}
    (hC : IsCycleModulo ℝ univ B (subset_univ _) k C)
    (h : relativeHomology.ofChain ℝ univ B (subset_univ _) k C = 0) :
    ∃ G, C - ((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom G ∈ chainsOn B k := by
  obtain ⟨G, b, hb⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ k univ B (subset_univ B) C 0 hC
    (by rw [map_zero]; exact IsCycle.zero ℝ k)
    (h.trans (by rw [map_zero, cycleClass_zero]; rfl))
  exact ⟨G, b, by rw [← sub_zero C, hb]; abel⟩

/-- Over a set the boundary of a chain is computed from the coefficients over the set. -/
theorem chainCoefficient_d_over {K : Set M} {b : C(Splx (k + 1), M) → ℝ}
    {B : (singularChainComplexB ℝ (univ : Set M)).X (k + 1)}
    (hB : ∀ σ : C(Splx (k + 1), M), (range σ ∩ K).Nonempty → chainCoefficient (k + 1) B σ = b σ)
    {τ : C(Splx k, M)} (hτ : (range τ ∩ K).Nonempty) :
    chainCoefficient k (((singularChainComplexB ℝ (univ : Set M)).d (k + 1) k).hom B) τ =
      ∑ i : Fin (k + 2), (-1 : ℝ) ^ (i : ℕ) *
        ∑ᶠ σ ∈ {σ : C(Splx (k + 1), M) | σ.comp (stdFace i) = τ}, b σ := by
  rw [chainCoefficient_d]
  refine Finset.sum_congr rfl fun i _ => congrArg _ (finsum_mem_congr rfl fun σ hσ => hB σ ?_)
  obtain ⟨_, ⟨t, rfl⟩, hK⟩ := hτ
  exact ⟨τ t, ⟨stdFace i t, ContinuousMap.congr_fun hσ t⟩, hK⟩

/-- A finite chain with the coefficients of a fundamental cycle over a set is a cycle modulo the
complement, with the classes of the orientation at the points of the set. -/
theorem IsLocallyFiniteFundamentalCycle.over {μ : ROrientation ℤ (n + 1) M}
    {c : C(Splx (n + 1), M) → ℝ} (hc : IsLocallyFiniteFundamentalCycle μ c) {K : Set M}
    {C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hC : ∀ σ : C(Splx (n + 1), M), (range σ ∩ K).Nonempty → chainCoefficient (n + 1) C σ = c σ) :
    ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C ∈ chainsOn Kᶜ n ∧
      ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
          (μ.toFun x).val := by
  refine ⟨mem_chainsOn fun τ hτ y hy hyK => hτ ?_, fun x hx => ?_⟩
  · rw [chainCoefficient_d_over hC ⟨y, hy, hyK⟩]
    exact hc.2.1 τ
  · obtain ⟨c₁, hc₁, hμ, hR⟩ := hc.2.2 x
    rw [← hμ, ← ofChain_changeCoeff _ hc₁, ← hR, ← ofChain_finsum_through x C]
    exact congrArg _ (finsum_mem_congr rfl fun σ hσ => by rw [hC σ ⟨x, hσ, hx⟩])

/-- A function on simplices which over the members of an exhaustion is a finite chain is locally
finite. -/
theorem finite_of_over (K : CompactExhaustion M) {c : C(Splx k, M) → ℝ}
    {C : ℕ → (singularChainComplexB ℝ (univ : Set M)).X k}
    (hC : ∀ N (σ : C(Splx k, M)), (range σ ∩ K N).Nonempty → chainCoefficient k (C N) σ = c σ)
    {L : Set M} (hL : IsCompact L) : {σ | c σ ≠ 0 ∧ (range σ ∩ L).Nonempty}.Finite := by
  obtain ⟨N, hN⟩ := K.exists_superset_of_isCompact hL
  refine (finite_chainCoefficient_ne_zero k (C N)).subset fun σ hσ => ?_
  show chainCoefficient k (C N) σ ≠ 0
  rw [hC N σ (hσ.2.mono (inter_subset_inter_right _ hN))]
  exact hσ.1

/-- A function on simplices which over the members of an exhaustion is a finite chain with these
properties is a fundamental cycle. -/
theorem isLocallyFiniteFundamentalCycle_of_over {μ : ROrientation ℤ (n + 1) M}
    (K : CompactExhaustion M) {c : C(Splx (n + 1), M) → ℝ}
    {C : ℕ → (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hC : ∀ N (σ : C(Splx (n + 1), M)), (range σ ∩ K N).Nonempty →
      chainCoefficient (n + 1) (C N) σ = c σ)
    (hd : ∀ N, ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom (C N) ∈
      chainsOn (K N)ᶜ n)
    (hx : ∀ N, ∀ x ∈ K N, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) (C N) =
      relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
        (μ.toFun x).val) :
    IsLocallyFiniteFundamentalCycle μ c := by
  refine ⟨fun L hL => finite_of_over K hC hL, fun τ => ?_, fun x => ?_⟩
  · obtain ⟨N, hN⟩ := K.exists_mem (τ (stdSimplex.vertex 0))
    have hτ : (range τ ∩ K N).Nonempty := ⟨_, mem_range_self _, hN⟩
    rw [← chainCoefficient_d_over (hC N) hτ]
    by_contra h
    obtain ⟨y, hy, hyK⟩ := hτ
    exact range_subset_of_mem (hd N) h hy hyK
  · obtain ⟨N, hN⟩ := K.exists_mem x
    obtain ⟨c₁, hc₁, hμ, hR⟩ := exists_localChain x (μ.toFun x).val
    refine ⟨c₁, hc₁, hμ, ?_⟩
    rw [hR, ← hx N x hN, ← ofChain_finsum_through x (C N)]
    exact congrArg _ (finsum_mem_congr rfl fun σ hσ => by rw [hC N σ ⟨x, hσ, hN⟩])

/-- Boundaries do not change the classes. -/
theorem add_d_mem {K : Set M} {μ : ROrientation ℤ (n + 1) M}
    {C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hd : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C ∈ chainsOn Kᶜ n)
    (hx : ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C =
      relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
        (μ.toFun x).val)
    (G : (singularChainComplexB ℝ (univ : Set M)).X (n + 2)) :
    ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom
        (C + ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom G) ∈ chainsOn Kᶜ n ∧
      ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1)
          (C + ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom G) =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
          (μ.toFun x).val := by
  have h : ∀ B : Set M, IsCycleModulo ℝ univ B (subset_univ _) (n + 1) C →
      IsCycleModulo ℝ univ B (subset_univ _) (n + 1)
        (C + ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom G) ∧
      relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1)
        (C + ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom G) =
        relativeHomology.ofChain ℝ univ B (subset_univ _) (n + 1) C := fun B hB =>
    cycleClass_toRelativeChainComplex_eq_of_d_eq ℝ univ B (subset_univ _) (n + 1) hB
      (add_sub_cancel_left _ _).symm
  have hC := isCycleModulo_iff.2 hd
  exact ⟨isCycleModulo_iff.1 (h _ hC).1, fun x hxK => (h _ (isCycleModulo_mono
    (compl_subset_compl.2 (singleton_subset_iff.2 hxK)) hC).1).2.trans (hx x hxK)⟩

variable [T2Space M] [ChartedSpace (EuclideanSpace ℝ (Fin (n + 1))) M]

variable (n) in
/-- The homology along a compact subset of a manifold: zero above the dimension, and detected by
the points in the dimension. -/
theorem vanishesAlongAbove_and_isDetectedAlong (R : Type) [CommRing R] {K : Set M}
    (hK : IsCompact K) : VanishesAlongAbove R (n + 1) K ∧ IsDetectedAlong R (n + 1) K :=
  vanishesAlongAbove_and_isDetectedAlong_of_isCompact_of_charts R (fun y => by
    obtain ⟨Φ, hΦ⟩ := exists_halfSpace_chart_of_model
      (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin (n + 1)))) (n := n + 1) (by simp) y
    exact ⟨Φ.source, _, Φ.open_source, hΦ, Φ.isOpenEmbedding_restrict⟩) hK

/-- Two chains of the dimension which are cycles modulo the complement of a compact set with the
same classes at its points differ by a boundary and a chain of the complement. -/
theorem exists_sub_sub_d_mem {K : Set M} (hK : IsCompact K)
    {C C' : (singularChainComplexB ℝ (univ : Set M)).X (n + 1)}
    (hC : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C ∈ chainsOn Kᶜ n)
    (hC' : ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C' ∈ chainsOn Kᶜ n)
    (h : ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C =
      relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C') :
    ∃ G, C - C' - ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom G ∈
      chainsOn Kᶜ (n + 1) := by
  rw [← isCycleModulo_iff] at hC hC'
  have e : relativeHomology.ofChain ℝ univ Kᶜ (subset_univ _) (n + 1) C =
      relativeHomology.ofChain ℝ univ Kᶜ (subset_univ _) (n + 1) C' := by
    refine sub_eq_zero.1 ((vanishesAlongAbove_and_isDetectedAlong n ℝ hK).2 _ fun x hx => ?_)
    have hx' := compl_subset_compl.2 (singleton_subset_iff.2 hx)
    rw [map_sub, sub_eq_zero]
    exact (isCycleModulo_mono hx' hC).2.symm.trans
      ((h x hx).trans (isCycleModulo_mono hx' hC').2)
  obtain ⟨G, b, hb⟩ := exists_sub_eq_d_add_inclusionChainMap ℝ (n + 1) univ Kᶜ (subset_univ _)
    C C' hC hC' e
  exact ⟨G, b, by rw [hb]; abel⟩

/-- Over a compact set an orientation is the family of classes of one finite chain. -/
theorem exists_chain_of_isCompact (μ : ROrientation ℤ (n + 1) M) {K : Set M} (hK : IsCompact K) :
    ∃ C : (singularChainComplexB ℝ (univ : Set M)).X (n + 1),
      ((singularChainComplexB ℝ (univ : Set M)).d (n + 1) n).hom C ∈ chainsOn Kᶜ n ∧
      ∀ x ∈ K, relativeHomology.ofChain ℝ univ {x}ᶜ (subset_univ _) (n + 1) C =
        relativeHomology.changeCoeff (Int.castRingHom ℝ) univ {x}ᶜ (subset_univ _) (n + 1)
          (μ.toFun x).val := by
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) M
  obtain ⟨α, hα⟩ := homologyAlong.exists_restrict_eq_of_isCompact
    (fun A hA => (vanishesAlongAbove_and_isDetectedAlong n ℤ hA).2) hK
    (fun x _ => (μ.toFun x).val) fun x _ => by
      obtain ⟨U, hU, hxU, z, -, hz⟩ := μ.locally_consistent x
      obtain ⟨A, hA, hAc, hAU⟩ := exists_mem_nhds_isClosed_subset (hU.mem_nhds hxU)
      refine ⟨A, hA, hAc, (homologyAlong.restrict ℤ hAU (n + 1)).hom z, fun y hy _ => ?_⟩
      rw [homologyAlong.restrict_restrict, hz y (hAU hy)]
  obtain ⟨c, hc, rfl⟩ := exists_ofChain_eq α
  refine ⟨singularChainComplexB.changeCoeff (Int.castRingHom ℝ) (univ : Set M) (n + 1) c,
    isCycleModulo_iff.1 (isCycleModulo_changeCoeff _ hc), fun x hx => ?_⟩
  have h := isCycleModulo_mono (compl_subset_compl.2 (singleton_subset_iff.2 hx)) hc
  rw [ofChain_changeCoeff _ h.1, h.2]
  exact congrArg _ (hα x hx)

variable [SecondCountableTopology M]

/-- **Existence.**  An oriented manifold without boundary, compact or not, has a locally finite
fundamental cycle. -/
theorem exists_isLocallyFiniteFundamentalCycle (μ : ROrientation ℤ (n + 1) M) :
    ∃ c, IsLocallyFiniteFundamentalCycle μ c := by
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) M
  let K : CompactExhaustion M := default
  choose D hDd hDx using fun N => exists_chain_of_isCompact μ (K.isCompact N)
  obtain ⟨c, E, hE⟩ := exists_limit_chain K D fun N => exists_sub_sub_d_mem (K.isCompact N)
    (chainsOn_mono (compl_subset_compl.2 (K.subset_succ N)) (hDd (N + 1))) (hDd N)
    fun x hx => (hDx (N + 1) x (K.subset_succ N hx)).trans (hDx N x hx).symm
  exact ⟨c, isLocallyFiniteFundamentalCycle_of_over K hE
    (fun N => (add_d_mem (hDd N) (hDx N) (E N)).1) fun N => (add_d_mem (hDd N) (hDx N) (E N)).2⟩

/-- **Uniqueness.**  Two locally finite fundamental cycles differ by the boundary of a locally
finite chain. -/
theorem IsLocallyFiniteFundamentalCycle.exists_sub_eq {μ : ROrientation ℤ (n + 1) M}
    {c c₀ : C(stdSimplex ℝ (Fin (n + 2)), M) → ℝ} (hc : IsLocallyFiniteFundamentalCycle μ c)
    (h₀ : IsLocallyFiniteFundamentalCycle μ c₀) :
    ∃ b : C(stdSimplex ℝ (Fin (n + 3)), M) → ℝ,
      (∀ K : Set M, IsCompact K → {σ | b σ ≠ 0 ∧ (range σ ∩ K).Nonempty}.Finite) ∧
      ∀ τ, c τ - c₀ τ = ∑ i : Fin (n + 3), (-1 : ℝ) ^ (i : ℕ) *
        ∑ᶠ σ ∈ {σ : C(stdSimplex ℝ (Fin (n + 3)), M) | σ.comp (stdFace i) = τ}, b σ := by
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) M
  let K : CompactExhaustion M := default
  choose C hC using fun N => exists_chain_over (hc.1 (K N) (K.isCompact N))
  choose C₀ hC₀ using fun N => exists_chain_over (h₀.1 (K N) (K.isCompact N))
  -- over each compact set the difference is a boundary
  choose B hB using fun N => exists_sub_sub_d_mem (K.isCompact N) (hc.over (hC N)).1
    (h₀.over (hC₀ N)).1 fun x hx =>
      ((hc.over (hC N)).2 x hx).trans ((h₀.over (hC₀ N)).2 x hx).symm
  have hstep : ∀ {e : C(Splx (n + 1), M) → ℝ}
      {E : ℕ → (singularChainComplexB ℝ (univ : Set M)).X (n + 1)},
      (∀ N (σ : C(Splx (n + 1), M)), (range σ ∩ K N).Nonempty →
        chainCoefficient (n + 1) (E N) σ = e σ) →
      ∀ N, E (N + 1) - E N ∈ chainsOn (K N)ᶜ (n + 1) := fun hE N =>
    sub_mem_chainsOn fun σ hσ => (hE (N + 1) σ
      (hσ.mono (inter_subset_inter_right _ (K.subset_succ N)))).trans (hE N σ hσ).symm
  obtain ⟨b, F, hF⟩ := exists_limit_chain K B fun N => exists_sub_d_mem (B := (K N)ᶜ)
    (isCycleModulo_iff.2 (by
      have h := sub_mem (sub_mem (hstep hC N) (hstep hC₀ N)) (sub_mem
        (chainsOn_mono (compl_subset_compl.2 (K.subset_succ N)) (hB (N + 1))) (hB N))
      convert h using 1
      rw [map_sub]
      abel))
    ((vanishesAlongAbove_and_isDetectedAlong n ℝ (K.isCompact N)).1 _ (Nat.lt_succ_self _) _)
  refine ⟨b, fun L hL => finite_of_over K hF hL, fun τ => ?_⟩
  obtain ⟨N, hN⟩ := K.exists_mem (τ (stdSimplex.vertex 0))
  have hτ : (range τ ∩ K N).Nonempty := ⟨_, mem_range_self _, hN⟩
  refine Eq.trans ?_ (chainCoefficient_d_over (hF N) hτ)
  have hdd : ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom
      (((singularChainComplexB ℝ (univ : Set M)).d (n + 3) (n + 2)).hom (F N)) = 0 :=
    congrArg (fun φ => φ.hom (F N))
      ((singularChainComplexB ℝ (univ : Set M)).d_comp_d (n + 3) (n + 2) (n + 1))
  have h0 : chainCoefficient (n + 1) (C N - C₀ N -
      ((singularChainComplexB ℝ (univ : Set M)).d (n + 2) (n + 1)).hom (B N)) τ = 0 := by
    by_contra h
    exact range_subset_of_mem (hB N) h (mem_range_self _) hN
  rw [map_add, hdd, add_zero, ← hC N τ hτ, ← hC₀ N τ hτ, ← sub_eq_zero, ← h0]
  simp [chainCoefficient]

/-- **The class of the locally finite fundamental cycles.**  An oriented manifold without boundary,
compact or not, has a locally finite fundamental cycle `c₀`, and the others are the functions that
differ from `c₀` by the boundary of a locally finite chain `b`: they are the cycles of one class in
locally finite homology. -/
theorem exists_isLocallyFiniteFundamentalCycle_iff (μ : ROrientation ℤ (n + 1) M) :
    ∃ c₀, IsLocallyFiniteFundamentalCycle μ c₀ ∧ ∀ c, IsLocallyFiniteFundamentalCycle μ c ↔
      ∃ b : C(stdSimplex ℝ (Fin (n + 3)), M) → ℝ,
        (∀ K : Set M, IsCompact K → {σ | b σ ≠ 0 ∧ (range σ ∩ K).Nonempty}.Finite) ∧
        ∀ τ, c τ - c₀ τ = ∑ i : Fin (n + 3), (-1 : ℝ) ^ (i : ℕ) *
          ∑ᶠ σ ∈ {σ : C(stdSimplex ℝ (Fin (n + 3)), M) | σ.comp (stdFace i) = τ}, b σ := by
  obtain ⟨c₀, h₀⟩ := exists_isLocallyFiniteFundamentalCycle μ
  refine ⟨c₀, h₀, fun c => ⟨fun hc => hc.exists_sub_eq h₀, ?_⟩⟩
  rintro ⟨b, hb, hcb⟩
  have : LocallyCompactSpace M :=
    ChartedSpace.locallyCompactSpace (EuclideanSpace ℝ (Fin (n + 1))) M
  let K : CompactExhaustion M := default
  choose B hB using fun N => exists_chain_over (hb (K N) (K.isCompact N))
  choose C₀ hC₀ using fun N => exists_chain_over (h₀.1 (K N) (K.isCompact N))
  have h := fun N => add_d_mem (h₀.over (hC₀ N)).1 (h₀.over (hC₀ N)).2 (B N)
  refine isLocallyFiniteFundamentalCycle_of_over K (fun N σ hσ => ?_) (fun N => (h N).1)
    fun N => (h N).2
  rw [← add_sub_cancel (c₀ σ) (c σ), hcb, ← chainCoefficient_d_over (hB N) hσ, ← hC₀ N σ hσ]
  simp [chainCoefficient]

end TopManifold
