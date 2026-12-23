/-
Chains over the 3-sphere are moved into general position.
-/
import Canon.Lemmas.Knot.Blanchfield.CrossingIndex
import Canon.Lemmas.Knot.Blanchfield.GeneralPosition
import Canon.Lemmas.Links5.ChainIntersection.RadialMove
import Canon.Published5.ChainIntersection

/-!
# General position

Over a local homeomorphism to the 3-sphere a 1-chain and a 2-chain, each missing the boundary of
the other, have an intersection number: both are moved to radial chains and the vertices of the
1-chain are chosen generically.

## Main results

* `Links5.ChainIntersection.inGeneralPosition_straightChain`: generic radial chains are in general
  position.
* `Links5.exists_isChainIntersection`: the intersection number exists.
-/

open CategoryTheory Simplicial Opposite Set AlgebraicTopology SingularSubdivision Metric
  RadialStraightening Published5 Published5.ChainIntersection

noncomputable section

namespace Links5

variable {E : Type} [TopologicalSpace E]

namespace ChainIntersection

/-- A simplex of a straightened chain is radial. -/
theorem exists_eq_radial {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {q : E → V}
    {f : V → V} {n : ℕ} {z : singularChain E n}
    (h : ∀ σ ∈ z.support, ∃ H, IsStraightening q f (SingularSimplex.toMap σ) H)
    {σ' : (TopCat.toSSet.obj (TopCat.of E)) _⦋n⦌} (hσ' : σ' ∈ (straightChain q f n z).support) :
    ∃ σ ∈ z.support, ∀ x, q (SingularSimplex.toMap σ' x) =
      radial (∑ i, x.1 i • f (q (SingularSimplex.toMap σ (stdSimplex.vertex i)))) := by
  classical
  obtain ⟨σ, hσ, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hσ')
  refine ⟨σ, hσ, fun x => ?_⟩
  rw [straightSimplex, SingularSimplex.toMap_ofMap]
  exact apply_straighten (h σ hσ) x

/-- **Generic radial chains** are in general position. -/
theorem inGeneralPosition_straightChain {q : E → EuclideanSpace ℝ (Fin 4)}
    {f g : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4)} {c : singularChain E 1}
    {d : singularChain E 2}
    (hc : ∀ σ ∈ c.support, ∃ H, IsStraightening q g (SingularSimplex.toMap σ) H)
    (hd : ∀ τ ∈ d.support, ∃ H, IsStraightening q f (SingularSimplex.toMap τ) H)
    (hc0 : ∀ σ ∈ c.support, ∀ x : stdSimplex ℝ (Fin 2),
      ∑ i, x.1 i • g (q (SingularSimplex.toMap σ (stdSimplex.vertex i))) ≠ 0)
    (hd0 : ∀ τ ∈ d.support, ∀ y : stdSimplex ℝ (Fin 3),
      ∑ i, y.1 i • f (q (SingularSimplex.toMap τ (stdSimplex.vertex i))) ≠ 0)
    (hgen : ∀ σ ∈ c.support, ∀ τ ∈ d.support, IsGeneric
      (fun i => g (q (SingularSimplex.toMap σ (stdSimplex.vertex i))))
      fun i => f (q (SingularSimplex.toMap τ (stdSimplex.vertex i)))) :
    InGeneralPosition q (straightChain q g 1 c) (straightChain q f 2 d) := by
  refine ⟨fun σ' hσ' => ?_, fun τ' hτ' => ?_, fun σ' hσ' τ' hτ' => ?_⟩
  · obtain ⟨σ, hσ, hqσ⟩ := exists_eq_radial hc hσ'
    exact isSmoothOnSimplex_radial _ _ (hc0 σ hσ) hqσ
  · obtain ⟨τ, hτ, hqτ⟩ := exists_eq_radial hd hτ'
    exact isSmoothOnSimplex_radial _ _ (hd0 τ hτ) hqτ
  · obtain ⟨σ, hσ, hqσ⟩ := exists_eq_radial hc hσ'
    obtain ⟨τ, hτ, hqτ⟩ := exists_eq_radial hd hτ'
    refine ⟨Subsingleton.finite ?_, ?_⟩
    · rintro ⟨x, y⟩ hz ⟨x', y'⟩ hz'
      obtain ⟨hx, hy⟩ := (hgen σ hσ τ hτ).eq_of_radial_eq x.2.2 y.2.2 x'.2.2 y'.2.2 (hc0 σ hσ x)
        (hc0 σ hσ x') ((hqσ x).symm.trans ((congrArg q hz).trans (hqτ y)))
        ((hqσ x').symm.trans ((congrArg q hz').trans (hqτ y')))
      exact Prod.ext (Subtype.ext hx) (Subtype.ext hy)
    · rintro ⟨x, y⟩ hz
      have hxy := (hqσ x).symm.trans ((congrArg q hz).trans (hqτ y))
      obtain ⟨hx, hy⟩ := (hgen σ hσ τ hτ).pos_of_radial_eq x.2.1 y.2.1 (hc0 σ hσ x) hxy
      exact ⟨hx, hy, Knot.crossingDet_ne_zero q σ' τ' (hgen σ hσ τ hτ) hqσ hqτ x y (hc0 σ hσ x)
        (hd0 τ hτ y) hxy⟩

/-- The simplices of a chain cover a compact set. -/
theorem isCompact_carrier {n : ℕ} (a : singularChain E n) :
    IsCompact (⋃ σ ∈ a.support, range (SingularSimplex.toMap σ)) :=
  a.support.isCompact_biUnion fun σ _ => isCompact_range (SingularSimplex.toMap σ).continuous

/-- Disjoint chains have disjoint neighbourhoods. -/
theorem exists_open_of_chainsDisjoint [T2Space E] {m n : ℕ} {a : singularChain E m}
    {b : singularChain E n} (h : ChainsDisjoint a b) :
    ∃ A B : Set E, IsOpen A ∧ IsOpen B ∧ (⋃ σ ∈ a.support, range (SingularSimplex.toMap σ)) ⊆ A ∧
      (⋃ σ ∈ b.support, range (SingularSimplex.toMap σ)) ⊆ B ∧ Disjoint A B :=
  SeparatedNhds.of_isCompact_isCompact (isCompact_carrier a) (isCompact_carrier b)
    h.disjoint_biUnion

end ChainIntersection

open ChainIntersection

/-- **Existence.**  Over a local homeomorphism to the 3-sphere a 1-chain and a 2-chain have an
intersection number if each misses the boundary of the other. -/
theorem exists_isChainIntersection [T2Space E] {p : E → sphere (0 : EuclideanSpace ℝ (Fin 4)) 1}
    (hp : IsLocalHomeomorph p) {c : singularChain E 1} {d : singularChain E 2}
    (h₁ : ChainsDisjoint (singularChainBoundary E 1 c) d)
    (h₂ : ChainsDisjoint c (singularChainBoundary E 2 d)) : ∃ m, IsChainIntersection p c d m := by
  classical
  obtain ⟨A, B, hA, hB, hcA, hdB, hAB⟩ := exists_open_of_chainsDisjoint h₂
  obtain ⟨A', B', hA', hB', hcA', hdB', hAB'⟩ := exists_open_of_chainsDisjoint h₁
  have hc := ChainsDisjoint.mem_biUnion c
  have hd := ChainsDisjoint.mem_biUnion d
  have hc' := ChainsDisjoint.mem_biUnion (singularChainBoundary E 1 c)
  have hd' := ChainsDisjoint.mem_biUnion (singularChainBoundary E 2 d)
  have hc'A : (⋃ σ ∈ (singularChainBoundary E 1 c).support, range (SingularSimplex.toMap σ)) ⊆ A :=
    iUnion₂_subset fun σ hσ => range_subset_iff.2 fun t => hcA ((mem_singularChainsIn_iff _).1
      (singularChainBoundary_mem_singularChainsIn (n := 1) hc) σ hσ t)
  set q : E → EuclideanSpace ℝ (Fin 4) := fun x => (p x : EuclideanSpace ℝ (Fin 4))
  -- the two moves
  obtain ⟨y, ctr', rad', hy, hymove⟩ := exists_radialMove hp (isCompact_carrier d).isClosed hB' hdB'
    (isCompact_carrier (singularChainBoundary E 2 d)).isClosed hB hdB hd hd'
  obtain ⟨z, ctr, rad, hz, hzmove⟩ := exists_radialMove hp (isCompact_carrier c).isClosed hA hcA
    (isCompact_carrier (singularChainBoundary E 1 c)).isClosed (hA'.inter hA)
    (subset_inter hcA' hc'A) hc hc'
  obtain ⟨g, hg, hgen⟩ := Knot.exists_generic_move
    (fun (σ : {σ // σ ∈ z.support}) i => q (SingularSimplex.toMap σ.1 (stdSimplex.vertex i)))
    (fun σ => ctr σ) (fun σ => rad σ) (fun σ i => (hz σ σ.2).2 _)
    (y.support.biUnion fun τ => Finset.univ.image fun i =>
      q (SingularSimplex.toMap τ (stdSimplex.vertex i)))
  obtain ⟨hyst, u', hu', v', hv', huv'⟩ := hymove id fun τ hτ i => (hy τ hτ).2 _
  obtain ⟨hzst, u, hu, v, hv, huv⟩ := hzmove g fun σ hσ i => hg ⟨σ, hσ⟩ i
  have hzuv : straightChain q g 1 z = singularChainBoundary E 2 u + c + v := by rw [huv]; abel
  have hzA : straightChain q g 1 z ∈ singularChainsIn E A 1 := by
    rw [hzuv]
    exact Submodule.add_mem _ (Submodule.add_mem _
      (singularChainBoundary_mem_singularChainsIn (n := 2) hu) (singularChainsIn_mono hcA _ hc))
      (singularChainsIn_mono inter_subset_right _ hv)
  have hzA' : singularChainBoundary E 1 (straightChain q g 1 z) ∈ singularChainsIn E A' 0 := by
    have h0 : singularChainBoundary E 1 (singularChainBoundary E 2 u) = 0 :=
      singularChainBoundary_singularChainBoundary_succ 1 u
    rw [hzuv, map_add, map_add, h0, zero_add]
    exact Submodule.add_mem _ (singularChainsIn_mono hcA' _ hc')
      (singularChainBoundary_mem_singularChainsIn (n := 1)
        (singularChainsIn_mono inter_subset_left _ hv))
  refine ⟨_, ⟨‹_›, hp⟩, ⟨h₁, h₂⟩, straightChain q g 1 z, straightChain q id 2 y,
    ⟨u, v, huv, ?_, ?_⟩, ⟨u', v', huv', ?_, ?_⟩, ?_, rfl⟩
  · exact ChainsDisjoint.of_mem hu (singularChainsIn_mono hdB _ hd') hAB
  · exact ChainsDisjoint.of_mem hv (singularChainsIn_mono hdB' _ hd)
      (hAB'.mono_left inter_subset_left)
  · exact ChainsDisjoint.of_mem hu' hzA' hAB'.symm
  · exact ChainsDisjoint.of_mem hv' hzA hAB.symm
  · exact inGeneralPosition_straightChain hzst hyst
      (fun σ hσ x => (hz σ hσ).1 _ ((convex_ball _ _).sum_mem (fun i _ => x.2.1 i) x.2.2
        fun i _ => hg ⟨σ, hσ⟩ i))
      (fun τ hτ x => (hy τ hτ).1 _ ((convex_ball _ _).sum_mem (fun i _ => x.2.1 i) x.2.2
        fun i _ => (hy τ hτ).2 _))
      fun σ hσ τ hτ => hgen ⟨σ, hσ⟩ _ fun i => Finset.mem_biUnion.2
        ⟨τ, hτ, Finset.mem_image_of_mem _ (Finset.mem_univ i)⟩

end Links5
