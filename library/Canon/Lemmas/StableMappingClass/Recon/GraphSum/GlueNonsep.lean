/-
The law of the non-separating gluing, one edge more.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NewPoint

/-!
# The non-separating gluing: one edge more

The recursion pushes the sums with `N` edges forward from the curves with one node.  Pulled back
to a non-separating node, each piece is either that node itself, giving the normal class, or the
curves with both nodes.  There the laws with at most `N` edges apply, and the pieces add up to the
recursion on the curve cut at the node.

Route: the calculus of one-node push-forwards and the projection formula.

## Main results

* `HasLoopLaw.succ`: the law with `N + 1` edges from those with at most `N`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E P : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}
  {g g' g'' n g₁ n₁ g₂ n₂ N K : ℕ}
  (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  (hE : ∀ x y, E x y = E y x)

include C H hc hE

/-- The piece with two non-separating nodes. -/
theorem loopPush_pairExchange (hN : HasLoopLaw M E c P N) (h : g'' + 1 = g')
    (hK : 3 * g' + (n + 2) - 2 ≤ K) (p : Fin n → ℕ × Fin r) :
    loopPush M (n := n + 2) h (ComplexCohomology.pullback
        ((M.glueNonsep (n := n + 2) h).hom.comp (M.relabel (g := g'') (pairExchange n)).hom)
        (edgeLoop M E c K E N p g')) =
      nodeTerm K P E (loopExcess M g' n) (fun L u w => loopPush M h (edgeLoop M E c K E L
        (Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w) g'')) N := by
  rw [edgeLoop, map_pairSum, pairSum_congr K E fun x y =>
    hN.pullback_pairExchange C H hc hE h hK p x y, pairSum_nodeTerm]
  refine map_nodeTerm K P E (loopPush M h) (Ψ' := loopExcess M g' n) (fun z => ?_) _ N
  rw [loopExcess, add_mul, add_mul, map_add, C.psiClass_mul_loopPush H h (by omega),
    C.psiClass_mul_loopPush H h (by omega)]

/-- The piece with a separating node between the points of the node. -/
theorem labelPush_splitPair (hN : HasPairLaw M E c P N) (hg : g₁ + g₂ = g')
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1 + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1 + 1)) (hK : 3 * g' + (n + 2) - 2 ≤ K) (p : Fin n → ℕ × Fin r) :
    labelPush M hg (splitPair e) (ComplexCohomology.pullback ((labelGlue M hg (splitPair e)).comp
        ((M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom.prodMap
          (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom))
        (edgeLoop M E c K E N p g')) =
      nodeTerm K P E (loopExcess M g' n) (fun L u w => labelPush M hg (splitPair e)
        (edgePair M E c K E L (Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w)
          g₁ (n₁ + 1) g₂ (n₂ + 1) (splitPair e))) N := by
  rw [edgeLoop, map_pairSum, pairSum_congr K E fun x y =>
    hN.pullback_splitPair C H hc hE hg e h₁ h₂ hK p x y, pairSum_nodeTerm]
  refine (map_nodeTerm K P E (labelPush M hg (splitPair e)) (Ψ' := loopExcess M g' n)
    (fun z => ?_) _ N).trans (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [loopExcess, ← natAdd_two_zero (n := n),
      ← natAdd_two_one (n := n), ← splitPair_inl_natAdd e 0,
      ← splitPair_inr_natAdd e 0, add_mul, add_mul, map_add, C.psiClass_mul_labelPush H hg _ h₁ h₂,
      C.psiClass_mul_labelPush H hg _ h₁ h₂, C.pullback_labelGlue_psiClass_inl hg _ h₁ h₂,
      C.pullback_labelGlue_psiClass_inr hg _ h₁ h₂, natAdd_one_eq_last, natAdd_one_eq_last]
    rfl
  · rw [edgePair, snoc_snoc_splitPair_inl, snoc_snoc_splitPair_inr]

/-- The piece with the node on the first side of a separating one. -/
theorem labelPush_addPairLeft (hN : ∀ a ≤ N, HasLoopLaw M E c P a) (h : g'' + 1 = g₁)
    (hg : g'' + g₂ = g') (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (hK : 3 * g₁ + (n₁ + 1) - 2 ≤ K) (p : Fin n → ℕ × Fin r) :
    labelPush M hg (addPairLeft e) (ComplexCohomology.pullback
        ((glueNonsepNew M (n := n₁) h).prodMap (ContinuousMap.id _))
        (edgePair M E c K E N p g₁ n₁ g₂ n₂ e)) =
      nodeTerm K P E (loopExcess M g' n) (fun L u w => labelPush M hg (addPairLeft e)
        (edgePair M E c K E L (Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w)
          g'' (n₁ + 2) g₂ n₂ (addPairLeft e))) N := by
  have hs : 2 < 2 * g'' + (n₁ + 3) := by omega
  rw [edgePair, map_pairSum, pairSum_congr K E fun x y => ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun (a : Fin (N + 1)) _ => (pullback_prodMap_pairClass _ _ _ _).trans
      (congrArg₂ pairClass ((hN a (Nat.lt_succ_iff.1 a.2)).pullback_glueNonsepNew C H hc hE h hs hK
        (fun i => p (e (.inl i))) x)
        (AlgHom.congr_fun (singularCohomologyRingMap_id ℂ) _)))).trans
    (sum_pairClass_nodeTerm K P E _ _
      (fun b => graphCoeff M E c b g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) y)) N),
    pairSum_nodeTerm]
  refine (map_nodeTerm K P E (labelPush M hg (addPairLeft e)) (Ψ' := loopExcess M g' n)
    (fun z => ?_) _ N).trans (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · have hA : ∀ k : Fin 2, ComplexCohomology.pullback (labelGlue M hg (addPairLeft e))
        (M.psiClass (Fin.natAdd n k)) = pullFst (M.psiClass (Fin.natAdd n₁ k).castSucc) := fun k =>
      by rw [← addPairLeft_natAdd e k,
        C.pullback_labelGlue_psiClass_inl hg (addPairLeft e) hs h₂]; rfl
    rw [loopExcess, ← natAdd_two_zero (n := n),
      ← natAdd_two_one (n := n), map_add, add_mul, add_mul, map_add,
      C.psiClass_mul_labelPush H hg _ hs h₂, C.psiClass_mul_labelPush H hg _ hs h₂, hA, hA,
      natAdd_two_zero, natAdd_two_one]
    rfl
  · rw [edgePair, snoc_snoc_addPairLeft_inl, snoc_snoc_addPairLeft_inr]

/-- The piece with the node on the second side of a separating one. -/
theorem labelPush_addPairRight (hN : ∀ a ≤ N, HasLoopLaw M E c P a) (h : g'' + 1 = g₂)
    (hg : g₁ + g'' = g') (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1)) (hK : 3 * g₂ + (n₂ + 1) - 2 ≤ K) (p : Fin n → ℕ × Fin r) :
    labelPush M hg (addPairRight e) (ComplexCohomology.pullback
        ((ContinuousMap.id _).prodMap (glueNonsepNew M (n := n₂) h))
        (edgePair M E c K E N p g₁ n₁ g₂ n₂ e)) =
      nodeTerm K P E (loopExcess M g' n) (fun L u w => labelPush M hg (addPairRight e)
        (edgePair M E c K E L (Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w)
          g₁ n₁ g'' (n₂ + 2) (addPairRight e))) N := by
  have hs : 2 < 2 * g'' + (n₂ + 3) := by omega
  rw [edgePair, map_pairSum, pairSum_congr K E fun x y => ((map_sum _ _ _).trans
    (Finset.sum_congr rfl fun (a : Fin (N + 1)) _ => (pullback_prodMap_pairClass _ _ _ _).trans
      (congrArg₂ pairClass (AlgHom.congr_fun (singularCohomologyRingMap_id ℂ) _)
        ((hN (N - (a : ℕ)) (Nat.sub_le _ _)).pullback_glueNonsepNew C H hc hE h hs hK
          (fun i => p (e (.inr i))) y)))).trans
    (sum_pairClass_nodeTerm_right K P E _ _
      (B := fun a => graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) x))
      (fun a => C.isEvenClass_graphCoeff H hc hE a h₁ _) N),
    pairSum_nodeTerm]
  refine (map_nodeTerm K P E (labelPush M hg (addPairRight e)) (Ψ' := loopExcess M g' n)
    (fun z => ?_) _ N).trans (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · have hA : ∀ k : Fin 2, ComplexCohomology.pullback (labelGlue M hg (addPairRight e))
        (M.psiClass (Fin.natAdd n k)) = pullSnd (M.psiClass (Fin.natAdd n₂ k).castSucc) := fun k =>
      by rw [← addPairRight_natAdd e k,
        C.pullback_labelGlue_psiClass_inr hg (addPairRight e) h₁ hs]; rfl
    rw [loopExcess, ← natAdd_two_zero (n := n),
      ← natAdd_two_one (n := n), map_add, add_mul, add_mul, map_add,
      C.psiClass_mul_labelPush H hg _ h₁ hs, C.psiClass_mul_labelPush H hg _ h₁ hs, hA, hA,
      natAdd_two_zero, natAdd_two_one]
    rfl
  · rw [edgePair, snoc_snoc_addPairRight_inl, snoc_snoc_addPairRight_inr]

/-- **One edge more at a non-separating node.** -/
theorem HasLoopLaw.succ (hL : ∀ a ≤ N, HasLoopLaw M E c P a)
    (hS : HasPairLaw M E c P N) : HasLoopLaw M E c P (N + 1) := by
  intro g g' n h hn hs K hK p
  have hgn : 2 < 2 * g + n := by omega
  have hrel : ∀ a ≤ N, ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) p,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (graphCoeff M E c a g n p) =
        graphCoeff M E c a g n (p ∘ σ) := fun a _ g n h σ p =>
    C.pullback_relabel_graphCoeff H hc hE a h σ p
  have hsymm : ComplexCohomology.pullback
      (M.relabel (g := g') (Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)))).hom
      (edgeLoop M E c K E N p g') = edgeLoop M E c K E N p g' := by
    rw [edgeLoop, map_pairSum]
    conv_rhs => rw [← pairSum_swap K E hE]
    exact pairSum_congr K E fun x y => by rw [hrel N le_rfl _ _ hs, snoc_snoc_comp_swap]
  let q : ℕ × Fin r → ℕ × Fin r → Fin (n + 2) → ℕ × Fin r := fun u w =>
    Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w
  have hS₁ : ∀ s : Split g n, ComplexCohomology.pullback (M.glueNonsep (n := n) h).hom
      (splitPush M s (edgePair M E c K E N p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card
        (splitLabel s))) =
      nodeTerm K P E (loopExcess M g' n) (fun L u w =>
        (∑ z : {z : Fin s.genusFst // (z : ℕ) + 1 = s.genusFst},
          labelPush M (show (z.1 : ℕ) + s.genusSnd = g' by
              have := z.2; have := s.genus_eq; omega) (addPairLeft (splitLabel s))
            (edgePair M E c K E L (q u w) z.1 (s.legs.card + 2) s.genusSnd s.legsᶜ.card
              (addPairLeft (splitLabel s)))) +
        ∑ z : {z : Fin s.genusSnd // (z : ℕ) + 1 = s.genusSnd},
          labelPush M (show s.genusFst + (z.1 : ℕ) = g' by
              have := z.2; have := s.genus_eq; omega) (addPairRight (splitLabel s))
            (edgePair M E c K E L (q u w) s.genusFst s.legs.card z.1 (s.legsᶜ.card + 2)
              (addPairRight (splitLabel s)))) N := fun s => by
    have := s.genus_eq
    have := s.card_add_card_compl
    have := s.stable_fst
    have := s.stable_snd
    rw [splitPush_eq_labelPush, C.glueNonsep_labelPush g g' n h _ _ _ _ s.genus_eq (splitLabel s)
      s.stable_fst s.stable_snd, ← nodeTerm_add, ← nodeTerm_sum, ← nodeTerm_sum]
    exact congrArg₂ (· + ·)
      (Finset.sum_congr rfl fun z _ => labelPush_addPairLeft C H hc hE hL z.2
        (by have := z.2; omega) _ s.stable_fst s.stable_snd (by omega) p)
      (Finset.sum_congr rfl fun z _ => labelPush_addPairRight C H hc hE hL z.2
        (by have := z.2; omega) _ s.stable_fst s.stable_snd (by omega) p)
  refine smul_right_injective _ (Nat.cast_add_one_ne_zero N : (N : ℂ) + 1 ≠ 0) ?_
  change ((N : ℂ) + 1) • _ = ((N : ℂ) + 1) • _
  rw [← map_smul, C.graphCoeff_succ_of_le H hc hE N hgn hK, boundaryPush, map_smul, map_add,
    map_sum, Fintype.sum_eq_single ⟨⟨g', by omega⟩, h⟩
      (fun x hx => absurd (Subtype.ext (Fin.ext (by have := x.2; simp; omega))) hx),
    C.glueNonsep_loopPush g g' n h hn hs _ hsymm, Finset.sum_congr rfl fun s _ => hS₁ s,
    nodeTerm_sum,
    Finset.sum_congr rfl fun (z : {z : Fin g' // (z : ℕ) + 1 = g'}) _ =>
      loopPush_pairExchange C H hc hE (hL N le_rfl) z.2 (K := K) (by omega) p,
    nodeTerm_sum,
    Finset.sum_congr rfl fun (t : LegSplit g' n 1 1) _ =>
      labelPush_splitPair C H hc hE hS t.genus_eq t.label t.stable_fst t.stable_snd (K := K)
        (by omega) p,
    nodeTerm_sum, smul_nodeTerm]
  have e : ∀ (A B C' D : ComplexCohomology (M.space g' (n + 2))),
      A + (B + C' + D) = B + (A + C' + D) := fun A B C' D => by abel
  rw [e, nodeTerm_add, nodeTerm_add, ← pairSum_loopFamily,
    show M.psiClass (g := g') (Fin.last n).castSucc + M.psiClass (Fin.last (n + 1)) =
      loopExcess M g' n from rfl, nodeTerm_recursion K P E _
    (loopFamily M E c p g') (N := N) fun L hLN u w => ?_, smul_smul]
  · congr 1
    ring
  · have hY := GluingCalculus.isPairFamily_edgePair L (fun a ha => hrel a (ha.trans hLN))
      (fun a _ g n h p => C.isEvenClass_graphCoeff H hc hE a h p) (g := g') K hE (q u w)
    have e' : ∀ A B D : ComplexCohomology (M.space g' (n + 2)), A + B + D = A + D + B :=
      fun A B D => by abel
    rw [e', ← C.sum_splitPush_addTwo H hY h, loopFamily, mul_smul,
      C.graphCoeff_succ_of_le H hc hE L hs (K := K) (by omega), boundaryPush, smul_smul,
      show (2 : ℂ) * (1 / 2) = 1 by norm_num, one_smul]

end StableMappingClass.Recon
