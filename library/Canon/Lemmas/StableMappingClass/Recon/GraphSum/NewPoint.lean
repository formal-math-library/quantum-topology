/-
The gluing laws on curves with a second node.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NodeTerms
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.SplitSums

/-!
# The laws next to a second node

When a curve carries two nodes, the sums over graphs are pulled back along the gluing of one of
them with the points of the other among the labels.  The permutation putting the points in their
places moves the indices accordingly.

## Main results

* `HasLoopLaw.pullback_glueNonsepNew`, `HasLoopLaw.pullback_pairExchange`,
  `HasPairLaw.pullback_splitPair`: the laws.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {α : Type*} {n n₁ n₂ : ℕ}

/-- The first of two last points. -/
theorem natAdd_two_zero : Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc := Fin.ext rfl

/-- The second of two last points. -/
theorem natAdd_two_one : Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) := Fin.ext rfl

/-- An old point beside two new ones. -/
theorem castAdd_two (j : Fin n) : Fin.castAdd 2 j = j.castSucc.castSucc := Fin.ext rfl

/-- An old point beside a new one. -/
theorem castAdd_one (j : Fin n) : Fin.castAdd 1 j = j.castSucc := Fin.ext rfl

/-- The one new point. -/
theorem natAdd_one_eq_last (k : Fin 1) : Fin.natAdd n k = Fin.last n :=
  Fin.ext (by simp [Fin.fin_one_eq_zero k])

section Indices

variable (p : Fin n → α) (x u w y : α) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n)

/-- A pair of indices on the first side. -/
theorem snoc_snoc_addPairLeft_inl :
    (fun i => (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α)
      (addPairLeft e (.inl i))) =
      Fin.snoc (Fin.snoc (fun i => p (e (.inl i))) u : Fin (n₁ + 1) → α) w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · (rw [addPairLeft_castAdd]; simp [castAdd_two])
  · fin_cases j <;> (rw [addPairLeft_natAdd]; simp [natAdd_two_zero, natAdd_two_one])

/-- The other side of a pair on the first side. -/
theorem snoc_snoc_addPairLeft_inr :
    (fun i => (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α)
      (addPairLeft e (.inr i))) = fun i => p (e (.inr i)) := by
  funext i
  simp [addPairLeft_inr, castAdd_two]

/-- The other side of a pair on the second side. -/
theorem snoc_snoc_addPairRight_inl :
    (fun i => (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α)
      (addPairRight e (.inl i))) = fun i => p (e (.inl i)) := by
  funext i
  simp [addPairRight_inl, castAdd_two]

/-- A pair of indices on the second side. -/
theorem snoc_snoc_addPairRight_inr :
    (fun i => (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α)
      (addPairRight e (.inr i))) =
      Fin.snoc (Fin.snoc (fun i => p (e (.inr i))) u : Fin (n₂ + 1) → α) w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · (rw [addPairRight_castAdd]; simp [castAdd_two])
  · fin_cases j <;> (rw [addPairRight_natAdd]; simp [natAdd_two_zero, natAdd_two_one])

/-- The first side of a divided pair. -/
theorem snoc_snoc_splitPair_inl :
    (fun i => (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α)
      (splitPair e (.inl i))) = Fin.snoc (fun i => p (e (.inl i))) u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [splitPair_inl_castAdd]; simp [castAdd_one, castAdd_two]
  · rw [splitPair_inl_natAdd, natAdd_one_eq_last, natAdd_two_zero]
    simp

/-- The second side of a divided pair. -/
theorem snoc_snoc_splitPair_inr :
    (fun i => (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α)
      (splitPair e (.inr i))) = Fin.snoc (fun i => p (e (.inr i))) w := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [splitPair_inr_castAdd]; simp [castAdd_one, castAdd_two]
  · rw [splitPair_inr_natAdd, natAdd_one_eq_last, natAdd_two_one]
    simp

/-- The first side with a point added on the second. -/
theorem snoc_addPoint_inl :
    (fun i => (Fin.snoc p u : Fin (n + 1) → α) (addPoint e (.inl i))) =
      fun i => p (e (.inl i)) := by
  funext i
  rw [addPoint_inl, castAdd_one, Fin.snoc_castSucc]

/-- The second side with the added point. -/
theorem snoc_addPoint_inr :
    (fun i => (Fin.snoc p u : Fin (n + 1) → α) (addPoint e (.inr i))) =
      Fin.snoc (fun i => p (e (.inr i))) u := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [addPoint_inr_castAdd, castAdd_one, castAdd_one]
    simp
  · rw [addPoint_inr_natAdd, natAdd_one_eq_last, natAdd_one_eq_last]
    simp

/-- The exchange of the last two indices. -/
theorem snoc_snoc_comp_swap :
    (Fin.snoc (Fin.snoc p x : Fin (n + 1) → α) y : Fin (n + 2) → α) ∘
        Equiv.swap (Fin.last n).castSucc (Fin.last (n + 1)) =
      Fin.snoc (Fin.snoc p y : Fin (n + 1) → α) x := by
  funext i
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => ?_) j) i
  · simp
  · simp
  · rw [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne] <;> simp [Fin.ext_iff] <;> omega

/-- The cycle of three last indices. -/
theorem snoc_snoc_snoc_comp_cycleIcc :
    (Fin.snoc (Fin.snoc (Fin.snoc p x : Fin (n + 1) → α) u : Fin (n + 2) → α) w :
        Fin (n + 3) → α) ∘
        Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)) =
      Fin.snoc (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α) x := by
  funext i
  rw [Function.comp_apply]
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k =>
    Fin.lastCases ?_ (fun l => ?_) k) j) i
  · rw [Fin.cycleIcc_of_last (Fin.le_last _)]
    simp
  · rw [Fin.cycleIcc_of_ge_of_lt (by simp [Fin.le_def]) (by simp [Fin.lt_def]), Fin.coeSucc_eq_succ,
      Fin.succ_last]
    simp
  · rw [Fin.cycleIcc_of_ge_of_lt le_rfl (by simp [Fin.lt_def]), Fin.coeSucc_eq_succ,
      Fin.succ_castSucc, Fin.succ_last]
    simp
  · rw [Fin.cycleIcc_of_lt (by simp [Fin.lt_def])]
    simp

/-- The exchange of two pairs of indices. -/
theorem snoc_comp_pairExchange :
    (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p x : Fin (n + 1) → α) y : Fin (n + 2) → α) u :
        Fin (n + 3) → α) w : Fin (n + 4) → α) ∘ pairExchange n =
      Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α) x :
        Fin (n + 3) → α) y := by
  funext i
  rw [Function.comp_apply, pairExchange, Equiv.Perm.mul_apply]
  simp only [show (⟨n, by omega⟩ : Fin (n + 4)) = (Fin.last n).castSucc.castSucc.castSucc from rfl,
    show (⟨n + 1, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 1)).castSucc.castSucc from rfl,
    show (⟨n + 2, by omega⟩ : Fin (n + 4)) = (Fin.last (n + 2)).castSucc from rfl,
    show (⟨n + 3, by omega⟩ : Fin (n + 4)) = Fin.last (n + 3) from rfl]
  refine Fin.lastCases ?_ (fun j => Fin.lastCases ?_ (fun k => Fin.lastCases ?_
    (fun l => Fin.lastCases ?_ (fun m => ?_) l) k) j) i
  all_goals simp [Equiv.swap_apply_def, Fin.ext_iff]
  all_goals split_ifs <;> first | omega | (simp only [Fin.val_castSucc] at *; omega) | simp

end Indices

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E P : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)} {g g' g₁ g₂ N K : ℕ}
  (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  (hE : ∀ x y, E x y = E y x)

include C H hc hE

/-- **A non-separating node beside a point.** -/
theorem HasLoopLaw.pullback_glueNonsepNew (hN : HasLoopLaw M E c P N) (h : g' + 1 = g)
    (hs : 2 < 2 * g' + (n + 3)) (hK : 3 * g + (n + 1) - 2 ≤ K) (p : Fin n → ℕ × Fin r)
    (x : ℕ × Fin r) :
    ComplexCohomology.pullback (glueNonsepNew M h)
        (graphCoeff M E c N g (n + 1) (Fin.snoc p x)) =
      nodeTerm K P E (M.psiClass (g := g') (Fin.last n).castSucc.castSucc +
          M.psiClass (g := g') (Fin.last (n + 1)).castSucc)
        (fun L u w => graphCoeff M E c L g' (n + 3)
          (Fin.snoc (Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w :
            Fin (n + 2) → ℕ × Fin r) x)) N := by
  rw [glueNonsepNew, ← singularCohomologyRingMap_map,
    hN g g' (n + 1) h (by omega) hs K hK, algHom_nodeTerm]
  refine (congrArg (fun t => nodeTerm K P E t _ N) ?_).trans
    (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [loopExcess, map_add, C.relabel g' (n + 3) hs, C.relabel g' (n + 3) hs]
    congr 2 <;> rw [Equiv.symm_apply_eq]
    · rw [Fin.cycleIcc_of_ge_of_lt le_rfl (by simp [Fin.lt_def]), Fin.coeSucc_eq_succ,
        Fin.succ_castSucc, Fin.succ_last]
    · rw [Fin.cycleIcc_of_ge_of_lt (by simp [Fin.le_def]) (by simp [Fin.lt_def]),
        Fin.coeSucc_eq_succ, Fin.succ_last]
  · rw [loopFamily, C.pullback_relabel_graphCoeff H hc hE L hs, snoc_snoc_snoc_comp_cycleIcc]

/-- **A non-separating node exchanged with a second one.** -/
theorem HasLoopLaw.pullback_pairExchange (hN : HasLoopLaw M E c P N) (h : g' + 1 = g)
    (hK : 3 * g + (n + 2) - 2 ≤ K) (p : Fin n → ℕ × Fin r) (x y : ℕ × Fin r) :
    ComplexCohomology.pullback
        ((M.glueNonsep (n := n + 2) h).hom.comp (M.relabel (g := g') (pairExchange n)).hom)
        (graphCoeff M E c N g (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) =
      nodeTerm K P E (M.psiClass (g := g') (Fin.last n).castSucc.castSucc.castSucc +
          M.psiClass (g := g') (Fin.last (n + 1)).castSucc.castSucc)
        (fun L u w => graphCoeff M E c L g' (n + 4)
          (Fin.snoc (Fin.snoc (Fin.snoc (Fin.snoc p u : Fin (n + 1) → ℕ × Fin r) w :
            Fin (n + 2) → ℕ × Fin r) x : Fin (n + 3) → ℕ × Fin r) y)) N := by
  have hs : 2 < 2 * g' + (n + 4) := by omega
  rw [← singularCohomologyRingMap_map, hN g g' (n + 2) h (by omega) hs K hK, algHom_nodeTerm]
  refine (congrArg (fun t => nodeTerm K P E t _ N) ?_).trans
    (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [loopExcess, map_add, C.relabel g' (n + 4) hs, C.relabel g' (n + 4) hs]
    congr 2 <;> rw [Equiv.symm_apply_eq, pairExchange, Equiv.Perm.mul_apply] <;>
      simp [Equiv.swap_apply_def, Fin.ext_iff]
  · rw [loopFamily, C.pullback_relabel_graphCoeff H hc hE L hs, snoc_comp_pairExchange]

/-- **A separating node between the two points of a second one.** -/
theorem HasPairLaw.pullback_splitPair (hN : HasPairLaw M E c P N) (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1 + 1))
    (h₂ : 2 < 2 * g₂ + (n₂ + 1 + 1)) (hK : 3 * g + (n + 2) - 2 ≤ K) (p : Fin n → ℕ × Fin r)
    (x y : ℕ × Fin r) :
    ComplexCohomology.pullback ((labelGlue M hg (splitPair e)).comp
        ((M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom.prodMap
          (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom))
        (graphCoeff M E c N g (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) =
      nodeTerm K P E
        (pullFst (M.psiClass (g := g₁) (Fin.last n₁).castSucc) +
          pullSnd (M.psiClass (g := g₂) (Fin.last n₂).castSucc))
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 2)
            (Fin.snoc (Fin.snoc (fun i => p (e (.inl i))) u : Fin (n₁ + 1) → ℕ × Fin r) x))
          (graphCoeff M E c (L - a) g₂ (n₂ + 2)
            (Fin.snoc (Fin.snoc (fun i => p (e (.inr i))) w : Fin (n₂ + 1) → ℕ × Fin r) y))) N := by
  rw [← singularCohomologyRingMap_map, hN.pullback_labelGlue C H hc hE hg _ h₁ h₂ hK,
    algHom_nodeTerm]
  refine (congrArg (fun t => nodeTerm K P E t _ N) ?_).trans
    (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [sepExcess, map_add, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_rhs => rw [show M.psiClass (g := g₁) (Fin.last n₁).castSucc =
        ComplexCohomology.pullback
          (M.relabel (g := g₁) (Equiv.swap (Fin.last n₁).castSucc (Fin.last (n₁ + 1)))).hom
          (M.psiClass (Fin.last (n₁ + 1))) by
            rw [C.relabel g₁ (n₁ + 2) h₁, Equiv.symm_swap, Equiv.swap_apply_right]]
      rw [pullFst, singularCohomologyRingMap_map]
      rfl
    · conv_rhs => rw [show M.psiClass (g := g₂) (Fin.last n₂).castSucc =
        ComplexCohomology.pullback
          (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom
          (M.psiClass (Fin.last (n₂ + 1))) by
            rw [C.relabel g₂ (n₂ + 2) h₂, Equiv.symm_swap, Equiv.swap_apply_right]]
      rw [pullSnd, singularCohomologyRingMap_map]
      rfl
  · rw [pairFamily, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodMap_pairClass, C.pullback_relabel_graphCoeff H hc hE _ h₁,
      C.pullback_relabel_graphCoeff H hc hE _ h₂, snoc_snoc_splitPair_inl,
      snoc_snoc_splitPair_inr, snoc_snoc_comp_swap, snoc_snoc_comp_swap]

end StableMappingClass.Recon
