/-
The separating law on curves with a second node.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NewPoint

/-!
# The separating law next to a second node

When one of the points of a second node is on a side of a separating node, it is put last there,
and the point at the separating node before it.

## Main results

* `HasPairLaw.pullback_glueSepLeft`, `pullback_glueSepRight`: with a new point on a side.
* `HasPairLaw.pullback_cycleLeft`, `pullback_cycleRight`: with both points of the second node on
  one side.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {α : Type*} {n n₁ n₂ : ℕ}

section Indices

variable (p : Fin n → α) (y : α) (hn : n₁ + n₂ = n)

/-- The first block when a new point comes last in it. -/
theorem snoc_comp_cycleIcc_inl (hn' : n₁ + 1 + n₂ = n + 1) :
    (fun i => ((Fin.snoc p y : Fin (n + 1) → α) ∘
        ((Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n))⁻¹ : Equiv.Perm (Fin (n + 1))))
      (blockLabel hn' (.inl i))) = Fin.snoc (fun i => p (blockLabel hn (.inl i))) y := by
  funext i
  rw [Function.comp_apply]
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show blockLabel hn' (.inl (Fin.last n₁)) =
      Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n) (Fin.last n) by
        rw [Fin.cycleIcc_of_last (Fin.le_last _)]; exact Fin.ext (by simp [blockLabel]),
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    simp
  · rw [show blockLabel hn' (.inl j.castSucc) =
      Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n)
        (blockLabel hn (.inl j)).castSucc by
        rw [Fin.cycleIcc_of_lt (by simp [Fin.lt_def, blockLabel])]
        exact Fin.ext (by simp [blockLabel]),
      Equiv.Perm.inv_def, Equiv.symm_apply_apply]
    simp

/-- The second block when a new point comes last in the first. -/
theorem snoc_comp_cycleIcc_inr (hn' : n₁ + 1 + n₂ = n + 1) :
    (fun i => ((Fin.snoc p y : Fin (n + 1) → α) ∘
        ((Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n))⁻¹ : Equiv.Perm (Fin (n + 1))))
      (blockLabel hn' (.inr i))) = fun i => p (blockLabel hn (.inr i)) := by
  funext j
  rw [Function.comp_apply, show blockLabel hn' (.inr j) =
      Fin.cycleIcc (⟨n₁, by omega⟩ : Fin (n + 1)) (Fin.last n)
        (blockLabel hn (.inr j)).castSucc by
      rw [Fin.cycleIcc_of_ge_of_lt (by simp [Fin.le_def, blockLabel])
        (by simp [Fin.lt_def, blockLabel]; omega)]
      refine Fin.ext ?_
      rw [Fin.coeSucc_eq_succ]
      simp [blockLabel]
      omega,
    Equiv.Perm.inv_def, Equiv.symm_apply_apply]
  simp

/-- The first block beside a new point after the second. -/
theorem snoc_comp_blockLabel_inl (hn' : n₁ + (n₂ + 1) = n + 1) :
    (fun i => (Fin.snoc p y : Fin (n + 1) → α) (blockLabel hn' (.inl i))) =
      fun i => p (blockLabel hn (.inl i)) := by
  funext i
  rw [show blockLabel hn' (.inl i) = (blockLabel hn (.inl i)).castSucc from
    Fin.ext (by simp [blockLabel]), Fin.snoc_castSucc]

/-- The second block with a new point after it. -/
theorem snoc_comp_blockLabel_inr (hn' : n₁ + (n₂ + 1) = n + 1) :
    (fun i => (Fin.snoc p y : Fin (n + 1) → α) (blockLabel hn' (.inr i))) =
      Fin.snoc (fun i => p (blockLabel hn (.inr i))) y := by
  funext i
  refine Fin.lastCases ?_ (fun j => ?_) i
  · rw [show blockLabel hn' (.inr (Fin.last n₂)) = Fin.last n from
      Fin.ext (by simp [blockLabel]; omega)]
    simp
  · rw [show blockLabel hn' (.inr j.castSucc) = (blockLabel hn (.inr j)).castSucc from
      Fin.ext (by simp [blockLabel])]
    simp

/-- The inverse cycle of three last indices. -/
theorem snoc_snoc_snoc_comp_cycleIcc_inv (x u w : α) :
    (Fin.snoc (Fin.snoc (Fin.snoc p u : Fin (n + 1) → α) w : Fin (n + 2) → α) x :
        Fin (n + 3) → α) ∘
        ((Fin.cycleIcc (Fin.last n).castSucc.castSucc (Fin.last (n + 2)))⁻¹ :
          Equiv.Perm (Fin (n + 3))) =
      Fin.snoc (Fin.snoc (Fin.snoc p x : Fin (n + 1) → α) u : Fin (n + 2) → α) w := by
  rw [← snoc_snoc_snoc_comp_cycleIcc p x u w]
  funext i
  simp [Equiv.Perm.inv_def]

end Indices

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E P : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)} {g g₁ g₂ N K : ℕ}
  (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  (hE : ∀ x y, E x y = E y x)

include C H hc hE

/-- **A separating node with a new point on the first side.** -/
theorem HasPairLaw.pullback_glueSepLeft (hN : HasPairLaw M E c P N) (hg : g₁ + g₂ = g)
    (hn : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1 + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hK : 3 * g + (n + 1) - 2 ≤ K) (p : Fin n → ℕ × Fin r) (y : ℕ × Fin r) :
    ComplexCohomology.pullback (glueSepLeft M hg hn)
        (graphCoeff M E c N g (n + 1) (Fin.snoc p y)) =
      nodeTerm K P E
        (pullFst (M.psiClass (g := g₁) (Fin.last n₁).castSucc) +
          pullSnd (M.psiClass (g := g₂) (Fin.last n₂)))
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 2) (Fin.snoc (Fin.snoc
            (fun i => p (blockLabel hn (.inl i))) u : Fin (n₁ + 1) → ℕ × Fin r) y))
          (graphCoeff M E c (L - a) g₂ (n₂ + 1)
            (Fin.snoc (fun i => p (blockLabel hn (.inr i))) w))) N := by
  have hn' : n₁ + 1 + n₂ = n + 1 := by omega
  rw [glueSepLeft, ← singularCohomologyRingMap_map, ← singularCohomologyRingMap_map,
    C.pullback_relabel_graphCoeff H hc hE N (by omega),
    hN g (n + 1) g₁ (n₁ + 1) g₂ n₂ hg hn' h₁ h₂ K hK, algHom_nodeTerm]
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
    · rfl
  · rw [pairFamily, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodMap_pairClass, C.pullback_relabel_graphCoeff H hc hE _ h₁,
      DFunLike.congr_fun (singularCohomologyRingMap_id ℂ), snoc_comp_cycleIcc_inl p y hn hn',
      snoc_comp_cycleIcc_inr p y hn hn', snoc_snoc_comp_swap]
    rfl

/-- **A separating node with a new point on the second side.** -/
theorem HasPairLaw.pullback_glueSepRight (hN : HasPairLaw M E c P N) (hg : g₁ + g₂ = g)
    (hn : n₁ + n₂ = n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1 + 1))
    (hK : 3 * g + (n + 1) - 2 ≤ K) (p : Fin n → ℕ × Fin r) (y : ℕ × Fin r) :
    ComplexCohomology.pullback (glueSepRight M hg hn)
        (graphCoeff M E c N g (n + 1) (Fin.snoc p y)) =
      nodeTerm K P E
        (pullFst (M.psiClass (g := g₁) (Fin.last n₁)) +
          pullSnd (M.psiClass (g := g₂) (Fin.last n₂).castSucc))
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (blockLabel hn (.inl i))) u))
          (graphCoeff M E c (L - a) g₂ (n₂ + 2) (Fin.snoc (Fin.snoc
            (fun i => p (blockLabel hn (.inr i))) w : Fin (n₂ + 1) → ℕ × Fin r) y))) N := by
  have hn' : n₁ + (n₂ + 1) = n + 1 := by omega
  rw [glueSepRight, ← singularCohomologyRingMap_map,
    hN g (n + 1) g₁ n₁ g₂ (n₂ + 1) hg hn' h₁ h₂ K hK, algHom_nodeTerm]
  refine (congrArg (fun t => nodeTerm K P E t _ N) ?_).trans
    (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [sepExcess, map_add, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg₂ (· + ·) ?_ ?_
    · rfl
    · conv_rhs => rw [show M.psiClass (g := g₂) (Fin.last n₂).castSucc =
        ComplexCohomology.pullback
          (M.relabel (g := g₂) (Equiv.swap (Fin.last n₂).castSucc (Fin.last (n₂ + 1)))).hom
          (M.psiClass (Fin.last (n₂ + 1))) by
            rw [C.relabel g₂ (n₂ + 2) h₂, Equiv.symm_swap, Equiv.swap_apply_right]]
      rw [pullSnd, singularCohomologyRingMap_map]
      rfl
  · rw [pairFamily, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodMap_pairClass, C.pullback_relabel_graphCoeff H hc hE _ h₂,
      DFunLike.congr_fun (singularCohomologyRingMap_id ℂ), snoc_comp_blockLabel_inl p y hn hn',
      snoc_comp_blockLabel_inr p y hn hn', snoc_snoc_comp_swap]
    rfl

/-- **A separating node with the two points of a second node on the first side.** -/
theorem HasPairLaw.pullback_cycleLeft (hN : HasPairLaw M E c P N) (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 2 + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hK : 3 * g + (n + 2) - 2 ≤ K) (p : Fin n → ℕ × Fin r) (x y : ℕ × Fin r) :
    ComplexCohomology.pullback ((labelGlue M hg (addPairLeft e)).comp
        ((M.relabel (g := g₁)
          (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))⁻¹).hom.prodMap
            (ContinuousMap.id _)))
        (graphCoeff M E c N g (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) =
      nodeTerm K P E
        (pullFst (M.psiClass (g := g₁) (Fin.last n₁).castSucc.castSucc) +
          pullSnd (M.psiClass (g := g₂) (Fin.last n₂)))
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 3) (Fin.snoc (Fin.snoc (Fin.snoc
            (fun i => p (e (.inl i))) u : Fin (n₁ + 1) → ℕ × Fin r) x :
              Fin (n₁ + 2) → ℕ × Fin r) y))
          (graphCoeff M E c (L - a) g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) w))) N := by
  rw [← singularCohomologyRingMap_map, hN.pullback_labelGlue C H hc hE hg _ h₁ h₂ hK,
    algHom_nodeTerm]
  refine (congrArg (fun t => nodeTerm K P E t _ N) ?_).trans
    (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [sepExcess, map_add, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg₂ (· + ·) ?_ ?_
    · conv_rhs => rw [show M.psiClass (g := g₁) (Fin.last n₁).castSucc.castSucc =
        ComplexCohomology.pullback
          (M.relabel (g := g₁)
            (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))⁻¹).hom
          (M.psiClass (Fin.last (n₁ + 2))) by
            rw [C.relabel g₁ (n₁ + 3) h₁, ← Equiv.Perm.inv_def, inv_inv,
              Fin.cycleIcc_of_last (Fin.le_last _)]]
      rw [pullFst, singularCohomologyRingMap_map]
      rfl
    · rfl
  · rw [pairFamily, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodMap_pairClass, C.pullback_relabel_graphCoeff H hc hE _ h₁,
      DFunLike.congr_fun (singularCohomologyRingMap_id ℂ), snoc_snoc_addPairLeft_inl,
      snoc_snoc_addPairLeft_inr, snoc_snoc_snoc_comp_cycleIcc_inv]
    rfl

/-- **A separating node with the two points of a second node on the second side.** -/
theorem HasPairLaw.pullback_cycleRight (hN : HasPairLaw M E c P N) (hg : g₁ + g₂ = g)
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 2 + 1))
    (hK : 3 * g + (n + 2) - 2 ≤ K) (p : Fin n → ℕ × Fin r) (x y : ℕ × Fin r) :
    ComplexCohomology.pullback ((labelGlue M hg (addPairRight e)).comp
        ((ContinuousMap.id _).prodMap (M.relabel (g := g₂)
          (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))⁻¹).hom))
        (graphCoeff M E c N g (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) =
      nodeTerm K P E
        (pullFst (M.psiClass (g := g₁) (Fin.last n₁)) +
          pullSnd (M.psiClass (g := g₂) (Fin.last n₂).castSucc.castSucc))
        (fun L u w => ∑ a : Fin (L + 1), pairClass
          (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) u))
          (graphCoeff M E c (L - a) g₂ (n₂ + 3) (Fin.snoc (Fin.snoc (Fin.snoc
            (fun i => p (e (.inr i))) w : Fin (n₂ + 1) → ℕ × Fin r) x :
              Fin (n₂ + 2) → ℕ × Fin r) y))) N := by
  rw [← singularCohomologyRingMap_map, hN.pullback_labelGlue C H hc hE hg _ h₁ h₂ hK,
    algHom_nodeTerm]
  refine (congrArg (fun t => nodeTerm K P E t _ N) ?_).trans
    (nodeTerm_congr K P E _ fun L _ u w => ?_)
  · rw [sepExcess, map_add, singularCohomologyRingMap_map, singularCohomologyRingMap_map]
    refine congrArg₂ (· + ·) ?_ ?_
    · rfl
    · conv_rhs => rw [show M.psiClass (g := g₂) (Fin.last n₂).castSucc.castSucc =
        ComplexCohomology.pullback
          (M.relabel (g := g₂)
            (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))⁻¹).hom
          (M.psiClass (Fin.last (n₂ + 2))) by
            rw [C.relabel g₂ (n₂ + 3) h₂, ← Equiv.Perm.inv_def, inv_inv,
              Fin.cycleIcc_of_last (Fin.le_last _)]]
      rw [pullSnd, singularCohomologyRingMap_map]
      rfl
  · rw [pairFamily, map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodMap_pairClass, C.pullback_relabel_graphCoeff H hc hE _ h₂,
      DFunLike.congr_fun (singularCohomologyRingMap_id ℂ), snoc_snoc_addPairRight_inl,
      snoc_snoc_addPairRight_inr, snoc_snoc_snoc_comp_cycleIcc_inv]
    rfl

end StableMappingClass.Recon
