/-
The pieces of a pullback to a separating node.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.CrossSums
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.NewPointSep

/-!
# The pieces at a separating node

Pulled back to a separating node, what the recursion pushes forward from a second node is carried
to terms at the first, by the laws with at most as many edges.

## Main results

* `hasCrossImage_cycleLeft`, `hasCrossImage_cycleRight`: a second node which does not separate.
* `hasCrossImage_blockLeft`, `hasCrossImage_blockRight`: a second node which separates.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {n n₁ n₂ m₁ m₂ : ℕ}

section Cross

variable {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y] {r : ℕ}

/-- A sum in the first factor. -/
theorem pairClass_sum_left {ι : Type*} (s : Finset ι) (f : ι → ComplexCohomology X)
    (b : ComplexCohomology Y) : pairClass (∑ i ∈ s, f i) b = ∑ i ∈ s, pairClass (f i) b := by
  simp only [pairClass, map_sum, Finset.sum_mul]

/-- A sum in the second factor. -/
theorem pairClass_sum_right {ι : Type*} (s : Finset ι) (a : ComplexCohomology X)
    (f : ι → ComplexCohomology Y) : pairClass a (∑ i ∈ s, f i) = ∑ i ∈ s, pairClass a (f i) := by
  simp only [pairClass, map_sum, Finset.mul_sum]

/-- A contraction in the first factor. -/
theorem pairClass_pairSum_left (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)
    (f : ℕ × Fin r → ℕ × Fin r → ComplexCohomology X) (b : ComplexCohomology Y) :
    pairClass (pairSum K F f) b = pairSum K F fun x y => pairClass (f x y) b := by
  simp only [pairSum, pairClass_sum_left, pairClass_smul_left]

/-- A contraction in the second factor. -/
theorem pairClass_pairSum_right (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ)
    (a : ComplexCohomology X) (f : ℕ × Fin r → ℕ × Fin r → ComplexCohomology Y) :
    pairClass a (pairSum K F f) = pairSum K F fun x y => pairClass a (f x y) := by
  simp only [pairSum, pairClass_sum_right, pairClass_smul_right]

/-- Regrouping three factors. -/
theorem pullback_assoc_pairClass {Z : Type 1} [TopologicalSpace Z] (f : C((X × Y) × Z, X × (Y × Z)))
    (hf : ∀ x, f x = (x.1.1, x.1.2, x.2)) (a : ComplexCohomology X) (b : ComplexCohomology Y)
    (c : ComplexCohomology Z) :
    singularCohomologyRingMap ℂ f (pairClass a (pairClass b c)) = pairClass (pairClass a b) c := by
  obtain rfl : f = ⟨fun x => (x.1.1, x.1.2, x.2), (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩ := ContinuousMap.ext hf
  simp only [pairClass, map_mul, ComplexCohomology.pullback, singularCohomologyRingMap_map,
    mul_assoc]
  rfl

/-- Exchanging the first two of three factors. -/
theorem pullback_exchange_pairClass {Z : Type 1} [TopologicalSpace Z]
    (f : C(Y × (X × Z), X × (Y × Z))) (hf : ∀ x, f x = (x.2.1, x.1, x.2.2))
    {a : ComplexCohomology X} (ha : IsEvenClass a) (b : ComplexCohomology Y)
    (c : ComplexCohomology Z) :
    singularCohomologyRingMap ℂ f (pairClass a (pairClass b c)) = pairClass b (pairClass a c) := by
  obtain rfl : f = ⟨fun x => (x.2.1, x.1, x.2.2), (continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩ := ContinuousMap.ext hf
  simp only [pairClass, map_mul, ComplexCohomology.pullback, singularCohomologyRingMap_map]
  rw [← mul_assoc, ((ha.pullback _).commute _).eq, mul_assoc]
  rfl

/-- Regrouping a class on the last two of three factors. -/
theorem pullback_assoc_snd {Z : Type 1} [TopologicalSpace Z] (f : C((X × Y) × Z, X × (Y × Z)))
    (hf : ∀ x, f x = (x.1.1, x.1.2, x.2)) (b : ComplexCohomology Y) (c : ComplexCohomology Z) :
    singularCohomologyRingMap ℂ f (ComplexCohomology.pullback
      (ContinuousMap.snd : C(X × (Y × Z), Y × Z)) (pullFst b + pullSnd c)) =
      pullFst (pullSnd b) + pullSnd c := by
  obtain rfl : f = ⟨fun x => (x.1.1, x.1.2, x.2), (continuous_fst.comp continuous_fst).prodMk
    ((continuous_snd.comp continuous_fst).prodMk continuous_snd)⟩ := ContinuousMap.ext hf
  simp only [map_add, pullFst, pullSnd, ComplexCohomology.pullback, singularCohomologyRingMap_map]
  rfl

/-- Exchanging a class on the last two of three factors. -/
theorem pullback_exchange_snd {Z : Type 1} [TopologicalSpace Z]
    (f : C(Y × (X × Z), X × (Y × Z))) (hf : ∀ x, f x = (x.2.1, x.1, x.2.2))
    (b : ComplexCohomology Y) (c : ComplexCohomology Z) :
    singularCohomologyRingMap ℂ f (ComplexCohomology.pullback
      (ContinuousMap.snd : C(X × (Y × Z), Y × Z)) (pullFst b + pullSnd c)) =
      pullFst b + pullSnd (pullSnd c) := by
  obtain rfl : f = ⟨fun x => (x.2.1, x.1, x.2.2), (continuous_fst.comp continuous_snd).prodMk
    (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩ := ContinuousMap.ext hf
  simp only [map_add, pullFst, pullSnd, ComplexCohomology.pullback, singularCohomologyRingMap_map]
  rfl

end Cross

section Indices

variable {α : Type*} (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n)

variable (p : Fin (n + n₂) → α) (q : Fin (n₁ + n) → α)

/-- The first side of a split of the first block. -/
theorem comp_blockLeft_inl :
    (fun i => p (blockLeft e n₂ (.inl i))) = fun i => p (blockLabel rfl (.inl (e (.inl i)))) := by
  funext i
  simp [blockLeft, blockLabel]

/-- The second side of a split of the first block, first block. -/
theorem comp_blockLeft_inr_inl :
    (fun i => p (blockLeft e n₂ (.inr (blockLabel rfl (.inl i))))) =
      fun i => p (blockLabel rfl (.inl (e (.inr i)))) := by
  funext i
  simp [blockLeft, blockLabel]

/-- The second side of a split of the first block, second block. -/
theorem comp_blockLeft_inr_inr :
    (fun i => p (blockLeft e n₂ (.inr (blockLabel rfl (.inr i))))) =
      fun i => p (blockLabel rfl (.inr i)) := by
  funext i
  simp [blockLeft, blockLabel]

/-- The first side of a split of the second block. -/
theorem comp_blockRight_inl :
    (fun i => q (blockRight n₁ e (.inl i))) = fun i => q (blockLabel rfl (.inr (e (.inl i)))) := by
  funext i
  simp [blockRight, blockLabel]

/-- The second side of a split of the second block, first block. -/
theorem comp_blockRight_inr_inl :
    (fun i => q (blockRight n₁ e (.inr (blockLabel rfl (.inl i))))) =
      fun i => q (blockLabel rfl (.inl i)) := by
  funext i
  simp [blockRight, blockLabel]

/-- The second side of a split of the second block, second block. -/
theorem comp_blockRight_inr_inr :
    (fun i => q (blockRight n₁ e (.inr (blockLabel rfl (.inr i))))) =
      fun i => q (blockLabel rfl (.inr (e (.inr i)))) := by
  funext i
  simp [blockRight, blockLabel]

end Indices

variable {M : ModuliIntersectionData.{1}} {r : ℕ} {E P : ℕ × Fin r → ℕ × Fin r → ℂ}
  {c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}
  {g g' g₁ g₂ k₁ k₂ N K : ℕ}

/-- A class `ψ` is even. -/
theorem isEvenClass_psi (j : Fin n) : IsEvenClass (M.psiClass (g := g) j) :=
  isEvenClass_of_isPureDegree even_two ⟨M.psi j, rfl⟩

variable (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)
  (hE : ∀ x y, E x y = E y x)

include C H hc hE

/-- A second node which does not separate, on the first side. -/
theorem hasCrossImage_cycleLeft (hN : HasPairLaw M E c P N) (h : g' + 1 = g₁)
    (hg : g' + g₂ = g) (hs : 2 < 2 * g₁ + (n₁ + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hK : 3 * g + (n₁ + n₂ + 2) - 2 ≤ K) (p : Fin (n₁ + n₂) → ℕ × Fin r) :
    HasCrossImage (loopPush M (n := n₁ + 1) h) LinearMap.id
      (ComplexCohomology.pullback
        ((labelGlue M hg (addPairLeft (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)))).comp
          ((M.relabel (g := g')
            (Fin.cycleIcc (Fin.last n₁).castSucc.castSucc (Fin.last (n₁ + 2)))⁻¹).hom.prodMap
              (ContinuousMap.id _))) (edgeLoop M E c K E N p g))
      (nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂) (fun L u w => ∑ a : Fin (L + 1), pairClass
        (loopPush M h (edgeLoop M E c K E a
          (Fin.snoc (fun i => p (blockLabel rfl (.inl i))) u) g'))
        (graphCoeff M E c (L - a) g₂ (n₂ + 1)
          (Fin.snoc (fun i => p (blockLabel rfl (.inr i))) w))) N) := by
  rw [edgeLoop, map_pairSum, pairSum_congr K E fun x y =>
    hN.pullback_cycleLeft C H hc hE hg _ (by omega) h₂ hK p x y, pairSum_nodeTerm]
  refine HasCrossImage.nodeTerm K P E (isEvenClass_psi _) (isEvenClass_psi _)
    (fun a => (C.psiClass_mul_loopPush H h (by omega) _ a).symm) (fun b => rfl)
    (fun L u w => ?_) N
  rw [pairSum_sum]
  refine HasCrossImage.sum fun a _ => ?_
  rw [← pairClass_pairSum_left]
  exact HasCrossImage.pairClass _ _

/-- A second node which does not separate, on the second side. -/
theorem hasCrossImage_cycleRight (hN : HasPairLaw M E c P N) (h : g' + 1 = g₂)
    (hg : g₁ + g' = g) (h₁ : 2 < 2 * g₁ + (n₁ + 1)) (hs : 2 < 2 * g₂ + (n₂ + 1))
    (hK : 3 * g + (n₁ + n₂ + 2) - 2 ≤ K) (p : Fin (n₁ + n₂) → ℕ × Fin r) :
    HasCrossImage LinearMap.id (loopPush M (n := n₂ + 1) h)
      (ComplexCohomology.pullback
        ((labelGlue M hg (addPairRight (blockLabel (rfl : n₁ + n₂ = n₁ + n₂)))).comp
          ((ContinuousMap.id _).prodMap (M.relabel (g := g')
            (Fin.cycleIcc (Fin.last n₂).castSucc.castSucc (Fin.last (n₂ + 2)))⁻¹).hom))
        (edgeLoop M E c K E N p g))
      (nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂) (fun L u w => ∑ a : Fin (L + 1), pairClass
        (graphCoeff M E c a g₁ (n₁ + 1)
          (Fin.snoc (fun i => p (blockLabel rfl (.inl i))) u))
        (loopPush M h (edgeLoop M E c K E (L - a)
          (Fin.snoc (fun i => p (blockLabel rfl (.inr i))) w) g'))) N) := by
  rw [edgeLoop, map_pairSum, pairSum_congr K E fun x y =>
    hN.pullback_cycleRight C H hc hE hg _ h₁ (by omega) hK p x y, pairSum_nodeTerm]
  refine HasCrossImage.nodeTerm K P E (isEvenClass_psi _) (isEvenClass_psi _)
    (fun a => rfl) (fun b => (C.psiClass_mul_loopPush H h (by omega) _ b).symm)
    (fun L u w => ?_) N
  rw [pairSum_sum]
  refine HasCrossImage.sum fun a _ => ?_
  rw [← pairClass_pairSum_right]
  exact HasCrossImage.pairClass _ _

/-- A second node which separates, on the first side. -/
theorem hasCrossImage_blockLeft (hS : ∀ a ≤ N, HasPairLaw M E c P a) (hg : k₁ + k₂ = g₁)
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n₁) (hk₁ : 2 < 2 * k₁ + (m₁ + 1))
    (hk₂ : 2 < 2 * k₂ + (m₂ + 1 + 1)) (h₂ : 2 < 2 * g₂ + (n₂ + 1))
    (hK : 3 * (k₂ + g₂) + (m₂ + n₂ + 1) - 2 ≤ K) (p : Fin (n₁ + n₂) → ℕ × Fin r) :
    HasCrossImage (labelPush M hg (addPoint e)) LinearMap.id
      (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepLeft M (n₁ := m₂) (n₂ := n₂) (rfl : k₂ + g₂ = k₂ + g₂) rfl)).comp
          ⟨Homeomorph.prodAssoc _ _ _, (Homeomorph.prodAssoc _ _ _).continuous⟩)
        (edgePair M E c K E N p k₁ m₁ (k₂ + g₂) (m₂ + n₂) (blockLeft e n₂)))
      (nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂) (fun L u w => ∑ a : Fin (L + 1), pairClass
        (labelPush M hg (addPoint e) (edgePair M E c K E a
          (Fin.snoc (fun i => p (blockLabel rfl (.inl i))) u) k₁ m₁ k₂ (m₂ + 1) (addPoint e)))
        (graphCoeff M E c (L - a) g₂ (n₂ + 1)
          (Fin.snoc (fun i => p (blockLabel rfl (.inr i))) w))) N) := by
  rw [edgePair, ← singularCohomologyRingMap_map, map_pairSum, map_pairSum,
    pairSum_congr K E fun x y => congrArg _ (((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun (a : Fin (N + 1)) _ => (pullback_prodMap_pairClass _ _ _ _).trans
        (congrArg₂ pairClass (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _)
          ((hS (N - (a : ℕ)) (Nat.sub_le _ _)).pullback_glueSepLeft C H hc hE rfl rfl hk₂ h₂ hK
            (fun i => p (blockLeft e n₂ (.inr i))) y)))).trans
      (sum_pairClass_nodeTerm_right K P E _ _
        (B := fun a => graphCoeff M E c a k₁ (m₁ + 1)
          (Fin.snoc (fun i => p (blockLeft e n₂ (.inl i))) x))
        (fun a => C.isEvenClass_graphCoeff H hc hE a hk₁ _) N))]
  simp only [algHom_nodeTerm]
  rw [pairSum_nodeTerm, pullback_assoc_snd _ (fun _ => rfl)]
  refine HasCrossImage.nodeTerm K P E (isEvenClass_psi _) (isEvenClass_psi _) (fun a => ?_)
    (fun b => rfl) (fun L u w => ?_) N
  · rw [← natAdd_one_eq_last (n := n₁) 0, ← addPoint_inr_natAdd e 0,
      C.psiClass_mul_labelPush H hg _ hk₁ hk₂,
      C.pullback_labelGlue_psiClass_inr hg _ hk₁ hk₂, natAdd_one_eq_last]
    rfl
  · simp only [comp_blockLeft_inl, comp_blockLeft_inr_inl, comp_blockLeft_inr_inr,
      pairClass_sum_right, map_sum]
    rw [pairSum_congr K E fun x y => (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
      fun b _ => pullback_assoc_pairClass _ (fun _ => rfl) _ _ _).trans
        (sum_sum_sub (fun a b d => pairClass (pairClass
      (graphCoeff M E c a k₁ (m₁ + 1)
        (Fin.snoc (fun i => p (blockLabel rfl (.inl (e (.inl i))))) x))
      (graphCoeff M E c b k₂ (m₂ + 2) (Fin.snoc (Fin.snoc
        (fun i => p (blockLabel rfl (.inl (e (.inr i))))) u : Fin (m₂ + 1) → ℕ × Fin r) y)))
      (graphCoeff M E c d g₂ (n₂ + 1)
        (Fin.snoc (fun i => p (blockLabel rfl (.inr i))) w))) L), pairSum_sum]
    refine HasCrossImage.sum fun a _ => ?_
    simp only [← pairClass_sum_left]
    rw [← pairClass_pairSum_left, edgePair, snoc_addPoint_inl, snoc_addPoint_inr]
    exact HasCrossImage.pairClass _ _

/-- A second node which separates, on the second side. -/
theorem hasCrossImage_blockRight (hS : ∀ a ≤ N, HasPairLaw M E c P a) (hg : k₁ + k₂ = g₂)
    (e : Fin m₁ ⊕ Fin m₂ ≃ Fin n₂) (hk₁ : 2 < 2 * k₁ + (m₁ + 1))
    (hk₂ : 2 < 2 * k₂ + (m₂ + 1 + 1)) (h₁ : 2 < 2 * g₁ + (n₁ + 1))
    (hK : 3 * (g₁ + k₂) + (n₁ + m₂ + 1) - 2 ≤ K) (p : Fin (n₁ + n₂) → ℕ × Fin r) :
    HasCrossImage LinearMap.id (labelPush M hg (addPoint e))
      (ComplexCohomology.pullback
        (((ContinuousMap.id _).prodMap
            (glueSepRight M (n₁ := n₁) (n₂ := m₂) (rfl : g₁ + k₂ = g₁ + k₂) rfl)).comp
          ⟨fun x : M.space g₁ (n₁ + 1) × (M.space k₁ (m₁ + 1) × M.space k₂ (m₂ + 2)) =>
              (x.2.1, x.1, x.2.2),
            (continuous_fst.comp continuous_snd).prodMk
              (continuous_fst.prodMk (continuous_snd.comp continuous_snd))⟩)
        (edgePair M E c K E N p k₁ m₁ (g₁ + k₂) (n₁ + m₂) (blockRight n₁ e)))
      (nodeTerm K P E (sepExcess M g₁ n₁ g₂ n₂) (fun L u w => ∑ a : Fin (L + 1), pairClass
        (graphCoeff M E c a g₁ (n₁ + 1)
          (Fin.snoc (fun i => p (blockLabel rfl (.inl i))) u))
        (labelPush M hg (addPoint e) (edgePair M E c K E (L - a)
          (Fin.snoc (fun i => p (blockLabel rfl (.inr i))) w) k₁ m₁ k₂ (m₂ + 1) (addPoint e)))) N)
    := by
  rw [edgePair, ← singularCohomologyRingMap_map, map_pairSum, map_pairSum,
    pairSum_congr K E fun x y => congrArg _ (((map_sum _ _ _).trans
      (Finset.sum_congr rfl fun (a : Fin (N + 1)) _ => (pullback_prodMap_pairClass _ _ _ _).trans
        (congrArg₂ pairClass (DFunLike.congr_fun (singularCohomologyRingMap_id ℂ) _)
          ((hS (N - (a : ℕ)) (Nat.sub_le _ _)).pullback_glueSepRight C H hc hE rfl rfl h₁ hk₂ hK
            (fun i => p (blockRight n₁ e (.inr i))) y)))).trans
      (sum_pairClass_nodeTerm_right K P E _ _
        (B := fun a => graphCoeff M E c a k₁ (m₁ + 1)
          (Fin.snoc (fun i => p (blockRight n₁ e (.inl i))) x))
        (fun a => C.isEvenClass_graphCoeff H hc hE a hk₁ _) N))]
  simp only [algHom_nodeTerm]
  rw [pairSum_nodeTerm, pullback_exchange_snd _ (fun _ => rfl)]
  refine HasCrossImage.nodeTerm K P E ((isEvenClass_psi _).pullback _) (isEvenClass_psi _)
    (fun a => rfl) (fun b => ?_) (fun L u w => ?_) N
  · rw [← natAdd_one_eq_last (n := n₂) 0, ← addPoint_inr_natAdd e 0,
      C.psiClass_mul_labelPush H hg _ hk₁ hk₂,
      C.pullback_labelGlue_psiClass_inr hg _ hk₁ hk₂, natAdd_one_eq_last]
    rfl
  · simp only [comp_blockRight_inl, comp_blockRight_inr_inl, comp_blockRight_inr_inr,
      pairClass_sum_right, map_sum]
    rw [pairSum_congr K E fun x y => (Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl
      fun b _ => pullback_exchange_pairClass _ (fun _ => rfl)
        (C.isEvenClass_graphCoeff H hc hE _ hk₁ _) _ _).trans
        (sum_sum_sub_comm (fun a b d => pairClass
      (graphCoeff M E c b g₁ (n₁ + 1) (Fin.snoc (fun i => p (blockLabel rfl (.inl i))) u))
      (pairClass
        (graphCoeff M E c a k₁ (m₁ + 1)
          (Fin.snoc (fun i => p (blockLabel rfl (.inr (e (.inl i))))) x))
        (graphCoeff M E c d k₂ (m₂ + 2) (Fin.snoc (Fin.snoc
          (fun i => p (blockLabel rfl (.inr (e (.inr i))))) w :
            Fin (m₂ + 1) → ℕ × Fin r) y)))) L), pairSum_sum]
    refine HasCrossImage.sum fun a _ => ?_
    simp only [← pairClass_sum_right]
    rw [← pairClass_pairSum_right, edgePair, snoc_addPoint_inl, snoc_addPoint_inr]
    exact HasCrossImage.pairClass _ _

end StableMappingClass.Recon
