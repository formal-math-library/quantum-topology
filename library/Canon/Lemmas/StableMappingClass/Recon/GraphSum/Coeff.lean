/-
The first properties of the sums over graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.Assembly.DegreePart
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Coloured
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.PairSum
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Transport

/-!
# The sums over graphs are natural and even

If the class of a vertex is natural in the labels and of even degrees, so is the sum over graphs
with `N` edges, by induction along the recursion.

## Main definitions

* `StableMappingClass.Recon.IsVertexClass c`: naturality, evenness and `ψ` raising the index.
* `StableMappingClass.Recon.edgePair`, `edgeLoop`: what the recursion pushes forward.

## Main results

* `graphCoeff_succ`: the recursion.
* `GluingCalculus.isPairFamily_edgePair`: its symmetry.
* `GluingCalculus.pullback_relabel_graphCoeff`, `GluingCalculus.isEvenClass_graphCoeff`.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {M : ModuliIntersectionData.{1}} {r : ℕ}

/-- The class of a vertex with indices at its points: natural, even, and a `ψ` raises a power. -/
structure IsVertexClass (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)) :
    Prop extends IsColouredFamily c where
  /-- A class `ψ` raises the power at its point. -/
  psiClass_mul : ∀ g n, 2 < 2 * g + n → ∀ (j : Fin n) p,
    M.psiClass j * c g n p = c g n (Function.update p j ((p j).1 + 1, (p j).2))

variable (M) (E : ℕ × Fin r → ℕ × Fin r → ℂ)
  (c : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n))

/-- `N` edges shared between the two sides of a node, contracted there with `F`. -/
def edgePair {n : ℕ} (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ) (N : ℕ) (p : Fin n → ℕ × Fin r)
    (g₁ n₁ g₂ n₂ : ℕ) (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) :
    ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) :=
  pairSum K F fun x y => ∑ a : Fin (N + 1), pairClass
    (graphCoeff M E c a g₁ (n₁ + 1) (Fin.snoc (fun i => p (e (.inl i))) x))
    (graphCoeff M E c (N - a) g₂ (n₂ + 1) (Fin.snoc (fun i => p (e (.inr i))) y))

/-- `N` edges on the curve with a non-separating node, contracted there with `F`. -/
def edgeLoop {n : ℕ} (K : ℕ) (F : ℕ × Fin r → ℕ × Fin r → ℂ) (N : ℕ) (p : Fin n → ℕ × Fin r)
    (g' : ℕ) : ComplexCohomology (M.space g' (n + 2)) :=
  pairSum K F fun x y =>
    graphCoeff M E c N g' (n + 2) (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)

/-- **The recursion.** -/
theorem graphCoeff_succ (N g n : ℕ) (p : Fin n → ℕ × Fin r) :
    graphCoeff M E c (N + 1) g n p = ((N : ℂ) + 1)⁻¹ • boundaryPush M g n
      (fun s => edgePair M E c (3 * g + n - 2) E N p s.genusFst s.legs.card s.genusSnd
        s.legsᶜ.card (splitLabel s))
      (fun z => edgeLoop M E c (3 * g + n - 2) E N p (z.1 : ℕ)) := by
  rw [graphCoeff]
  have hY : ∀ s : Split g n,
      edgePair M E c (3 * g + n - 2) E N p s.genusFst s.legs.card s.genusSnd s.legsᶜ.card
        (splitLabel s) =
      ∑ a : Fin (N + 1), ∑ x ∈ nodeIndex g n r, ∑ y ∈ nodeIndex g n r, E x y • pairClass
        (graphCoeff M E c a s.genusFst (s.legs.card + 1)
          (Fin.snoc (fun i => p (s.label (.inl i))) x))
        (graphCoeff M E c (N - a) s.genusSnd (s.legsᶜ.card + 1)
          (Fin.snoc (fun i => p (s.label (.inr i))) y)) := fun s => by
    rw [edgePair, pairSum_sum]
    rfl
  simp only [hY]
  rfl

variable {M E c}

/-- The label of a curve without the two points of a node. -/
theorem snoc_snoc_comp_sumCongr {n : ℕ} (p : Fin n → ℕ × Fin r) (x y : ℕ × Fin r)
    (σ : Equiv.Perm (Fin n)) :
    (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y : Fin (n + 2) → ℕ × Fin r) ∘
        finSumFinEquiv.permCongr (σ.sumCongr (1 : Equiv.Perm (Fin 2))) =
      Fin.snoc (Fin.snoc (p ∘ σ) x : Fin (n + 1) → ℕ × Fin r) y := by
  funext i
  rw [Function.comp_apply]
  obtain ⟨j | j, rfl⟩ := finSumFinEquiv.surjective i
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp [show ∀ k : Fin n, Fin.castAdd 2 k = k.castSucc.castSucc from fun k => rfl]
  · rw [Equiv.permCongr_apply, Equiv.symm_apply_apply]
    simp only [Equiv.sumCongr_apply, Sum.map_inr, Equiv.Perm.coe_one, id_eq,
      finSumFinEquiv_apply_right]
    fin_cases j
    · simp [show Fin.natAdd n (0 : Fin 2) = (Fin.last n).castSucc from Fin.ext rfl]
    · simp [show Fin.natAdd n (1 : Fin 2) = Fin.last (n + 1) from Fin.ext rfl]

/-- The label of a side without its node. -/
theorem snoc_comp_extendPerm {n : ℕ} (p : Fin n → ℕ × Fin r) (x : ℕ × Fin r)
    (σ : Equiv.Perm (Fin n)) :
    (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) ∘ extendPerm σ = Fin.snoc (p ∘ σ) x := by
  funext i
  cases i using Fin.lastCases <;> simp [extendPerm_last, extendPerm_castSucc]

/-- Exchanging the factors of a cross product of an even class. -/
theorem pullback_prodSwap_pairClass {X Y : Type 1} [TopologicalSpace X] [TopologicalSpace Y]
    {a : ComplexCohomology X} (ha : IsEvenClass a) (b : ComplexCohomology Y) :
    ComplexCohomology.pullback ContinuousMap.prodSwap (pairClass a b) =
      (pairClass b a : ComplexCohomology (Y × X)) := by
  simp only [pairClass, map_mul, ComplexCohomology.pullback, singularCohomologyRingMap_map]
  exact (ha.pullback _).commute _

/-- The push-forward of an even class is even, for integrals killing the odd classes. -/
theorem isEvenClass_of_isPushforward (H : IntersectionFacts M) {g n : ℕ} (h : 2 < 2 * g + n)
    {X : Type 1} [TopologicalSpace X] {f : C(X, M.space g n)}
    {I : ComplexCohomology X →ₗ[ℂ] ℂ} (hI : ∀ q, Odd q → ∀ x, IsPureDegree q x → I x = 0)
    {α : ComplexCohomology X} (hα : IsEvenClass α) {β : ComplexCohomology (M.space g n)}
    (hβ : IsPushforward f I (M.integral g n) α β) : IsEvenClass β := fun q hq => by
  refine H.eq_zero_of_integral_mul g n h _ fun y => ?_
  obtain ⟨s, hs⟩ := exists_sum_degreePart y
  rw [hs, Finset.mul_sum, map_sum]
  refine Finset.sum_eq_zero fun p _ => ?_
  have hp := isPureDegree_degreePart p y
  by_cases hqp : q + p = 2 * (3 * g + n - 3)
  · obtain ⟨t, ht⟩ := exists_sum_degreePart β
    have e : M.integral g n (β * degreePart (M.space g n) p y) =
        M.integral g n (degreePart (M.space g n) q β * degreePart (M.space g n) p y) := by
      conv_lhs => rw [ht, Finset.sum_mul, map_sum]
      refine Finset.sum_eq_single q (fun i _ hi => ?_) fun hqt => ?_
      · exact H.toIntegralFacts.eq_zero h ((isPureDegree_degreePart i β).mul hp) (by omega)
      · have h0 : degreePart (M.space g n) q β = 0 := by
          rw [ht, map_sum]
          refine Finset.sum_eq_zero fun i hi => ?_
          rw [(isPureDegree_degreePart i β).degreePart_eq, if_neg]
          rintro rfl
          exact hqt hi
        rw [h0, zero_mul, map_zero]
    rw [← e, hβ]
    obtain ⟨u, hu⟩ := exists_sum_degreePart α
    rw [hu, Finset.sum_mul, map_sum]
    refine Finset.sum_eq_zero fun i _ => ?_
    rcases Nat.even_or_odd i with hi | hi
    · refine hI (i + p) ?_ _ ((isPureDegree_degreePart i α).mul (hp.pullback f))
      exact hi.add_odd (Nat.odd_iff.2 (by have := Nat.odd_iff.1 hq; omega))
    · rw [hα i hi, zero_mul, map_zero]
  · exact H.toIntegralFacts.eq_zero h ((isPureDegree_degreePart q β).mul hp) hqp

namespace GluingCalculus

variable (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)

/-- The contraction at a node is natural and symmetric once the sums with at most `N` edges are
natural and even. -/
theorem isPairFamily_edgePair (N : ℕ)
    (hrel : ∀ a ≤ N, ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) p,
      ComplexCohomology.pullback (M.relabel (g := g) σ).hom (graphCoeff M E c a g n p) =
        graphCoeff M E c a g n (p ∘ σ))
    (heven : ∀ a ≤ N, ∀ g n, 2 < 2 * g + n → ∀ p, IsEvenClass (graphCoeff M E c a g n p))
    {g n : ℕ} (K : ℕ) {F : ℕ × Fin r → ℕ × Fin r → ℂ} (hF : ∀ x y, F x y = F y x)
    (p : Fin n → ℕ × Fin r) :
    IsPairFamily M (g := g)
      (fun g₁ n₁ g₂ n₂ _ e => edgePair M E c K F N p g₁ n₁ g₂ n₂ e) where
  sumCongr g₁ n₁ g₂ n₂ _ e h₁ h₂ σ₁ σ₂ := by
    rw [edgePair, edgePair, map_pairSum]
    refine pairSum_congr K F fun x y => ?_
    rw [map_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodMap_pairClass, hrel _ (by omega) _ _ h₁, hrel _ (by omega) _ _ h₂,
      snoc_comp_extendPerm, snoc_comp_extendPerm]
    rfl
  swap g₁ n₁ g₂ n₂ _ _ e h₁ h₂ := by
    rw [edgePair, edgePair, map_pairSum, ← pairSum_swap K F hF]
    refine pairSum_congr K F fun x y => ?_
    rw [map_sum, ← Equiv.sum_comp Fin.revPerm]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [pullback_prodSwap_pairClass (heven _ (by omega) _ _ h₁ _)]
    simp only [Fin.revPerm_apply, Fin.val_rev, Equiv.trans_apply, Equiv.sumComm_apply,
      Sum.swap_inl, Sum.swap_inr]
    rw [show N + 1 - ((a : ℕ) + 1) = N - a by omega, show N - (N - (a : ℕ)) = a by
      have := a.2; omega]

include C H hc in
/-- **Naturality and evenness.** -/
theorem relabel_and_isEvenClass_graphCoeff (hE : ∀ x y, E x y = E y x) : ∀ N g n,
    2 < 2 * g + n → ∀ p,
      (∀ σ : Equiv.Perm (Fin n), ComplexCohomology.pullback (M.relabel (g := g) σ).hom
        (graphCoeff M E c N g n p) = graphCoeff M E c N g n (p ∘ σ)) ∧
      IsEvenClass (graphCoeff M E c N g n p) := by
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g n h p
  rcases N with _ | N
  · simp only [graphCoeff_zero]
    exact ⟨fun σ => hc.relabel g n h σ p, hc.isEvenClass g n h p⟩
  · have hrel : ∀ a ≤ N, ∀ g n, 2 < 2 * g + n → ∀ (σ : Equiv.Perm (Fin n)) p,
        ComplexCohomology.pullback (M.relabel (g := g) σ).hom (graphCoeff M E c a g n p) =
          graphCoeff M E c a g n (p ∘ σ) := fun a ha g n h σ p =>
      (ih a (by omega) g n h p).1 σ
    have heven : ∀ a ≤ N, ∀ g n, 2 < 2 * g + n → ∀ p,
        IsEvenClass (graphCoeff M E c a g n p) := fun a ha g n h p => (ih a (by omega) g n h p).2
    refine ⟨fun σ => ?_, ?_⟩
    · rw [graphCoeff_succ, graphCoeff_succ, map_smul]
      refine congrArg _ ?_
      rw [boundaryPush, boundaryPush, map_smul, map_add, map_sum, map_sum]
      refine congrArg _ (congrArg₂ (· + ·) ?_ ?_)
      · have hY := isPairFamily_edgePair N hrel heven (g := g) (3 * g + n - 2) hE (p ∘ σ)
        let φ : Split g n → Split g n := fun s =>
          Split.ofLabel s.genus_eq ((splitLabel s).trans σ.symm) s.stable_fst s.stable_snd
        have hφ : Function.Bijective φ := by
          refine (Finite.injective_iff_bijective).1 fun s t hst => ?_
          have hlegs := congrArg Split.legs hst
          simp only [φ, Split.legs_ofLabel_trans, Split.ofLabel_splitLabel] at hlegs
          exact Split.ext (congrArg Split.genusFst hst :) (congrArg Split.genusSnd hst :)
            (Finset.map_injective _ hlegs)
        refine Fintype.sum_bijective φ hφ _ _ fun s => ?_
        rw [splitPush_eq_labelPush, C.pullback_relabel_labelPush H s.genus_eq _ s.stable_fst
          s.stable_snd]
        refine Eq.trans (congrArg _ ?_) (C.labelPush_eq_splitPush H hY s.genus_eq
          ((splitLabel s).trans σ.symm) s.stable_fst s.stable_snd)
        simp [edgePair]
      · refine Finset.sum_congr rfl fun z _ => ?_
        have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
        rw [C.pullback_relabel_loopPush H z.2 hs]
        refine congrArg _ ?_
        rw [edgeLoop, edgeLoop, map_pairSum]
        exact pairSum_congr _ _ fun x y => by rw [hrel N le_rfl _ _ hs, snoc_snoc_comp_sumCongr]
    · rw [graphCoeff_succ, boundaryPush]
      refine IsEvenClass.smul _ (IsEvenClass.smul _ (fun q hq => ?_))
      rw [map_add, map_sum, map_sum, Finset.sum_eq_zero, Finset.sum_eq_zero, add_zero]
      · intro z _
        have hs : 2 < 2 * (z.1 : ℕ) + (n + 2) := by have := z.2; omega
        refine isEvenClass_of_isPushforward H h (fun q hq x hx => H.toIntegralFacts.eq_zero hs hx
          (by rintro rfl; exact (Nat.not_odd_iff_even.2 (even_two_mul _)) hq)) ?_
          (C.isPushforward_loopPush z.2 hs _) q hq
        exact IsEvenClass.sum fun x _ => IsEvenClass.sum fun y _ =>
          (heven N le_rfl _ _ hs _).smul _
      · intro s _
        refine isEvenClass_of_isPushforward H h (C.pairIntegral_of_odd _ _ _ _ s.stable_fst
          s.stable_snd) ?_ (C.isPushforward_labelPush s.genus_eq (splitLabel s) s.stable_fst
          s.stable_snd _) q hq
        exact IsEvenClass.sum fun x _ => IsEvenClass.sum fun y _ => (IsEvenClass.sum fun a _ =>
          ((heven _ (by omega) _ _ s.stable_fst _).pullback _).mul
            ((heven _ (by omega) _ _ s.stable_snd _).pullback _)).smul _

include C H hc in
/-- The sums over graphs are natural in the labels. -/
theorem pullback_relabel_graphCoeff (hE : ∀ x y, E x y = E y x) (N : ℕ) {g n : ℕ}
    (h : 2 < 2 * g + n) (σ : Equiv.Perm (Fin n)) (p : Fin n → ℕ × Fin r) :
    ComplexCohomology.pullback (M.relabel (g := g) σ).hom (graphCoeff M E c N g n p) =
      graphCoeff M E c N g n (p ∘ σ) :=
  (C.relabel_and_isEvenClass_graphCoeff H hc hE N g n h p).1 σ

include C H hc in
/-- The sums over graphs have even degrees. -/
theorem isEvenClass_graphCoeff (hE : ∀ x y, E x y = E y x) (N : ℕ) {g n : ℕ}
    (h : 2 < 2 * g + n) (p : Fin n → ℕ × Fin r) : IsEvenClass (graphCoeff M E c N g n p) :=
  (C.relabel_and_isEvenClass_graphCoeff H hc hE N g n h p).2

end GluingCalculus

end StableMappingClass.Recon
