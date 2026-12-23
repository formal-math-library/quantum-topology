/-
Sums over graphs of sums over graphs.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Comparison
import Mathlib.Algebra.Polynomial.BigOperators
import Mathlib.Algebra.Polynomial.Derivative

/-!
# Sums over graphs whose vertices are sums over graphs

If the class of every vertex is itself a sum over graphs with the edge numbers `B`, the sum over
graphs with the edge numbers `A` is a sum over finer graphs with both sorts of edges.  With all
numbers of `A`-edges taken together every edge carries `A + B`.

Route: the number of a colouring with `N` edges of the first sort is the coefficient of `t^N` in
`∏ (B + tA)`; its derivative chooses one such edge, and cutting there gives the recursion.

## Main definitions

* `StableMappingClass.Recon.mixedWeight`, `mixedTerm`: colourings with `N` edges of the first sort.

## Main results

* `graphCoeff_eq_mixedSum`: sums over graphs of sums over graphs.
* `sum_graphCoeff_eq_sum_graphCoeff_add`: with all numbers of edges, the edge numbers add.
-/

open AlgebraicTopology ModuliIntersectionData StableMappingClass.Moduli Finset

noncomputable section

namespace StableMappingClass.Recon

section Weights

variable {C : Type} {g n : ℕ} (A B : C → C → ℂ) (Γ : StableGraph g n) (f : Γ.Slot → C)

/-- The factor `B + tA` of an edge. -/
def edgeFactor (e : Fin Γ.numEdges) : Polynomial ℂ :=
  Polynomial.C (B (f (.inr (e, false))) (f (.inr (e, true)))) +
    Polynomial.X * Polynomial.C (A (f (.inr (e, false))) (f (.inr (e, true))))

/-- The number of a colouring with `N` edges of the first sort. -/
def mixedWeight (N : ℕ) : ℂ := (∏ e, edgeFactor A B Γ f e).coeff N

/-- The number of a colouring with a chosen edge of the first sort and `N` others. -/
def markedWeight (e : Fin Γ.numEdges) (N : ℕ) : ℂ :=
  A (f (.inr (e, false))) (f (.inr (e, true))) *
    (∏ j ∈ univ.erase e, edgeFactor A B Γ f j).coeff N

/-- Without edges of the first sort the numbers are those of the second. -/
theorem mixedWeight_zero : mixedWeight A B Γ f 0 = colouredWeight B Γ f := by
  simp [mixedWeight, Polynomial.coeff_zero_prod, edgeFactor, colouredWeight]

/-- Choosing one edge of the first sort. -/
theorem sum_markedWeight (N : ℕ) :
    ∑ e, markedWeight A B Γ f e N = ((N : ℂ) + 1) * mixedWeight A B Γ f (N + 1) := by
  rw [mixedWeight, mul_comm, ← Polynomial.coeff_derivative, Polynomial.derivative_prod_finset,
    Polynomial.finsetSum_coeff]
  refine Finset.sum_congr rfl fun e _ => ?_
  rw [markedWeight, show Polynomial.derivative (edgeFactor A B Γ f e) =
      Polynomial.C (A (f (.inr (e, false))) (f (.inr (e, true)))) by simp [edgeFactor],
    Polynomial.coeff_mul_C, mul_comm]

/-- All numbers of edges of the first sort together. -/
theorem sum_mixedWeight {K : ℕ} (hK : Γ.numEdges < K) :
    ∑ N ∈ range K, mixedWeight A B Γ f N = colouredWeight (fun x y => A x y + B x y) Γ f := by
  have hdeg : (∏ e, edgeFactor A B Γ f e).natDegree < K := by
    refine lt_of_le_of_lt ((Polynomial.natDegree_prod_le _ _).trans ?_) hK
    refine (Finset.sum_le_card_nsmul _ _ 1 fun e _ => ?_).trans (by simp)
    refine (Polynomial.natDegree_add_le _ _).trans (max_le (by simp) ?_)
    exact Polynomial.natDegree_mul_le.trans (by simp)
  have h := Polynomial.eval_eq_sum_range' hdeg (1 : ℂ)
  simp only [one_pow, mul_one] at h
  simp only [mixedWeight, ← h]
  simp [Polynomial.eval_prod, edgeFactor, colouredWeight, add_comm]

variable {e : Fin Γ.numEdges}

/-- The product over the other edges. -/
theorem prod_erase_edgeFactor :
    ∏ j ∈ univ.erase e, edgeFactor A B Γ f j =
      ∏ j, Function.update (edgeFactor A B Γ f) e 1 j := by
  refine (Finset.prod_congr rfl fun j hj => ?_).trans
    (Finset.prod_erase univ (Function.update_self e (1 : Polynomial ℂ) (edgeFactor A B Γ f)))
  rw [Function.update_of_ne (Finset.ne_of_mem_erase hj)]

/-- The number at a separating edge. -/
theorem markedWeight_sepCut {s : Split g n} {L : StableGraph s.genusFst (s.legs.card + 1)}
    {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)} (d : Cut.SepCut Γ e s L R) (N : ℕ) :
    markedWeight A B Γ f e N = A (f (.inr (e, false))) (f (.inr (e, true))) *
      ∑ a ∈ antidiagonal N,
        mixedWeight A B L (f ∘ d.fst.slot) a.1 * mixedWeight A B R (f ∘ d.snd.slot) a.2 := by
  rw [markedWeight]
  refine congrArg (_ * ·) ?_
  simp only [mixedWeight]
  rw [← Polynomial.coeff_mul]
  refine congrArg (Polynomial.coeff · N) ?_
  rw [prod_erase_edgeFactor,
    ← d.bijective_edge.prod_comp, Fintype.prod_sum_type, Fintype.prod_sum_type]
  have hne : ∀ i, Sum.elim d.fst.edge d.snd.edge i ≠ e := fun i h =>
    Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl i) (a₂ := .inr ()) h)
  simp only [Sum.elim_inl, Sum.elim_inr, Function.update_self, Finset.prod_const_one, mul_one]
  refine congrArg₂ (· * ·) (Finset.prod_congr rfl fun a _ => ?_)
    (Finset.prod_congr rfl fun a _ => ?_)
  · rw [Function.update_of_ne (show d.fst.edge a ≠ e from hne (.inl a))]
    rfl
  · rw [Function.update_of_ne (show d.snd.edge a ≠ e from hne (.inr a))]
    rfl

/-- The number at a non-separating edge. -/
theorem markedWeight_loopCut {x : {g' : Fin g // (g' : ℕ) + 1 = g}}
    {L : StableGraph (x.1 : ℕ) (n + 2)} (d : Cut.LoopCut Γ e x L) (N : ℕ) :
    markedWeight A B Γ f e N = A (f (.inr (e, false))) (f (.inr (e, true))) *
      mixedWeight A B L (f ∘ d.part.slot) N := by
  rw [markedWeight]
  refine congrArg (_ * ·) (congrArg (Polynomial.coeff · N) ?_)
  rw [prod_erase_edgeFactor,
    ← d.bijective_edge.prod_comp, Fintype.prod_sum_type]
  simp only [Sum.elim_inl, Sum.elim_inr, Function.update_self, Finset.prod_const_one, mul_one]
  refine Finset.prod_congr rfl fun a _ => ?_
  rw [Function.update_of_ne (show d.part.edge a ≠ e from fun h =>
    Sum.inl_ne_inr (d.bijective_edge.1 (a₁ := .inl a) (a₂ := .inr ()) h))]
  rfl

end Weights

variable {M : ModuliIntersectionData.{1}} {C : Type} {g n : ℕ}
  (Φ : ∀ g m, (Fin m → C) → ComplexCohomology (M.space g m)) (A B : C → C → ℂ)
  (Γ : StableGraph g n)

/-- The sum over the colourings with `N` edges of the first sort. -/
def mixedTerm (S : Finset C) (p : Fin n → C) (N : ℕ) :
    ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) :=
  ∑ f ∈ colourings Γ S p, mixedWeight A B Γ f N • colouredClass Φ Γ f

/-- The sum over the colourings with a chosen edge of the first sort and `N` others. -/
def markedTerm (S : Finset C) (p : Fin n → C) (e : Fin Γ.numEdges) (N : ℕ) :
    ComplexCohomology (∀ w, M.space (Γ.genus w) (Γ.valence w)) :=
  ∑ f ∈ colourings Γ S p, markedWeight A B Γ f e N • colouredClass Φ Γ f

variable {Φ} in
/-- The mixed terms are even. -/
theorem isEvenClass_mixedTerm (hΦ : IsColouredFamily Φ) (S : Finset C) (p : Fin n → C) (N : ℕ) :
    IsEvenClass (mixedTerm Φ A B Γ S p N) :=
  IsEvenClass.sum fun f _ => (isEvenClass_colouredClass Γ hΦ f).smul _

/-- All choices of one edge of the first sort. -/
theorem sum_markedTerm (S : Finset C) (p : Fin n → C) (N : ℕ) :
    ∑ e, markedTerm Φ A B Γ S p e N = ((N : ℂ) + 1) • mixedTerm Φ A B Γ S p (N + 1) := by
  simp only [markedTerm, mixedTerm, Finset.smul_sum, smul_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun f _ => by rw [← Finset.sum_smul, sum_markedWeight]

variable {A B Γ} {e : Fin Γ.numEdges}

section Separating

variable {s : Split g n} {L : StableGraph s.genusFst (s.legs.card + 1)}
  {R : StableGraph s.genusSnd (s.legsᶜ.card + 1)} (d : Cut.SepCut Γ e s L R)
  (cut : C((∀ w, M.space (Γ.genus w) (Γ.valence w)),
    (∀ w, M.space (L.genus w) (L.valence w)) × (∀ w, M.space (R.genus w) (R.valence w))))
  (hfst : ∀ x v, (cut x).1 v = Cut.Part.vertexMap M d.isFull_fst v (x (d.fst.vertex v)))
  (hsnd : ∀ x v, (cut x).2 v = Cut.Part.vertexMap M d.isFull_snd v (x (d.snd.vertex v)))

variable {Φ} in
include hfst hsnd in
/-- The marked term at a separating edge. -/
theorem markedTerm_sepCut (hΦ : IsColouredFamily Φ) (S : Finset C) (p : Fin n → C) (N : ℕ) :
    markedTerm Φ A B Γ S p e N = ∑ a ∈ antidiagonal N, ∑ x ∈ S, ∑ y ∈ S, A x y •
      ComplexCohomology.pullback cut (pairClass
        (mixedTerm Φ A B L S (Fin.snoc (fun i => p (s.label (.inl i))) x) a.1)
        (mixedTerm Φ A B R S (Fin.snoc (fun i => p (s.label (.inr i))) y) a.2)) := by
  simp only [markedTerm, markedWeight_sepCut A B Γ _ d N, Finset.mul_sum, Finset.sum_smul]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun a _ =>
    sum_colourings_sepCut d cut hfst hsnd hΦ S p A _ _ fun f => rfl

end Separating

section NonSeparating

variable {x : {g' : Fin g // (g' : ℕ) + 1 = g}} {L : StableGraph (x.1 : ℕ) (n + 2)}
  (d : Cut.LoopCut Γ e x L)
  (cut : C((∀ w, M.space (Γ.genus w) (Γ.valence w)), (∀ w, M.space (L.genus w) (L.valence w))))
  (hcut : ∀ y v, cut y v = Cut.Part.vertexMap M d.isFull v (y (d.part.vertex v)))

variable {Φ} in
include hcut in
/-- The marked term at a non-separating edge. -/
theorem markedTerm_loopCut (hΦ : IsColouredFamily Φ) (S : Finset C) (p : Fin n → C) (N : ℕ) :
    markedTerm Φ A B Γ S p e N = ∑ a ∈ S, ∑ b ∈ S, A a b • ComplexCohomology.pullback cut
      (mixedTerm Φ A B L S (Fin.snoc (Fin.snoc p a : Fin (n + 1) → C) b) N) :=
  sum_colourings_loopCut d cut hcut hΦ S p A _ fun f => markedWeight_loopCut A B Γ f d N

end NonSeparating

section Composition

variable {r : ℕ} {c c' : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)}
  {A B : ℕ × Fin r → ℕ × Fin r → ℂ}
  (H : IntersectionFacts M) (G : GraphGlueFacts M) (hc : IsColouredFamily c)
  (hvan : ∀ g m, 2 < 2 * g + m → ∀ (q : Fin m → ℕ × Fin r) a,
    3 * g + m - 2 ≤ (q a).1 → c g m q = 0)
  (hc' : ∀ g n, 2 < 2 * g + n → ∀ p,
    c' g n p = ∑ K ∈ range (3 * g + n - 2), graphCoeff M B c K g n p)

include H G hc hvan hc' in
/-- **Sums over graphs of sums over graphs**: the sum with `N` edges of the first sort is the sum
over the finer graphs of their mixed terms. -/
theorem graphCoeff_eq_mixedSum : ∀ (N g n : ℕ), 2 < 2 * g + n → ∀ (S : Finset (ℕ × Fin r)),
    nodeIndex g n r ⊆ S → ∀ (p : Fin n → ℕ × Fin r)
    (β : StableGraph g n → ComplexCohomology (M.space g n)),
    (∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.integral g n) (mixedTerm c A B Γ S p N) (β Γ)) →
    graphCoeff M A c' N g n p = ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ := by
  classical
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
    intro g n h S hS p β hβ
    rcases N with _ | N
    · rw [graphCoeff_zero, hc' g n h,
        ← Finset.sum_fiberwise_of_maps_to (g := fun Γ : StableGraph g n => Γ.numEdges)
          (t := range (3 * g + n - 2))]
      · refine Finset.sum_congr rfl fun K _ =>
          graphCoeff_eq_sum H G hc hvan B K g n h S hS p β fun Γ _ => ?_
        simpa only [mixedTerm, mixedWeight_zero, colouredTerm] using hβ Γ
      · intro Γ _
        have := Γ.bounds
        exact mem_range.2 (by omega)
    set S₀ := nodeIndex g n r
    choose bs hbs using fun (a g' n' : ℕ) (L : StableGraph g' n') (q : Fin n' → ℕ × Fin r) =>
      G.exists_isPushforward g' n' L (mixedTerm c A B L S₀ q a)
    have hsum : ∀ g' n' (a : ℕ), a ≤ N → 2 < 2 * g' + n' → 3 * g' + n' ≤ 3 * g + n →
        ∀ q : Fin n' → ℕ × Fin r, graphCoeff M A c' a g' n' q =
          ∑ L : StableGraph g' n', (L.weight : ℂ) • bs a g' n' L q :=
      fun g' n' a ha h' hd q => ih a (by omega) g' n' h' S₀ (nodeIndex_subset hd) q _
        fun L => hbs a g' n' L q
    choose γ hγ using fun (Γ : StableGraph g n) (e : Fin Γ.numEdges) =>
      G.exists_isPushforward g n Γ (markedTerm c A B Γ S₀ p e N)
    have hβγ : ∀ Γ, ∑ e, γ Γ e = ((N : ℂ) + 1) • β Γ := fun Γ => by
      have h1 := IsPushforward.sum (s := univ) fun e _ => hγ Γ e
      rw [sum_markedTerm] at h1
      refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h) h1 (IsPushforward.smul _ ?_)
      have h2 := hβ Γ
      rw [mixedTerm, sum_colourings_eq_of_subset c Γ hS p fun w q a hqa => hvan _ _
        (Γ.two_lt_valence w) q a (by
          have := three_mul_genus_add_valence_le Γ w
          simp only [S₀, nodeIndex, mem_product, mem_range, mem_univ, and_true, not_lt] at hqa
          omega)] at h2
      exact h2
    let K : ∀ s : Split g n, StableGraph s.genusFst (s.legs.card + 1) →
        StableGraph s.genusSnd (s.legsᶜ.card + 1) → ComplexCohomology (M.space g n) := fun s L R =>
      ∑ a ∈ antidiagonal N, ∑ x ∈ S₀, ∑ y ∈ S₀, A x y • splitPush M s (pairClass
        (bs a.1 _ _ L (Fin.snoc (fun i => p (s.label (.inl i))) x))
        (bs a.2 _ _ R (Fin.snoc (fun i => p (s.label (.inr i))) y)))
    let K' : ∀ z : {g' : Fin g // (g' : ℕ) + 1 = g}, StableGraph (z.1 : ℕ) (n + 2) →
        ComplexCohomology (M.space g n) := fun z L =>
      ∑ x ∈ S₀, ∑ y ∈ S₀, A x y • loopPush M z.2
        (bs N _ _ L (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y))
    have hcut := Cut.sum_weight_smul_sum_edges γ K K'
      (fun Γ e s L R d => by
        obtain ⟨cut, hfst, hsnd, hpush⟩ := G.sep g n Γ e s L R d
        have hb := hγ Γ e
        rw [markedTerm_sepCut d cut hfst hsnd hc] at hb
        refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h) hb
          (IsPushforward.sum fun a _ => IsPushforward.sum fun x _ => IsPushforward.sum fun y _ =>
            IsPushforward.smul _ ?_)
        exact hpush _ _ _ _ (isEvenClass_mixedTerm A B L hc _ _ _)
          (isEvenClass_mixedTerm A B R hc _ _ _) (hbs _ _ _ L _) (hbs _ _ _ R _))
      (fun Γ e z L d => by
        obtain ⟨cut, hcomp, hpush⟩ := G.loop g n Γ e z L d
        have hb := hγ Γ e
        rw [markedTerm_loopCut d cut hcomp hc] at hb
        refine IsPushforward.unique (H.eq_zero_of_integral_mul g n h) hb
          (IsPushforward.sum fun x _ => IsPushforward.sum fun y _ => IsPushforward.smul _ ?_)
        exact hpush _ _ (isEvenClass_mixedTerm A B L hc _ _ _) (hbs _ _ _ L _))
    have hsplit : ∀ s : Split g n, ∑ L, ∑ R, ((L.weight : ℂ) * R.weight) • K s L R =
        splitPush M s (∑ a : Fin (N + 1), ∑ x ∈ S₀, ∑ y ∈ S₀, A x y • pairClass
          (graphCoeff M A c' (a : ℕ) s.genusFst (s.legs.card + 1)
            (Fin.snoc (fun i => p (s.label (.inl i))) x))
          (graphCoeff M A c' (N - a) s.genusSnd (s.legsᶜ.card + 1)
            (Fin.snoc (fun i => p (s.label (.inr i))) y))) := by
      intro s
      have hdim := s.genus_eq
      have hcard := s.card_add_card_compl
      have hf := s.stable_fst
      have hs' := s.stable_snd
      simp only [hsum _ _ _ (Nat.le_of_lt_succ (Fin.isLt _)) hf (by omega),
        hsum _ _ _ (Nat.sub_le N _) hs' (by omega), pairClass_sum_smul, map_sum, map_smul, K,
        Finset.smul_sum, smul_smul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        Finset.sum_range]
      symm
      rw [Finset.sum_congr rfl fun a _ =>
        (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      rw [Finset.sum_congr rfl fun a _ =>
        (Finset.sum_congr rfl fun x _ => Finset.sum_comm).trans Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun R _ => ?_
      simp only [mul_comm (A _ _)]
    have hloop : ∀ z : {g' : Fin g // (g' : ℕ) + 1 = g}, ∑ L, (L.weight : ℂ) • K' z L =
        loopPush M z.2 (∑ x ∈ S₀, ∑ y ∈ S₀, A x y • graphCoeff M A c' N (z.1 : ℕ) (n + 2)
          (Fin.snoc (Fin.snoc p x : Fin (n + 1) → ℕ × Fin r) y)) := by
      intro z
      have := z.2
      simp only [hsum _ _ N le_rfl (show 2 < 2 * (z.1 : ℕ) + (n + 2) by omega) (by omega),
        map_sum, map_smul, K', Finset.smul_sum, smul_smul]
      symm
      rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
      refine Finset.sum_congr rfl fun L _ => ?_
      simp only [mul_comm (A _ _)]
    have hleft : ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • ∑ e, γ Γ e =
        ((N : ℂ) + 1) • ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • β Γ := by
      simp only [hβγ, Finset.smul_sum, smul_comm ((N : ℂ) + 1)]
    rw [hleft] at hcut
    rw [graphCoeff, boundaryPush,
      inv_smul_eq_iff₀ (by exact_mod_cast Nat.succ_ne_zero N : ((N : ℂ) + 1) ≠ 0), smul_add, hcut]
    simp only [hsplit, hloop, pairClass]
    rfl

include H G hc hvan hc' in
/-- **The edge numbers add**, with all numbers of edges taken together. -/
theorem sum_graphCoeff_eq_sum_graphCoeff_add {g n : ℕ} (h : 2 < 2 * g + n)
    (p : Fin n → ℕ × Fin r) :
    ∑ N ∈ range (3 * g + n - 2), graphCoeff M A c' N g n p =
      ∑ K ∈ range (3 * g + n - 2), graphCoeff M (fun x y => A x y + B x y) c K g n p := by
  classical
  choose β hβ using fun (N : ℕ) (Γ : StableGraph g n) =>
    G.exists_isPushforward g n Γ (mixedTerm c A B Γ (nodeIndex g n r) p N)
  have htot : ∀ Γ : StableGraph g n, IsPushforward (M.glueGraph Γ)
      (M.productIntegral Γ.genus Γ.valence) (M.integral g n)
      (colouredTerm c (fun x y => A x y + B x y) Γ (nodeIndex g n r) p)
      (∑ N ∈ range (3 * g + n - 2), β N Γ) := fun Γ => by
    have h1 := IsPushforward.sum (s := range (3 * g + n - 2)) fun N _ => hβ N Γ
    have hlt : Γ.numEdges < 3 * g + n - 2 := by
      have := Γ.bounds
      omega
    simp only [mixedTerm] at h1
    rw [Finset.sum_comm] at h1
    simpa only [colouredTerm, ← Finset.sum_smul, sum_mixedWeight A B Γ _ hlt] using h1
  calc _ = ∑ Γ : StableGraph g n, (Γ.weight : ℂ) • ∑ N ∈ range (3 * g + n - 2), β N Γ := by
        simp only [Finset.smul_sum]
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun N _ => graphCoeff_eq_mixedSum H G hc hvan hc' N g n h _
          Finset.Subset.rfl p _ (hβ N)
    _ = _ := by
        rw [← Finset.sum_fiberwise_of_maps_to (g := fun Γ : StableGraph g n => Γ.numEdges)
          (t := range (3 * g + n - 2))]
        · exact Finset.sum_congr rfl fun K _ => (graphCoeff_eq_sum H G hc hvan _ K g n h _
            Finset.Subset.rfl p _ fun Γ _ => htot Γ).symm
        · intro Γ _
          have := Γ.bounds
          exact mem_range.2 (by omega)

end Composition

end StableMappingClass.Recon
