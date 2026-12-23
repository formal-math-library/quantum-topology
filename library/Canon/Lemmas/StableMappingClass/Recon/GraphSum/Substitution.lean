/-
Substituting vectors of series at the points of the vertices.
-/
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Shift
import Canon.Lemmas.StableMappingClass.Recon.GraphSum.Comparison
import Canon.Lemmas.StableMappingClass.Recon.Semisimple.GluingLaws

/-!
# Substituting series at the points of the vertices

If the classes of the vertices are those of a second family with a triangular matrix substituted
at every point, the sums over graphs are those of the second family, the matrix substituted at the
legs and at both ends of every edge.

Route: induction along the recursion on the edges.

## Main definitions

* `StableMappingClass.Recon.substMatrix T E`: `E` with `T` substituted at both ends.

## Main results

* `GluingCalculus.graphCoeff_subst`: the substitution.
-/

open DirectSum AlgebraicTopology Finset ModuliIntersectionData StableMappingClass.Moduli

noncomputable section

namespace StableMappingClass.Recon

variable {r : ℕ} (T E : ℕ × Fin r → ℕ × Fin r → ℂ)

/-- The edge numbers with a triangular matrix substituted at both ends. -/
def substMatrix (x' y' : ℕ × Fin r) : ℂ :=
  ∑ x ∈ range (x'.1 + 1) ×ˢ univ, ∑ y ∈ range (y'.1 + 1) ×ˢ univ, E x y * (T x x' * T y y')

/-- Substitution keeps symmetry. -/
theorem substMatrix_symm (hE : ∀ x y, E x y = E y x) (x' y' : ℕ × Fin r) :
    substMatrix T E x' y' = substMatrix T E y' x' := by
  rw [substMatrix, substMatrix, Finset.sum_comm]
  exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by
    rw [hE x y, mul_comm (T x x')]

variable {T}

/-- A contraction of substituted terms. -/
theorem pairSum_subst (hT : ∀ x x', x'.1 < x.1 → T x x' = 0) {A : Type*} [AddCommGroup A]
    [Module ℂ A] (K : ℕ) (φ : ℕ × Fin r → ℕ × Fin r → A) :
    pairSum K E (fun x y => ∑ x' ∈ range K ×ˢ univ, ∑ y' ∈ range K ×ˢ univ,
        (T x x' * T y y') • φ x' y') =
      pairSum K (substMatrix T E) φ := by
  simp only [pairSum, Finset.smul_sum, smul_smul]
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun x' hx' => ?_
  rw [Finset.sum_congr rfl fun x _ => Finset.sum_comm, Finset.sum_comm]
  refine Finset.sum_congr rfl fun y' hy' => ?_
  simp only [mem_product, mem_range, mem_univ, and_true] at hx' hy'
  simp only [← Finset.sum_smul]
  refine congrArg (· • _) ?_
  have hsub : ∀ {z : ℕ}, z < K →
      Finset.range (z + 1) ×ˢ (univ : Finset (Fin r)) ⊆ Finset.range K ×ˢ univ := fun hz =>
    Finset.product_subset_product_left (Finset.range_subset_range.2 hz)
  have hout : ∀ {x z : ℕ × Fin r},
      x ∉ Finset.range (z.1 + 1) ×ˢ (univ : Finset (Fin r)) → T x z = 0 := fun {x z} hx =>
    hT x z (by simpa [Nat.lt_succ_iff] using hx)
  rw [substMatrix, ← Finset.sum_subset (hsub hx') fun x _ hx =>
    Finset.sum_eq_zero fun y _ => by rw [hout hx, zero_mul, mul_zero]]
  refine Finset.sum_congr rfl fun x _ => (Finset.sum_subset (hsub hy') fun y _ hy => ?_).symm
  rw [hout hy, mul_zero, mul_zero]

/-- Sums over functions on labels shared between two sides. -/
theorem sum_piFinset_labels {α A : Type*} [AddCommMonoid A] {n₁ n₂ n : ℕ}
    (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n) (I : Finset α) (φ : (Fin n → α) → A) :
    ∑ q ∈ Fintype.piFinset (fun _ => I), φ q =
      ∑ qL ∈ Fintype.piFinset (fun _ : Fin n₁ => I),
        ∑ qR ∈ Fintype.piFinset (fun _ : Fin n₂ => I), φ (Sum.elim qL qR ∘ e.symm) := by
  rw [← Finset.sum_product']
  refine Finset.sum_bij' (fun q _ => (fun i => q (e (.inl i)), fun i => q (e (.inr i))))
    (fun qs _ => Sum.elim qs.1 qs.2 ∘ e.symm) ?_ ?_ ?_ ?_ ?_
  · intro q hq
    rw [Fintype.mem_piFinset] at hq
    exact Finset.mem_product.2 ⟨Fintype.mem_piFinset.2 fun i => hq _,
      Fintype.mem_piFinset.2 fun i => hq _⟩
  · intro qs hqs
    rw [Finset.mem_product, Fintype.mem_piFinset, Fintype.mem_piFinset] at hqs
    refine Fintype.mem_piFinset.2 fun i => ?_
    obtain ⟨j | j, rfl⟩ := e.surjective i
    · simpa using hqs.1 j
    · simpa using hqs.2 j
  · intro q _
    funext i
    obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp
  · intro qs _
    simp
  · intro q _
    refine congrArg φ (funext fun i => ?_)
    obtain ⟨j | j, rfl⟩ := e.surjective i <;> simp

variable {M : ModuliIntersectionData.{1}}
  {c c' : ∀ g n, (Fin n → ℕ × Fin r) → ComplexCohomology (M.space g n)} {E}

namespace GluingCalculus

variable (C : GluingCalculus M) (H : IntersectionFacts M) (hc : IsVertexClass c)

include C H hc

/-- The substituted sum with a larger bound. -/
theorem sum_subst_eq_of_le (hE : ∀ x y, E x y = E y x) (N : ℕ) {g n K : ℕ}
    (h : 2 < 2 * g + n) (hK : 3 * g + n - 2 ≤ K) (u : (Fin n → ℕ × Fin r) → ℂ) :
    ∑ q ∈ Fintype.piFinset (fun _ : Fin n => range K ×ˢ (univ : Finset (Fin r))),
        u q • graphCoeff M E c N g n q =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin n => nodeIndex g n r),
        u q • graphCoeff M E c N g n q := by
  refine (Finset.sum_subset (Fintype.piFinset_subset _ _ fun _ =>
    Finset.product_subset_product_left (Finset.range_subset_range.2 hK)) fun q _ hq => ?_).symm
  obtain ⟨a, ha⟩ : ∃ a, q a ∉ nodeIndex g n r := by
    by_contra hall
    push Not at hall
    exact hq (Fintype.mem_piFinset.2 hall)
  rw [C.graphCoeff_eq_zero_of_le H hc hE N h a q
    (by simpa [nodeIndex] using ha), smul_zero]

/-- **Substitution at the points of the vertices.** -/
theorem graphCoeff_subst (hE : ∀ x y, E x y = E y x) (hT : ∀ x x', x'.1 < x.1 → T x x' = 0)
    (hc' : ∀ g n, 2 < 2 * g + n → ∀ p, c' g n p =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin n => nodeIndex g n r),
        (∏ a, T (p a) (q a)) • c g n q) :
    ∀ N g n, 2 < 2 * g + n → ∀ K, 3 * g + n - 2 ≤ K → ∀ p, graphCoeff M E c' N g n p =
      ∑ q ∈ Fintype.piFinset (fun _ : Fin n => range K ×ˢ (univ : Finset (Fin r))),
        (∏ a, T (p a) (q a)) • graphCoeff M (substMatrix T E) c N g n q := by
  classical
  have hE' := substMatrix_symm T E hE
  intro N
  induction N using Nat.strong_induction_on with
  | _ N ih =>
  intro g n h K hK p
  rw [C.sum_subst_eq_of_le H hc hE' N h hK fun q => ∏ a, T (p a) (q a)]
  rcases N with _ | N
  · simp only [graphCoeff_zero]
    exact hc' g n h p
  set K₀ := 3 * g + n - 2
  have hpair : ∀ g₁ n₁ g₂ n₂ (e : Fin n₁ ⊕ Fin n₂ ≃ Fin n),
      2 < 2 * g₁ + (n₁ + 1) → 2 < 2 * g₂ + (n₂ + 1) → 3 * g₁ + (n₁ + 1) - 2 ≤ K₀ →
      3 * g₂ + (n₂ + 1) - 2 ≤ K₀ →
      edgePair M E c' K₀ E N p g₁ n₁ g₂ n₂ e =
        ∑ q ∈ Fintype.piFinset (fun _ : Fin n => range K₀ ×ˢ (univ : Finset (Fin r))),
          (∏ a, T (p a) (q a)) •
            edgePair M (substMatrix T E) c K₀ (substMatrix T E) N q g₁ n₁ g₂ n₂ e := by
    intro g₁ n₁ g₂ n₂ e h₁ h₂ hK₁ hK₂
    let Z : ∀ g m, ℕ → (Fin m → ℕ × Fin r) → ComplexCohomology (M.space g m) := fun g m a q =>
      graphCoeff M (substMatrix T E) c a g m q
    let Q : Fin (N + 1) → (Fin n₁ → ℕ × Fin r) → (Fin n₂ → ℕ × Fin r) →
        ℕ × Fin r → ℕ × Fin r →
          ComplexCohomology (M.space g₁ (n₁ + 1) × M.space g₂ (n₂ + 1)) := fun a qL qR x' y' =>
      pairClass (Z g₁ (n₁ + 1) a (Fin.snoc qL x')) (Z g₂ (n₂ + 1) (N - a) (Fin.snoc qR y'))
    let u : (Fin n₁ → ℕ × Fin r) → (Fin n₂ → ℕ × Fin r) → ℂ := fun qL qR =>
      (∏ i, T (p (e (.inl i))) (qL i)) * ∏ i, T (p (e (.inr i))) (qR i)
    calc _ = pairSum K₀ E fun x y => ∑ a : Fin (N + 1),
          ∑ qL ∈ Fintype.piFinset (fun _ : Fin n₁ => range K₀ ×ˢ (univ : Finset (Fin r))),
            ∑ qR ∈ Fintype.piFinset (fun _ : Fin n₂ => range K₀ ×ˢ (univ : Finset (Fin r))),
              u qL qR • ∑ x' ∈ range K₀ ×ˢ univ, ∑ y' ∈ range K₀ ×ˢ univ,
                (T x x' * T y y') • Q a qL qR x' y' := by
          refine pairSum_congr _ _ fun x y => Finset.sum_congr rfl fun a _ => ?_
          rw [ih a (by omega) g₁ _ h₁ K₀ hK₁, ih (N - a) (by omega) g₂ _ h₂ K₀ hK₂,
            pairClass_sum_smul, sum_piFinset_snoc]
          refine Finset.sum_congr rfl fun qL _ => ?_
          simp only [sum_piFinset_snoc, Finset.smul_sum]
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun qR _ => ?_
          refine Finset.sum_congr rfl fun x' _ => Finset.sum_congr rfl fun y' _ => ?_
          simp only [Fin.prod_univ_castSucc, Fin.snoc_castSucc, Fin.snoc_last, smul_smul, u, Q, Z]
          congr 1
          ring
      _ = ∑ qL ∈ Fintype.piFinset (fun _ : Fin n₁ => range K₀ ×ˢ (univ : Finset (Fin r))),
            ∑ qR ∈ Fintype.piFinset (fun _ : Fin n₂ => range K₀ ×ˢ (univ : Finset (Fin r))),
              u qL qR • pairSum K₀ (substMatrix T E) fun x' y' => ∑ a, Q a qL qR x' y' := by
          rw [pairSum_sum, Finset.sum_congr rfl fun a _ => pairSum_sum _ _ _ _, Finset.sum_comm]
          refine Finset.sum_congr rfl fun qL _ => ?_
          rw [Finset.sum_congr rfl fun a _ => pairSum_sum _ _ _ _, Finset.sum_comm]
          refine Finset.sum_congr rfl fun qR _ => ?_
          rw [pairSum_sum, Finset.smul_sum]
          exact Finset.sum_congr rfl fun a _ => by rw [pairSum_smul, pairSum_subst E hT]
      _ = _ := by
          rw [sum_piFinset_labels e]
          refine Finset.sum_congr rfl fun qL _ => Finset.sum_congr rfl fun qR _ => ?_
          refine congrArg₂ (· • ·) ?_ ?_
          · rw [← e.prod_comp, Fintype.prod_sum_type]
            simp [u]
          · simp [edgePair, Q, Z]
  have hloop : ∀ g', 2 < 2 * g' + (n + 2) → 3 * g' + (n + 2) - 2 ≤ K₀ →
      edgeLoop M E c' K₀ E N p g' =
        ∑ q ∈ Fintype.piFinset (fun _ : Fin n => range K₀ ×ˢ (univ : Finset (Fin r))),
          (∏ a, T (p a) (q a)) •
            edgeLoop M (substMatrix T E) c K₀ (substMatrix T E) N q g' := by
    intro g' hs hK'
    calc _ = pairSum K₀ E fun x y =>
          ∑ q ∈ Fintype.piFinset (fun _ : Fin n => range K₀ ×ˢ (univ : Finset (Fin r))),
            (∏ a, T (p a) (q a)) • ∑ x' ∈ range K₀ ×ˢ univ, ∑ y' ∈ range K₀ ×ˢ univ,
              (T x x' * T y y') • graphCoeff M (substMatrix T E) c N g' (n + 2)
                (Fin.snoc (Fin.snoc q x' : Fin (n + 1) → ℕ × Fin r) y') := by
          refine pairSum_congr _ _ fun x y => ?_
          rw [ih N (by omega) g' _ hs K₀ hK', sum_piFinset_snoc, sum_piFinset_snoc]
          simp only [Finset.smul_sum, smul_smul, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
            Fin.snoc_last, mul_assoc]
      _ = _ := by
          rw [pairSum_sum]
          refine Finset.sum_congr rfl fun q _ => ?_
          rw [pairSum_smul, pairSum_subst E hT]
          rfl
  simp only [graphCoeff_succ, boundaryPush]
  rw [Finset.sum_congr rfl fun q _ => smul_comm _ _ _, ← Finset.smul_sum]
  refine congrArg _ ?_
  rw [Finset.sum_congr rfl fun q _ => smul_comm _ _ _, ← Finset.smul_sum]
  refine congrArg _ ?_
  rw [Finset.sum_congr rfl fun q _ => smul_add _ _ _, Finset.sum_add_distrib]
  refine congrArg₂ (· + ·) ?_ ?_
  · rw [Finset.sum_congr rfl fun q _ => Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun s _ => ?_
    have := s.genus_eq
    have := s.card_add_card_compl
    have := s.stable_fst
    have := s.stable_snd
    rw [hpair _ _ _ _ (splitLabel s) s.stable_fst s.stable_snd (by omega) (by omega), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _
  · rw [Finset.sum_congr rfl fun q _ => Finset.smul_sum, Finset.sum_comm]
    refine Finset.sum_congr rfl fun z _ => ?_
    have := z.2
    rw [hloop _ (by omega) (by omega), map_sum]
    exact Finset.sum_congr rfl fun q _ => map_smul _ _ _

end GluingCalculus

end StableMappingClass.Recon
