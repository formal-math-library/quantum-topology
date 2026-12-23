/-
Bounds on the subgraphs that collapse at the boundary in BF-like models.
-/
import Canon.Lemmas.FieldTheoryResults.BVBFV.GraphStates
import Canon.Lemmas.FieldTheory.BVBFV.Interacting.OperatorDegree
import Canon.Lemmas.FieldTheory.BVBFV.Stokes.FactorOrder

/-!
# The subgraphs that may collapse at the boundary

In a theory with at least three fields in each monomial the power of `ħ` of a collapse grows with
the number of bulk vertices.  In BF and split Chern–Simons theory moreover the external word of a
collapse whose form is not zero is bounded by the collapsed fields.

## Main definitions

* `QuantisationTheory.BVBFV.collapseExponent`: the power of `ħ` of a collapse.
* `QuantisationTheory.BVBFV.HasBoundedWords`: the bound on the external words.

## Main results

* `QuantisationTheory.BVBFV.vertices_le_collapseExponent`: the growth.
* `QuantisationTheory.BVBFV.hasBoundedWords_of_isBFOrSplitChernSimons`: the models have bounded words.
* `QuantisationTheory.BVBFV.three_le_arity_of_isBFOrSplitChernSimons`: their monomials are cubic.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff
open BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace (n + 1)) M]
  [IsManifold (𝓡∂ (n + 1)) ∞ M]
  {N : Type} [TopologicalSpace N] [ChartedSpace (EuclideanSpace ℝ (Fin n)) N]
  [IsManifold (𝓡 n) ∞ N]
  {ι : Type} {V : Interaction n M ι} {G : GaugeData n M N} {S : List (G.variables ι).Point}
  {k' : ℕ} {τ : Fin (k' + 1) → V.Monomial}
  {P : HalfEdge V G τ S → Option (HalfEdge V G τ S)}

/-- The power of `ħ` of the collapse of the subgraph with the joins `P`. -/
def collapseExponent (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) : ℤ :=
  1 + (internalEdgeCount V G τ S P : ℤ) - ((k' : ℤ) + 1) -
    (∑ b, ((blockAt G S b).2.length : ℤ)) + (externalWord V G τ S P).length

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- The external word has a letter for each insertion that is not joined. -/
theorem length_externalWord (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    (externalWord V G τ S P).length =
      (Finset.univ.filter fun h => ¬(P h).isSome = true).card := by
  classical
  rw [externalWord, List.length_map,
    ← List.toFinset_card_of_nodup (l := externalInsertions V G τ S P) (nodup_insertionList.filter _)]
  congr 1
  ext h
  simp [externalInsertions, mem_insertionList, Option.isNone_iff_eq_none]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- An even number of insertions is joined. -/
theorem two_mul_internalEdgeCount {k : ℕ} {τ : Fin k → V.Monomial}
    {S : List (G.variables ι).Point} {Q : HalfEdge V G τ S → Option (HalfEdge V G τ S)}
    (hQ : IsJoining V G τ S Q) :
    2 * internalEdgeCount V G τ S Q =
      (Finset.univ.filter fun h => (Q h).isSome = true).card := by
  classical
  set A := Finset.univ.filter fun h => (Q h).isSome = true
  have hpair : ∀ h ∈ A, ∃ h', Q h = some h' ∧ Q h' = some h ∧ h' ≠ h := fun h hh => by
    obtain ⟨h', he⟩ := Option.isSome_iff_exists.1 (Finset.mem_filter.1 hh).2
    obtain ⟨he', hj, -⟩ := hQ h h' he
    refine ⟨h', he, he', fun heq => ?_⟩
    subst heq
    rcases hj with ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩ <;> rw [h₁] at h₂ <;> cases h₂
  have h0 : ∑ _h ∈ A, (1 : ZMod 2) = 0 := by
    refine Finset.sum_involution (fun h _ => (Q h).getD h) (fun h hh => by decide)
      (fun h hh _ => ?_) (fun h hh => ?_) fun h hh => ?_
    all_goals obtain ⟨h', he, he', hne⟩ := hpair h hh
    · simpa [he] using hne
    · simp [A, he, he']
    · simp [he, he']
  rw [Finset.sum_const, nsmul_one, ZMod.natCast_eq_zero_iff_even] at h0
  obtain ⟨c, hc⟩ := h0
  rw [internalEdgeCount, hc]
  omega

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- **Three fields at each vertex make the power of `ħ` grow with the vertices.** -/
theorem vertices_le_collapseExponent (h3 : ∀ t, 3 ≤ V.arity t)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)) :
    (k' : ℤ) + 1 ≤ 2 * collapseExponent P + ∑ b, ((blockAt G S b).2.length : ℤ) := by
  classical
  have hcard := Finset.card_filter_add_card_filter_not (s := (Finset.univ : Finset (HalfEdge V G τ S)))
    (fun h => (P h).isSome = true)
  have htot : 3 * (k' + 1) + ∑ b, (blockAt G S b).2.length ≤
      (Finset.univ : Finset (HalfEdge V G τ S)).card := by
    rw [Finset.card_univ, Fintype.card_sum, Fintype.card_sigma, Fintype.card_sigma]
    simp only [Fintype.card_fin]
    refine Nat.add_le_add_right ?_ _
    calc 3 * (k' + 1) = ∑ _v : Fin (k' + 1), 3 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun v _ => h3 (τ v)
  have hp := length_externalWord P
  have hE : (Finset.univ.filter fun h => (P h).isSome = true).card / 2 =
      internalEdgeCount V G τ S P := rfl
  rw [collapseExponent, ← Nat.cast_sum]
  omega

variable (V G) in
/-- The external word of a collapse whose form has no negative degree is bounded by the collapsed
fields. -/
def HasBoundedWords : Prop :=
  ∀ (inA : Bool) (k' : ℕ) (τ : Fin (k' + 1) → V.Monomial) (S : List (G.variables ι).Point)
    (P : HalfEdge V G τ S → Option (HalfEdge V G τ S)),
    IsOnPart G inA S → IsCollapsedGraph V G τ S inA P →
    k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S P →
      ((externalWord V G τ S P).length : ℤ) ≤
        (∑ b, ((blockAt G S b).2.length : ℤ)) + |(G.variables ι).listDegree S| + (n + 1)

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- By degrees, words are bounded on the `B`-part, and on both parts in dimension at least
three. -/
theorem length_externalWord_le_of_degree {inA : Bool} (h2 : 2 ≤ n ∨ inA = false)
    (hS : IsOnPart G inA S) (hP : IsCollapsedGraph V G τ S inA P)
    (hdim : k' * (n + 1) + boundaryCount G S * n ≤ internalDegree V G τ S P) :
    ((externalWord V G τ S P).length : ℤ) ≤ |(G.variables ι).listDegree S| + (n + 1) := by
  have h := internalDegree_add hS hP
  have ha := neg_abs_le ((G.variables ι).listDegree S)
  have hdim' : ((k' * (n + 1) + boundaryCount G S * n : ℕ) : ℤ) ≤ internalDegree V G τ S P := by
    exact_mod_cast hdim
  have hdeg : compositeDegree n inA (externalWord V G τ S P).length ≥
      (G.variables ι).listDegree S - 1 := by
    linarith
  cases inA
  · simp only [compositeDegree, Bool.false_eq_true, if_false] at hdeg
    linarith
  · have hn : (2 : ℤ) ≤ n := by exact_mod_cast h2.resolve_right (by simp)
    simp only [compositeDegree, if_true] at hdeg
    have hp : (0 : ℤ) ≤ (externalWord V G τ S P).length := Nat.cast_nonneg _
    nlinarith [mul_nonneg hp (sub_nonneg.2 hn)]

section Models

variable [Fintype ι] {𝔤 : Type} [LieRing 𝔤] [LieAlgebra ℝ 𝔤]

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] in
/-- On the `A`-part of BF theory every `A` of a vertex is joined to a `B`, so the external word
has at most the letters of the collapsed fields. -/
theorem length_externalWord_bf_le (b : Module.Basis ι ℝ 𝔤)
    {τ : Fin (k' + 1) → (Interaction.bf n M b).Monomial}
    {P : HalfEdge (Interaction.bf n M b) G τ S → Option (HalfEdge (Interaction.bf n M b) G τ S)}
    (hS : IsOnPart G true S) (hP : IsCollapsedGraph (Interaction.bf n M b) G τ S true P) :
    (externalWord (Interaction.bf n M b) G τ S P).length ≤
      ∑ c, (blockAt G S c).2.length := by
  classical
  set A := Finset.univ.filter fun h : HalfEdge (Interaction.bf n M b) G τ S =>
    h.field.isLeft = true
  set B := Finset.univ.filter fun h : HalfEdge (Interaction.bf n M b) G τ S =>
    h.field.isRight = true
  set X := Finset.univ.filter fun h : HalfEdge (Interaction.bf n M b) G τ S =>
    ¬(P h).isSome = true
  have hjoin : ∀ h ∈ A, ∃ h', P h = some h' ∧ P h' = some h ∧ h'.field.isRight = true := by
    intro h hh
    have hf := (Finset.mem_filter.1 hh).2
    rcases hP' : P h with _ | h'
    · obtain ⟨i, hi⟩ := hP.2 h hP'
      rw [hi] at hf
      simp at hf
    · obtain ⟨e, ⟨i, h₁, h₂⟩ | ⟨i, h₁, h₂⟩, -⟩ := hP.1 h h' hP'
      · exact ⟨h', rfl, e, by rw [h₂]; rfl⟩
      · rw [h₁] at hf
        simp at hf
  choose g hg₁ hg₂ hg₃ using hjoin
  have hsub : A.card + X.card ≤ B.card := by
    have hX : X ⊆ B := fun h hh => by
      obtain ⟨i, hi⟩ := hP.2 h (Option.not_isSome_iff_eq_none.1 (Finset.mem_filter.1 hh).2)
      simp [B, hi]
    rw [← Finset.card_sdiff_add_card_eq_card hX]
    refine Nat.add_le_add_right (Finset.card_le_card_of_injOn
      (fun h => if hh : h ∈ A then g h hh else h) (fun h hh => ?_) fun h hh h' hh' e => ?_) _
    · have hh : h ∈ A := hh
      simp only [dif_pos hh]
      exact Finset.mem_sdiff.2 ⟨Finset.mem_filter.2 ⟨Finset.mem_univ _, hg₃ h hh⟩,
        fun hX' => by simpa [hg₂ h hh] using (Finset.mem_filter.1 hX').2⟩
    · have hh : h ∈ A := hh
      have hh' : h' ∈ A := hh'
      simp only [dif_pos hh, dif_pos hh'] at e
      exact Option.some.inj ((hg₂ h hh).symm.trans ((congrArg P e).trans (hg₂ h' hh')))
  have hblock : ∀ c, (blockAt G S c).1 = true := fun c => by
    obtain ⟨J, hJ⟩ := hS (S.get ((boundaryPositions G S).get c)) (List.get_mem _ _)
    rw [blockAt, hJ]
    rfl
  have hfA : ∀ v, (∑ p, if ((Interaction.bf n M b).field (τ v) p).isLeft = true then (1 : ℕ) else 0) =
      2 := fun v => by
    show (∑ p : Fin 3, if (![Sum.inr (τ v).1, Sum.inl (τ v).2.1, Sum.inl (τ v).2.2] p : ι ⊕ ι).isLeft =
      true then (1 : ℕ) else 0) = 2
    rw [Fin.sum_univ_three]
    rfl
  have hfB : ∀ v, (∑ p, if ((Interaction.bf n M b).field (τ v) p).isRight = true then (1 : ℕ) else 0) =
      1 := fun v => by
    show (∑ p : Fin 3, if (![Sum.inr (τ v).1, Sum.inl (τ v).2.1, Sum.inl (τ v).2.2] p : ι ⊕ ι).isRight =
      true then (1 : ℕ) else 0) = 1
    rw [Fin.sum_univ_three]
    rfl
  have hA : A.card = 2 * (k' + 1) := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [HalfEdge.field, hblock, if_true, Sum.isLeft_inr]
    rw [Finset.sum_congr rfl fun v _ => (Finset.sum_congr rfl fun p _ => by congr).trans (hfA v)]
    simp [mul_comm]
  have hB : B.card = (k' + 1) + ∑ c, (blockAt G S c).2.length := by
    rw [Finset.card_filter, Fintype.sum_sum_type, Fintype.sum_sigma, Fintype.sum_sigma]
    simp only [HalfEdge.field, hblock, if_true, Sum.isRight_inr]
    rw [Finset.sum_congr rfl fun v _ => (Finset.sum_congr rfl fun p _ => by congr).trans (hfB v)]
    simp
  have hp : (externalWord (Interaction.bf n M b) G τ S P).length = X.card := length_externalWord P
  omega

end Models

section BFLike

variable {P' : PolarisedManifold n} [hι : Fintype ι] [hι' : DecidableEq ι]
  {Vs : ∀ P : PolarisedManifold n, Interaction n P.M ι}
  {C : ∀ P : PolarisedManifold n, Set (ResidualSpace P)} {Z : Set (LaurentSeries ℂ)}

omit hι hι' in
/-- Both models are cubic. -/
theorem three_le_arity_of_isBFOrSplitChernSimons (h : IsBFOrSplitChernSimons Vs C Z)
    (P' : PolarisedManifold n)
    (t : (Vs P').Monomial) : 3 ≤ (Vs P').arity t := by
  cases h <;> exact le_refl 3

omit [IsManifold (𝓡∂ (n + 1)) ∞ M] hι hι' in
/-- **Both models have bounded external words.** -/
theorem hasBoundedWords_of_isBFOrSplitChernSimons (h : IsBFOrSplitChernSimons Vs C Z)
    (P' : PolarisedManifold n)
    (G : GaugeData n P'.M P'.N) : HasBoundedWords (Vs P') G := by
  intro inA k' τ S Q hS hQ hdim
  have hL : 0 ≤ ∑ b, ((blockAt G S b).2.length : ℤ) :=
    Finset.sum_nonneg fun _ _ => Nat.cast_nonneg _
  by_cases h2 : 2 ≤ n ∨ inA = false
  · linarith [length_externalWord_le_of_degree h2 hS hQ hdim]
  · obtain ⟨h2, rfl⟩ : n < 2 ∧ inA = true := by simpa using h2
    have ha := abs_nonneg ((G.variables ι).listDegree S)
    cases h with
    | @bf _ _ i₁ hn 𝔤 _ _ b htr =>
      refine (Nat.cast_le.2 (length_externalWord_bf_le b hS hQ)).trans ?_
      push_cast
      linarith
    | splitChernSimons B e hB he htr => omega

end BFLike

end QuantisationTheory.BVBFV
