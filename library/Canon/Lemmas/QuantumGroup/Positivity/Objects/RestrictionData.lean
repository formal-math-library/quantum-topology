/-
Decomposition data from indecomposable pieces.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.PairFamily
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Restriction

/-!
# The decomposition data

The restriction of an indecomposable piece to a pair of weights decomposes into pairs of
indecomposable pieces, and these decompositions complete the summand data to decomposition data.

* `QuantumGroup.PositivityRoute.Indecomposables.restrictClass`: the pairs in a restriction.
* `QuantumGroup.PositivityRoute.Indecomposables.decompositionData`: the decomposition data.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I] {C : CartanDatum I}

omit [Fintype I] [LinearOrder I] in
/-- The two words of a split have together the letters of the word. -/
theorem count_add_count_of_mem_splits [DecidableEq I] (C : CartanDatum I) {w : List I}
    {t : (List I × List I) × ℤ} (ht : t ∈ splits C w) (i : I) :
    t.1.1.count i + t.1.2.count i = w.count i := by
  induction w generalizing t with
  | nil =>
    simp only [splits_nil, List.mem_singleton] at ht
    subst ht
    simp
  | cons a w ih =>
    simp only [splits_cons, List.mem_append, List.mem_map] at ht
    rcases ht with ⟨s, hs, rfl⟩ | ⟨s, hs, rfl⟩
    · have := ih hs
      simp only [List.count_cons]
      omega
    · have := ih hs
      simp only [List.count_cons]
      omega

namespace Indecomposables

variable {L : OperatorLaws C} (X : Indecomposables L) {ν' ν'' : I → ℕ}

/-- The summands of two weights, as a pair. -/
abbrev pairIndex (p : X.Index ν' × X.Index ν'') : X.Summands × X.Summands :=
  (⟨ν', p.1⟩, ⟨ν'', p.2⟩)

/-- The restriction of every piece is decomposed by pairs of indecomposable pieces. -/
theorem nonempty_restrictDecomposition (Q : Piece (L.wordHoms (ν' + ν''))) :
    Nonempty (Decomposition (X.pairFamily ν' ν'') (L.restrictPiece Q)) := by
  classical
  obtain ⟨d₀, -⟩ := L.nonempty_shuffleDecomposition Q.obj Q.shift
  let d := d₀.bind (P := X.pairFamily ν' ν'') fun s =>
    L.pairDecomposition (X.decomp ν' _) (X.decomp ν'' _)
  have h1 : L.restrictMatrix ((L.wordPiece Q.obj).shifted Q.shift).idem_mem = 1 :=
    (OperatorLaws.IsRestriction.eq_restrictMatrix L (L.isRestriction_one Q.obj) _).symm
  have he : L.restrictMatrix Q.idem_mem ∈
      (L.restrictPiece ((L.wordPiece Q.obj).shifted Q.shift)).corner
        (L.restrictPiece ((L.wordPiece Q.obj).shifted Q.shift)) 0 := by
    refine ⟨fun t s => GradedHoms.mem_of_eq _
      ((L.isRestriction_restrictMatrix Q.idem_mem).1 t s) (by simp), ?_, ?_⟩
    · rw [show (L.restrictPiece ((L.wordPiece Q.obj).shifted Q.shift)).idem = 1 from h1,
        Matrix.one_mul]
    · rw [show (L.restrictPiece ((L.wordPiece Q.obj).shifted Q.shift)).idem = 1 from h1,
        Matrix.mul_one]
  obtain ⟨e⟩ := (X.isBasicFamily_pair ν' ν'').nonempty_decomposition_cut d he
    (L.restrictPiece Q).idem_mul_idem
  exact ⟨{
    Index := e.Index
    index := e.index
    shift := e.shift
    incl := e.incl
    proj := e.proj
    incl_mem := fun k => by
      obtain ⟨h1, h2, h3⟩ := e.incl_mem k
      exact ⟨fun i j => GradedHoms.mem_of_eq _ (h1 i j) (by simp), h2, h3⟩
    proj_mem := fun k => by
      obtain ⟨h1, h2, h3⟩ := e.proj_mem k
      exact ⟨fun i j => GradedHoms.mem_of_eq _ (h1 i j) (by simp), h2, h3⟩
    proj_mul_incl_self := e.proj_mul_incl_self
    proj_mul_incl := e.proj_mul_incl
    sum_incl_mul_proj := e.sum_incl_mul_proj }⟩

/-- The multiplicities of the pairs in the restriction of a piece. -/
noncomputable def restrictClass (Q : Piece (L.wordHoms (ν' + ν''))) :
    X.Summands × X.Summands →₀ RatFunc ℚ :=
  (X.nonempty_restrictDecomposition Q).some.multiplicity.mapDomain X.pairIndex

/-- The pairs of a restriction can be read from any decomposition. -/
theorem restrictClass_eq {Q : Piece (L.wordHoms (ν' + ν''))}
    (d : Decomposition (X.pairFamily ν' ν'') (L.restrictPiece Q)) :
    X.restrictClass Q = d.multiplicity.mapDomain X.pairIndex := by
  rw [restrictClass,
    (X.isBasicFamily_pair ν' ν'').multiplicity_eq d (X.nonempty_restrictDecomposition Q).some]

/-- The pairs of a restriction lie in `ℕ[q, q⁻¹]`. -/
theorem restrictClass_mem (Q : Piece (L.wordHoms (ν' + ν''))) (p : X.Summands × X.Summands) :
    X.restrictClass Q p ∈ natLaurent := by
  classical
  rw [restrictClass, Decomposition.multiplicity, Finsupp.mapDomain_finsetSum,
    Finsupp.finsetSum_apply]
  refine sum_mem fun k _ => ?_
  rw [Finsupp.mapDomain_single, Finsupp.single_apply]
  split_ifs
  exacts [X_zpow_mem_natLaurent _, zero_mem _]

/-- The restriction of a decomposition by pieces gives the pairs as a combination. -/
theorem restrictClass_eq_sum_smul {Q : Piece (L.wordHoms (ν' + ν''))} {J : Type}
    {R : J → Piece (L.wordHoms (ν' + ν''))}
    (d : Decomposition (fun j => (R j).toSummand) Q.toSummand) :
    X.restrictClass Q =
      ∑ k, (RatFunc.X : RatFunc ℚ) ^ d.shift k • X.restrictClass (R (d.index k)) := by
  rw [X.restrictClass_eq ((L.restrictDecomposition d).bind fun k =>
      (X.nonempty_restrictDecomposition (R (d.index k))).some),
    Decomposition.multiplicity_bind, Finsupp.mapDomain_finsetSum]
  exact Finset.sum_congr rfl fun k _ => Finsupp.mapDomain_smul _ _

/-- The pairs in the restriction of a word are the pairs of the words of its shuffles. -/
theorem restrictClass_wordPiece (w : Word (ν' + ν'')) :
    X.restrictClass (L.wordPiece w) = (((splits C w.1).filter fun t =>
        decide (∀ i, t.1.1.count i = ν' i)).map fun t => (RatFunc.X : RatFunc ℚ) ^ t.2 •
      bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
        (X.wordClass t.1.1) (X.wordClass t.1.2)).sum := by
  classical
  obtain ⟨d₀, hd₀⟩ := L.nonempty_shuffleDecomposition w 0
  let e := fun s : d₀.Index => L.pairDecomposition
    (X.decomp ν' ((L.shuffles w).left (d₀.index s)))
    (X.decomp ν'' ((L.shuffles w).right (d₀.index s)))
  have hpair : ∀ (u : Word ν') (v : Word ν''),
      (L.pairDecomposition (X.decomp ν' u) (X.decomp ν'' v)).multiplicity.mapDomain X.pairIndex =
        bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
          (X.wordClass u.1) (X.wordClass v.1) := by
    intro u v
    rw [X.wordClass_eq_sum u, X.wordClass_eq_sum v]
    simp only [Decomposition.multiplicity, Finsupp.mapDomain_finsetSum, Finsupp.mapDomain_single,
      map_sum, LinearMap.coe_sum, Finset.sum_apply, bilinExtend_single, Fintype.sum_prod_type,
      Finsupp.smul_single, smul_eq_mul, mul_one,
      zpow_add₀ (RatFunc.X_ne_zero : (RatFunc.X : RatFunc ℚ) ≠ 0)]
    exact Finset.sum_comm
  have hmult : ((d₀.bind (P := X.pairFamily ν' ν'') e).multiplicity).mapDomain X.pairIndex =
      ∑ s, (RatFunc.X : RatFunc ℚ) ^ (L.shuffles w).shift s •
        bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
          (X.wordClass ((L.shuffles w).left s).1) (X.wordClass ((L.shuffles w).right s).1) := by
    rw [Decomposition.multiplicity_bind, Finsupp.mapDomain_finsetSum]
    simp only [Finsupp.mapDomain_smul, e, hpair]
    simpa using hd₀ _ fun s m => (RatFunc.X : RatFunc ℚ) ^ m •
      bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
        (X.wordClass ((L.shuffles w).left s).1) (X.wordClass ((L.shuffles w).right s).1)
  rw [show X.restrictClass (L.wordPiece w) = _ from
    X.restrictClass_eq (Q := L.wordPiece w) (d₀.bind (P := X.pairFamily ν' ν'') e), hmult]
  have h := congrArg (fun m => (Multiset.map (fun t : (List I × List I) × ℤ =>
    (RatFunc.X : RatFunc ℚ) ^ t.2 • bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
      (X.wordClass t.1.1) (X.wordClass t.1.2)) m).sum) (L.shuffles w).terms_eq
  simpa [Multiset.map_map, Function.comp_def] using h

/-- The pairs in the restriction of an indecomposable piece to two weights adding up to its
own. -/
noncomputable def restrictClassAt {ν : I → ℕ} (ν' : I → ℕ) (i : X.Index ν) :
    X.Summands × X.Summands →₀ RatFunc ℚ :=
  if h : ν' + (ν - ν') = ν then X.restrictClass (X.piece _ (h.symm ▸ i)) else 0

/-- The restrictions of the terms of a word add up to the pairs of its shuffles. -/
theorem sum_restrictClassAt {ν : I → ℕ} (w : Word ν) {ν' ν'' : I → ℕ} (h : ν' + ν'' = ν) :
    ∑ k, (RatFunc.X : RatFunc ℚ) ^ (X.decomp ν w).shift k •
        X.restrictClassAt ν' ((X.decomp ν w).index k) =
      (((splits C w.1).filter fun t => decide (∀ i, t.1.1.count i = ν' i)).map fun t =>
        (RatFunc.X : RatFunc ℚ) ^ t.2 •
          bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
            (X.wordClass t.1.1) (X.wordClass t.1.2)).sum := by
  subst h
  rw [← X.restrictClass_wordPiece w,
    X.restrictClass_eq_sum_smul (R := X.piece (ν' + ν'')) (X.decomp _ w)]
  refine Finset.sum_congr rfl fun k _ => congrArg _ ?_
  have hgen : ∀ μ, μ = ν'' → ∀ (hμ : ν' + μ = ν' + ν''),
      X.restrictClass (X.piece _ (hμ.symm ▸ (X.decomp _ w).index k)) =
        X.restrictClass (X.piece (ν' + ν'') ((X.decomp _ w).index k)) := by
    rintro μ rfl hμ
    rfl
  have hsub : ν' + ν'' - ν' = ν'' := funext fun i => Nat.add_sub_cancel_left ..
  have hμ : ν' + (ν' + ν'' - ν') = ν' + ν'' := by rw [hsub]
  rw [restrictClassAt, dif_pos hμ]
  exact hgen _ hsub hμ

/-- The first weights of the pairs that add up to `ν`. -/
abbrev firstWeights (ν : I → ℕ) : Finset (I → ℕ) :=
  Fintype.piFinset fun i => Finset.range (ν i + 1)

/-- The pairs in the restrictions of an indecomposable piece to all pairs of weights. -/
noncomputable def restrictionVector (a : X.Summands) : X.Summands × X.Summands →₀ RatFunc ℚ :=
  ∑ ν' ∈ firstWeights a.1, X.restrictClassAt ν' a.2

/-- The restrictions are positive. -/
theorem restrictionVector_mem (a : X.Summands) (p : X.Summands × X.Summands) :
    X.restrictionVector a p ∈ natLaurent := by
  rw [restrictionVector, Finsupp.finsetSum_apply]
  refine sum_mem fun ν' _ => ?_
  rw [restrictClassAt]
  split_ifs
  exacts [X.restrictClass_mem _ p, zero_mem _]

/-- Restriction of the object of a word gives its pairs of subwords. -/
theorem linearCombination_restrictionVector (w : List I) :
    Finsupp.linearCombination (RatFunc ℚ) X.restrictionVector (X.wordClass w) =
      ((splits C w).map fun s => (RatFunc.X : RatFunc ℚ) ^ s.2 •
        bilinExtend (fun a b => Finsupp.single (a, b) (1 : RatFunc ℚ))
          (X.wordClass s.1.1) (X.wordClass s.1.2)).sum := by
  classical
  let ν : I → ℕ := fun i => w.count i
  let v : Word ν := ⟨w, fun _ => rfl⟩
  have hsplit : ∀ (l : List ((List I × List I) × ℤ)) (f : (List I × List I) × ℤ →
      X.Summands × X.Summands →₀ RatFunc ℚ),
      (∀ t ∈ l, ∀ i, t.1.1.count i ≤ ν i) → (l.map f).sum = ∑ ν' ∈ firstWeights ν,
        ((l.filter fun t => decide (∀ i, t.1.1.count i = ν' i)).map f).sum := by
    intro l f
    induction l with
    | nil => simp
    | cons t l ih =>
      intro hl
      rw [List.map_cons, List.sum_cons, ih fun s hs => hl s (List.mem_cons_of_mem _ hs)]
      have hmem : (fun i => t.1.1.count i) ∈ firstWeights ν :=
        Fintype.mem_piFinset.mpr fun i =>
          Finset.mem_range.mpr (Nat.lt_succ_of_le (hl t List.mem_cons_self i))
      rw [← Finset.add_sum_erase _ _ hmem, ← Finset.add_sum_erase _ _ hmem, List.filter_cons,
        if_pos (by simp), List.map_cons, List.sum_cons, add_assoc]
      congr 1
      congr 1
      refine Finset.sum_congr rfl fun ν' hν' => ?_
      rw [List.filter_cons, if_neg]
      simp only [decide_eq_true_eq]
      exact fun h => (Finset.ne_of_mem_erase hν') (funext fun i => (h i).symm)
  rw [hsplit _ _ fun t ht i => by
    have := count_add_count_of_mem_splits C ht i
    change t.1.1.count i ≤ w.count i
    omega]
  rw [show X.wordClass w = X.wordClass v.1 from rfl, X.wordClass_eq_sum v, map_sum]
  simp only [Finsupp.linearCombination_single, restrictionVector, Finset.smul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun ν' hν' => ?_
  exact X.sum_restrictClassAt v (ν'' := fun i => ν i - ν' i) (funext fun i => by
    have := Finset.mem_range.mp (Fintype.mem_piFinset.mp hν' i)
    change ν' i + (ν i - ν' i) = ν i
    omega)

/-- The decomposition data of the indecomposable pieces. -/
noncomputable def decompositionData : DecompositionData C X.Summands where
  toSummandData := X.summandData
  restriction := X.restrictionVector
  restriction_mem := X.restrictionVector_mem
  restriction_mult := X.linearCombination_restrictionVector

end Indecomposables

end PositivityRoute

end QuantumGroup
