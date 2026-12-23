/-
Restriction of pieces to pairs of weights.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Indecomposables

/-!
# Restriction

The operators out of juxtapositions of words are free over pairs of operators on the shuffles, so
an operator between two words is a matrix of pairs of operators.  This sends a piece to a summand
in the pairs of words, and decompositions to decompositions; a word is sent to its shuffles.

* `QuantumGroup.PositivityRoute.WordRestriction`: the shuffles of a word.
* `QuantumGroup.PositivityRoute.OperatorLaws.IsRestriction`: the matrix of an operator.
* `QuantumGroup.PositivityRoute.OperatorLaws.restrictPiece`: the restriction of a piece.
* `QuantumGroup.PositivityRoute.OperatorLaws.restrictDecomposition`: that of a decomposition.
* `QuantumGroup.PositivityRoute.OperatorLaws.nonempty_shuffleDecomposition`: that of a word.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The shuffles of a word into words of two weights, with their crossings. -/
structure WordRestriction (C : CartanDatum I) (ν' ν'' : I → ℕ) (w : Word (ν' + ν'')) where
  /-- The shuffles. -/
  Index : Type
  /-- There are finitely many of them. -/
  [fintype : Fintype Index]
  /-- The first word of a shuffle. -/
  left : Index → Word ν'
  /-- The second word of a shuffle. -/
  right : Index → Word ν''
  /-- The degree of a shuffle. -/
  shift : Index → ℤ
  /-- The crossing of a shuffle. -/
  crossing : Index → Module.End ℝ (Pol (ν' + ν''))
  /-- The shuffles are the terms of the comultiplication. -/
  terms_eq : (Finset.univ.val.map fun s => (((left s).1, (right s).1), shift s)) =
    (((splits C w.1).filter fun t => decide (∀ i, t.1.1.count i = ν' i)) :
      Multiset ((List I × List I) × ℤ))
  /-- A crossing has the degree of its shuffle. -/
  crossing_mem : ∀ s, crossing s ∈
    gradedOperators C (ν' + ν'') (appendWord ν' ν'' (left s) (right s)) w (shift s)
  /-- The crossings form a basis of the operators out of juxtapositions over pairs. -/
  existsUnique : ∀ (x : Word ν') (y : Word ν'') (N : ℤ),
    ∀ f ∈ gradedOperators C (ν' + ν'') (appendWord ν' ν'' x y) w N,
      ∃! F : Index → Module.End ℝ (Pol (ν' + ν'')),
        (∀ s, F s ∈ juxtHom C ν' ν'' (x, y) (left s, right s) (N - shift s)) ∧
          f = ∑ s, crossing s * F s

instance WordRestriction.instFintypeIndex {C : CartanDatum I} {ν' ν'' : I → ℕ}
    {w : Word (ν' + ν'')} (R : WordRestriction C ν' ν'' w) : Fintype R.Index :=
  R.fintype

namespace OperatorLaws

variable {C : CartanDatum I} (L : OperatorLaws C) {ν' ν'' : I → ℕ}

include L in
/-- Every word has its shuffles. -/
theorem nonempty_wordRestriction (w : Word (ν' + ν'')) :
    Nonempty (WordRestriction C ν' ν'' w) := by
  obtain ⟨S, hS, u, v, d, σ, h1, h2, h3⟩ := L.exists_restriction ν' ν'' w
  exact ⟨@WordRestriction.mk _ _ _ _ _ _ _ S hS u v d σ h1 h2 h3⟩

/-- The shuffles of a word. -/
noncomputable def shuffles (w : Word (ν' + ν'')) : WordRestriction C ν' ν'' w :=
  (L.nonempty_wordRestriction w).some

/-- The matrix of pairs of operators that gives an operator of degree `N` between two words on
their shuffles. -/
def IsRestriction (v w : Word (ν' + ν'')) (N : ℤ) (g : Module.End ℝ (Pol (ν' + ν'')))
    (M : Matrix (L.shuffles w).Index (L.shuffles v).Index (Module.End ℝ (Pol (ν' + ν'')))) :
    Prop :=
  (∀ t s, M t s ∈ (L.pairHoms ν' ν'').hom ((L.shuffles v).left s, (L.shuffles v).right s)
      ((L.shuffles w).left t, (L.shuffles w).right t)
      (N + (L.shuffles v).shift s - (L.shuffles w).shift t)) ∧
    ∀ s, g * (L.shuffles v).crossing s = ∑ t, (L.shuffles w).crossing t * M t s

variable {u v w : Word (ν' + ν'')} {N K : ℤ}

/-- An operator has exactly one matrix. -/
theorem existsUnique_isRestriction {g : Module.End ℝ (Pol (ν' + ν''))}
    (hg : g ∈ gradedOperators C (ν' + ν'') v w N) :
    ∃! M, L.IsRestriction v w N g M := by
  have h := fun s => (L.shuffles w).existsUnique _ _ (N + (L.shuffles v).shift s) _
    (by
      rw [add_comm N]
      exact mul_mem_gradedOperators C L.pairing_self ((L.shuffles v).crossing_mem s) hg)
  choose F hF huniq using h
  refine ⟨fun t s => F s t, ⟨fun t s => (hF s).1 t, fun s => (hF s).2⟩, fun M hM => ?_⟩
  refine Matrix.ext fun t s => ?_
  exact congrFun (huniq s (fun t => M t s) ⟨fun t => hM.1 t s, hM.2 s⟩) t

/-- The matrix of a composite is the product. -/
theorem IsRestriction.mul {g g' : Module.End ℝ (Pol (ν' + ν''))}
    {M : Matrix (L.shuffles v).Index (L.shuffles u).Index _}
    {M' : Matrix (L.shuffles w).Index (L.shuffles v).Index _}
    (h : L.IsRestriction u v N g M) (h' : L.IsRestriction v w K g' M') :
    L.IsRestriction u w (N + K) (g' * g) (M' * M) := by
  refine ⟨fun r s => ?_, fun s => ?_⟩
  · rw [Matrix.mul_apply]
    exact sum_mem fun t _ => GradedHoms.mem_of_eq _
      ((L.pairHoms ν' ν'').mul_mem (h.1 t s) (h'.1 r t)) (by ring)
  · calc g' * g * (L.shuffles u).crossing s
        = ∑ t, g' * (L.shuffles v).crossing t * M t s := by
          rw [mul_assoc, h.2 s, Finset.mul_sum]
          simp only [mul_assoc]
      _ = ∑ t, ∑ r, (L.shuffles w).crossing r * (M' r t * M t s) := by
          refine Finset.sum_congr rfl fun t _ => ?_
          rw [h'.2 t, Finset.sum_mul]
          simp only [mul_assoc]
      _ = _ := by
          rw [Finset.sum_comm]
          simp only [Matrix.mul_apply, Finset.mul_sum]

/-- The matrix of a sum is the sum. -/
theorem isRestriction_sum {κ : Type*} (s : Finset κ) {g : κ → Module.End ℝ (Pol (ν' + ν''))}
    {M : κ → Matrix (L.shuffles w).Index (L.shuffles v).Index _}
    (h : ∀ k ∈ s, L.IsRestriction v w N (g k) (M k)) :
    L.IsRestriction v w N (∑ k ∈ s, g k) (∑ k ∈ s, M k) := by
  refine ⟨fun t r => ?_, fun r => ?_⟩
  · rw [Matrix.sum_apply]
    exact sum_mem fun k hk => (h k hk).1 t r
  · simp only [Finset.sum_mul, Matrix.sum_apply, Finset.mul_sum]
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun k hk => (h k hk).2 r

open Classical in
/-- The matrix of the identity is the identity. -/
theorem isRestriction_one (w : Word (ν' + ν'')) : L.IsRestriction w w 0 1 1 := by
  refine ⟨fun t s => ?_, fun s => ?_⟩
  · rw [Matrix.one_apply]
    split_ifs with h
    · subst h
      rw [← juxt_one ν' ν'']
      exact L.juxt_mem_pairHoms (one_mem_gradedOperators C _) (one_mem_gradedOperators C _)
        (by ring)
    · exact zero_mem _
  · simp [Matrix.one_apply]

/-- The matrix of an operator. -/
noncomputable def restrictMatrix {g : Module.End ℝ (Pol (ν' + ν''))}
    (hg : g ∈ gradedOperators C (ν' + ν'') v w N) :
    Matrix (L.shuffles w).Index (L.shuffles v).Index (Module.End ℝ (Pol (ν' + ν''))) :=
  (L.existsUnique_isRestriction hg).choose

theorem isRestriction_restrictMatrix {g : Module.End ℝ (Pol (ν' + ν''))}
    (hg : g ∈ gradedOperators C (ν' + ν'') v w N) :
    L.IsRestriction v w N g (L.restrictMatrix hg) :=
  (L.existsUnique_isRestriction hg).choose_spec.1

/-- A matrix of an operator is its matrix. -/
theorem IsRestriction.eq_restrictMatrix {g : Module.End ℝ (Pol (ν' + ν''))}
    {M : Matrix (L.shuffles w).Index (L.shuffles v).Index _} (h : L.IsRestriction v w N g M)
    (hg : g ∈ gradedOperators C (ν' + ν'') v w N) : M = L.restrictMatrix hg :=
  (L.existsUnique_isRestriction hg).choose_spec.2 M h

/-- The restriction of a piece to pairs of weights `ν'`, `ν''`. -/
noncomputable abbrev restrictPiece (P : Piece (L.wordHoms (ν' + ν''))) :
    Summand (L.pairHoms ν' ν'') where
  Index := (L.shuffles P.obj).Index
  fintype := (L.shuffles P.obj).fintype
  obj s := ((L.shuffles P.obj).left s, (L.shuffles P.obj).right s)
  shift s := (L.shuffles P.obj).shift s + P.shift
  idem := L.restrictMatrix P.idem_mem
  idem_mem t s := GradedHoms.mem_of_eq _ ((L.isRestriction_restrictMatrix P.idem_mem).1 t s)
    (by ring)
  idem_mul_idem := by
    have h := (L.isRestriction_restrictMatrix P.idem_mem).mul L
      (L.isRestriction_restrictMatrix P.idem_mem)
    rw [P.idem_mul_idem] at h
    exact IsRestriction.eq_restrictMatrix L h P.idem_mem

variable {P Q : Piece (L.wordHoms (ν' + ν''))}

/-- The matrix of a homomorphism of pieces is one of their restrictions. -/
theorem restrictMatrix_mem_corner {f : Matrix Unit Unit (Module.End ℝ (Pol (ν' + ν'')))}
    (hf : f ∈ P.toSummand.corner Q.toSummand N) :
    L.restrictMatrix (Piece.mem_corner_iff.mp hf).1 ∈
      (L.restrictPiece P).corner (L.restrictPiece Q) N := by
  obtain ⟨h1, h2, h3⟩ := Piece.mem_corner_iff.mp hf
  have hM := L.isRestriction_restrictMatrix h1
  refine ⟨fun t s => GradedHoms.mem_of_eq _ (hM.1 t s) (by ring), ?_, ?_⟩
  · have h := hM.mul L (L.isRestriction_restrictMatrix Q.idem_mem)
    rw [h2, add_zero] at h
    exact IsRestriction.eq_restrictMatrix L h h1
  · have h := (L.isRestriction_restrictMatrix P.idem_mem).mul L hM
    rw [h3, zero_add] at h
    exact IsRestriction.eq_restrictMatrix L h h1

/-- The restriction of a decomposition. -/
noncomputable abbrev restrictDecomposition {J : Type}
    {R : J → Piece (L.wordHoms (ν' + ν''))} {X : Piece (L.wordHoms (ν' + ν''))}
    (d : Decomposition (fun j => (R j).toSummand) X.toSummand) :
    Decomposition (fun j => L.restrictPiece (R j)) (L.restrictPiece X) where
  Index := d.Index
  index := d.index
  shift := d.shift
  incl k := L.restrictMatrix (Piece.mem_corner_iff.mp (d.incl_mem k)).1
  proj k := L.restrictMatrix (Piece.mem_corner_iff.mp (d.proj_mem k)).1
  incl_mem k := L.restrictMatrix_mem_corner (d.incl_mem k)
  proj_mem k := L.restrictMatrix_mem_corner (d.proj_mem k)
  proj_mul_incl_self k := by
    have h := (L.isRestriction_restrictMatrix (Piece.mem_corner_iff.mp (d.incl_mem k)).1).mul L
      (L.isRestriction_restrictMatrix (Piece.mem_corner_iff.mp (d.proj_mem k)).1)
    rw [← Piece.mul_apply, d.proj_mul_incl_self k] at h
    ring_nf at h
    exact IsRestriction.eq_restrictMatrix L h (R (d.index k)).idem_mem
  proj_mul_incl k l hkl := by
    have h := (L.isRestriction_restrictMatrix (Piece.mem_corner_iff.mp (d.incl_mem l)).1).mul L
      (L.isRestriction_restrictMatrix (Piece.mem_corner_iff.mp (d.proj_mem k)).1)
    rw [← Piece.mul_apply, d.proj_mul_incl k l hkl, Matrix.zero_apply] at h
    have hz : L.IsRestriction (R (d.index l)).obj (R (d.index k)).obj
        (d.shift l + (R (d.index l)).shift - X.shift +
          (-d.shift k + X.shift - (R (d.index k)).shift)) 0 0 :=
      ⟨fun _ _ => zero_mem _, fun _ => by simp⟩
    exact (IsRestriction.eq_restrictMatrix L h (zero_mem _)).trans
      (IsRestriction.eq_restrictMatrix L hz (zero_mem _)).symm
  sum_incl_mul_proj := by
    have h := L.isRestriction_sum (v := X.obj) (w := X.obj) (N := 0) Finset.univ
      (g := fun k => d.incl k () () * d.proj k () ())
      (M := fun k => L.restrictMatrix (Piece.mem_corner_iff.mp (d.incl_mem k)).1 *
        L.restrictMatrix (Piece.mem_corner_iff.mp (d.proj_mem k)).1) fun k _ => by
      have h := (L.isRestriction_restrictMatrix (Piece.mem_corner_iff.mp (d.proj_mem k)).1).mul L
        (L.isRestriction_restrictMatrix (Piece.mem_corner_iff.mp (d.incl_mem k)).1)
      ring_nf at h
      exact h
    have hsum : ∑ k, d.incl k () () * d.proj k () () = X.idem := by
      have h1 := congrFun (congrFun d.sum_incl_mul_proj ()) ()
      rw [Matrix.sum_apply] at h1
      simpa [Piece.mul_apply] using h1
    rw [hsum] at h
    exact IsRestriction.eq_restrictMatrix L h X.idem_mem

/-- The restriction of a shifted word is the sum of its shuffles. -/
theorem nonempty_shuffleDecomposition (w : Word (ν' + ν'')) (c : ℤ) :
    ∃ d : Decomposition (fun s : (L.shuffles w).Index =>
        (L.pairPiece (L.wordPiece ((L.shuffles w).left s))
          (L.wordPiece ((L.shuffles w).right s))).toSummand)
        (L.restrictPiece ((L.wordPiece w).shifted c)),
      ∀ (M : Type) [AddCommMonoid M] (F : (L.shuffles w).Index → ℤ → M),
        ∑ k, F (d.index k) (d.shift k) = ∑ s, F s ((L.shuffles w).shift s + c) := by
  classical
  have h1 : L.restrictMatrix ((L.wordPiece w).shifted c).idem_mem = 1 :=
    (IsRestriction.eq_restrictMatrix L (L.isRestriction_one w) _).symm
  have hmem : ∀ t s : (L.shuffles w).Index,
      (if t = s then (1 : Module.End ℝ (Pol (ν' + ν''))) else 0) ∈
      (L.pairHoms ν' ν'').hom ((L.shuffles w).left s, (L.shuffles w).right s)
        ((L.shuffles w).left t, (L.shuffles w).right t) 0 := fun t s => by
    split_ifs with h
    · subst h
      rw [← juxt_one ν' ν'']
      exact L.juxt_mem_pairHoms (one_mem_gradedOperators C _) (one_mem_gradedOperators C _)
        (zero_add 0)
    · exact zero_mem _
  refine ⟨{
    Index := (L.shuffles w).Index
    index := id
    shift := fun s => (L.shuffles w).shift s + c
    incl := fun s => Matrix.of fun t _ => if t = s then 1 else 0
    proj := fun s => Matrix.of fun _ t => if t = s then 1 else 0
    incl_mem := fun s => ⟨fun t _ => ?_, ?_, ?_⟩
    proj_mem := fun s => ⟨fun _ t => ?_, ?_, ?_⟩
    proj_mul_incl_self := fun s => ?_
    proj_mul_incl := fun s s' h => ?_
    sum_incl_mul_proj := ?_ }, fun _ _ _ => rfl⟩
  · by_cases h : t = s
    · subst h
      exact GradedHoms.mem_of_eq _ (hmem t t) (by simp)
    · simp [h]
  · rw [show (L.restrictPiece ((L.wordPiece w).shifted c)).idem = 1 from h1, Matrix.one_mul]
  · ext t x
    simp [Matrix.mul_apply]
  · by_cases h : t = s
    · subst h
      exact GradedHoms.mem_of_eq _ (hmem t t) (by simp)
    · simp [h]
  · ext x t
    simp [Matrix.mul_apply]
  · rw [show (L.restrictPiece ((L.wordPiece w).shifted c)).idem = 1 from h1, Matrix.mul_one]
  · ext x y
    simp [Matrix.mul_apply]
  · ext x y
    simp [Matrix.mul_apply, Ne.symm h]
  · rw [show (L.restrictPiece ((L.wordPiece w).shifted c)).idem = 1 from h1]
    ext x y
    simp [Matrix.mul_apply, Matrix.sum_apply, Matrix.one_apply, eq_comm]

end OperatorLaws

end PositivityRoute

end QuantumGroup
