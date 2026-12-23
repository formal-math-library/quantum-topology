/-
Graded homomorphisms of words and of pairs of words.
-/
import Canon.Lemmas.QuantumGroup.Positivity.Objects.Decomposition
import Canon.Lemmas.QuantumGroup.Positivity.Operators.JuxtOperators
import Canon.Lemmas.QuantumGroup.Positivity.Basis.Data

/-!
# The systems of words and of pairs of words

The graded operators between the words of a weight, and between the juxtapositions of the words
of two weights, form systems of graded homomorphisms, given the properties of the operators that
the basis of `f` needs.

* `QuantumGroup.PositivityRoute.OperatorLaws`: those properties.
* `QuantumGroup.PositivityRoute.OperatorLaws.wordHoms`,
  `QuantumGroup.PositivityRoute.OperatorLaws.pairHoms`: the systems.
* `QuantumGroup.PositivityRoute.OperatorLaws.pairDecomposition`: the juxtaposition of two
  decompositions.
-/

open scoped RatFunc

namespace QuantumGroup

namespace PositivityRoute

variable {I : Type} [Fintype I] [LinearOrder I]

/-- The properties of the graded operators used for the basis of `f`: their dimensions are counted
by Lusztig's form, and the operators out of a juxtaposition of words are
free over pairs of operators on the shuffles. -/
structure OperatorLaws (C : CartanDatum I) : Prop where
  /-- The diagonal of the symmetric datum. -/
  pairing_self : ∀ i, C.pairing i i = 2
  /-- The operators of one degree form a finite-dimensional space. -/
  finite : ∀ ν (u v : Word ν) N, FiniteDimensional ℝ (gradedOperators C ν u v N)
  /-- Lusztig's form counts the operators. -/
  coeff_form : ∀ ν (u v : Word ν) (N : ℤ),
    (algebraMap (RatFunc ℚ) (LaurentSeries ℚ)
        (LusztigFree.form C (LusztigFree.word u.1) (LusztigFree.word v.1))).coeff N =
      (Module.finrank ℝ (gradedOperators C ν u v N) : ℚ)
  /-- An operator out of a juxtaposition is uniquely a sum over the shuffles of a crossing after
  pairs of operators; the shuffles are the terms of the comultiplication of the word. -/
  exists_restriction : ∀ ν' ν'' (w : Word (ν' + ν'')),
    ∃ (S : Type) (_ : Fintype S) (u : S → Word ν') (v : S → Word ν'') (d : S → ℤ)
      (σ : S → Module.End ℝ (Pol (ν' + ν''))),
      (Finset.univ.val.map fun s => (((u s).1, (v s).1), d s)) =
          (((splits C w.1).filter fun t => decide (∀ i, t.1.1.count i = ν' i)) :
            Multiset ((List I × List I) × ℤ)) ∧
      (∀ s, σ s ∈ gradedOperators C (ν' + ν'') (appendWord ν' ν'' (u s) (v s)) w (d s)) ∧
      ∀ (x : Word ν') (y : Word ν'') (N : ℤ),
        ∀ f ∈ gradedOperators C (ν' + ν'') (appendWord ν' ν'' x y) w N,
          ∃! F : S → Module.End ℝ (Pol (ν' + ν'')),
            (∀ s, F s ∈ juxtHom C ν' ν'' (x, y) (u s, v s) (N - d s)) ∧
            f = ∑ s, σ s * F s

omit [Fintype I] in
/-- Monomials of different weights are orthogonal for Lusztig's form. -/
theorem form_word_eq_zero_of_count_ne (C : CartanDatum I) {u v : List I} {i : I}
    (h : u.count i ≠ v.count i) :
    LusztigFree.form C (LusztigFree.word u) (LusztigFree.word v) = 0 := by
  classical
  by_cases hlen : u.length = v.length
  · obtain ⟨m, f, rfl⟩ : ∃ (m : ℕ) (f : Fin m → I), u = List.ofFn f :=
      ⟨_, u.get, (List.ofFn_get u).symm⟩
    rw [List.length_ofFn] at hlen
    obtain ⟨g, rfl⟩ : ∃ g : Fin m → I, v = List.ofFn g :=
      ⟨v.get ∘ Fin.cast hlen, by
        conv_lhs => rw [← List.ofFn_get v, List.ofFn_congr hlen.symm]
        rfl⟩
    rw [LusztigFree.form_word_ofFn]
    refine mul_eq_zero_of_right _ (Finset.sum_eq_zero fun σ _ => if_neg fun hσ => h ?_)
    rw [show f = g ∘ σ from funext fun a => (hσ a).symm]
    exact (Equiv.Perm.ofFn_comp_perm σ g).count_eq i
  · exact LusztigFree.form_word_eq_zero_of_length_ne C u v hlen

namespace OperatorLaws

variable {C : CartanDatum I} (L : OperatorLaws C)

/-- The operators between the words of weight `ν`. -/
noncomputable def wordHoms (ν : I → ℕ) : GradedHoms (Word ν) (Module.End ℝ (Pol ν)) where
  hom u v N := gradedOperators C ν u v N
  mul_mem := mul_mem_gradedOperators C L.pairing_self
  finite := L.finite ν

/-- A word, as a piece of shift `0`. -/
noncomputable abbrev wordPiece {ν : I → ℕ} (u : Word ν) : Piece (L.wordHoms ν) :=
  Piece.whole u (one_mem_gradedOperators C u)

/-- The juxtapositions of operators, as homomorphisms between pairs of words. -/
noncomputable def pairHoms (ν' ν'' : I → ℕ) :
    GradedHoms (Word ν' × Word ν'') (Module.End ℝ (Pol (ν' + ν''))) where
  hom := juxtHom C ν' ν''
  mul_mem := mul_mem_juxtHom C L.pairing_self
  finite x y N := by
    have := L.finite (ν' + ν'') (appendWord ν' ν'' x.1 x.2) (appendWord ν' ν'' y.1 y.2) N
    exact Submodule.finiteDimensional_of_le (juxtHom_le_gradedOperators C L.pairing_self x y N)

variable {ν' ν'' : I → ℕ}

theorem juxt_mem_pairHoms {u v : Word ν'} {u' v' : Word ν''} {N M K : ℤ}
    {f : Module.End ℝ (Pol ν')} {g : Module.End ℝ (Pol ν'')}
    (hf : f ∈ gradedOperators C ν' u v N) (hg : g ∈ gradedOperators C ν'' u' v' M)
    (h : N + M = K) : juxt ν' ν'' f g ∈ (L.pairHoms ν' ν'').hom (u, u') (v, v') K :=
Submodule.subset_span ⟨N, M, f, g, h, hf, hg, rfl⟩

/-- The juxtapositions are operators between the concatenations. -/
theorem pairHoms_le (x y : Word ν' × Word ν'') (N : ℤ) :
    (L.pairHoms ν' ν'').hom x y N ≤
      (L.wordHoms (ν' + ν'')).hom (appendWord ν' ν'' x.1 x.2) (appendWord ν' ν'' y.1 y.2) N :=
  juxtHom_le_gradedOperators C L.pairing_self x y N

/-- The juxtaposition of two pieces. -/
noncomputable abbrev pairPiece (P : Piece (L.wordHoms ν')) (Q : Piece (L.wordHoms ν'')) :
    Piece (L.pairHoms ν' ν'') where
  obj := (P.obj, Q.obj)
  shift := P.shift + Q.shift
  idem := juxt ν' ν'' P.idem Q.idem
  idem_mem := L.juxt_mem_pairHoms P.idem_mem Q.idem_mem (zero_add 0)
  idem_mul_idem := by rw [juxt_mul_juxt, P.idem_mul_idem, Q.idem_mul_idem]

theorem juxt_mem_corner {P P₂ : Piece (L.wordHoms ν')} {Q Q₂ : Piece (L.wordHoms ν'')} {N M : ℤ}
    {f : Matrix Unit Unit (Module.End ℝ (Pol ν'))}
    {g : Matrix Unit Unit (Module.End ℝ (Pol ν''))} (hf : f ∈ P.toSummand.corner P₂.toSummand N)
    (hg : g ∈ Q.toSummand.corner Q₂.toSummand M) :
    Piece.toMatrix (juxt ν' ν'' (f () ()) (g () ())) ∈
      (L.pairPiece P Q).toSummand.corner (L.pairPiece P₂ Q₂).toSummand (N + M) := by
  obtain ⟨hf1, hf2, hf3⟩ := Piece.mem_corner_iff.mp hf
  obtain ⟨hg1, hg2, hg3⟩ := Piece.mem_corner_iff.mp hg
  exact Piece.toMatrix_mem_corner_iff.mpr ⟨L.juxt_mem_pairHoms hf1 hg1 (by ring),
    by rw [juxt_mul_juxt, hf2, hg2], by rw [juxt_mul_juxt, hf3, hg3]⟩

/-- The juxtaposition of two decompositions. -/
noncomputable abbrev pairDecomposition {J J' : Type} {P : J → Piece (L.wordHoms ν')}
    {Q : J' → Piece (L.wordHoms ν'')} {X : Piece (L.wordHoms ν')} {Y : Piece (L.wordHoms ν'')}
    (d : Decomposition (fun j => (P j).toSummand) X.toSummand)
    (d' : Decomposition (fun j => (Q j).toSummand) Y.toSummand) :
    Decomposition (fun p : J × J' => (L.pairPiece (P p.1) (Q p.2)).toSummand)
      (L.pairPiece X Y).toSummand where
  Index := d.Index × d'.Index
  index k := (d.index k.1, d'.index k.2)
  shift k := d.shift k.1 + d'.shift k.2
  incl k := Piece.toMatrix (juxt ν' ν'' (d.incl k.1 () ()) (d'.incl k.2 () ()))
  proj k := Piece.toMatrix (juxt ν' ν'' (d.proj k.1 () ()) (d'.proj k.2 () ()))
  incl_mem k := L.juxt_mem_corner (d.incl_mem k.1) (d'.incl_mem k.2)
  proj_mem k := Summand.mem_corner_of_eq
    (L.juxt_mem_corner (d.proj_mem k.1) (d'.proj_mem k.2)) (by ring)
  proj_mul_incl_self k := by
    rw [Piece.toMatrix_mul, juxt_mul_juxt, ← Piece.mul_apply, ← Piece.mul_apply,
      d.proj_mul_incl_self, d'.proj_mul_incl_self]
    rfl
  proj_mul_incl := by
    rintro ⟨k, k'⟩ ⟨l, l'⟩ h
    rw [Piece.toMatrix_mul, juxt_mul_juxt, ← Piece.mul_apply, ← Piece.mul_apply]
    by_cases hk : k = l
    · rw [d'.proj_mul_incl k' l' fun hk' => h (by rw [hk, hk']), Matrix.zero_apply, map_zero]
      rfl
    · rw [d.proj_mul_incl k l hk, Matrix.zero_apply, map_zero, LinearMap.zero_apply]
      rfl
  sum_incl_mul_proj := by
    have h1 := congrFun (congrFun d.sum_incl_mul_proj ()) ()
    have h2 := congrFun (congrFun d'.sum_incl_mul_proj ()) ()
    rw [Matrix.sum_apply] at h1 h2
    refine Matrix.ext fun _ _ => ?_
    simp only [Piece.toMatrix_mul, juxt_mul_juxt, ← Piece.mul_apply, Matrix.sum_apply,
      Matrix.of_apply, Fintype.sum_prod_type]
    rw [← show (∑ k, (d.incl k * d.proj k) () ()) = X.idem from h1,
      ← show (∑ k, (d'.incl k * d'.proj k) () ()) = Y.idem from h2]
    simp only [map_sum, LinearMap.coe_sum, Finset.sum_apply]
    exact Finset.sum_comm' (by simp)

end OperatorLaws

end PositivityRoute

end QuantumGroup
