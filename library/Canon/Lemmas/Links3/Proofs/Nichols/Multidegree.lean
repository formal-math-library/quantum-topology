import Canon.Lemmas.GarsideBaxter.FiniteGeneration.Pointed.Degree
import Canon.Lemmas.Links3.Nichols.Pairing
import Canon.Lemmas.Links3.Proofs.Nichols.NullQuotient
import Canon.Published3.Nichols.Multidegree

/-!
# The pairing and the grading of the Nichols algebra

The pairing of the free algebra with words in the proofs on Nichols algebras is the bilinear form at
the words, and the homogeneous parts of the Nichols algebra are the official ones.  The proofs index
them by all functions on the generators; a function with infinite support is not the degree of a
word, and its part is zero.

## Main results

* `Published3.Links.NullQuotient.pairing_eq`
* `Published3.Links.NullQuotient.piece_eq`, `Published3.Links.NullQuotient.piece_eq_bot`
-/

namespace Published3.Links.NullQuotient

open GarsideBaxter.FiniteGeneration.Pointed Nichols

variable {k I : Type*} [Field k] [DecidableEq I]

/-- **The pairing with words** gives the values of the bilinear form at the words. -/
theorem pairing_eq (q : I → I → kˣ) (a : FreeAlgebra k I) (w : List I) :
    pairing (fun i j => (q i j : k)) a w = bilinForm q 1 a (w.map (FreeAlgebra.ι k)).prod := by
  have h : (w.map (1 : I → kˣ)).prod = 1 := List.prod_eq_one (by simp)
  rw [bilinForm_word, h, Units.val_one, one_mul]
  exact congrArg FreeAlgebra.algebraMapInv (rightDWord_eq q w a)

/-- The degree of a word, as a function and as an element of the free abelian group. -/
theorem wordDegree_eq (w : List I) :
    wordDegree w = (w.map fun i => Finsupp.single i (1 : ℤ)).sum := by
  induction w with
  | nil => exact wordDegree_nil
  | cons i w ih =>
    rw [wordDegree_cons, ih, List.map_cons, List.sum_cons, Finsupp.coe_add,
      Finsupp.single_eq_pi_single]

/-- **The homogeneous parts** of the Nichols algebra. -/
theorem piece_eq (q : I → I → k) (ν : I →₀ ℤ) :
    piece q ν = multidegreePart k (fun i => nullMk q (FreeAlgebra.ι k i)) ν := by
  have h (w : List I) :
      nullMk q (wordProd w) = (w.map fun i => nullMk q (FreeAlgebra.ι k i)).prod :=
    (map_list_prod _ _).trans (congrArg _ List.map_map)
  rw [piece, freePiece, Submodule.map_span, Set.image_image, multidegreePart]
  refine congrArg _ (Set.ext fun a => exists_congr fun w => and_congr ?_ ?_)
  · rw [Set.mem_ofPred_eq, wordDegree_eq, DFunLike.coe_fn_eq]
  · exact iff_of_eq (congrArg (· = a) (h w))

/-- The part of a function with infinite support is zero. -/
theorem piece_eq_bot (q : I → I → k) {v : I → ℤ} (hv : ¬ v.support.Finite) : piece q v = ⊥ := by
  have h : {w : List I | wordDegree w = v} = ∅ := Set.eq_empty_of_forall_notMem fun w hw => by
    obtain rfl : wordDegree w = v := hw
    exact hv (wordDegree_eq w ▸ Finsupp.hasFiniteSupport _)
  rw [piece, freePiece, h, Set.image_empty, Submodule.span_empty, Submodule.map_bot]

end Published3.Links.NullQuotient
