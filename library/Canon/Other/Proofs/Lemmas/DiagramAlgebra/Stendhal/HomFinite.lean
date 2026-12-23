import Canon.Other.Proofs.Category.GradedProjective.Rank
import Canon.Other.Proofs.DiagramAlgebra.Stendhal.Projective
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.FiniteDimensional
import Canon.Other.Proofs.Lemmas.DiagramAlgebra.Stendhal.Homogeneous

/-!
# Maps between projective modules of tensor product algebras

Over a field `T^lam` is finite dimensional, so the maps of each degree between two graded
projective modules are finite dimensional and are zero in all but finitely many degrees.

## Main statements

* `Canon.TensorProductAlgebra.finite_finrank_hom_ne_zero`: finitely many degrees carry maps.
-/

noncomputable section

namespace Canon.TensorProductAlgebra

universe u v

open CategoryTheory Stendhal
open scoped Classical

variable {I : Type u} {D : CartanDatum I} {k : Type v} [Field k] (P : KLRParameters D k)
  {ℓ : ℕ} (lam : Fin ℓ → I → ℕ) {ν : I →₀ ℕ}

/-- Over a field the homogeneous parts of `T^lam` are finite dimensional. -/
lemma degreePiece_fg (n : ℤ) : (degreePiece P lam ν n).FG :=
  IsNoetherian.noetherian _

/-- The degrees of `T^lam` are bounded below. -/
lemma degreePiece_bddBelow : ∃ b, ∀ n < b, degreePiece P lam ν n = ⊥ := by
  obtain ⟨b, hb⟩ := (WellFoundedGT.finite_ne_bot_of_iSupIndep
    (Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep).bddBelow
  exact ⟨b, fun n hn => by_contra fun h => absurd (hb h) (not_le.2 hn)⟩

/-- Nonzero maps between two projective modules occur in finitely many degrees only. -/
lemma finite_finrank_hom_ne_zero (X Y : GradedProjective (degreePiece P lam ν)) :
    {n : ℤ | Module.finrank k ((GradedProjective.shift n).obj X ⟶ Y) ≠ 0}.Finite := by
  refine Set.Finite.subset (Set.finite_iUnion fun p : X.index × Y.index =>
    ((WellFoundedGT.finite_ne_bot_of_iSupIndep
      (Stendhal.isInternal_quotient_degreePiece P lam ν).submodule_iSupIndep).image
        fun m => m - X.deg p.1 + Y.deg p.2)) fun n hn => ?_
  by_contra hnot
  simp only [Set.mem_iUnion, Set.mem_image, Set.mem_ofPred_eq, not_exists, not_and] at hnot
  refine hn ?_
  have h0 : ∀ f : (GradedProjective.shift n).obj X ⟶ Y, f = 0 := fun f => by
    refine GradedProjective.hom_ext (Matrix.ext fun i j => ?_)
    by_contra hne
    refine hnot (i, j) (X.deg i + n - Y.deg j) (fun hbot => hne ?_) (by ring)
    have hm := GradedProjective.matrix_mem f i j
    rw [show ((GradedProjective.shift n).obj X).deg i - Y.deg j = X.deg i + n - Y.deg j from rfl,
      hbot, Submodule.mem_bot] at hm
    exact hm
  have : Subsingleton ((GradedProjective.shift n).obj X ⟶ Y) :=
    ⟨fun f g => (h0 f).trans (h0 g).symm⟩
  exact Module.finrank_zero_of_subsingleton

end Canon.TensorProductAlgebra

end
