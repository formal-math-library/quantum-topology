/-
Two versions of the summands of the tensor powers of the vector comodule of `O_q(SL_n)`.
-/
import Canon.Lemmas.Links5.Proofs.HeckeMatrixUnit

/-!
# Two versions of the summands of standard tableaux

A standard tableau with `m` cells cuts a summand out of the `m`-th tensor power of the vector
comodule of `O_q(SL_n)`, by a diagonal matrix unit of the Hecke algebra. In
`Published5.OqSL.tableauSummand` it is a subcomodule of the tensor power, in
`QuantumGroup.OqSL.wordSummand` one of the comodule of the words of length `m`.

## Main results

* `Links5.Hecke.summandIso`: the two summands are isomorphic, by the isomorphism of the tensor power
  with the comodule of words.
* `Links5.Hecke.exists_summandIso_comp`: the isomorphisms between the summands of two tableaux of
  one shape agree up to a nonzero scalar.
-/

universe u

namespace Links5.Hecke

open CategoryTheory CategoryTheory.Limits MonoidalCategory QuantumGroup QuantumGroup.OqSL
  HeckeAlgebraB HeckeAlgebraB.Seminormal BraidRep Published5 Published5.OqSL

variable {k : Type u} [Field k] {q : kˣ} {n m : ℕ} {μ : YoungDiagram}
  (ht : ContentRep.Admissible (q ^ 2)) (hq : IsGeneric ((q : k) ^ 2)) (hμ : μ.card = m)

/-- **The isomorphisms between the summands of two tableaux of one shape agree**, up to a nonzero
scalar. -/
theorem exists_summandIso_comp (S T : StandardYoungTableau μ) : ∃ c : k, c ≠ 0 ∧
    (tableauSummandIso n hq hμ S T).hom ≫ (summandIso ht hq hμ T).hom =
      c • (summandIso ht hq hμ S).hom ≫ (wordSummandIso q n ht
        ((Tableau.shape_cellSeq hμ S).trans (Tableau.shape_cellSeq hμ T).symm)).hom := by
  obtain ⟨c, hc, h⟩ := exists_matrixUnit_eq_smul (t := q ^ 2) ht hq hμ T S
  refine ⟨c, hc, ?_⟩
  have h1 : heckeAction q n m (matrixUnit hq.isUnit hμ T S) ≫
      heckeAction q n m (matrixUnit hq.isUnit hμ T T) =
        heckeAction q n m (matrixUnit hq.isUnit hμ T S) := by
    rw [← End.mul_def, ← map_mul, matrixUnit_mul_matrixUnit hq]
  have h2 : heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ S) (Tableau.cellSeq hμ S)) ≫
      heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ T) (Tableau.cellSeq hμ S)) =
        heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ T) (Tableau.cellSeq hμ S)) := by
    rw [heckeEnd_matUnit_comp q n ht
      ((Tableau.shape_cellSeq hμ T).trans (Tableau.shape_cellSeq hμ S).symm) rfl, if_pos rfl]
  have h3 : heckeAction q n m (matrixUnit hq.isUnit hμ T S) ≫ (wordPowIso q n m).inv =
      c • (wordPowIso q n m).inv ≫
        heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ T) (Tableau.cellSeq hμ S)) := by
    have h6 : heckeEnd q n m (matrixUnit hq.isUnit hμ T S) =
        c • heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ T) (Tableau.cellSeq hμ S)) :=
      (congrArg (heckeEnd q n m) h).trans (map_smul _ _ _)
    rw [heckeAction_eq_conj, h6, Category.assoc, Category.assoc, Iso.hom_inv_id, Category.comp_id]
    exact Linear.comp_smul _ _ _ _ _ _
  have h4 : (tableauSummandIso n hq hμ S T).hom ≫ (summandIso ht hq hμ T).hom =
      image.ι (heckeAction q n m (matrixUnit hq.isUnit hμ S S)) ≫
        (heckeAction q n m (matrixUnit hq.isUnit hμ T S) ≫
          heckeAction q n m (matrixUnit hq.isUnit hμ T T)) ≫
            (wordPowIso q n m).inv ≫ wordSummandπ q n ht (Tableau.cellSeq hμ T) := by
    exact (comp_comp_comp_comp _ _ _ _ _ _).trans (congrArg (fun z => image.ι _ ≫
      (heckeAction q n m (matrixUnit hq.isUnit hμ T S) ≫ z) ≫ (wordPowIso q n m).inv ≫
        wordSummandπ q n ht (Tableau.cellSeq hμ T)) (image.fac _))
  have h5 : (summandIso ht hq hμ S).hom ≫ (wordSummandIso q n ht
      ((Tableau.shape_cellSeq hμ S).trans (Tableau.shape_cellSeq hμ T).symm)).hom =
        image.ι (heckeAction q n m (matrixUnit hq.isUnit hμ S S)) ≫ (wordPowIso q n m).inv ≫
          (heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ S) (Tableau.cellSeq hμ S)) ≫
            heckeEnd q n m (ContentRep.matUnit ht (Tableau.cellSeq hμ T) (Tableau.cellSeq hμ S))) ≫
              wordSummandπ q n ht (Tableau.cellSeq hμ T) := by
    refine (comp_comp_comp_comp _ _ _ _ _ _).trans ?_
    rw [wordSummandπ_ι]
    simp only [Category.assoc]
    rfl
  rw [h4, h5, h1, h2, reassoc_of% h3, Linear.smul_comp, Category.assoc]
  exact Linear.comp_smul _ _ _ _ _ _

end Links5.Hecke
