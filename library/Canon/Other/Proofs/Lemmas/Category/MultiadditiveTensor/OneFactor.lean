import Canon.Other.Proofs.Category.MultiadditiveTensor
import Canon.Other.Proofs.Lemmas.Category.Mat.Monoidal
import Mathlib.Algebra.BigOperators.Fin

/-!
# The tensor product of one complex along evaluation

Evaluation of a family of one object is multiadditive, and the tensor product along it is the
complex itself.
-/

open CategoryTheory

noncomputable section

namespace CategoryTheory.Functor

universe v u

variable {C : Fin 1 → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]

instance : (Pi.eval C 0).IsMultiadditive where
  map_update_add f i g g' := by
    obtain rfl : i = 0 := Subsingleton.elim _ _
    show Function.update f 0 (g + g') 0 = Function.update f 0 g 0 + Function.update f 0 g' 0
    simp

variable (K : ∀ i, CochainComplex (Mat_ (C i)) ℤ) [∀ i, Finite (Σ s, ((K i).X s).ι)]

/-- The summands of one degree as families of one summand. -/
def oneFactorEquiv (r : ℤ) :
    ((K 0).X r).ι ≃ (((Pi.eval C 0).tensorComplex K).X r).ι :=
  Equiv.ofBijective (fun t => ⟨Fin.cons ⟨r, t⟩ finZeroElim, by simp⟩)
    ⟨fun t t' h => eq_of_heq (Sigma.mk.inj (congrArg (fun x => x.1 0) h :
        (⟨r, t⟩ : Σ s, ((K 0).X s).ι) = ⟨r, t'⟩)).2,
    fun ⟨x, hx⟩ => by
      rw [Fin.sum_univ_one] at hx
      subst hx
      exact ⟨(x 0).2, Subtype.ext (funext fun i => by obtain rfl := Subsingleton.elim i 0; rfl)⟩⟩

/-- One factor along evaluation gives the complex itself. -/
def tensorComplexEvalIso : (Pi.eval C 0).tensorComplex K ≅ K 0 :=
  (HomologicalComplex.Hom.isoOfComponents
    (fun r => Mat_.reindexIso (M := (K 0).X r) (N := ((Pi.eval C 0).tensorComplex K).X r)
      (oneFactorEquiv K r) fun _ => Iso.refl _)
    (by
      rintro r _ (rfl : r + 1 = _)
      refine Mat_.hom_ext _ _ fun t x => ?_
      obtain ⟨u, rfl⟩ := (oneFactorEquiv K (r + 1)).surjective x
      refine (Mat_.reindex_comp_apply _ _ _ t _).trans (Eq.trans ?_
        (Mat_.comp_reindex_apply _ _ _ t u).symm)
      have h : ((Pi.eval C 0).tensorEntry K (oneFactorEquiv K r t).1
            (oneFactorEquiv K (r + 1) u).1 : ((K 0).X r).X t ⟶ ((K 0).X (r + 1)).X u) =
          (K 0).d r (r + 1) t u := by
        simp only [tensorEntry, Fin.sum_univ_one, show Finset.Iio (0 : Fin 1) = ∅ by decide,
          Finset.sum_empty, Int.negOnePow_zero, one_smul]
        rfl
      exact (Category.id_comp (X := ((K 0).X r).X t) (Y := ((K 0).X (r + 1)).X u) _).trans
        (((Pi.eval C 0).tensorComplex_d_apply K r _ _).trans
          (h.trans (Category.comp_id _).symm)))).symm

end CategoryTheory.Functor

end
