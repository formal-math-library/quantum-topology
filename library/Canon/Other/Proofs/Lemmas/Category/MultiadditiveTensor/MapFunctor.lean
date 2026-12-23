import Canon.Other.Proofs.Lemmas.Category.Mat.Additive
import Canon.Other.Proofs.Lemmas.Category.MultiadditiveTensor.Map
import Mathlib.Algebra.Homology.Additive

/-!
# Additive functors applied to tensor products of complexes

If additive functors on the factors and on the target commute with two multiadditive functors up
to a natural isomorphism, then applying them commutes with the tensor products of complexes.
-/

open CategoryTheory

noncomputable section

namespace CategoryTheory.Functor

universe v u

variable {d : ℕ} {C C' : Fin d → Type u} [∀ i, Category.{v} (C i)] [∀ i, Preadditive (C i)]
  [∀ i, Category.{v} (C' i)] [∀ i, Preadditive (C' i)] {E E' : Type u} [Category.{v} E]
  [Preadditive E] [Category.{v} E'] [Preadditive E'] (G : ∀ i, C i ⥤ C' i) [∀ i, (G i).Additive]
  (H : E ⥤ E') [H.Additive] (K : ∀ i, CochainComplex (Mat_ (C i)) ℤ)
  [∀ i, Finite (Σ s, ((K i).X s).ι)]

instance finite_mapMat_complex (i : Fin d) :
    Finite (Σ s, ((((G i).mapMat_.mapHomologicalComplex (ComplexShape.up ℤ)).obj (K i)).X s).ι) :=
  inferInstanceAs (Finite (Σ s, ((K i).X s).ι))

/-- Applying functors to the factors and then tensoring is tensoring and then applying the functor
on the target. -/
def tensorComplexMapIso {F : (∀ i, C i) ⥤ E} [F.IsMultiadditive] {F' : (∀ i, C' i) ⥤ E'}
    [F'.IsMultiadditive] (α : Functor.pi G ⋙ F' ≅ F ⋙ H) :
    F'.tensorComplex (fun i => ((G i).mapMat_.mapHomologicalComplex _).obj (K i)) ≅
      (H.mapMat_.mapHomologicalComplex _).obj (F.tensorComplex K) :=
  HomologicalComplex.Hom.isoOfComponents
    (fun r => @Mat_.diagonalIso _ _ _ _
      ((F'.tensorComplex fun i => ((G i).mapMat_.mapHomologicalComplex _).obj (K i)).X r).fintype
      _ _ fun x => α.app (tensorSummand K x.1)) (by
      rintro r _ (rfl : r + 1 = _)
      refine Mat_.hom_ext _ _ fun x z => ?_
      refine (Mat_.diagonal_comp _ _ x z).trans (Eq.trans ?_ (Mat_.comp_diagonal _ _ x z).symm)
      refine (congrArg (_ ≫ ·) (congrArg H.map (F.tensorComplex_d_apply K r x z))).trans
        (Eq.trans ?_ (congrArg (· ≫ _) (F'.tensorComplex_d_apply _ r x z)).symm)
      show α.hom.app (tensorSummand K x.1) ≫ H.map (F.tensorEntry K x.1 z.1) =
        F'.tensorEntry (fun i => ((G i).mapMat_.mapHomologicalComplex _).obj (K i)) x.1 z.1 ≫
          α.hom.app (tensorSummand K z.1)
      simp only [tensorEntry, Functor.map_sum, Preadditive.comp_sum]
      erw [Preadditive.sum_comp]
      refine Finset.sum_congr rfl fun i _ => ?_
      simp only [Units.smul_def, Functor.map_zsmul, Preadditive.comp_zsmul]
      erw [Preadditive.zsmul_comp]
      refine congrArg _ ?_
      have h : (Functor.pi G).map (tensorFamily K i x.1 z.1 : tensorSummand K x.1 ⟶ _) =
          tensorFamily (fun i => ((G i).mapMat_.mapHomologicalComplex _).obj (K i)) i x.1 z.1 := by
        funext j
        by_cases hj : j = i
        · subst hj
          exact (congrArg (G j).map (if_pos rfl)).trans (if_pos rfl).symm
        · refine (congrArg (G j).map (if_neg hj)).trans (Eq.trans ?_ (if_neg hj).symm)
          by_cases hx : x.1 j = z.1 j
          · refine (congrArg (G j).map (dif_pos hx)).trans (Eq.trans ?_ (dif_pos hx).symm)
            exact eqToHom_map (G j) _
          · refine (congrArg (G j).map (dif_neg hx)).trans (Eq.trans ?_ (dif_neg hx).symm)
            exact (G j).map_zero _ _
      exact (α.hom.naturality _).symm.trans
        (congrArg (fun f => F'.map f ≫ α.hom.app (tensorSummand K z.1)) h))

end CategoryTheory.Functor

end
