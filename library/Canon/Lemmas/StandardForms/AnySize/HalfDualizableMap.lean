import Canon.Lemmas.CobordismProgram.HalfDualizable.Structure
import Canon.Lemmas.StandardForms.AnySize.AdjointEnds
import Canon.StandardForms.AnySize.HalfDualizable

/-!
# Half dualizable objects along maps of targets

A map of symmetric monoidal complete 2-fold Segal spaces induces a braided monoidal functor of the
homotopy categories, which keeps right adjoints.  So it keeps half dualizable objects.

## Main results

* `StandardForms.AnySize.IsHalfDualizable.map`
-/

universe w

open CategoryTheory Simplicial Opposite MonoidalCategory HigherCat
open HigherCat.NUpleSimplicialSpace (truncation objMap)
open CobordismProgram (exists_related_evaluation_map isSymmetricMonoidal_truncationOne)

noncomputable section

namespace StandardForms.AnySize

/-- Maps of targets keep half dualizable objects. -/
theorem IsHalfDualizable.map {C C' : SegalGamma ⥤ NUpleSimplicialSpace.{w} 2}
    {hC : IsSymmetricMonoidalComplete C} (hC' : IsSymmetricMonoidalComplete C') (Z : C ⟶ C')
    {x : (C.obj (1 : ℕ)).Obj} (hx : IsHalfDualizable hC x) :
    IsHalfDualizable hC' (objMap (Z.app (1 : ℕ)) x) := by
  obtain ⟨y, p, S, hS⟩ := hx
  have hA : IsSymmetricMonoidal (C ⋙ truncation 1 1) := isSymmetricMonoidal_truncationOne hC.1
  have hA' : IsSymmetricMonoidal (C' ⋙ truncation 1 1) := isSymmetricMonoidal_truncationOne hC'.1
  let F := hoCat.map ((truncation 1 1).map (Z.app (1 : ℕ)))
  let _ : MonoidalCategory (hoCat ((truncation 1 1).obj (C'.obj (1 : ℕ)))) := (hoSymmMonoidal hA').1
  let _ : SymmetricCategory (hoCat ((truncation 1 1).obj (C'.obj (1 : ℕ)))) :=
    (hoSymmMonoidal hA').2
  obtain ⟨b⟩ := @InducedComparisons.nonempty_braided_map (C ⋙ truncation 1 1)
    (C' ⋙ truncation 1 1) (hoSymmMonoidal hA).1 (hoSymmMonoidal hA).2
    (hoSymmMonoidal_nonempty_comparisons hA) hA (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2
    (hoSymmMonoidal_nonempty_comparisons hA') (Functor.whiskerRight Z (truncation 1 1))
  obtain ⟨y', p', h⟩ := @exists_related_evaluation_map _ _ (hoSymmMonoidal hA).1
    (hoSymmMonoidal hA).2 _ _ (hoSymmMonoidal hA').1 (hoSymmMonoidal hA').2 F b
    (fun f g => IsRightAdjointHom (C.obj (1 : ℕ)) f g)
    (fun f g => IsRightAdjointHom (C'.obj (1 : ℕ)) f g) (.map (Z.app (1 : ℕ)))
    (isRightAdjointHom_conj_iso_of_complete hC') _ S.hom ⟨y, p, hS⟩
  have e : objMap ((truncation 1 1).map (Z.app (1 : ℕ))) (toTruncObj x) =
      toTruncObj (objMap (Z.app (1 : ℕ)) x) :=
    congrArg (fun t => t.app (op ⦋0⦌) x)
      ((Z.app (1 : ℕ)).naturality (toZero ((appendZeroFunctor 1 1).obj (zeroIndex 1))).op)
  exact Eq.subst (motive := fun z => ∃ (y : _) (p : ExactPairing z y) (S : z ≅ z),
    IsRightAdjointHom _ ((β_ z y).hom ≫ p.evaluation') (p.coevaluation' ≫ S.hom ▷ y))
      (congrArg hoCat.mk e) ⟨y', p', F.mapIso S, h⟩

end StandardForms.AnySize
