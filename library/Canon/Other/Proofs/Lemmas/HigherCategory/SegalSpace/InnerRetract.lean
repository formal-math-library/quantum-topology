import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.InnerParts
import Canon.Other.Proofs.Lemmas.HigherCategory.SegalSpace.SegalRetract

/-!
# Retracts of the inner parts of symmetric monoidal Segal spaces

Fixing the first indices of an `n`-fold Segal space leaves the Segal condition and the essential
constancy in the remaining directions. So a diagram over finite pointed sets with Kan levels is
symmetric monoidal Segal when, compatibly with the projections, it maps to and back from the inner
parts of such a diagram with composites that are levelwise weak equivalences.

## Main results

* `Canon.MultiSimplicialSpace.innerPart_direction`, `Canon.MultiSimplex.innerIncl_map_toZeroAbove`
* `Canon.GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.of_weakRetract_innerPart`
-/

open CategoryTheory Simplicial Opposite

namespace Canon

variable {d r : ℕ} (o : MultiSimplex d)

namespace MultiSimplex

theorem innerIncl_obj_zeroAbove (i : Fin r) (k : MultiSimplex r) :
    (innerIncl o).obj (MultiSimplicialSpace.zeroAbove i k) =
      MultiSimplicialSpace.zeroAbove (Fin.natAdd d i) ((innerIncl o).obj k) := by
  funext j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_) j
  · have h : ¬ Fin.natAdd d i < Fin.castAdd r a := by simp [Fin.lt_def]; omega
    simp [MultiSimplicialSpace.zeroAbove, h]
  · simp [MultiSimplicialSpace.zeroAbove, -Fin.val_fin_lt, Fin.natAdd_lt_natAdd_iff]

/-- Fixed indices in front commute with setting the later indices to zero. -/
theorem innerIncl_map_toZeroAbove (i : Fin r) (k : MultiSimplex r) :
    (innerIncl o).map (MultiSimplicialSpace.toZeroAbove i k) =
      MultiSimplicialSpace.toZeroAbove (Fin.natAdd d i) ((innerIncl o).obj k) ≫
        eqToHom (innerIncl_obj_zeroAbove o i k).symm := by
  refine funext fun j ↦ ?_
  revert j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_)
  · have h : ¬ Fin.natAdd d i < Fin.castAdd r a := by simp [Fin.lt_def]; omega
    simp only [innerIncl_map_castAdd, MultiSimplicialSpace.toZeroAbove, Pi.comp_apply, dif_neg h,
      Functor.eqToHom_proj]
    exact (eqToHom_trans _ _).symm
  · by_cases h : i < a
    · refine (innerIncl_map_natAdd o _ a).trans ?_
      have hz : (innerIncl o).obj (MultiSimplicialSpace.zeroAbove i k) (Fin.natAdd d a) = ⦋0⦌ := by
        simp [MultiSimplicialSpace.zeroAbove, h]
      refine (cancel_mono (eqToHom hz)).1 ?_
      exact Subsingleton.elim _ _
    · have h' : ¬ Fin.natAdd d i < Fin.natAdd d a := (Fin.natAdd_lt_natAdd_iff d).not.2 h
      simp only [innerIncl_map_natAdd, MultiSimplicialSpace.toZeroAbove, Pi.comp_apply, dif_neg h,
        dif_neg h', Functor.eqToHom_proj]
      erw [eqToHom_trans, eqToHom_trans, eqToHom_trans]

end MultiSimplex

namespace MultiSimplicialSpace

variable {o}

/-- A direction of an inner part is that direction of the whole. -/
theorem innerPart_direction (X : MultiSimplicialSpace.{0} (d + r)) (i : Fin r)
    (k : MultiSimplex r) :
    (X.innerPart o).direction i k =
      X.direction (Fin.natAdd d i) ((MultiSimplex.innerIncl o).obj k) := by
  refine congrArg (fun F : SimplexCategory ⥤ MultiSimplex (d + r) ↦ F.op ⋙ X)
    (Functor.pi_ext (Functor.pi' (fun j ↦ if j = i then 𝟭 SimplexCategory
      else (Functor.const SimplexCategory).obj (k j)) ⋙ MultiSimplex.innerIncl o) _ fun j ↦ ?_)
  rw [Functor.assoc, MultiSimplex.innerIncl, Functor.pi'_eval, Functor.pi'_eval]
  revert j
  refine Fin.addCases (fun a ↦ ?_) (fun a ↦ ?_)
  · have h : Fin.castAdd r a ≠ Fin.natAdd d i := by simp [Fin.ext_iff]; omega
    simp [h]
    rfl
  · rw [Fin.addCases_right, Functor.pi'_eval]
    rcases eq_or_ne a i with rfl | h
    · simp
    · simp [h, Fin.ext_iff, Fin.val_ne_of_ne h]

end MultiSimplicialSpace

open MultiSimplicialSpace

/-- A diagram over finite pointed sets with Kan levels is a symmetric monoidal `r`-fold Segal
space when it maps to and back from the inner parts of a symmetric monoidal `(d + r)`-fold one,
compatibly with the projections, by maps composing to levelwise weak equivalences. -/
theorem GammaSpace.IsSymmetricMonoidalNFoldSegalSpace.of_weakRetract_innerPart
    {A : GammaSpace.{0} r} {B : GammaSpace.{0} (d + r)}
    (hB : B.IsSymmetricMonoidalNFoldSegalSpace) (hA : ∀ p, SSet.KanComplex (A.obj p))
    (i : ∀ m, A.level m ⟶ (B.level m).innerPart o) (q : ∀ m, (B.level m).innerPart o ⟶ A.level m)
    (hi : ∀ m β k, (A.levelMap (SegalGamma.proj m β)).app k ≫ (i 1).app k =
      (i m).app k ≫ (B.levelMap (SegalGamma.proj m β)).app ((MultiSimplex.innerIncl o).op.obj k))
    (hq : ∀ m β k,
      (B.levelMap (SegalGamma.proj m β)).app ((MultiSimplex.innerIncl o).op.obj k) ≫ (q 1).app k =
        (q m).app k ≫ (A.levelMap (SegalGamma.proj m β)).app k)
    (hiq : ∀ m, IsLevelwiseWeakEquivalence (i m ≫ q m)) :
    A.IsSymmetricMonoidalNFoldSegalSpace where
  isNFold m :=
    { isKan := fun k ↦ hA (SegalGamma.mk m, k)
      isSegal := fun j k ↦ by
        refine SimplicialSpace.IsSegalSpace.of_weakRetract (Functor.whiskerLeft _ (i m))
          (Functor.whiskerLeft _ (q m)) (fun a ↦ hiq m _) (fun a ↦ hA (SegalGamma.mk m, _)) ?_
        show (((B.level m).innerPart o).direction j k).IsSegalSpace
        rw [innerPart_direction]
        exact (hB.isNFold m).isSegal _ _
      essentiallyConstant := fun j k hk ↦ by
        refine IsWeakEquivalence.of_weakRetract (hiq m _) (hiq m _) ((i m).naturality _).symm
          ((q m).naturality _).symm ?_
        show IsWeakEquivalence ((B.level m).map
          ((MultiSimplex.innerIncl o).map (toZeroAbove j k)).op)
        rw [MultiSimplex.innerIncl_map_toZeroAbove, op_comp, Functor.map_comp, eqToHom_op,
          eqToHom_map]
        exact (IsWeakEquivalence.of_isIso _).comp
          ((hB.isNFold m).essentiallyConstant _ _ (by simp [hk])) }
  segal m k := GammaSpace.isWeakEquivalence_segalMap_of_weakRetract (fun β ↦ hi m β k)
    (fun β ↦ hq m β k) (hiq m k) (hiq 1 k) (hB.segal m _)

end Canon
