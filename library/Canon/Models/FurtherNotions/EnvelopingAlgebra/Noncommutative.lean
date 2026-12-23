import Canon.Lemmas.InfinityCat.KanExtension.ColimitCriterion
import Canon.Lemmas.InfinityCat.NerveColimit
import Canon.Lemmas.InfinityCat.OrdinaryMonads.Nerve
import Canon.Lemmas.InfinityCat.Witnesses.CommutativeMonoidAlgebras
import Canon.Models.FurtherNotions.EnvelopingAlgebra.PowerSetBimodule

/-!
# Commutative algebras among the sets and their monoids

If the algebra of a monoid among the sets is a commutative algebra whose commutativity is forgotten,
the monoid is commutative, as the exchange of two factors keeps their product.

## Main results

* `FurtherNotions.PowerSetBimodule.mul_comm_of_areNaturallyEquivalent_cut`
-/

open CategoryTheory SSet Simplicial Opposite Limits InfinityCat
open FoundationalLemmas.MonoidAction

namespace FurtherNotions.PowerSetBimodule

variable {M : Type} [Monoid M]

/-- The products of the elements of a pair over the cells of an interval. -/
theorem pointEquiv_comp_monoidFam_map (x y : M) (i : Fin 3) :
    TypeProd.pointEquiv ((monoidFam M).obj (obj 2)) ![x, y] ≫
        (monoidFam M).map (arrow (SimplexCategory.δ i)) =
      TypeProd.pointEquiv ((monoidFam M).obj (obj 1)) fun _ => ![y, x * y, x] i := by
  refine (TypeProd.pointEquiv_comp _ _).trans (congrArg _ (funext fun j => ?_))
  obtain rfl : j = (0 : Fin 1) := Subsingleton.elim (α := Fin 1) _ _
  let f : obj 2 ⟶ obj 1 := arrow (SimplexCategory.δ i)
  have h : ∀ k, vert f 0 ≤ k → k < vert f 1 → factor M f (0 : Fin 1) (fun i _ => ![x, y] i) k =
      if k = 0 then x else y := fun k h₁ h₂ => by
    have hk : k < 2 := h₂.trans_le (vert_le f 1)
    refine (factor_eq f (0 : Fin 1) _ (cell (obj 2) k hk)
      ((cut_map_eq_some_iff' f _ (0 : Fin 1)).2 ⟨h₁, h₂⟩)).trans ?_
    interval_cases k <;> rfl
  refine (intervalProd_congr h).trans ?_
  fin_cases i
  · exact mul_one y
  · exact congrArg (x * ·) (mul_one y)
  · exact mul_one x

/-- The exchange of the two cells of an interval. -/
def exchange : (DeltaN.cut.{1} 1).obj (obj 2) ⟶ (DeltaN.cut.{1} 1).obj (obj 2) :=
  fun i => some i.rev

/-- The exchange turns the faces around. -/
theorem exchange_comp_cut_map (i : Fin 3) :
    exchange ≫ (DeltaN.cut.{1} 1).map (arrow (SimplexCategory.δ i)) =
      (DeltaN.cut.{1} 1).map (arrow (SimplexCategory.δ i.rev)) := by
  refine funext fun (j : Fin 2) => Option.ext fun (k : Fin 1) => ?_
  refine (cut_map_eq_some_iff' (arrow (SimplexCategory.δ i)) j.rev k).trans
    (Iff.trans ?_ (cut_map_eq_some_iff' (arrow (SimplexCategory.δ i.rev)) j k).symm)
  obtain rfl : k = 0 := Subsingleton.elim _ _
  fin_cases i <;> fin_cases j <;> decide

/-- **Only commutative monoids are commutative algebras.**  If the algebra of a monoid is equivalent
to the composite of a commutative algebra with the cut functor, the monoid is commutative. -/
theorem mul_comm_of_areNaturallyEquivalent_cut {O : NFin.{1} ⟶ nerve TypeProd}
    (h : AreNaturallyEquivalent ((algebra M).1 ≫ pullback.fst _ _) (NDelta.cut.{1} 1 ≫ O))
    (x y : M) : x * y = y * x := by
  obtain ⟨S, rfl⟩ : ∃ S, nerveMap S = O := ⟨_, nerveMap_functorOfNerveMap O⟩
  obtain ⟨F, F', e, hF, hF'⟩ := OrdinaryMonads.exists_iso_of_areNaturallyEquivalent h
  obtain rfl := NerveCone.nerveMap_injective ((monoidAlg_fst M).symm.trans hF)
  obtain rfl : DeltaN.cut.{1} 1 ⋙ S = F' := NerveCone.nerveMap_injective hF'
  obtain ⟨v, hv⟩ := (TypeProd.pointEquiv ((monoidFam M).obj (obj 2))).surjective
    (TypeProd.pointEquiv ((monoidFam M).obj (obj 2)) ![x, y] ≫ e.hom.app (obj 2) ≫
      S.map exchange ≫ e.inv.app (obj 2))
  obtain ⟨x', y', rfl⟩ : ∃ x' y' : M, v = ![x', y'] :=
    ⟨v (0 : Fin 2), v (1 : Fin 2), funext fun j : Fin 2 => by fin_cases j <;> rfl⟩
  have nat (i : Fin 3) : TypeProd.pointEquiv ((monoidFam M).obj (obj 2)) ![x', y'] ≫
      (monoidFam M).map (arrow (SimplexCategory.δ i)) =
        TypeProd.pointEquiv ((monoidFam M).obj (obj 2)) ![x, y] ≫
          (monoidFam M).map (arrow (SimplexCategory.δ i.rev)) := by
    rw [hv, Category.assoc]
    refine congrArg (_ ≫ ·) ?_
    rw [Category.assoc, Category.assoc, ← e.inv.naturality, Functor.comp_map,
      ← Functor.map_comp_assoc, exchange_comp_cut_map, ← Functor.comp_map, e.inv.naturality,
      Iso.hom_inv_id_app_assoc]
  have key (i : Fin 3) : ![y', x' * y', x'] i = ![y, x * y, x] i.rev :=
    congrFun ((TypeProd.pointEquiv ((monoidFam M).obj (obj 1))).injective
      ((pointEquiv_comp_monoidFam_map x' y' i).symm.trans
        ((nat i).trans (pointEquiv_comp_monoidFam_map x y i.rev)))) (0 : Fin 1)
  have h₀ : y' = x := key 0
  have h₁ : x' * y' = x * y := key 1
  have h₂ : x' = y := key 2
  rw [← h₁, h₀, h₂]

end FurtherNotions.PowerSetBimodule
