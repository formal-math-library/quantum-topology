import Canon.Lemmas.InfinityCat.Witnesses.MonoidTrace.Algebra
import Canon.Models.FoundationalLemmas.LeftModule.MonoidFamilies

/-!
# A monoid on the intervals

A monoid is an associative algebra in the sets with the cartesian product, as a map from the
associative ∞-operad.  Its values on the intervals are the algebra over `N(Δᵒᵖ)` of the monoid.

## Main results

* `FurtherNotions.monoidFam_eq`: the functors of families agree.
* `FurtherNotions.monoidAlg_comp_fst`
-/

open CategoryTheory SSet Simplicial Opposite InfinityCat FurtherTheory
open FoundationalLemmas.MonoidAction MonoidTrace

namespace FurtherNotions

variable (M : Type) [Monoid M]

/-- Morphisms between families of copies of `M` are equal if they have the same map of index sets
and the same values on tuples. -/
theorem hom_eq_of_tuples {a b a' b' : ℕ} (ha : a = a') (hb : b = b')
    (g : TypeProd.mk a (fun _ => M) ⟶ TypeProd.mk b fun _ => M)
    (g' : TypeProd.mk a' (fun _ => M) ⟶ TypeProd.mk b' fun _ => M)
    (h : ∀ i j, g.index i = some j ↔ g'.index (Fin.cast ha i) = some (Fin.cast hb j))
    (h' : ∀ j (x : ℕ → M), g.map j (fun i _ => x i) = g'.map (Fin.cast hb j) fun i _ => x i) :
    g = eqToHom (congrArg (TypeProd.mk · fun _ => M) ha) ≫ g' ≫
      eqToHom (congrArg (TypeProd.mk · fun _ => M) hb).symm := by
  subst ha hb
  rw [eqToHom_refl, eqToHom_refl, Category.id_comp, Category.comp_id]
  refine TypeProd.hom_ext (funext fun i => Option.ext fun j => h i j) fun j x => ?_
  classical
  let y (n : ℕ) : M := if hn : ∃ h : n < a, g.index ⟨n, h⟩ = some j then x _ hn.snd else 1
  have hy (i : Fin a) (hi : g.index i = some j) : y i = x i hi :=
    dif_pos (c := ∃ h : (i : ℕ) < a, g.index ⟨i, h⟩ = some j) ⟨i.2, hi⟩
  rw [← show (fun (i : Fin a) _ => y i) = x from funext fun i => funext (hy i)]
  exact h' j y

/-- The functor of copies of `M` on the intervals is the one of the associative ∞-operad. -/
theorem monoidFam_eq : monoidFam M =
    AssociativeCut.toSimplexOp ⋙ SimplexCategory.cutFunctor ⋙ tuples M := by
  refine CategoryTheory.Functor.ext
    (fun x => congrArg (TypeProd.mk · fun _ => M) (numCells_eq x)) fun x y f =>
      hom_eq_of_tuples M (numCells_eq x) (numCells_eq y) _ _
        (AssociativeCut.cut_map_eq_some_iff_cutMap f (numCells_eq x) (numCells_eq y)) fun j z => ?_
  let P (i : Fin (len x)) : Prop :=
    SimplexCategory.cutMap (f.unop 0).toOrderHom i = some (Fin.cast (numCells_eq y) j)
  have hP (i : Fin (len x)) : P i ↔ vert f j ≤ i ∧ (i : ℕ) < vert f (j + 1) :=
    (AssociativeCut.cut_map_eq_some_iff_cutMap f (numCells_eq x) (numCells_eq y)
      (cell x i i.2) j).symm.trans (cut_map_eq_some_iff' f _ j)
  let l := (List.finRange (len x)).filter fun i => decide (P i)
  have hl (i : Fin (len x)) : i ∈ l ↔ P i := by
    rw [List.mem_filter, decide_eq_true_iff, and_iff_right (List.mem_finRange i)]
  have h : l.map Fin.val = List.Ico (vert f j) (vert f (j + 1)) := by
    have hs : (l.map Fin.val).Pairwise (· < ·) :=
      List.pairwise_map.2 (((List.sortedLT_finRange _).pairwise).filter _)
    refine List.Perm.eq_of_sortedLE (hs.imp le_of_lt).sortedLE
      ((List.Ico.pairwise_lt _ _).imp le_of_lt).sortedLE ((List.perm_ext_iff_of_nodup
        (hs.imp ne_of_lt) (List.Ico.nodup _ _)).2 fun n => ?_)
    rw [List.mem_map, List.Ico.mem]
    exact ⟨fun ⟨i, hi, h⟩ => h ▸ (hP i).1 ((hl i).1 hi), fun hn =>
      ⟨⟨n, hn.2.trans_le (vert_le f _)⟩, (hl _).2 ((hP _).2 hn), rfl⟩⟩
  exact (intervalProd_congr fun n h₁ h₂ => factor_eq f j _ (cell x n (h₂.trans_le (vert_le f _)))
    ((cut_map_eq_some_iff' f _ j).2 ⟨h₁, h₂⟩)).trans ((congrArg (fun l => (l.map z).prod)
      h).symm.trans (congrArg List.prod (List.map_map.trans (List.map_congr_left fun i hi =>
        (fill_of (P := P) (fun i _ => z i) ((hl i).1 hi)).symm))))

/-- **The algebra of a monoid over `N(Δᵒᵖ)`** is its algebra over the associative ∞-operad on the
intervals. -/
theorem monoidAlg_comp_fst : monoidAlg M ≫ prodFst =
    AssociativeCut.simplexMap ≫ cutNerve ≫ monoidAlgebra M := by
  rw [monoidAlg_fst, monoidFam_eq]
  rfl

end FurtherNotions
