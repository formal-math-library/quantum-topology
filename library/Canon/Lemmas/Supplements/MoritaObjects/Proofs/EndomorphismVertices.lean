import Canon.HigherCat.DwyerKan.Witnesses.DwyerKanSegal
import Canon.Lemmas.HigherCat.OneFoldSegal
import Canon.Lemmas.HigherCat.UnderlyingSegalNUple
import Canon.Lemmas.Supplements.CobordismAction.EndomorphismComposition
import Canon.Lemmas.Supplements.CobordismAction.Proofs.EndomorphismFamilies
import Canon.Lemmas.Supplements.CobordismAction.Proofs.SegalFamilies
import Canon.Lemmas.Supplements.MoritaObjects.LastDirectionSlices

/-!
# The 2-endomorphisms of families of objects

The 2-endomorphisms of a family of objects are those of each of its members.  So a map of them is a
Dwyer–Kan equivalence for families when it is one for single objects.

## Main results

* `Supplements.isDwyerKanEquivalence_postcomp_of_vertex`
-/

universe u

open CategoryTheory Simplicial Opposite HigherCat HigherCat.NUpleSimplicialSpace

namespace Supplements

/-- **The 2-endomorphisms of a family are those of a member.**  If a commutative square gives a
Dwyer–Kan equivalence in the last direction between the 2-endomorphisms of the single objects, it
gives one between those of the families of objects. -/
theorem isDwyerKanEquivalence_postcomp_of_vertex {X Y E D : NUpleSimplicialSpace.{u} 3} {p₀ : X ⟶ Y}
    {p : E ⟶ D} {e : X ⟶ E} {d : Y ⟶ D} (h : p₀ ≫ d = e ≫ p) (hX : IsNUpleSegal X)
    (hY : IsNUpleSegal Y) (hE : IsNUpleSegal E) (hD : IsNUpleSegal D) (κ : Fin 2 → SimplexCategory)
    (hv : ∀ v : X.core _⦋0⦌, IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection κ).op
      ((twoEndomorphismFamilies.postcomp e d h).app ⟨op ⦋0⦌, v⟩))) (x : X.core.Elements) :
    IsDwyerKanEquivalence (Functor.whiskerLeft (lastDirection κ).op
      ((twoEndomorphismFamilies.postcomp e d h).app x)) := by
  let ι := (SimplexCategory.const ⦋0⦌ x.1.unop 0).op
  let f : x ⟶ ⟨op ⦋0⦌, X.core.map ι x.2⟩ := ⟨ι, rfl⟩
  let W := (Functor.whiskeringLeft _ _ SSet.{u}).obj (lastDirection κ).op
  have s {F : NUpleSimplicialSpace.{u} 3} (hF : IsNUpleSegal F) : IsNFoldSegal (W.obj F) :=
    (isNFoldSegal_ofSimplicial_iff _).2 (isSegalSpace_splitThird_comp hF κ)
  have k {F : NUpleSimplicialSpace.{u} 3} (hF : IsNUpleSegal F) (c) : SSet.KanComplex (F.obj c) :=
    IsNUpleSegal.kanComplex_obj hF 0 c.unop
  have s₁ := isNUpleSegal_twoEndomorphismFamilies p₀ hX hY
  have s₂ := isNUpleSegal_twoEndomorphismFamilies p hE hD
  exact (isDwyerKanEquivalence_iff_of_levelwise (a := W.map ((twoEndomorphismFamilies p₀).map f))
    (b := W.map ((twoEndomorphismFamilies p).map ((CategoryOfElements.map _).map f)))
    (congrArg W.map ((twoEndomorphismFamilies.postcomp e d h).naturality f)).symm
    (s (s₁ _)) (s (s₂ _)) (s (s₁ _)) (s (s₂ _))
    (fun _ => isWeakEquivalence_twoEndomorphismFamilies_map p₀ (k hX) (k hY) f _)
    (fun _ => isWeakEquivalence_twoEndomorphismFamilies_map p (k hE) (k hD) _ _)
    (fun _ => k (s₁ _) _) (fun _ => k (s₂ _) _) (fun _ => k (s₁ _) _) fun _ => k (s₂ _) _).2 (hv _)

end Supplements
