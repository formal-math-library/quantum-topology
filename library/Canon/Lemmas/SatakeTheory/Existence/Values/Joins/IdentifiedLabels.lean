import Canon.Lemmas.SatakeTheory.Existence.JoinOperations
import Canon.Lemmas.SatakeTheory.Existence.StratumMaps

/-!
# Labels of a step identified along a surjection

The labels of a step of Hecke kind are identified along a surjective map of labels.  This is the
restriction to the diagonal of this map; the restriction to the stratum where the labels agree
along the map only makes the labels that are left disjoint.

## Main definitions and results

* `SatakeTheory.identifyLabels q hq`: the labels identified along a surjection.
* `SatakeTheory.isUnaryMap_identifyLabels`, `SatakeTheory.isUnaryMap_separateLabels`.
-/

universe w

open CategoryTheory InfinityCat LanglandsStatement FactorisationOperad

noncomputable section

namespace SatakeTheory

variable {n m : ℕ}

/-- The labels of a step identified along a surjection. -/
def identifyLabels (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q) :
    single.{w} (FactorisationColour.whole n true) ⟶ single (FactorisationColour.whole m true) where
  index := 𝟙 _
  label _ _ _ i := q i
  reflects _ _ _ _ _ _ := trivial
  isHecke_eq_false _ _ _ h := nomatch h
  exists_eq_label b _ j := ⟨b, rfl, (hq j).choose, rfl, (hq j).choose_spec⟩
  before _ _ _ _ := False
  before_congr _ _ _ _ := rfl
  meets_of_before _ _ _ _ h := h.elim
  acyclic _ h := (Relation.TransGen.head'_iff.1 h).elim fun _ hs => hs.1.elim fun _ ⟨_, h⟩ => h
  before_trans _ _ _ _ _ h := h.elim
  before_total _ _ (a a' : Fin 1) _ _ hne := absurd (Subsingleton.elim a a') hne

/-- Identified labels restrict the step. -/
theorem isUnaryMap_identifyLabels (q : Fin (n + 1) → Fin (m + 1)) (hq : Function.Surjective q) :
    IsUnaryMap (identifyLabels.{w} q hq) where
  existsUnique (b : Fin 1) := ⟨b, rfl, fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  surjective _ _ _ := hq
  isHecke_eq _ _ _ := rfl

/-- Labels made disjoint restrict the step. -/
theorem isUnaryMap_separateLabels (n : ℕ) : IsUnaryMap (separateLabels.{w} n) where
  existsUnique (b : Fin 1) := ⟨b, rfl, fun _ _ => Subsingleton.elim (α := Fin 1) _ _⟩
  surjective _ _ _ := Function.surjective_id
  isHecke_eq _ _ _ := rfl

end SatakeTheory
