import Canon.Lemmas.MainEquivalence.Reducible.DualFactors
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.MultipliedWords
import Canon.Lemmas.MainEquivalence.Reducible.Proofs.SystemWords

/-!
# Duality for the values of words

Let `V` and `V'` be functors from labels to sheaves on a classifying stack with dual values.  Then
the product of the values of a word is dual to the product of the values of its dual labels, and a
further factor of the label at `x` is paired first.

## Main definitions and results

* `MainEquivalence.LabelWord.exactPairing`: the values of a word and of its dual labels are dual.
* `MainEquivalence.LabelWord.exactValue`: the values at `x` are dual.
* `MainEquivalence.LabelWord.factorValues_pairing`: the pairing with a further factor.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsSpectral MonoidalCategory Opposite SatakeTheory.CoarseFunctor SatakeTheory.MainEquivalence

namespace MainEquivalence

variable {k : Type u} [Field k] [CharZero k] {B : Prestack k}

/-- Equalities of pullbacks along a composite are mates. -/
theorem areMates_eqToHom {Y Y' : Prestack k} {g : Y ⟶ Y'} {p' : Y' ⟶ B} {p : Y ⟶ B}
    (hp : g ≫ p' = p) {A A' : sheafColours B} (q : A ⊗ A' ⟶ 𝟙_ _) :
    AreMates (SatakeTheory.MainEquivalence.mapPairing (colourPullback g)
      (SatakeTheory.MainEquivalence.mapPairing (colourPullback p') q))
        (SatakeTheory.MainEquivalence.mapPairing (colourPullback p) q)
          (eqToHom (colourPullback_obj_of_comp hp A).symm)
            (eqToHom (colourPullback_obj_of_comp hp A')) := by
  rw [AreMates, ← eqToHom_mapPairing hp q, ← tensorHom_id, tensorHom_comp_tensorHom_assoc,
    eqToHom_trans, eqToHom_refl, Category.id_comp, id_tensorHom]

namespace LabelWord

variable {X : Over (Spec (CommRingCat.of k))} {x : point k ⟶ schemeDeRham X} {𝒱 : Type*}
  [Category* 𝒱] [MonoidalCategory 𝒱] {V : 𝒱 ⥤ sheafColours B} [V.Monoidal]
  {V' : 𝒱ᵒᵖ ⥤ sheafColours B} [V'.Monoidal] (h : DualPairing V V')

private theorem exists_exactPairing (a : LabelWord x 𝒱) :
    ∃ _ : ExactPairing (a.dualValues V') (a.values V),
      ε_ (a.dualValues V') (a.values V) = a.pairing h := by
  let _ := h.exact a.labels.1
  let _ := fun j => h.exact (a.labels.2 j)
  exact exists_exactPairing_values (labelPoints x B a.length 0)
    (fun j => labelPoints x B a.length j.succ) (V.obj a.labels.1) (V'.obj (op a.labels.1))
      (fun j => V.obj (a.labels.2 j)) fun j => V'.obj (op (a.labels.2 j))

/-- The values of a word and those of its dual labels are dual. -/
abbrev exactPairing (a : LabelWord x 𝒱) : ExactPairing (a.dualValues V') (a.values V) :=
  (a.exists_exactPairing h).choose

theorem evaluation_exactPairing (a : LabelWord x 𝒱) :
    (a.exactPairing h).evaluation' = a.pairing h :=
  (a.exists_exactPairing h).choose_spec

variable (x) in
/-- The values at `x` are dual. -/
abbrev exactValue (L : 𝒱) : ExactPairing ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)))
    ((colourPullback (evaluationAt x B)).obj (V.obj L)) :=
  let _ := h.exact L
  Functor.Monoidal.mapExactPairing _ _ _

private theorem multiplyValues_pairing (L : 𝒱) (a : LabelWord x 𝒱) :
    ((multiplyValues x V (𝟭 _) L a.labels.1 a.labels.2).hom ⊗ₘ
      a.mulValues V' L (labelPoints x B a.length)) ≫
        pairing (x := x) h { a with labels := (L ⊗ a.labels.1, a.labels.2) } =
          mulPairing (SatakeTheory.MainEquivalence.mapPairing
            (colourPullback (labelPoints x B a.length 0)) (h.exact L).evaluation') (a.pairing h) :=
  h.map_mulPairing (colourPullback (labelPoints x B a.length 0)) L a.labels.1 _

/-- Pairings with a further factor of the label at `x`. -/
theorem factorValues_pairing (L : 𝒱) (a : LabelWord x 𝒱) :
    let _ := exactValue x h L
    let _ := a.exactPairing h
    let _ := exactPairing (x := x) h { a with labels := (L ⊗ a.labels.1, a.labels.2) }
    (eqToHom (colourPullback_obj_of_comp rfl (V.obj L)).symm ▷ a.values V ≫
      (multiplyValues x V (𝟭 _) L a.labels.1 a.labels.2).hom) ▷
        dualValues (x := x) V' { a with labels := (L ⊗ a.labels.1, a.labels.2) } ≫
          ε_ (dualValues (x := x) V' { a with labels := (L ⊗ a.labels.1, a.labels.2) })
            (values (x := x) V { a with labels := (L ⊗ a.labels.1, a.labels.2) }) =
    (α_ _ _ _).hom ≫ (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length))).obj
      ((colourPullback (evaluationAt x B)).obj (V.obj L)) ◁ evaluate (a.factorValues V' L) ≫
        SatakeTheory.MainEquivalence.mapPairing
          (colourPullback (prod.fst (localSystems X B) (pointTuples X a.length)))
          (ε_ ((colourPullback (evaluationAt x B)).obj (V'.obj (op L)))
            ((colourPullback (evaluationAt x B)).obj (V.obj L))) := by
  intro _ _ _
  refine whiskerRight_comp_evaluation (m := (multiplyValues x V (𝟭 _) L a.labels.1 a.labels.2).hom)
    (m' := a.mulValues V' L (labelPoints x B a.length)) ?_ (areMates_eqToHom rfl _)
  have h₁ := multiplyValues_pairing h L a
  rw [← a.evaluation_exactPairing h, ← evaluation_exactPairing h] at h₁
  exact h₁

end LabelWord

end MainEquivalence

end
