import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictSections

/-!
# Values of relative sections

A section over a family of spaces has a value at each point of the family.  The sections are
determined by their values: lifts to the relative sections are, through their values, the lifts of
the family along the given left fibration.

## Main definitions and results

* `LanglandsSpectral.relativeSections.evaluation z g p`: the values.
* `LanglandsSpectral.relativeSections.bijective_mapπ₀_liftsAlong_evaluation`: lifts.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral

variable {B T Z A M : SSet.{u}}

/-- A cylinder of maps over the base, on pairs. -/
theorem cylinderPair_pairsMap {q : T ⟶ B} (z : Z ⟶ B) {m : M ⟶ B} (x : T ⊗ A ⟶ M)
    (hx : x ≫ m = fst T A ≫ q) {l : pullback q z ⊗ A ⟶ pullback m z}
    (h₁ : l ≫ pullback.fst m z = pullback.fst q z ▷ A ≫ x)
    (h₂ : l ≫ pullback.snd m z = fst _ A ≫ pullback.snd q z) :
    cylinderPair q z A ≫ pairsMap x hx z = l := by
  refine pullback.hom_ext ?_ ?_
  · rw [Category.assoc, pullback.lift_fst, h₁, cylinderPair, pullback.lift_fst_assoc]
    refine congrArg (· ≫ x) ?_
    apply CartesianMonoidalCategory.hom_ext <;> simp
  · rw [Category.assoc, pullback.lift_snd, h₂, cylinderPair, pullback.lift_snd]

namespace relativeSections

variable {K Γ Y P A : SSet.{u}} (z : Γ ⟶ K) (g : Γ ⟶ Y) (p : P ⟶ Y)

/-- The value of a section at a point of the family over its base. -/
def evaluation : pullback (relativeSections z g p).hom z ⟶ pullback p g :=
  pullback.lift (constTriple (relativeSections z g p).hom z ≫
      value (T := relativeSections z g p) (𝟙 (relativeSections z g p)))
    (pullback.snd _ _) (by
      rw [Category.assoc, value_comp, ← Category.assoc]
      exact congrArg (· ≫ g) (pullback.lift_snd _ _ _))

/-- The values of a cylinder of families of sections at the points of the family over the base. -/
theorem constTriple_value (T : Over K) (f : cylinderOver T A ⟶ relativeSections z g p)
    {l : pullback T.hom z ⊗ A ⟶ pullback (relativeSections z g p).hom z}
    (hl : l ≫ pullback.fst _ z = pullback.fst T.hom z ▷ A ≫ f.left)
    (hl' : l ≫ pullback.snd _ z = fst _ A ≫ pullback.snd T.hom z) :
    (constTriple T.hom z ▷ A) ≫ cylinderTriple T.hom z A ≫ value (T := cylinderOver T A) f =
      l ≫ evaluation z g p ≫ pullback.fst p g := by
  have h₁ : value (T := cylinderOver T A) f = arrowTriplesMap f.left (Over.w f) z ≫
      value (T := relativeSections z g p) (𝟙 (relativeSections z g p)) :=
    (congrArg value (Category.comp_id f).symm).trans (value_naturality f _)
  have h₂ := constTriple_cylinderTriple T.hom z A
  have h₃ := constTriple_naturality f.left (q' := fst T.left A ≫ T.hom) (Over.w f) z
  have h₄ := cylinderPair_pairsMap z f.left (Over.w f) hl hl'
  have h₅ : evaluation z g p ≫ pullback.fst p g = _ := pullback.lift_fst _ _ _
  rw [h₁, h₅, ← h₄, reassoc_of% h₂, reassoc_of% h₃, Category.assoc]

/-- Sections are determined by their values. -/
theorem bijective_mapπ₀_liftsAlong_evaluation (hp : SSet.leftFibrations p) {T : SSet.{u}}
    {t : T ⟶ K} (ht : SSet.leftFibrations t) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong (IsPullback.of_hasPullback
      (relativeSections z g p).hom z) (evaluation z g p) (pullback.lift_snd _ _ _)
      (z := t) (z' := pullback.snd t z) (g := pullback.fst t z) pullback.condition.symm)) := by
  have e : liftsAlong (IsPullback.of_hasPullback
      (relativeSections z g p).hom z) (evaluation z g p) (pullback.lift_snd _ _ _)
      (z := t) (z' := pullback.snd t z) (g := pullback.fst t z) pullback.condition.symm ≫
      (mapOverIsoOfIsPullback (IsPullback.of_hasPullback p g) (pullback.snd t z)).hom =
        lifts z g p (Over.mk t) := by
    refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
    rw [NatTrans.comp_app, ConcreteCategory.comp_apply]
    refine (mapOverIsoOfIsPullback_hom_app_val _ _ _).trans
      (Eq.trans ?_ (lifts_app_val (Over.mk t) x).symm)
    refine (congrArg (· ≫ pullback.fst p g) (liftsAlong_app_val _ _ _ _ x)).trans ?_
    exact (Category.assoc _ _ _).trans
      (constTriple_value z g p (Over.mk t) (endsPushforward.cylinderHom x)
        (IsPullback.lift_fst _ _ _ _) (IsPullback.lift_snd _ _ _ _)).symm
  refine bijective_mapπ₀_of_square (l := 𝟙 _) (r := (mapOverIsoOfIsPullback
    (IsPullback.of_hasPullback p g) (pullback.snd t z)).hom) (e.trans (Category.id_comp _).symm)
    (bijective_mapπ₀_of_isIso _) (bijective_mapπ₀_of_isIso _) ?_
  exact (isHomotopyEquivalence_lifts _ _ (T := Over.mk t) ht hp).bijective_mapπ₀

end relativeSections

end LanglandsSpectral

end
