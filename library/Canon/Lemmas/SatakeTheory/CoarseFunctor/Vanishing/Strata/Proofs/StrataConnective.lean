import Canon.Lemmas.LanglandsSpectral.SL.Proofs.ConnectiveOrthogonal
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.Diagonals

/-!
# Sheaves that are connective on the strata

The tuples of points of a curve `X` indexed by a finite set `J` are stratified by which points
coincide: a stratum consists of the tuples of distinct points indexed by a quotient of `J`.  On a
prestack over the tuples, as the spread prestack `B_{X^J}`, we consider the sheaves that are
connective over every stratum.

## Main definitions

* `SatakeTheory.CoarseFunctor.strataConnective q`: the class of sheaves.

## Main results

* `SatakeTheory.CoarseFunctor.strataConnective.pullback`: pullback over the tuples.
* `SatakeTheory.CoarseFunctor.strataConnective.of_comp_tuplesDiagonal`: restriction to a diagonal.
* `SatakeTheory.CoarseFunctor.strataConnective_spreadProj_iff`: the spread prestack.
-/

universe u

open CategoryTheory Opposite AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack
  LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {J K : Type u}
  {Y Y' : Prestack k}

/-- The sheaves on a prestack over the tuples of points that are connective over every stratum:
over the tuples of distinct points indexed by a quotient of the labels. -/
def strataConnective (q : Y ⟶ tuplesDeRham X J) : ObjectProperty (qcohHo.obj (op Y)) := fun Z =>
  ∀ ⦃K : Type u⦄ ⦃f : J → K⦄, Function.Surjective f → ∀ ⦃T : Prestack k⦄ (g : T ⟶ Y)
    (t : T ⟶ distinctTuples X K), t ≫ distinctInclusion X K ≫ tuplesDiagonal X f = g ≫ q →
      connectiveHo T ((sheafPullback g).obj Z)

variable {q : Y ⟶ tuplesDeRham X J}

instance : (strataConnective q).IsStableUnderRetracts where
  of_retract r h _ _ hf _ g t ht :=
    (connectiveHo _).prop_of_retract (r.map (sheafPullback g)) (h hf g t ht)

/-- Connective sheaves are connective on the strata. -/
theorem strataConnective_of_connectiveHo {Z : qcohHo.obj (op Y)} (hZ : connectiveHo Y Z) :
    strataConnective q Z := fun _ _ _ _ g _ _ => connectiveHo_pullback g hZ

namespace strataConnective

/-- **Pullback over the tuples** keeps the sheaves that are connective on the strata. -/
theorem pullback {Z : qcohHo.obj (op Y)} (hZ : strataConnective q Z) (φ : Y' ⟶ Y)
    {q' : Y' ⟶ tuplesDeRham X J} (h : φ ≫ q = q') :
    strataConnective q' ((sheafPullback φ).obj Z) := fun K f hf T g t ht => by
  have := hZ hf (g ≫ φ) t (by rw [ht, ← h, Category.assoc])
  rwa [sheafPullback_comp] at this

/-- **Over a diagonal** the strata are among those of all tuples. -/
theorem of_comp_tuplesDiagonal {f : J → K} (hf : Function.Surjective f)
    {q : Y ⟶ tuplesDeRham X K} {Z : qcohHo.obj (op Y)}
    (hZ : strataConnective (q ≫ tuplesDiagonal X f) Z) : strataConnective q Z :=
  fun L g hg T a t ht => hZ (hg.comp hf) a t (by
    rw [tuplesDiagonal_comp, ← Category.assoc, ← Category.assoc, Category.assoc t, ht,
      Category.assoc])

end strataConnective

omit [CharZero k] in
variable (X) in
/-- The part over distinct points of the base change of the spread prestack to a diagonal. -/
theorem isPullback_distinct_surjective {B : Prestack k} {f : J → K} (hf : Function.Surjective f) :
    IsPullback (distinctSpreadProj X B K).hom.left
      (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f).hom.left
      (distinctInclusion X K ≫ tuplesDiagonal X f).hom.left (spreadProj X B J).hom.left :=
  (subprestack.isPullback_map distinctPoints_closed (spreadProj X B K)).paste_vert
    (isPullback_spreadDiagonal X B hf).flip

/-- **Sheaves on the spread prestack** are tested on its parts over distinct points. -/
theorem strataConnective_spreadProj_iff {B : Prestack k}
    {Z : qcohHo.obj (op (spreadPrestack X B J))} :
    strataConnective (spreadProj X B J) Z ↔ ∀ ⦃K : Type u⦄ (f : J → K), Function.Surjective f →
      connectiveHo _ ((sheafPullback
        (distinctSpreadInclusion X B K ≫ spreadDiagonal X B f)).obj Z) := by
  refine ⟨fun h K f hf => h hf _ (distinctSpreadProj X B K) (ObjectProperty.hom_ext _
    (Over.OverMorphism.ext (isPullback_distinct_surjective X hf).w)), fun h K f hf T g t ht => ?_⟩
  have sq := isPullback_distinct_surjective X (B := B) hf
  let l := sq.lift t.hom.left g.hom.left (congrArg (fun φ => φ.hom.left) ht)
  let φ : T ⟶ distinctSpread X B K := ObjectProperty.homMk (Over.homMk l (by
    rw [← Over.w (distinctSpreadProj X B K).hom, ← Category.assoc]
    exact (congrArg (· ≫ _) (sq.lift_fst _ _ _)).trans (Over.w t.hom)))
  have e : g = φ ≫ distinctSpreadInclusion X B K ≫ spreadDiagonal X B f :=
    ObjectProperty.hom_ext _ (Over.OverMorphism.ext (sq.lift_snd _ _ _).symm)
  rw [e, sheafPullback_comp]
  exact connectiveHo_pullback φ (h f hf)

end SatakeTheory.CoarseFunctor

end
