import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PointwiseAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictSections

/-!
# Base change of relative sections

Restriction of sections to the base change of a family along a left fibration of bases is an
equivalence.  So affineness of sections over a point may be tested after such a base change.

See more: Lurie, *Higher topos theory*, Proposition 2.1.2.9.

## Main results

* `LanglandsSpectral.relativeSections.isEquivalenceOver_restrictAll`: base change.
* `LanglandsSpectral.relativeSections.exists_isStronglyInitial_underObjects_iff`: affineness.
-/

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Limits Simplicial Opposite
open InfinityCat InfinityCat.mappingFibration SSet.ArrowRetraction

noncomputable section

namespace LanglandsSpectral.relativeSections

variable {K K' Γ Γ' Y P : SSet.{u}} {z : Γ ⟶ K} {z' : Γ' ⟶ K'} {g : Γ ⟶ Y} {g' : Γ' ⟶ Y}
  {p : P ⟶ Y} {s : K' ⟶ K} {h : Γ' ⟶ Γ} (hz : h ≫ z = z' ≫ s) (hg : h ≫ g = g')

variable (z g p) in
/-- The space of lifts of `T` mapped to the maps out of its triples. -/
def values (T : Over K) :
    mapOver T.hom (relativeSections z g p).hom ⟶ mapOver (tripleEnd T.hom z ≫ g) p :=
  endsPushforward.curriedMap z (pullback.snd p g) T ≫
    (mapOverIsoOfIsPullback (IsPullback.of_hasPullback p g) (tripleEnd T.hom z)).hom

/-- The map out of triples of a simplex of families of sections. -/
theorem values_app_val (T : Over K) {n : SimplexCategoryᵒᵖ}
    (x : (mapOver T.hom (relativeSections z g p).hom).obj n) :
    ((values z g p T).app n x).1 = cylinderTriple T.hom z _ ≫
      value (T := cylinderOver T (SSet.stdSimplex.obj n.unop))
        (endsPushforward.cylinderHom x) := by
  rw [values, NatTrans.comp_app, ConcreteCategory.comp_apply]
  refine (mapOverIsoOfIsPullback_hom_app_val _ _ _).trans ?_
  rw [curriedMap_app_val]
  exact Category.assoc _ _ _

/-- The values of a restricted cylinder of families of sections, on triples. -/
theorem cylinderTriple_value_restrict {T : SSet.{u}} (τ : T ⟶ K') {A : SSet.{u}}
    (f : cylinderOver (Over.mk (τ ≫ s)) A ⟶ relativeSections z g p)
    (y : cylinderOver (Over.mk τ) A ⟶ relativeSections z' g' p)
    (hy : value (T := cylinderOver (Over.mk τ) A) y =
      familyTriples hz (fst T A ≫ τ) (fst T A ≫ τ ≫ s) (Category.assoc _ _ _) ≫
        value (T := cylinderOver (Over.mk (τ ≫ s)) A) f) :
    cylinderTriple τ z' A ≫ value (T := cylinderOver (Over.mk τ) A) y =
      (familyTriples hz τ (τ ≫ s) rfl ▷ A) ≫ cylinderTriple (τ ≫ s) z A ≫
        value (T := cylinderOver (Over.mk (τ ≫ s)) A) f := by
  have h := cylinderTriple_familyTriples hz τ (τ ≫ s) rfl A
  rw [hy, reassoc_of% h]

include hg in
/-- The point over the end of a triple of the new family. -/
theorem familyTriples_comp {T : SSet.{u}} (σ : T ⟶ K') (τ : T ⟶ K) (hτ : σ ≫ s = τ) :
    familyTriples hz σ τ hτ ≫ tripleEnd τ z ≫ g = tripleEnd σ z' ≫ g' := by
  rw [← hg, ← Category.assoc, ← Category.assoc]
  exact congrArg (· ≫ g) (familyTriples_end hz σ τ hτ)

variable {M M' : SSet.{u}} {gM : M' ⟶ (relativeSections z g p).left} {q' : M' ⟶ K'}
  (sq : IsPullback gM q' (relativeSections z g p).hom s)

/-- Restriction lies over the new base. -/
theorem restrictAll_comp : restrictAll hz hg sq ≫ (relativeSections z' g' p).hom = q' :=
  Over.w (restrict hz hg sq.w.symm (Over.homMk gM rfl :
    Over.mk (gM ≫ (relativeSections z g p).hom) ⟶ relativeSections z g p))

/-- The values of the restriction of a cylinder of families of sections. -/
theorem value_homMk_restrictAll {T A : SSet.{u}} {τ : T ⟶ K'} (x : T ⊗ A ⟶ M')
    (hx : x ≫ q' = fst T A ≫ τ) (f : cylinderOver (Over.mk (τ ≫ s)) A ⟶ relativeSections z g p)
    (hf : x ≫ gM = f.left) (y : cylinderOver (Over.mk τ) A ⟶ relativeSections z' g' p)
    (hy : y.left = x ≫ restrictAll hz hg sq) :
    value (T := cylinderOver (Over.mk τ) A) y =
      familyTriples hz (fst T A ≫ τ) (fst T A ≫ τ ≫ s) (Category.assoc _ _ _) ≫
        value (T := cylinderOver (Over.mk (τ ≫ s)) A) f :=
  value_comp_restrictAll hz hg sq x hx (Category.assoc _ _ _) f hf y hy

/-- **Restriction on values** is composition with the map of triples. -/
theorem postcomp_restrictAll_values {T : SSet.{u}} (τ : T ⟶ K') :
    mapOver.postcomp τ (restrictAll hz hg sq) (restrictAll_comp hz hg sq) ≫
        values z' g' p (Over.mk τ) =
      (mapOverIsoOfIsPullback sq τ).hom ≫ values z g p (Over.mk (τ ≫ s)) ≫
        mapOver.precomp (familyTriples hz τ (τ ≫ s) rfl) (familyTriples_comp hz hg τ _ rfl) p := by
  refine SSet.hom_ext fun n ↦ ConcreteCategory.hom_ext _ _ fun x ↦ Subtype.ext ?_
  rw [NatTrans.comp_app, NatTrans.comp_app, NatTrans.comp_app, ConcreteCategory.comp_apply,
    ConcreteCategory.comp_apply, ConcreteCategory.comp_apply]
  refine (values_app_val (Over.mk τ) _).trans (Eq.trans ?_ (congrArg
    (familyTriples hz τ (τ ≫ s) rfl ▷ _ ≫ ·) (values_app_val (Over.mk (τ ≫ s)) _)).symm)
  refine cylinderTriple_value_restrict hz τ _ _ ?_
  exact value_homMk_restrictAll hz hg sq x.1 x.2 _ (mapOverIsoOfIsPullback_hom_app_val sq τ x).symm
    _ rfl

/-- **Sections over a left fibration of bases** are the base change of the sections. -/
theorem isEquivalenceOver_restrictAll [SSet.Quasicategory K] [SSet.Quasicategory K']
    [SSet.Quasicategory Y]
    (hs : SSet.leftFibrations s) (hl : SSet.leftFibrations z) (hp : SSet.leftFibrations p)
    (hh : IsPullback h z' z s) :
    IsEquivalenceOver q' (relativeSections z' g' p).hom (restrictAll hz hg sq) := by
  refine SSet.leftFibrations.isEquivalenceOver_of_fibrewise
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq (leftFibrations_hom hp))
    (leftFibrations_hom hp) _ (restrictAll_comp hz hg sq) fun b ↦ ?_
  let τ : (Δ[0] : SSet.{u}) ⟶ K' := SSet.const b
  have hpre : HigherCat.IsWeakEquivalence (mapOver.precomp (familyTriples hz τ (τ ≫ s) rfl)
      (familyTriples_comp hz hg τ _ rfl) p) :=
    mapOver.isWeakEquivalence_precomp_of_isEquivalence hp
      (isEquivalence_alongTriples_of_leftFibrations (N := Over.mk z) (N₁ := Over.mk z') hs hl hh b
        rfl) _
  have hmaps : HigherCat.IsWeakEquivalence
      (mapOver.postcomp τ (restrictAll hz hg sq) (restrictAll_comp hz hg sq)) := by
    have h₁ : IsIso (values z' g' p (Over.mk τ)) := by
      rw [values]
      infer_instance
    have h₂ : IsIso (values z g p (Over.mk (τ ≫ s))) := by
      rw [values]
      infer_instance
    refine (HigherCat.isWeakEquivalence_of_isIso (values z' g' p (Over.mk τ))).of_comp_right ?_
    rw [postcomp_restrictAll_values]
    exact (HigherCat.isWeakEquivalence_of_isIso _).comp
      ((HigherCat.isWeakEquivalence_of_isIso _).comp hpre)
  refine (HigherCat.isWeakEquivalence_of_isIso (mapOver.pointIso q' b).hom).of_comp_left ?_
  rw [← mapOver.pointIso_hom_naturality]
  exact hmaps.comp (HigherCat.isWeakEquivalence_of_isIso _)

open DerivedGeometry

include hz hg in
/-- **Affineness of sections over a point** may be tested after base change of the family along a
left fibration of bases. -/
theorem exists_isStronglyInitial_underObjects_iff [SSet.Quasicategory K] [SSet.Quasicategory Y]
    (hs : SSet.leftFibrations s) (hl : SSet.leftFibrations z) (hp : SSet.leftFibrations p)
    (hh : IsPullback h z' z s) (x : K' _⦋0⦌) :
    (∃ v : (underObjects (relativeSections z' g' p).hom x) _⦋0⦌, IsStronglyInitial v) ↔
      ∃ v : (underObjects (relativeSections z g p).hom (s.app _ x)) _⦋0⦌, IsStronglyInitial v := by
  have : SSet.Quasicategory K' := quasicategory_of_leftFibrations hs
  have sq := IsPullback.of_hasPullback (relativeSections z g p).hom s
  have hE := isEquivalenceOver_restrictAll hz hg sq hs hl hp hh
  have : SSet.Quasicategory (relativeSections z' g' p).left :=
    quasicategory_of_leftFibrations (leftFibrations_hom hp)
  have : SSet.Quasicategory (pullback (relativeSections z g p).hom s : SSet.{u}) :=
    quasicategory_of_leftFibrations (MorphismProperty.pullback_snd
      (P := SSet.leftHornInclusions.rlp) _ _ (leftFibrations_hom hp))
  rw [← exists_isStronglyInitial_underObjects_comp_iff hE.isEquivalence, restrictAll_comp,
    exists_isStronglyInitial_underObjects_iff_of_isPullback sq hs]

end LanglandsSpectral.relativeSections

end
