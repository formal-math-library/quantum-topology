import Canon.Lemmas.SatakeTheory.CoarseFunctor.Colours.Proofs.ReductiveFaithful
import Canon.Lemmas.SatakeTheory.Tori.Characters.Proofs.CharacterAdjoints
import Canon.Lemmas.SatakeTheory.Tori.Mates.Proofs.SpreadActions

/-!
# Crystals and characters as words that act on colours

For the classifying stack of a torus let sheaves on the spread prestack act on colours with the same
labels.  The values of crystals on the unit colour form a full subcategory.  Arrows that are colocal
for it stay so under the action of crystals, and an arrow is invertible if it is colocal after the
action of each family of characters.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.Tori.isEquivalence_act_colours`: invertible sheaves act by equivalences.
* `SatakeTheory.Tori.fullyFaithful_wordValues_crystals`: the values of crystals on the unit colour.
* `SatakeTheory.Tori.isColocal_valueMap_crystals`: colocal arrows and crystals.
* `SatakeTheory.Tori.isIso_of_isColocal_characters`: colocal arrows and characters.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry DerivedGeometry.Prestack InfinityCat LanglandsStatement
  SSet InfinityCat.Operators InfinityCat.SymmetricMonoidalInfinityCategory LanglandsSpectral
  SegalAction
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp fibreHoAt)

noncomputable section

namespace SatakeTheory.Tori

open LabelledOperator

section Colours

variable {k : Type u} [Field k] [CharZero k]

/-- Tensoring with an invertible sheaf is an equivalence. -/
theorem isEquivalence_tensorRight_of_isUnit {Z : Prestack k}
    {O : (QCoh Z : SSet.{u + 1}) _⦋0⦌} (hO : IsUnit (sheafClass O)) :
    (MonoidalCategory.tensorRight ((toSheafColours Z).obj (hoObj O))).IsEquivalence := by
  obtain ⟨c, hc⟩ := hO
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso ((toSheafColours Z).obj (hoObj O))
  have h : toSkeleton ((toSheafColours Z).obj (hoObj O)) = (c : SheafClasses Z) := hc.symm
  rw [h] at i
  have : (toSheafColours Z).IsEquivalence := isEquivalence_underlyingToColours _
  have := Functor.isEquivalence_of_iso i.symm
  exact Functor.isEquivalence_of_comp_left (toSheafColours Z) _

variable (X : Over (Spec (CommRingCat.of k))) {B : Prestack k} {Λ : Type u} [AddCommGroup Λ]
  (χ : Multiplicative Λ →* (SheafClasses B)ˣ) {J : Type u} [Fintype J]

/-- Arrows that are colocal for a family of characters, read on colours. -/
theorem isColocal_characterFunctor_iff {l : J → Λ}
    {O : (QCoh (spreadPrestack X B J) : SSet.{u + 1}) _⦋0⦌}
    (hO : sheafClass O = characterClass X χ J (.ofAdd (-l))) {V V'} {v : V ⟶ V'} :
    IsColocal (characterFunctor X χ l) v ↔
      IsColocal (sheafPullback (spreadProj X B J) ⋙ toSheafColours _)
        ((toSheafColours _).map v ▷ (toSheafColours _).obj (hoObj O)) := by
  let K := toSheafColours (spreadPrestack X B J)
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  obtain ⟨i⟩ := nonempty_toSheafColours_comp_tensorRight_iso (K.obj (hoObj O))
  have h : toSkeleton (K.obj (hoObj O)) = characterClass X χ J (.ofAdd (-l)) := hO
  rw [h] at i
  obtain ⟨j⟩ := nonempty_tensorClass_mul_iso
    (characterClass X χ J (.ofAdd l) : SheafClasses (spreadPrestack X B J))
    (characterClass X χ J (.ofAdd (-l)))
  obtain ⟨e⟩ := nonempty_tensorClass_one_iso (Y := spreadPrestack X B J)
  rw [← Units.val_mul, ← map_mul, ← ofAdd_add, add_neg_cancel, ofAdd_zero, map_one,
    Units.val_one] at j
  have := isEquivalence_tensorRight_of_isUnit (O := O) (hO ▸ Units.isUnit _)
  exact (isColocal_map_iff (Φ' := sheafPullback (spreadProj X B J) ⋙ K) (E := 𝟭 _)
    (E' := K ⋙ MonoidalCategory.tensorRight (K.obj (hoObj O)))
    (Functor.isoWhiskerLeft (characterFunctor X χ l) i ≪≫ Functor.isoWhiskerLeft
      (sheafPullback (spreadProj X B J)) (Functor.isoWhiskerRight (j ≪≫ e) K))).symm

end Colours

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {B : Prestack k}
  {m : ℕ} {E : SSet.{u + 1}} {q : E ⟶ nerve PlainOperator.{u + 1}}
  {col : E ⟶ representationFamily X B} (Y : ColourEmbedding q (representationFamily.proj X B) col)
  (hten : IsTensored (indexFunctor (pullback.snd (representationFamily.proj X B)
    (nerveMap (relabel ⋙ PlainOperator.colours)))) (mapHo Y.keptMap)
      (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m) (ForgetsColours m))
  (ht : ForgetsColours m (toModuleAlone
    (labelled (withModule.{u + 1} ⟨FinPtd.of 0, Fin.elim0⟩ m) m)))
  {P : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (pullback.snd (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled (withModule ⟨FinPtd.of 0, Fin.elim0⟩ m) m))}
  (hP : P ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)
  {J : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) ⟶
    fibre (Y.keptMap ≫ pullback.snd (representationFamily.proj X B)
      (nerveMap (relabel ⋙ PlainOperator.colours)))
        (nerveEquiv.symm (labelled ⟨FinPtd.of 0, Fin.elim0⟩ m))}
  (hJ : J ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X B m ≫ (fibre _ _).ι)

include hP hJ

/-- **Invertible sheaves** act on colours by equivalences. -/
theorem isEquivalence_act_colours
    {O : (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : IsUnit (sheafClass O)) : (act hten (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj O))).IsEquivalence := by
  obtain ⟨Φ, hΦ, -, ⟨β⟩, -⟩ := exists_wordAction_crystals_iso Y hten ht hP hJ
  exact isEquivalence_act_of_tensor β (isEquivalence_tensorRight_of_isUnit hO)

variable [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {η : classifyingPoints k H ⟶ B.obj} (hη : IsClassifyingStack k H η)
include hη

/-- **Arrows of colours that are colocal for all characters** are invertible. -/
theorem isIso_of_isColocal_characters {Λ : Type u} [AddCommGroup Λ]
    (χ : Multiplicative Λ →* (SheafClasses B)ˣ)
    (hχ : HasWeights B fun l : Λ => (χ (.ofAdd l) : SheafClasses B)) {O : (Labels.{u} m → Λ) →
      (QCoh (spreadPrestack X B (Labels.{u} m)) : SSet.{u + 1}) _⦋0⦌}
    (hO : ∀ l, sheafClass (O l) = characterClass X χ (Labels.{u} m) (.ofAdd l)) :
    let t := wordValues hten ((mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ {V V'} {v : V ⟶ V'}, (∀ l, IsColocal t (valueMap hten (𝟙 (((mapHo P ⋙ fibreToFiber _ _) ⋙
      fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht).obj (hoObj (O l)))) v)) → IsIso v := by
  obtain ⟨Φ, hΦ, ⟨u⟩, ⟨β⟩, ⟨β'⟩⟩ := exists_wordAction_crystals_iso Y hten ht hP hJ
  intro t V V' v hv
  let K := toSheafColours (spreadPrestack X B (Labels.{u} m))
  have : K.IsEquivalence := isEquivalence_underlyingToColours _
  let i (V) : K.obj (K.objPreimage (Φ.obj V)) ≅ Φ.obj V := K.objObjPreimageIso _
  let v₀ : K.objPreimage (Φ.obj V) ⟶ K.objPreimage (Φ.obj V') :=
    K.preimage ((i V).hom ≫ Φ.map v ≫ (i V').inv)
  have hv₀ : K.map v₀ = (i V).hom ≫ Φ.map v ≫ (i V').inv := K.map_preimage _
  have h : (i V).hom ≫ Φ.map v = K.map v₀ ≫ (i V').hom := by simp [hv₀]
  have : IsIso v₀ := isIso_of_characterFunctor X χ (fun _ => isZero_of_characters X χ hη hχ) v₀
    fun l => (isColocal_characterFunctor_iff X χ (hO (-l))).2 <|
      ((isColocal_map_valueMap_iff β).1 ((isColocal_wordValues_iff β' u).1 (hv (-l)))).of_iso
        (whiskerRightIso (i V) _) (whiskerRightIso (i V') _)
          ((comp_whiskerRight _ _ _).symm.trans ((congrArg (· ▷ _) h).trans
            (comp_whiskerRight _ _ _)))
  have : IsIso (Φ.map v) := (isIso_comp_left_iff (i V).hom _).1 (h ▸ inferInstance)
  exact isIso_of_reflects_iso v Φ

variable [IsAlgClosed k] [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)
  (hL : IsPerfectArtinStack (localSystems X B))
include hH hL

/-- **The values of crystals on the unit colour** form a full subcategory. -/
theorem fullyFaithful_wordValues_crystals :
    let t := wordValues hten ((mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht)
        ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    t.Full ∧ t.Faithful := by
  obtain ⟨Φ, hΦ, ⟨u⟩, -, ⟨β⟩⟩ := exists_wordAction_crystals_iso Y hten ht hP hJ
  obtain ⟨h⟩ := CoarseFunctor.nonempty_fullyFaithful_reductive hη hH hL (J := Labels.{u} m)
  have : (toSheafColours (spreadPrestack X B (Labels.{u} m))).IsEquivalence :=
    isEquivalence_underlyingToColours _
  exact fullyFaithful_wordValues β u (h.comp (.ofFullyFaithful (toSheafColours _)))

/-- **Colocal arrows for crystals** stay colocal under the action of crystals. -/
theorem isColocal_valueMap_crystals (N : qcohHo.obj (op (tuplesDeRham X (Labels.{u} m)))) :
    let w := (mapHo (underlyingPullback (spreadProj X B (Labels.{u} m)) ≫ P) ⋙
      fibreToFiber _ _) ⋙ fibreWord (actOn ⟨FinPtd.of 0, Fin.elim0⟩ m) ht
    let t := wordValues hten w ((mapHo J ⋙ fibreHoAt _ _ _).obj (hoObj (structureSheaf _)))
    ∀ {V V'} {v : V ⟶ V'}, IsColocal t v → IsColocal t (valueMap hten (𝟙 (w.obj N)) v) := by
  obtain ⟨Φ, hΦ, ⟨u⟩, -, ⟨β⟩⟩ := exists_wordAction_crystals_iso Y hten ht hP hJ
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFamily_moduleFamilyProj k
  let κ : toSheafColours (tuplesDeRham X (Labels.{u} m)) ⋙
      LanglandsSpectral.colourPullback (spreadProj X B (Labels.{u} m)) ≅
        sheafPullback (spreadProj X B (Labels.{u} m)) ⋙ toSheafColours _ :=
    underlyingToColoursIso (Prestack.isSymmetricMonoidalFunctor_pullback hq _)
  have : (toSheafColours (tuplesDeRham X (Labels.{u} m))).IsEquivalence :=
    isEquivalence_underlyingToColours _
  have key {V V'} (e : V ⟶ V') :
      IsColocal (LanglandsSpectral.colourPullback (spreadProj X B (Labels.{u} m))) e ↔
        IsColocal (sheafPullback (spreadProj X B (Labels.{u} m)) ⋙ toSheafColours _) e :=
    isColocal_map_iff (E := toSheafColours _) (E' := 𝟭 _) (Functor.rightUnitor _ ≪≫ κ.symm)
  intro w t V V' v hv
  exact (isColocal_wordValues_iff β u).2 ((isColocal_map_valueMap_iff β).2
    (((key _).1 (CoarseFunctor.isColocal_whiskerRight_reductive hη hH hL ((key _).2
      ((isColocal_wordValues_iff β u).1 hv)) ((toSheafColours _).obj N))).of_iso
        (whiskerLeftIso (Φ.obj V) (κ.app N).symm) (whiskerLeftIso (Φ.obj V') (κ.app N).symm)
          (whisker_exchange _ _)))

end SatakeTheory.Tori
