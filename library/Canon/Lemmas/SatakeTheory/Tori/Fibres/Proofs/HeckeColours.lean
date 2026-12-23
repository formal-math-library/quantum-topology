import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ColourDiagonals
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.FusedColours

/-!
# Tuples of Hecke colours with different labels

Sheaves on the spread prestacks over several powers of the curve give a tuple of Hecke colours.  An
operation to one Hecke colour takes it to the tensor product of their pullbacks along the maps of
labels.  So the exterior product of two sheaves is the convolution of the two colours.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_heckeColours`: the tuple of colours and its operations.
* `SatakeTheory.exists_exteriorColours`: two colours and their exterior product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet
open LanglandsTheory.RanTuples (Labels)
open LanglandsSpectral (vertexSections toFibre toFamily sectionsOn sectionsPullback)
open LanglandsTheory.Sections (positionPoints positionOperation)
open LanglandsStatement.HeckeActionOperad (pairObject convolveMap actFirstMap leftLabel rightLabel)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  {Y : FactorisationOperad.{u + 1}}
  (hY : ∀ i j j', (Y.colour i).cluster j j') (hs : ∀ i, (Y.colour i).isHecke = true)
  {J : Fin (FactorisationOperad.toFinPtd.obj Y).card → Type u} (e : ∀ i, (Y.colour i).Label ≃ J i)
  {K : SSet.{u + 1}}

include hY hs in
/-- **A tuple of Hecke colours**: every operation to one Hecke colour takes it to the tensor product
of the pullbacks along the maps of labels. -/
theorem exists_heckeColours
    (V : ∀ i, K ⟶ (Prestack.QCoh (spreadPrestack X W (J i)) : SSet.{u + 1})) :
    ∃ w : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm Y) : SSet.{u + 1}),
      ∀ {n : ℕ} {f : Y ⟶ oneColour.{u} n true} {φ : ∀ i, J i → Labels.{u} n},
        (∀ i (h : f.index i = some (0 : Fin 1)) j,
          oneLabels n true (f.label i (0 : Fin 1) h j) = φ i (e i j)) → ∀ {r : ℕ}
        {i₀ : Fin r → Fin (FactorisationOperad.toFinPtd.obj Y).card}, StrictMono i₀ →
        (∀ i, positionMap FactorisationOperad.toFinPtd f i = some (0 : Fin 1) ↔
          i ∈ Set.range i₀) → ∀ {N}, IsTensorOfSheaves (fun j => V (i₀ j) ≫
            Prestack.underlyingPullback (spreadDiagonal X W (φ (i₀ j)))) N →
              Carries (representationFamily.proj X W) f w (N ≫ fromSpreadSheaves X W n) := by
  have := LanglandsSpectral.quasicategory_moduleBase k
  obtain ⟨a', ha'⟩ := exists_hom_vertexSections (ω := colourOperations X W)
    (β := colourAlgebras X W) (p := moduleFamilyProj k) (σ₀ := ComposableArrows.mk₀ Y)
    fun i => V i ≫ positionSections (moduleFamilyProj k) (colourSpread X W (κ := positionOperation
      (π := FactorisationOperad.toFinPtd) (ComposableArrows.mk₀ Y) i) (hY i) (hs i) (e i))
        (colourSpread_algebra X W _ _ _)
  have ha : (a' ≫ toFibre _ _ _ _) ≫ (fibre (representationFamily.proj X W) _).ι =
      a' ≫ toFamily _ _ _ _ :=
    (Category.assoc _ _ _).trans (congrArg (a' ≫ ·) (Subcomplex.lift_ι _ _))
  refine ⟨a' ≫ toFibre _ _ _ _, fun {n f φ} hf _ i₀ hi₀ hi N ⟨x, pr, t, h⟩ => ?_⟩
  refine carries_fromSpreadSheaves ha hi₀ hi (fun j => {
      space := _
      base := Prestack.dgPoints.algebra (spreadPrestack X W (J (i₀ j)))
      map := colourSpread X W (κ := positionOperation
        (π := FactorisationOperad.toFinPtd) (ComposableArrows.mk₀ Y) (i₀ j)) (hY (i₀ j))
          (hs (i₀ j)) (e (i₀ j))
      map_base := colourSpread_algebra X W _ _ _
      sections := V (i₀ j)
      valueAt_eq := ha' (i₀ j) })
    (g := fun j => Prestack.dgPointsMap (spreadDiagonal X W (φ (i₀ j))))
    (fun _ => Prestack.dgPointsMap_algebra _) (fun j => ?_) (x := x) (pr := pr) (t := t) ?_
  · exact isTransportedMap_colourSpread_diagonal (f := toInput ((hi (i₀ j)).2 ⟨j, rfl⟩))
      (cluster_oneOperation n true) (hY (i₀ j)) rfl (hs (i₀ j)) (oneLabels n true) (e (i₀ j))
      (hf (i₀ j) ((hi (i₀ j)).2 ⟨j, rfl⟩))
  · refine (congrArg (fun F => IsUniversalTransformation F _ _ _ x pr t)
      (funext fun j => ?_)).mp h
    exact (Category.assoc _ _ _).trans ((congrArg (V (i₀ j) ≫ ·) ((Subcomplex.lift_ι _ _).trans
      (congrArg (_ ≫ ·) (LanglandsTheory.sectionsPullback_dgPointsMap _).symm))).trans
        (Category.assoc _ _ _).symm)

variable {n r : ℕ}

/-- **Two Hecke colours and their exterior product**, which is their convolution. -/
theorem exists_exteriorColours {V : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} n)) :
      SSet.{u + 1})} {V' : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} r)) : SSet.{u + 1})}
    {N : K ⟶ (Prestack.QCoh (spreadPrestack X W (Labels.{u} (n + r + 1))) : SSet.{u + 1})}
    (h : IsTensorOfSheaves
      ![V ≫ Prestack.underlyingPullback (spreadDiagonal X W fun i : Labels.{u} n =>
          (ULift.up (leftLabel n r i.down) : Labels.{u} (n + r + 1))),
        V' ≫ Prestack.underlyingPullback (spreadDiagonal X W fun i : Labels.{u} r =>
          (ULift.up (rightLabel n r i.down) : Labels.{u} (n + r + 1)))] N) :
    ∃ d : K ⟶ (fibre (representationFamily.proj X W) (nerveEquiv.symm (pairObject n r).points) :
        SSet.{u + 1}),
      Carries (representationFamily.proj X W) (LanglandsTheory.keepFirst n r) d
        (V ≫ fromSpreadSheaves X W n) ∧
      Carries (representationFamily.proj X W)
        (HeckeActionOperad.Hom.points (actFirstMap n r)) d (V' ≫ fromSpreadSheaves X W r) ∧
      Carries (representationFamily.proj X W)
        (HeckeActionOperad.Hom.points (convolveMap n r)) d
          (N ≫ fromSpreadSheaves X W (n + r + 1)) := by
  let Y : FactorisationOperad.{u + 1} := (pairObject n r).points
  obtain ⟨d, hd⟩ := exists_heckeColours (X := X) (W := W) (Y := Y)
    (J := fun i => Labels.{u} (Y.colour i).size) (fun (i : Fin 2) _ _ => by
      match i with
      | 0 => trivial
      | 1 => trivial) (fun (i : Fin 2) => by
      match i with
      | 0 => rfl
      | 1 => rfl) (fun i => Equiv.ulift.symm)
    (Fin.cases (motive := fun i : Fin 2 => K ⟶ (Prestack.QCoh (spreadPrestack X W
      (Labels.{u} (Y.colour i).size)) : SSet.{u + 1})) V fun _ => V')
  refine ⟨d, hd (f := LanglandsTheory.keepFirst n r) (φ := Fin.cases (motive := fun i : Fin 2 =>
      Labels.{u} (Y.colour i).size → Labels.{u} n) id fun _ _ => ULift.up 0)
      (fun (i : Fin 2) h j => ?_) (Subsingleton.strictMono fun _ : Fin 1 => (0 : Fin 2))
      (fun (i : Fin 2) => ?_) (isTensorOfSheaves_one ?_),
    hd (f := HeckeActionOperad.Hom.points (actFirstMap n r)) (φ := Fin.cases (motive := fun i :
      Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} r) (fun _ => ULift.up 0) fun _ => id)
      (fun (i : Fin 2) h j => ?_) (Subsingleton.strictMono fun _ : Fin 1 => (1 : Fin 2))
      (fun (i : Fin 2) => ?_) (isTensorOfSheaves_one ?_),
    hd (f := HeckeActionOperad.Hom.points (convolveMap n r)) (φ := Fin.cases (motive := fun i :
      Fin 2 => Labels.{u} (Y.colour i).size → Labels.{u} (n + r + 1))
      (fun i => ULift.up (leftLabel n r i.down)) fun _ i => ULift.up (rightLabel n r i.down))
      (fun (i : Fin 2) h j => ?_) (i₀ := id) strictMono_id
      (fun a => ⟨fun _ => ⟨a, rfl⟩, fun _ => rfl⟩) ?_⟩
  · match i, h with
    | 0, _ => rfl
  · match i with
    | 0 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
    | 1 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
  · exact (congrArg (AreNaturallyEquivalent · V) ((congrArg (V ≫ ·) ((congrArg _
      (spreadDiagonal_id X W)).trans (Prestack.underlyingPullback_id _))).trans
        (Category.comp_id _))).mpr (areNaturallyEquivalent_refl _)
  · match i, h with
    | 1, _ => rfl
  · match i with
    | 0 => exact ⟨(nomatch ·), fun ⟨_, h⟩ => nomatch h⟩
    | 1 => exact ⟨fun _ => ⟨0, rfl⟩, fun _ => rfl⟩
  · exact (congrArg (AreNaturallyEquivalent · V') ((congrArg (V' ≫ ·) ((congrArg _
      (spreadDiagonal_id X W)).trans (Prestack.underlyingPullback_id _))).trans
        (Category.comp_id _))).mpr (areNaturallyEquivalent_refl _)
  · match i with
    | 0 => rfl
    | 1 => rfl
  · refine (congrArg (fun F => IsTensorOfSheaves F N) (funext fun (j : Fin 2) => ?_)).mp h
    match j with
    | 0 => exact (Matrix.cons_val_zero _ _).trans rfl
    | 1 => exact (Matrix.cons_val_one _ _).trans rfl

end SatakeTheory

end
