import Canon.Lemmas.InfinityCat.Operators.TensorComm
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Prestacks.Proofs.TensoredArrows
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.EquivalenceOnto
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Parts of the sheaves in the monoidal homotopy category

A part of the quasi-coherent sheaves on a prestack that is a stable category maps to the monoidal
homotopy category of the sheaves.  Pullbacks of sheaves in parts and tensor products with one sheaf
become those of the monoidal homotopy categories.

## Main definitions

* `SatakeTheory.CoarseFunctor.partColours`: the functor to the monoidal homotopy category.

## Main results

* `SatakeTheory.CoarseFunctor.nonempty_partColours_iso`: pullbacks.
* `SatakeTheory.CoarseFunctor.nonempty_partColours_tensor_iso`: tensor products with one sheaf.
-/

universe u

open CategoryTheory Limits Simplicial Opposite SSet InfinityCat DerivedGeometry
  DerivedGeometry.Prestack MonoidalCategory CartesianMonoidalCategory InfinityCat.Operators
  LanglandsSpectral

noncomputable section

namespace SatakeTheory.CoarseFunctor

variable {k : Type u} [Field k] [CharZero k] {Y Z : Prestack k}
  {S : (QCoh Y : SSet.{u + 1}).Subcomplex} {R : (QCoh Z : SSet.{u + 1}).Subcomplex}
  {hS : IsStableCategory (S : SSet.{u + 1})} {hR : IsStableCategory (R : SSet.{u + 1})} {f : Y ⟶ Z}

variable (hS) in
/-- Sheaves in a part of the sheaves, in the monoidal homotopy category. -/
abbrev partColours : StableHomotopy hS ⥤ sheafColours Y :=
  (hoFunctor.map S.ι).toFunctor ⋙ toSheafColours Y

/-- A full subcategory is one of the monoidal homotopy category. -/
theorem full_faithful_partColours {P : Set ((QCoh Y : SSet.{u + 1}) _⦋0⦌)}
    (h : S = InfinityCat.fullSubcomplex (QCoh Y : SSet.{u + 1}) P) :
    (partColours hS).Full ∧ (partColours hS).Faithful := by
  subst h
  have := quasicategory_qcoh Y
  have : (toSheafColours Y).IsEquivalence := isEquivalence_underlyingToColours (sheafTensor Y)
  have h := OneLabel.full_faithful_fullSubcomplex_ι P
  exact ⟨@Functor.Full.comp _ _ _ _ _ _ _ (toSheafColours Y) h.1 inferInstance,
    @Functor.Faithful.comp _ _ _ _ _ _ _ (toSheafColours Y) h.2 inferInstance⟩

/-- Pullback of sheaves in parts of the sheaves is pullback of sheaves. -/
theorem nonempty_partColours_iso {g : (R : SSet.{u + 1}) ⟶ S}
    (h : g ≫ S.ι = R.ι ≫ underlyingPullback f) :
    Nonempty (StableHomotopy.map hR hS g ⋙ partColours hS ≅ partColours hR ⋙ colourPullback f) := by
  have e : StableHomotopy.map hR hS g ⋙ (hoFunctor.map S.ι).toFunctor =
      (hoFunctor.map R.ι).toFunctor ⋙ sheafPullback f :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp g S.ι)).symm.trans
      ((congrArg (fun z => (hoFunctor.map z).toFunctor) h).trans
        (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp _ _)))
  exact ⟨eqToIso (congrArg (· ⋙ toSheafColours Y) e) ≪≫ Functor.isoWhiskerLeft
    (hoFunctor.map R.ι).toFunctor
      (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).symm⟩

/-- **Tensor products with a sheaf** in a part of the sheaves are those of the monoidal homotopy
category. -/
theorem nonempty_partColours_tensor_iso {J : sheafColours Z ⥤ hoFunctor.obj (QCoh Z : SSet.{u + 1})}
    (ε : J ⋙ toSheafColours Z ≅ 𝟭 _) {T} (hT : (sheafTensor Y).IsTensorProduct T)
    {K : (QCoh Y : SSet.{u + 1}) _⦋0⦌} {g : (QCoh Z : SSet.{u + 1}) ⟶ S}
    (h : g ≫ S.ι = lift (underlyingPullback f) (SSet.const K) ≫ T) :
    Nonempty ((J ⋙ (hoFunctor.map g).toFunctor) ⋙ partColours hS ≅
      colourPullback f ⋙ tensorRight ((toSheafColours Y).obj (hoObj K))) := by
  obtain ⟨i⟩ := nonempty_tensorRight_iso hT K
  have e : (hoFunctor.map g).toFunctor ⋙ (hoFunctor.map S.ι).toFunctor =
      sheafPullback f ⋙ (hoFunctor.map (lift (𝟙 _) (SSet.const K) ≫ T)).toFunctor :=
    (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp g S.ι)).symm.trans
      ((congrArg (fun z => (hoFunctor.map z).toFunctor) (h.trans (by
        rw [comp_lift_assoc, SSet.comp_const, Category.comp_id]))).trans
          (congrArg Cat.Hom.toFunctor (hoFunctor.map_comp (underlyingPullback f) _)))
  exact ⟨Functor.isoWhiskerLeft J (eqToIso (congrArg (· ⋙ toSheafColours Y) e) ≪≫
    Functor.isoWhiskerLeft (sheafPullback f) i.symm ≪≫
      Functor.isoWhiskerRight (underlyingToColoursIso (isSymmetricMonoidalFunctor_pullback f)).symm
        (tensorRight ((toSheafColours Y).obj (hoObj K)))) ≪≫
      Functor.isoWhiskerRight ε (colourPullback f ⋙ tensorRight ((toSheafColours Y).obj (hoObj K)))⟩

end SatakeTheory.CoarseFunctor

end
