import Canon.Lemmas.SatakeTheory.CoarseFunctor.Existence.Proofs.PlainActions
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Vanishing.Proofs.CrystalDuality
import Canon.Lemmas.SatakeTheory.HeckeAssembly.TensorPairs
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeAction
import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.ModuleSheaves

/-!
# Actions of colours on sheaves on local systems

In the spectral family the modules with labels are the quasi-coherent sheaves on local systems with
a tuple of points.  On homotopy categories, the labels are changed by pullback of sheaves, and a
colour acts by the tensor product with the pullback of its sheaf.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.moduleColours`: modules as sheaves.
* `SatakeTheory.CoarseFunctor.nonempty_labels_iso`: the change of labels.
* `SatakeTheory.CoarseFunctor.nonempty_colourAction_iso`: the actions of colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
  DerivedGeometry.Prestack InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators
  LanglandsSpectral LanglandsSpectral.RankOne
open LanglandsTheory.ModuleLabels (fromTupleSheaves isEquivalence_fromTupleSheaves)
open LanglandsTheory.RanTuples (Labels)
open InfinityCat.SegalFibration (mapHo mapHo_comp)

noncomputable section

namespace SatakeTheory.CoarseFunctor

open NewLabels

section Equivalences

/-- A square of functors between equivalences, on homotopy categories. -/
theorem nonempty_mapHo_inv_iso {A B A' B' : SSet.{u}} [Quasicategory A] [Quasicategory B]
    [Quasicategory A'] [Quasicategory B'] {e : A ⟶ A'} {e' : B ⟶ B'} [(mapHo e).IsEquivalence]
    [(mapHo e').IsEquivalence] {f : A ⟶ B} {f' : A' ⟶ B'}
    (h : AreNaturallyEquivalent (e ≫ f') (f ≫ e')) :
    Nonempty (mapHo f' ⋙ (mapHo e').inv ≅ (mapHo e).inv ⋙ mapHo f) := by
  obtain ⟨i⟩ := h.nonempty_iso_hoFunctor
  let j : mapHo e ⋙ mapHo f' ≅ mapHo f ⋙ mapHo e' :=
    eqToIso (mapHo_comp e f').symm ≪≫ i ≪≫ eqToIso (mapHo_comp f e')
  let E := (mapHo e).asEquivalence
  let E' := (mapHo e').asEquivalence
  exact ⟨(Functor.leftUnitor _).symm ≪≫ Functor.isoWhiskerRight E.counitIso.symm _ ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft (mapHo e).inv
      ((Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight j _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft (mapHo f) E'.unitIso.symm ≪≫ Functor.rightUnitor _)⟩

end Equivalences

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

section Modules

variable (X W) in
/-- Sheaves on local systems with a tuple of points, as modules with labels. -/
def tupleModules (n : ℕ) :
    (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
      modulesOver (plainProj (spectralFamily.proj X W)) n :=
  fromTupleSheaves X W n ≫ (plainFibreIso _ (PlainOperator.moduleObject n)).inv

variable (X W) in
theorem isEquivalence_tupleModules (n : ℕ) : IsEquivalence (tupleModules X W n) := by
  have h := isEquivalence_fromTupleSheaves X W n
  have := h.2.1
  exact h.comp (@isEquivalence_of_isIso _ _ _ (Iso.isIso_inv (plainFibreIso
    (spectralFamily.proj X W) (PlainOperator.moduleObject n))) _)

variable (X W) in
theorem tupleModules_comp_iso (n : ℕ) :
    tupleModules X W n ≫ (plainFibreIso _ _).hom = fromTupleSheaves X W n :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Iso.inv_hom_id _)).trans (Category.comp_id _))

/-- Families of modules in the family of local systems. -/
theorem areNaturallyEquivalent_tupleModules {K : SSet.{u + 1}} {n : ℕ}
    {z : K ⟶ modulesOver (plainProj (spectralFamily.proj X W)) n}
    {N : K ⟶ (QCoh (localSystemsWithTuples X W (ULift.{u} (Fin n))) : SSet.{u + 1})}
    (h : AreNaturallyEquivalent (z ≫ (plainFibreIso _ _).hom) (N ≫ fromTupleSheaves X W n)) :
    AreNaturallyEquivalent z (N ≫ tupleModules X W n) := by
  refine areNaturallyEquivalent_of_comp_isIso
    (plainFibreIso _ (PlainOperator.moduleObject n)).isIso_hom ?_
  exact (congrArg (AreNaturallyEquivalent _) ((Category.assoc _ _ _).trans
    (congrArg (N ≫ ·) (tupleModules_comp_iso X W n)))).mpr h

/-- **Labels of modules** are changed by pullback of sheaves. -/
theorem areNaturallyEquivalent_labels {m n : ℕ}
    {f : PlainOperator.moduleObject.{u + 1} m ⟶ PlainOperator.moduleObject n}
    {p : modulesOver (plainProj (spectralFamily.proj X W)) m ⟶ modulesOver _ n}
    (h : Carries (plainProj (spectralFamily.proj X W)) f (𝟙 _) p) :
    AreNaturallyEquivalent (tupleModules X W m ≫ p) (underlyingPullback (tupleChange X W
      (moduleLabelMap (PlainOperator.toHecke.map f))) ≫ tupleModules X W n) := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have h₁ := Carries.comp_plainFibreIso hQ (h.precomp (tupleModules X W m))
  have e := (congrArg (· ≫ (plainFibreIso _ (PlainOperator.moduleObject m)).hom)
    (Category.comp_id (tupleModules X W m))).trans (tupleModules_comp_iso X W m)
  exact areNaturallyEquivalent_tupleModules
    (((congrArg (Carries _ _ · _) e).mp h₁).unique hQ (Tori.carries_fromTupleSheaves X W _))

variable [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}

/-- **The action of a colour on modules** is the tensor product with the pullback of its sheaf. -/
theorem areNaturallyEquivalent_colourAction {Q : NewLabels.{u + 1} 0}
    {O : (QCoh (spreadPrestack X W (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌} {s t : ℕ}
    {f : (⟨colour.obj Q, s⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject t}
    {e : Fin (Q.card + 1) → Fin t} (he : HeckeActionOperad.Hom.act f (0 : Fin 1) = some e)
    {a : modulesOver (plainProj (spectralFamily.proj X W)) s ⟶ modulesOver _ t}
    (ha : IsColourAction (plainProj (spectralFamily.proj X W))
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W) ((fromSpreadSheaves X W Q.card).app _ O)
        f a) {T} (hT : (qcohMonoidal hm
          (localSystemsWithTuples X W (ULift.{u} (Fin t)))).IsTensorProduct T) :
    AreNaturallyEquivalent (tupleModules X W s ≫ a)
      ((underlyingPullback (tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map f))) ≫
        lift (𝟙 _) (SSet.const ((underlyingPullback (restrictToPoints X W e)).app _ O)) ≫ T) ≫
          tupleModules X W t) := by
  have hQ := SpectralFibration.isCoCartesianFibration_spectralFamily X W
  have hR := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  obtain ⟨g, hg, hg'⟩ := ha.exists_isPair hQ hR (spectralFamily.keepColours_proj X W)
    (tupleModules X W s)
  let N := underlyingPullback (tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map f))) ≫
    lift (𝟙 _) (SSet.const ((underlyingPullback (restrictToPoints X W e)).app _ O)) ≫ T
  have hN : lift (𝟙 _ ≫ underlyingPullback (tupleChange X W
      (moduleLabelMap (PlainOperator.toHecke.map f)))) (SSet.const O ≫
        underlyingPullback (restrictToPoints X W e)) ≫ T = N := by
    refine Eq.trans ?_ (comp_lift_assoc _ _ _ _).symm
    exact congrArg (· ≫ T) (congrArg₂ lift ((Category.id_comp _).trans (Category.comp_id _).symm)
      ((SSet.const_comp _ _).trans (SSet.comp_const _ _).symm))
  obtain ⟨_, _, _, ht⟩ := exists_isPointwiseTensorOf_pair (C := qcohMonoidal hm _) hT
    ((congrArg (AreNaturallyEquivalent _) hN).mp
      (areNaturallyEquivalent_tensor_comm (C := qcohMonoidal hm _) hT _ _))
  refine areNaturallyEquivalent_tupleModules (hg'.unique hQ (carries_heckeAction
    (f := PlainOperator.toHecke.map f) he ?_ ht))
  exact (congrArg₂ (IsPair (spectralFamily.keepColours_proj X W) _ · · g) (SSet.const_comp _ _).symm
    ((tupleModules_comp_iso X W s).trans (Category.id_comp _).symm)).mp hg

variable (X W hm) in
/-- Modules with labels as sheaves on local systems with a tuple of points. -/
def moduleColours (n : ℕ) :
    Truncated.HomotopyCategory ((truncation 2).obj
      (modulesOver (plainProj (spectralFamily.proj X W)) n)) ⥤
        ColoursQCoh hm (localSystemsWithTuples X W (ULift.{u} (Fin n))) :=
  have : (mapHo (tupleModules X W n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_tupleModules X W n)
  (mapHo (tupleModules X W n)).inv ⋙ hoToColours hm _

instance (n : ℕ) : (moduleColours X W hm n).IsEquivalence := by
  have : (mapHo (tupleModules X W n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_tupleModules X W n)
  have := isEquivalence_underlyingToColours (qcohMonoidal hm
    (localSystemsWithTuples X W (ULift.{u} (Fin n))))
  exact Functor.isEquivalence_trans (mapHo (tupleModules X W n)).inv (hoToColours hm _)

/-- **Labels of modules** are changed by pullback of sheaves, on homotopy categories. -/
theorem nonempty_labels_iso {m n : ℕ}
    {f : PlainOperator.moduleObject.{u + 1} m ⟶ PlainOperator.moduleObject n}
    {p : modulesOver (plainProj (spectralFamily.proj X W)) m ⟶ modulesOver _ n}
    (h : Carries (plainProj (spectralFamily.proj X W)) f (𝟙 _) p) :
    Nonempty (mapHo p ⋙ moduleColours X W hm n ≅ moduleColours X W hm m ⋙ pullbackColourMap hm
      (tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map f)))) := by
  have hE (n : ℕ) : (mapHo (tupleModules X W n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_tupleModules X W n)
  have := hE m
  have := hE n
  have := (isEquivalence_tupleModules X W m).1
  have := (isEquivalence_tupleModules X W m).2.1
  have := (isEquivalence_tupleModules X W n).1
  have := (isEquivalence_tupleModules X W n).2.1
  obtain ⟨i⟩ := nonempty_mapHo_inv_iso (areNaturallyEquivalent_labels h)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i (hoToColours hm _) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Tori.hoToColoursSquare hm _) ≪≫
      (Functor.associator _ _ _).symm⟩

/-- **The action of a colour** is the tensor product with the pullback of its sheaf, on homotopy
categories. -/
theorem nonempty_colourAction_iso {Q : NewLabels.{u + 1} 0}
    {O : (QCoh (spreadPrestack X W (Labels.{u} Q.card)) : SSet.{u + 1}) _⦋0⦌} {s t : ℕ}
    {f : (⟨colour.obj Q, s⟩ : PlainOperator.{u + 1}) ⟶ PlainOperator.moduleObject t}
    {e : Fin (Q.card + 1) → Fin t} (he : HeckeActionOperad.Hom.act f (0 : Fin 1) = some e)
    {a : modulesOver (plainProj (spectralFamily.proj X W)) s ⟶ modulesOver _ t}
    (ha : IsColourAction (plainProj (spectralFamily.proj X W))
      (pullback.fst _ _ ≫ spectralFamily.keepColours X W) ((fromSpreadSheaves X W Q.card).app _ O)
        f a) :
    Nonempty (mapHo a ⋙ moduleColours X W hm t ≅ moduleColours X W hm s ⋙ pullbackColourMap hm
      (tupleChange X W (moduleLabelMap (PlainOperator.toHecke.map f))) ⋙
        tensorRight ((hoToColours hm _).obj
          (hoObj ((underlyingPullback (restrictToPoints X W e)).app _ O)))) := by
  have hE (n : ℕ) : (mapHo (tupleModules X W n)).IsEquivalence :=
    isEquivalence_hoFunctor_map (isEquivalence_tupleModules X W n)
  have := hE s
  have := hE t
  have := (isEquivalence_tupleModules X W s).1
  have := (isEquivalence_tupleModules X W s).2.1
  have := (isEquivalence_tupleModules X W t).1
  have := (isEquivalence_tupleModules X W t).2.1
  obtain ⟨T, hT⟩ := exists_tensorProduct
    (qcohMonoidal hm (localSystemsWithTuples X W (ULift.{u} (Fin t))))
  obtain ⟨i⟩ := nonempty_mapHo_inv_iso (areNaturallyEquivalent_colourAction he ha hT)
  obtain ⟨j⟩ := nonempty_tensorRight_iso (C := qcohMonoidal hm _) hT
    ((underlyingPullback (restrictToPoints X W e)).app _ O)
  exact ⟨(Functor.associator _ _ _).symm ≪≫ Functor.isoWhiskerRight i (hoToColours hm _) ≪≫
    Functor.associator _ _ _ ≪≫ Functor.isoWhiskerLeft _ (Functor.isoWhiskerRight
      (eqToIso (mapHo_comp _ _)) _ ≪≫ Functor.associator _ _ _ ≪≫
        Functor.isoWhiskerLeft _ j.symm ≪≫ (Functor.associator _ _ _).symm ≪≫
          Functor.isoWhiskerRight (Tori.hoToColoursSquare hm _) _ ≪≫ Functor.associator _ _ _) ≪≫
            (Functor.associator _ _ _).symm⟩

end Modules

end SatakeTheory.CoarseFunctor
