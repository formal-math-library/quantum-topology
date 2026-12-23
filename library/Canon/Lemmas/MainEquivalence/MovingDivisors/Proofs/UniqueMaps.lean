import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.RegularSections
import Canon.Lemmas.MainEquivalence.Push.PartPoints
import Canon.Lemmas.MainEquivalence.Zeros.SmoothZeros

/-!
# Maps of modifications are unique

A section of a line with finitely many zeros has a regular equation on every torsor, so that two
maps of torsors that agree where it is invertible are equal. Hence the modifications of a bundle at
the zeros of a section have no automorphisms.

## Main results

* `MainEquivalence.SectionOfLine.HasDegree.mapOver_ext`: maps of torsors.
* `MainEquivalence.SectionOfLine.HasDegree.faithful_modifications`: modifications.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsSpectral DerivedGeometry LanglandsStatement
open DerivedGeometry.ClassicalPrestack SatakeTheory.MainEquivalence
open AlgebraicGeometry.SchemeTorsor (MapOver)
open scoped MonObj

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {S A : CommAlgCat.{u} k}
  {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
  {m : ℕ} (hs : s.HasDegree m)

include hs

omit [IsAlgClosed k] [IsSmoothProjectiveCurve X.hom] in
/-- Changes of the family keep the number of zeros. -/
theorem SectionOfLine.HasDegree.pullback (f : S ⟶ A) :
    (s.pullback (X ◁ (algSpec (.of k)).map f.op)).HasDegree m := fun K _ _ _ y => by
  obtain ⟨x, hx⟩ := hs K (y ≫ (algSpec (.of k)).map f.op)
  exact ⟨x, hx.of_mapOver (s := s) (MonoidalCategory.whiskerLeft_comp ..) (.ofPullback ℓ _)
    ((MapOver.ofPullback _ _).comp (.ofPullback ℓ _)) rfl (Category.assoc _ _ _)⟩

variable {G : Over (Spec (CommRingCat.of k))} [GrpObj G] [IsAffineHom G.hom]

/-- **Maps of torsors that agree on the part without zeros** are equal. -/
theorem SectionOfLine.HasDegree.mapOver_ext (f : S ⟶ A)
    {T : SchemeTorsor G (X ⊗ (algSpec (.of k)).obj (op A))} {Y : Over (Spec (CommRingCat.of k))}
    {q : _ ⟶ Y} {Q : SchemeTorsor G Y} {t t' : MapOver q T Q}
    (h : T.pullbackFst (s.partMap f) ≫ t.hom = T.pullbackFst (s.partMap f) ≫ t'.hom) : t = t' := by
  let L := ℓ.pullback (X ◁ (algSpec (.of k)).map f.op)
  let σ : SectionOfLine L := s.pullback _
  have hT := T.isPullback_prodFst L
  have := L.flat
  have := L.surjective
  have := L.locallyOfFinitePresentation
  have := T.flat
  have h₁ := hT.map (Over.forget _)
  have : Flat (T.prodFst L).left := MorphismProperty.of_isPullback h₁.flip L.flat
  have : Surjective (T.prodFst L).left := MorphismProperty.of_isPullback h₁.flip L.surjective
  have : LocallyOfFinitePresentation (T.prodFst L).left :=
    MorphismProperty.of_isPullback h₁.flip L.locallyOfFinitePresentation
  have : Flat (T.prodSnd L).left := MorphismProperty.of_isPullback h₁ T.flat
  have : Epi (T.prodFst L) := Over.epi_of_epi_left _
  have hr : HasRegularEquations ((lineZero k).comap (T.prodSnd L ≫ σ.toFun).left) := by
    rw [Over.comp_left, Scheme.IdealSheafData.comap_comp]
    exact (hs.pullback f).hasRegularEquations.comap _
  refine MapOver.ext ((cancel_epi (T.prodFst L)).1 (hr.torsor_hom_ext ?_ fun {V} y u hu => ?_))
  · rw [Category.assoc, Category.assoc, t.isPullback.w, t'.isPullback.w]
  · obtain ⟨a, ha⟩ := s.exists_partMap_eq (s' := σ) (.ofPullback ℓ _) rfl
      ((Category.assoc y (T.prodSnd L) σ.toFun).trans hu)
    obtain ⟨z, hz, -⟩ := (T.isPullback_pullbackFst (s.partMap f)).exists_lift (y ≫ T.prodFst L) a
      (by rw [ha, Category.assoc, Category.assoc, hT.w])
    rw [← Category.assoc, ← Category.assoc, ← hz, Category.assoc, h, Category.assoc]

/-- Maps of bundles that agree on the part without zeros are equal. -/
theorem SectionOfLine.HasDegree.bunPoint_hom_ext {b b' : BunPoint X G} (f : S ⟶ b'.algebra)
    {t t' : b ⟶ b'} (h : t.map = t'.map) (ht : b'.torsor.pullbackFst (s.partMap f) ≫ t.torsor.hom =
      b'.torsor.pullbackFst (s.partMap f) ≫ t'.torsor.hom) : t = t' := by
  obtain ⟨a, t⟩ := t
  obtain ⟨a', t'⟩ := t'
  obtain rfl : a = a' := h
  obtain rfl : t = t' := hs.mapOver_ext f ht
  rfl

/-- **Modifications have at most one map** over each map of algebras. -/
theorem SectionOfLine.HasDegree.faithful_modifications (E : BunPoint X G) (g : E.algebra ⟶ S) :
    (s.modifications E g).p.Faithful where
  map_injective {a b t t'} h := by
    have h₁ : t.fst.fst.map = t'.fst.fst.map := h
    have h₂ : t.fst.snd = t'.fst.snd := by
      have e := FiberProductPoint.isHomLift_snd t.fst
      have e' := FiberProductPoint.isHomLift_snd t'.fst
      refine CategoryOfElements.ext _ _ _ ((@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ e).trans
        (Eq.trans ?_ (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ e').symm))
      exact congrArg (_ ≫ · ≫ _) h₁
    have h₃ : t.snd = t'.snd := by
      have e := FiberProductPoint.isHomLift_snd t
      have e' := FiberProductPoint.isHomLift_snd t'
      refine CategoryOfElements.ext _ _ _ ((@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ e).trans
        (Eq.trans ?_ (@IsHomLift.fac' _ _ _ _ _ _ _ _ _ _ _ e').symm))
      exact congrArg (_ ≫ · ≫ _) h₁
    have h₄ := (cancel_mono b.iso.hom).1 (t.w.trans ((congrArg (fun z => a.iso.hom ≫ (pointsTo
      (Z := partialBundles s.partToBase G) (s.partBundle E g)).map z) h₃).trans t'.w.symm))
    refine FiberProductPoint.Hom.ext (FiberProductPoint.Hom.ext (hs.bunPoint_hom_ext
      (b.fst.snd.2 ≫ b.fst.iso.inv) h₁ ?_) h₂) h₃
    exact (PartialBundle.restrictionMap_hom_fst ..).symm.trans
      ((congrArg (fun z => z.torsor.hom ≫ a.fst.fst.torsor.pullbackFst _) h₄).trans
        (PartialBundle.restrictionMap_hom_fst ..))

end MainEquivalence

end
