import Canon.Lemmas.SatakeTheory.Tori.Fibres.Proofs.HeckeColours
import Canon.Lemmas.SatakeTheory.Tori.Localisation.NewColours
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ColourPairs
import Canon.Lemmas.SatakeTheory.Tori.Orbit.ModuleOrbits
import Canon.Lemmas.SatakeTheory.Tori.Orbit.OrbitColimits

/-!
# The tensor product with a fixed colour, on sheaves

Representations over colours with labels `J` are sheaves on the spread prestack `B_{X^J}`.  The
tensor product with a colour with further labels `Q`, given by a sheaf `C` on `B_{X^Q}`, takes such
a sheaf to its exterior product with `C`, a sheaf on the spread prestack of the union of `J`
and `Q`.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.2.

## Main results

* `SatakeTheory.exists_coloursOver_of_spreadSheaves`: sheaves as objects over colours.
* `SatakeTheory.IsTensorWithColour.areNaturallyEquivalent_sheaves`: the tensor product with a colour
  is the exterior product.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory
  CartesianMonoidalCategory DerivedGeometry InfinityCat LanglandsStatement SSet LanglandsTheory
open LanglandsTheory.RanTuples (Labels wholeObj)
open LanglandsStatement.HeckeActionOperad (leftLabel rightLabel)

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}

variable (X W) in
/-- **Sheaves on the spread prestack are the objects over one Hecke colour**, also over a category
of colours. -/
theorem exists_coloursOver_of_spreadSheaves {D : Type (u + 1)} [Category.{0} D]
    (F : D ⥤ FactorisationOperad.{u + 1}) {d : D} {m : ℕ} (hd : F.obj d = wholeObj.{u} m) :
    ∃ E : (Prestack.QCoh (spreadPrestack X W (Labels m)) : SSet.{u + 1}) ⟶
        fibre (pullback.snd (representationFamily.proj X W) (nerveMap F)) (nerveEquiv.symm d),
      IsEquivalence E ∧
        E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W m ≫ (fibre _ _).ι := by
  obtain ⟨e, he⟩ := exists_fibre_iso_of_isPullback (IsPullback.of_hasPullback
    (representationFamily.proj X W) (nerveMap F)) (s := nerveEquiv.symm d)
    (v := nerveEquiv.symm (wholeObj.{u} m)) (ComposableArrows.ext₀ hd)
  have := (LanglandsSpectral.isCoCartesianFibration_representationFamily X W).1
  have h := isEquivalence_fromSpreadSheaves X W m
  have := h.2.1
  refine ⟨fromSpreadSheaves X W m ≫ e.inv, h.comp (isEquivalence_of_isIso e.inv), ?_⟩
  rw [Category.assoc, ← he, e.inv_hom_id_assoc]

/-- What is carried along a component is a transport of objects at a fixed index. -/
theorem Carries.isTransportOf_app {O D : Type u} [Category.{0} O] [Category.{0} D] {K Y : SSet.{u}}
    {q : Y ⟶ nerve O} {F G : D ⥤ O} {α : F ⟶ G} {x : D}
    {a : K ⟶ (fibre q (nerveEquiv.symm (F.obj x)) : SSet.{u})}
    {b : K ⟶ (fibre q (nerveEquiv.symm (G.obj x)) : SSet.{u})} (h : Carries q (α.app x) a b) :
    IsTransportOf q α (SSet.const (nerveEquiv.symm x)) (a ≫ (fibre q _).ι)
      (b ≫ (fibre q _).ι) := by
  obtain ⟨H, ⟨hH, hHe⟩, h₀, h₁⟩ := h
  exact ⟨H, hH.trans (const_whiskerRight_nerveHomotopy α x _).symm, h₀, h₁, hHe⟩

open NewLabels in
/-- **The tensor product with a fixed colour is the exterior product** of sheaves. -/
theorem IsTensorWithColour.areNaturallyEquivalent_sheaves {J Q : NewLabels.{u + 1} 0}
    {B : (Prestack.QCoh (spreadPrestack X W (Labels Q.card)) : SSet.{u + 1}) _⦋0⦌} {v T}
    (h : IsTensorWithColour (representationFamily.proj X W) (Q := Q)
      ((fromSpreadSheaves X W Q.card).app _ B) v T)
    {E : (Prestack.QCoh (spreadPrestack X W (Labels J.card)) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap colour)) (nerveEquiv.symm J)}
    (hE : E ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W J.card ≫ (fibre _ _).ι)
    {E' : (Prestack.QCoh (spreadPrestack X W (Labels (J.card + Q.card + 1))) : SSet.{u + 1}) ⟶
      fibre (pullback.snd (representationFamily.proj X W) (nerveMap _)) (nerveEquiv.symm J)}
    (hE' : E' ≫ (fibre _ _).ι ≫ pullback.fst _ _ = fromSpreadSheaves X W _ ≫ (fibre _ _).ι)
    {N : (Prestack.QCoh (spreadPrestack X W (Labels J.card)) : SSet.{u + 1}) ⟶
      Prestack.QCoh (spreadPrestack X W (Labels (J.card + Q.card + 1)))}
    (hN : IsTensorOfSheaves
      ![Prestack.underlyingPullback (spreadDiagonal X W fun i : Labels.{u} J.card =>
          (ULift.up (leftLabel J.card Q.card i.down) : Labels.{u} (J.card + Q.card + 1))),
        SSet.const ((Prestack.underlyingPullback (spreadDiagonal X W fun i : Labels.{u} Q.card =>
          (ULift.up (rightLabel J.card Q.card i.down) :
            Labels.{u} (J.card + Q.card + 1)))).app _ B)] N) :
    AreNaturallyEquivalent (E ≫ InfinityCat.fibreMap T h.comp_snd _) (N ≫ E') := by
  have hr := LanglandsSpectral.isCoCartesianFibration_representationFamily X W
  obtain ⟨d, hd₁, hd₂, hd₃⟩ := exists_exteriorColours (V := 𝟙 _) (V' := SSet.const B) (N := N)
    (by rwa [Category.id_comp, SSet.const_comp])
  let a := E ≫ (fibre _ _).ι
  let L : NewLabels.{u + 1} 0 ⥤ NewLabels.{u + 1} 0 × NewLabels.{u + 1} 0 :=
    CategoryTheory.Prod.sectL _ Q
  have ha : SSet.const (nerveEquiv.symm (J, Q)) =
      a ≫ withFixed (representationFamily.proj X W) Q := by
    have h₀ : a ≫ pullback.snd _ _ = SSet.const (nerveEquiv.symm J) :=
      (Category.assoc _ _ _).trans ((congrArg (E ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
    refine Eq.trans ?_ ((congrArg (· ≫ nerveMap L) h₀.symm).trans (Category.assoc _ _ _))
    exact (congrArg SSet.const (ComposableArrows.ext₀ rfl)).trans (SSet.const_comp _ _).symm
  have h₁ := (Carries.isTransportOf_app (α := NewLabels.keepLabels) (x := (J, Q)) (a := d)
    (b := 𝟙 _ ≫ fromSpreadSheaves X W J.card) hd₁).of_eq (e' := a ≫ pullback.fst _ _) ha rfl
      ((congrArg (· ≫ _) (Category.id_comp _)).trans (hE.symm.trans (Category.assoc _ _ _).symm))
  have h₂ := (Carries.isTransportOf_app (α := NewLabels.keepFurther) (x := (J, Q)) (a := d)
    (b := SSet.const B ≫ fromSpreadSheaves X W Q.card) hd₂).of_eq
      (e' := a ≫ SSet.const ((fromSpreadSheaves X W Q.card).app _ B).1) ha rfl
        ((Category.assoc _ _ _).trans ((SSet.const_comp _ _).trans (comp_const _ _).symm))
  have h₃ := (Carries.isTransportOf_app (α := NewLabels.convolve) (x := (J, Q)) (a := d)
    (b := N ≫ fromSpreadSheaves X W (J.card + Q.card + 1)) hd₃).of_eq ha rfl rfl
  have key := h.equivalent hr (splitsFibre_keepColour X W) (fun i => match i with
    | 0 => h₁
    | 1 => h₂) h₃
  refine areNaturallyEquivalent_of_fibre (CatTransfer.areNaturallyEquivalentOver_symm
    (hr.of_isPullback (.of_hasPullback _ _)) (areNaturallyEquivalentOver_of_isPullback
      (.of_hasPullback _ _) hr ?_ ?_))
  · have hc {K : SSet.{u + 1}} (c : K ⟶ (fibre (pullback.snd (representationFamily.proj X W)
        (nerveMap (CategoryTheory.Prod.sectL _ Q ⋙ union ⋙ colour))) (nerveEquiv.symm J) :
          SSet.{u + 1})) : (c ≫ (fibre _ _).ι) ≫ pullback.snd _ _ = SSet.const _ :=
      (Category.assoc _ _ _).trans ((congrArg (c ≫ ·) (fibre_ι_comp _ _)).trans (comp_const _ _))
    exact (hc _).trans (hc _).symm
  · refine (congrArg₂ (AreNaturallyEquivalentOver (representationFamily.proj X W)) ?_ ?_).mp key
    · exact (Category.assoc _ _ _).trans ((congrArg (N ≫ ·) hE'.symm).trans (by
        simp only [Category.assoc]))
    · have e := congrArg (E ≫ · ≫ pullback.fst _ _)
        (Straightening.fibreMap_ι T h.comp_snd (nerveEquiv.symm J))
      simpa only [a, Category.assoc] using e.symm

end SatakeTheory

end
