import Canon.Lemmas.DerivedGeometry.BaseChange.LeftFibrationSquares
import Canon.Lemmas.DerivedGeometry.ClassifyingStack.Sections.Exists
import Canon.Lemmas.SatakeTheory.RankOne.DerivedGeometry.PerfectStacks.Proofs.QuotientAtlas

/-!
# The pushforward of the structure sheaf to a quotient stack comes from the classifying stack

The atlas of `X/G` is, up to equivalence, the base change along `X/G ⟶ pt/G` of the slice of
`pt/G` under the trivial torsor, an affine left fibration.  Pushforward along it commutes with
pullback, so `q_* 𝟙` is the pullback of the pushforward of the structure sheaf of the slice.

See more: BFN, proof of Proposition 3.21.

## Main results

* `DerivedGeometry.Prestack.exists_isIso_exchangeMap_unit_of_isPullback`: base change at `𝟙`.
* `DerivedGeometry.Prestack.nonempty_iso_pushforward_unit_of_isPullback`: base change of `p_* 𝟙`.
* `DerivedGeometry.IsQuotientStack.exists_iso_pushforward_unit`: the quotient stack.
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite SSet InfinityCat
open InfinityCat.SymmetricMonoidalInfinityCategory InfinityCat.Operators

namespace SatakeTheory.RankOne.DerivedGeometry

open _root_.DerivedGeometry

variable {k : Type u} [Field k] [CharZero k] [Quasicategory (DGAlgebra k)]
  (hm : IsCoCartesianFamily (moduleFamilyProj k))

/-- **The exchange map at the unit of a pullback square of an affine left fibration** is
invertible. -/
theorem Prestack.exists_isIso_exchangeMap_unit_of_isPullback {P B Y Z : Prestack k} (p : P ⟶ B)
    (hp : leftFibrations (Prestack.Hom.points p)) (ha : IsAffineMorphism (Prestack.Hom.points p))
    (f : Z ⟶ B)
    {a : Y ⟶ P} {p' : Y ⟶ Z} (w : a ≫ p = p' ≫ f)
    (hsq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points p') (Prestack.Hom.points p)
      (Prestack.Hom.points f))
    {ΓP : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm P)) ⥤
      Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm B))}
    (adjP : pullbackColourMap hm p ⊣ ΓP)
    {Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Y)) ⥤
      Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))}
    (adj : pullbackColourMap hm p' ⊣ Γ) :
    ∃ e : pullbackColourMap hm f ⋙ pullbackColourMap hm p' ≅
        pullbackColourMap hm p ⋙ pullbackColourMap hm a,
      IsIso (CategoryTheory.Adjunction.exchangeMap adjP adj e.hom (𝟙_ _)) := by
  have hT := isEquivalence_toAnimated (k := k)
  have hpd := Prestack.leftFibrations_dgPointsMap p hp
  have had := Prestack.isAffineMorphism_dgPointsMap p hp hT ha
  have hq₁ : IsCoCartesianFibration (moduleOneProj k) :=
    hm.1.of_isPullback isPullback_moduleOneProj
  have hsqd := Prestack.isPullback_dgPointsMap_of_points hsq w
  have hp'l : leftFibrations (Prestack.Hom.points p') :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hsq hp
  have := animatedAlgebras.quasicategory k
  have := Prestack.pointSlice.quasicategory_base B
  have hp'a : IsAffineMorphism (Prestack.Hom.points p') :=
    ha.of_isPullback_over hp B.property
      (by rw [Prestack.Hom.points_proj f]; exact Z.property) hsq
  obtain ⟨G, adjG, -, hP, -⟩ := Prestack.exists_affinePushforward p hpd had
    (underlyingQCat (Prestack.qcohMonoidal hm B)).property
    (underlyingQCat (Prestack.qcohMonoidal hm P)).property
  obtain ⟨G', adjG', -, -, -⟩ := Prestack.exists_affinePushforward p'
    (Prestack.leftFibrations_dgPointsMap p' hp'l)
    (Prestack.isAffineMorphism_dgPointsMap p' hp'l hT hp'a)
    (underlyingQCat (Prestack.qcohMonoidal hm Z)).property
    (underlyingQCat (Prestack.qcohMonoidal hm Y)).property
  have hQ : Prestack.underlyingPullback p ≫ Prestack.underlyingPullback a =
      Prestack.underlyingPullback f ≫ Prestack.underlyingPullback p' := by
    rw [← Prestack.underlyingPullback_comp, ← Prestack.underlyingPullback_comp, w]
  have hsq' : Prestack.pullback f ≫ Prestack.pullback p' = Prestack.pullback p ≫
    Prestack.pullback a := by
    rw [← Prestack.pullback_comp, ← Prestack.pullback_comp, w]
  obtain ⟨e, -, he⟩ := exists_strictColourSquare (Y := Prestack.qcohMonoidal hm B)
    (X₁ := Prestack.qcohMonoidal hm P) (X₂ := Prestack.qcohMonoidal hm Z) (X :=
      Prestack.qcohMonoidal hm Y)
    (Prestack.isSymMonFunctor_pullback hm p) (Prestack.isSymMonFunctor_pullback hm f)
    (Prestack.isSymMonFunctor_pullback hm a) (Prestack.isSymMonFunctor_pullback hm p') hsq'
  have hexch := Adjunction.isExchangeEquivalence_of_isStronglyFinal adjG adjG'
    (ObjectProperty.homMk (Prestack.underlyingPullback f))
    (ObjectProperty.homMk (Prestack.underlyingPullback a)) hQ
    fun d => Prestack.isStronglyFinal_mapSquare_of_leftFibration hm.1 hq₁ p hp hP adjG f hsqd hQ d
  have := isIso_exchangeMap_of_isExchangeEquivalence (Y := Prestack.qcohMonoidal hm B)
    (X₁ := Prestack.qcohMonoidal hm P) (X₂ := Prestack.qcohMonoidal hm Z) (X :=
      Prestack.qcohMonoidal hm Y)
    (Prestack.isSymMonFunctor_pullback hm p) (Prestack.isSymMonFunctor_pullback hm f)
    (Prestack.isSymMonFunctor_pullback hm a) (Prestack.isSymMonFunctor_pullback hm p') hsq' hexch
    adjP adj e he
    (𝟙_ _)
  exact ⟨e, this⟩

/-- **Base change of the pushforward of the structure sheaf** along an affine left fibration. -/
theorem Prestack.nonempty_iso_pushforward_unit_of_isPullback {P B Y Z : Prestack k} (p : P ⟶ B)
    (hp : leftFibrations (Prestack.Hom.points p)) (ha : IsAffineMorphism (Prestack.Hom.points p))
    (f : Z ⟶ B)
    {a : Y ⟶ P} {p' : Y ⟶ Z} (w : a ≫ p = p' ≫ f)
    (hsq : IsPullback (Prestack.Hom.points a) (Prestack.Hom.points p') (Prestack.Hom.points p)
      (Prestack.Hom.points f))
    {ΓP : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm P)) ⥤
      Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm B))}
    (adjP : pullbackColourMap hm p ⊣ ΓP)
    {Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Y)) ⥤
      Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))}
    (adj : pullbackColourMap hm p' ⊣ Γ) :
    Nonempty ((pullbackColourMap hm f).obj (ΓP.obj (𝟙_ _)) ≅ Γ.obj (𝟙_ _)) := by
  obtain ⟨e, _⟩ := Prestack.exists_isIso_exchangeMap_unit_of_isPullback hm p hp ha f w hsq adjP adj
  exact ⟨asIso (CategoryTheory.Adjunction.exchangeMap adjP adj e.hom (𝟙_ _)) ≪≫
    Γ.mapIso (Functor.Monoidal.εIso (pullbackColourMap hm a)).symm⟩

variable {H : Type u} [CommRing H] [HopfAlgebra k H] {X Z : Prestack k} {q : X ⟶ Z}

/-- **`q_* 𝟙` is pulled back from the pushforward along the slice of `pt/G`.** -/
theorem IsQuotientStack.exists_iso_pushforward_unit (hq : IsQuotientStack k H q)
    (hBG : ∀ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj), IsClassifyingStack k H η →
      IsAffineMorphism (altSlice.forget
        (SSet.const (η.left.app _ (trivialTorsor k H)) : Δ[0] ⟶ BG.obj.left)))
    {Γ : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm X)) ⥤
      Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm Z))}
    (adj : Prestack.pullbackColourMap hm q ⊣ Γ) :
    ∃ (BG : Prestack k) (η : classifyingPoints k H ⟶ BG.obj) (π : Prestack.point k ⟶ BG)
      (f : Z ⟶ BG), IsClassifyingStack k H η ∧ IsTrivialTorsorPoint k H η π ∧
      ∀ {ΓP : Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm
            (Prestack.pointSlice BG (η.left.app _ (trivialTorsor k H))))) ⥤
          Colours (isOperatorCategory_homotopyIndex (Prestack.qcohMonoidal hm BG))}
        (_ : Prestack.pullbackColourMap hm
          (Prestack.pointSlice.toBase BG (η.left.app _ (trivialTorsor k H))) ⊣ ΓP),
        Nonempty ((Prestack.pullbackColourMap hm f).obj (ΓP.obj (𝟙_ _)) ≅ Γ.obj (𝟙_ _)) := by
  obtain ⟨-, BG, η, f, e, hη, he, hqe⟩ := hq
  obtain ⟨π, hπ⟩ := exists_isTrivialTorsorPoint k H (isEquivalence_toAnimated (k := k)) η
  refine ⟨BG, η, π, ObjectProperty.homMk f, hη, hπ, fun {ΓP} adjP => ?_⟩
  let b := η.left.app (op ⦋0⦌) (trivialTorsor k H)
  have := animatedAlgebras.quasicategory k
  have := Prestack.pointSlice.quasicategory_base BG
  have hcart : IsPullback ((pointFibreProduct f.left b).ι ≫ fst _ _)
      ((pointFibreProduct f.left b).ι ≫ snd _ _) f.left
      (altSlice.forget (SSet.const b : Δ[0] ⟶ BG.obj.left)) :=
    isPullback_fibreProduct f.left (altSlice.forget _)
  let Y : Prestack k := ⟨basePointFibre f b, UnitLocusQuotient.leftFibrations_fibre f b⟩
  let e' : X ⟶ Y := ObjectProperty.homMk e
  let p' : Y ⟶ Z := ObjectProperty.homMk (basePointFibre.fst f b)
  let a : Y ⟶ Prestack.pointSlice BG b :=
    ObjectProperty.homMk (Over.homMk ((pointFibreProduct f.left b).ι ≫ snd _ _) (by
      refine (Category.assoc _ _ _).symm.trans ?_
      refine (congrArg (· ≫ BG.obj.hom) hcart.w.symm).trans ?_
      exact (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (Over.w f)).trans
        (Category.assoc _ _ _))))
  have hqe' : e' ≫ p' = q := InducedCategory.hom_ext hqe
  subst hqe'
  have := innerFibration_moduleFamilyProj k
  have := quasicategory_moduleFamily k
  have : (Prestack.pullbackColourMap hm e').IsEquivalence :=
    isEquivalence_colourMap (C := Prestack.qcohMonoidal hm Y) (D := Prestack.qcohMonoidal hm X)
      (Prestack.isSymMonFunctor_pullback hm e')
      (Prestack.isEquivalence_underlyingPullback_of_isEquivalence e' he)
  obtain ⟨Γ', adj', -⟩ := Prestack.exists_iso_tensorRight_of_affine hm p'
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp) hcart.flip
      (altSlice.leftFibrations_forget _))
    (isAffineMorphism_basePointFibre_fst f b (hBG BG η hη))
  obtain ⟨i⟩ := Prestack.nonempty_iso_pushforward_unit_of_isPullback hm
    (Prestack.pointSlice.toBase BG b) (Prestack.pointSlice.leftFibrations_points BG b)
    (hBG BG η hη) (ObjectProperty.homMk f) (a := a) (p' := p')
    (InducedCategory.hom_ext (Over.OverMorphism.ext hcart.w.symm)) hcart.flip adjP adj'
  let E := (Prestack.pullbackColourMap hm e').asEquivalence
  let c : Prestack.pullbackColourMap hm p' ⋙ Prestack.pullbackColourMap hm e' ≅
      Prestack.pullbackColourMap hm (e' ≫ p') :=
    colourMapComp _ _ _ (Prestack.pullback_comp e' p').symm
  exact ⟨i ≪≫ Γ'.mapIso (E.unitIso.app _ ≪≫ E.inverse.mapIso
    (Functor.Monoidal.εIso (Prestack.pullbackColourMap hm e')).symm) ≪≫
      (((adj'.comp E.toAdjunction).ofNatIsoLeft c).rightAdjointUniq adj).app _⟩

end SatakeTheory.RankOne.DerivedGeometry
