import Canon.Bridge.Proofs.InfinityCat.IndCompletion.DetectsIso
import Canon.Lemmas.FoundationalLemmas.FullyFaithful.MapSpaceComparison
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ColourValues
import Canon.Lemmas.SatakeTheory.Tori.Proofs.ModuleImage

/-!
# Maps of families fix the sheaves that generate

Let the modules of a family over the operators of Hecke actions be the sheaves on local systems with
tuples of points, and let a map to the spectral family turn its orbit of colours into that of the
spectral family.  On modules without labels the map is an endofunctor of the sheaves on local
systems.  It fixes the pushforwards from smooth algebras and their shifts, up to equivalence.

See more: Gaitsgory–Raskin, *Proof of the geometric Langlands conjecture I*, 1.5.4.

## Main results

* `SatakeTheory.Tori.nonempty_iso_of_smoothAlgebra`
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral DerivedGeometry.Prestack
  LanglandsTheory.ModuleLabels LanglandsSpectral.RankOne
open LanglandsTheory.RanTuples (Labels)

noncomputable section

namespace SatakeTheory.Tori

attribute [local instance] DivisionRing.toRatAlgebra hasShiftColours

/-- Fully faithful functors reflect equivalent objects. -/
theorem nonempty_iso_of_isFullyFaithful {C M N : SSet.{u}} [Quasicategory C] [Quasicategory M]
    [Quasicategory N] {j : C ⟶ M} (hj : IsEquivalence j) {y : M ⟶ N}
    (hy : InfinityCat.IsFullyFaithful y) {a b : C _⦋0⦌}
    (h : N.VertexIso ((j ≫ y).app _ a) ((j ≫ y).app _ b)) : Nonempty (hoObj a ≅ hoObj b) := by
  obtain ⟨F⟩ := nonempty_fullyFaithful_hoFunctor hy.toQuasicategory
  obtain ⟨G⟩ := nonempty_fullyFaithful_hoFunctor hj.isFullyFaithful_mapSpace.toQuasicategory
  obtain ⟨h⟩ := h
  exact ⟨G.preimageIso (F.preimageIso h)⟩

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {BG : Prestack k} {H : Type u} [CommRing H] [HopfAlgebra k H]
  {η : classifyingPoints k H ⟶ BG.obj} {Λ : Type u} [AddCommGroup Λ]
  {ψ : Multiplicative Λ →* (SheafClasses BG)ˣ} {A : SSet.{u + 1}}
  {Q : A ⟶ nerve HeckeActionOperad.{u + 1}}
  {D : ∀ n, (QCoh (localSystemsWithTuples X BG (ULift.{u} (Fin n))) : SSet.{u + 1}) ⟶
    fibre Q (nerveEquiv.symm (HeckeActionOperad.moduleObject n))}
  {colA : plainPart Q ⟶ representationFamily X BG}
  {YA : ColourEmbedding (plainProj Q) (representationFamily.proj X BG) colA}
  {colB : plainPart (spectralFamily.proj X BG) ⟶ representationFamily X BG}
  {YB : ColourEmbedding (plainProj (spectralFamily.proj X BG)) (representationFamily.proj X BG)
    colB}

/-- **Maps of families that keep the orbits of colours fix pushforwards from smooth algebras.** -/
theorem nonempty_iso_of_smoothAlgebra (hη : IsClassifyingStack k H η)
    (hψ : HasWeights BG fun l : Λ => (ψ (.ofAdd l)).val) (hQ : IsCoCartesianFibration Q)
    (hD : ∀ n, IsEquivalence (D n))
    (hDc : ∀ {m n} (f : HeckeActionOperad.moduleObject m ⟶ HeckeActionOperad.moduleObject n),
      Carries Q f (D m) (underlyingPullback (tupleChange X BG fun i : ULift.{u} (Fin m) =>
        ULift.up (f.label i.down)) ≫ D n))
    (hV : HasCharacterValues ψ D YA) (hVB : HasRestrictionValues (fromTupleSheaves X BG) YB)
    (hH : HopfAlgebra.IsReductive k H) (hψc : ∀ l, (ψ l).val ∈ connectiveClasses BG)
    (hL : IsPerfectArtinStack (localSystems X BG)) (x₀ : point k ⟶ tuplesDeRham X (Labels.{u} 0))
    (hff : ∀ s, InfinityCat.IsFullyFaithful (fibreMap YB.map YB.map_proj s))
    {Φ : plainPart Q ⟶ plainPart (spectralFamily.proj X BG)}
    {hΦ : Φ ≫ plainProj (spectralFamily.proj X BG) = plainProj Q}
    (hΦY : AreNaturallyEquivalentOver (SectionFamily.proj _ _) (Φ ≫ YB.map) YA.map)
    {i : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj Q) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hi : i ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ D 0) ≫ (fibre _ _).ι)
    {j : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶
      fibre (plainProj (spectralFamily.proj X BG)) (nerveEquiv.symm (PlainOperator.moduleObject 0))}
    (hje : IsEquivalence j)
    (hj : j ≫ (fibre _ _).ι ≫ pullback.fst _ _ =
      (underlyingPullback (forgetTuple X BG (ULift.{u} (Fin 0))) ≫ fromTupleSheaves X BG 0) ≫
        (fibre _ _).ι)
    {c : (QCoh (localSystems X BG) : SSet.{u + 1}) ⟶ QCoh (localSystems X BG)}
    (hc : AreNaturallyEquivalent (i ≫ fibreMap Φ hΦ _) (c ≫ j))
    -- the sheaf
    [Quasicategory (DGAlgebra k)] {hm : IsCoCartesianFamily (moduleFamilyProj k)}
    {R : CommAlgCat.{u} k} [Algebra.Smooth k R]
    {f : Prestack.Spec ((animatedAlgebras.ofAlgebraFunctor k).app (op ⦋0⦌)
      (ComposableArrows.mk₀ R)) ⟶ localSystems X BG}
    {S : ColoursQCoh hm _ ⥤ ColoursQCoh hm (localSystems X BG)} (adj : pullbackColourMap hm f ⊣ S)
    {n : ℤ} {y : (QCoh (localSystems X BG) : SSet.{u + 1}) _⦋0⦌}
    (g : (hoToColours hm _).obj (hoObj y) ≅ (S.obj (𝟙_ _))⟦n⟧) :
    Nonempty (hoObj (c.app _ y) ≅ hoObj y) := by
  have hr := isCoCartesianFibration_representationFamily X BG
  have := hr.1
  have := hje.1
  have := hje.2.1
  have := quasicategory_colourSectionsOver hr (PlainOperator.moduleObject.{u + 1} 0)
  have : InnerFibration (plainProj Q) :=
    (IsCoCartesianFibration.of_isPullback (IsPullback.of_hasPullback _ _) hQ).1
  obtain ⟨h⟩ := vertexIso_of_smoothAlgebra hη ψ hψ hQ hD hDc YA
    (fun {m} l {E} hE {M} hM => hV.nonempty_iso hD l hE hM) YB
    (fun {m} l {E} hE {M} hM => hVB l hE hM) hi hj hH hψc hL x₀ adj g
  have h₀ : (Φ ≫ YB.map) ≫ SectionFamily.proj _ _ = plainProj Q :=
    (Category.assoc _ _ _).trans ((congrArg (Φ ≫ ·) YB.map_proj).trans hΦ)
  have h₁ := (hΦY.fibreMap (hF := h₀) (hG := YA.map_proj)
    (nerveEquiv.symm (PlainOperator.moduleObject 0))).comp_left i
  have h₂ : fibreMap (Φ ≫ YB.map) h₀ (nerveEquiv.symm (PlainOperator.moduleObject 0)) =
      fibreMap Φ hΦ _ ≫ fibreMap YB.map YB.map_proj _ := rfl
  rw [h₂, ← Category.assoc] at h₁
  obtain ⟨e, he⟩ := ((hc.comp_right (fibreMap YB.map YB.map_proj _)).symm.trans h₁).exists_edge y
  exact nonempty_iso_of_isFullyFaithful hje (hff _) ⟨(nonempty_hoIso_of_edge e he).some ≪≫ h.symm⟩

end SatakeTheory.Tori
