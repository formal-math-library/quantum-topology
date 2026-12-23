import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.KilledProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledProducts
import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.LabelledSections

/-!
# Coefficients at the zero of a section

Hecke colours act on a crystal at a point of an affine open part of the curve, the zero of a section
of a line over this part. Coefficients of the values that are read on pairs of bundles off this zero
do not see the maps of colours that are multiplication with the class of a line.

## Main results

* `SatakeTheory.MainEquivalence.isAction_fixed`: the action on a fixed crystal.
* `SatakeTheory.MainEquivalence.map_action_eq_zero_of_hasZeros`: coefficients at the zero of a
  section.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Simplicial Limits MonoidalCategory CartesianMonoidalCategory
  Opposite DerivedGeometry InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory LanglandsTheory.Hecke LanglandsStatement.HeckeActionOperad SatakeTheory.HeckeKernel
  _root_.MainEquivalence
open DerivedGeometry.ClassicalPrestack (deRhamMap fiberProductFst fiberProductSnd)
open SatakeTheory.ModuleFibre SatakeTheory.Tori SatakeTheory.CoarseFunctor
open LanglandsTheory.RanTuples (wholeObj Labels)
open BunUnipotent (IsFreeExtension)

namespace SatakeTheory.MainEquivalence

/-- A functor of two variables on maps of the first, where the second is fixed. -/
theorem map_app_eq_zero_of_fixed {A C D : SSet.{u}} {hA : IsStableCategory A}
    {hC : IsStableCategory C} {hD : IsStableCategory D} {t : A ⊗ C ⟶ D} {N : StableHomotopy hC}
    {a b : StableHomotopy hA} {r : a ⟶ b} {E : Type*} [Category* E] [HasZeroMorphisms E]
    (T : StableHomotopy hD ⥤ E) (h : T.map ((StableHomotopy.map hA hD
      (lift (𝟙 A) (SSet.const N.as.as) ≫ t)).map r) = 0) :
    T.map (((StableHomotopy.map₂ hA hC hD t).map r).app N) = 0 := by
  have e {F G : StableHomotopy hA ⥤ StableHomotopy hD} (e : F = G) (h : T.map (G.map r) = 0) :
      T.map (F.map r) = 0 := by
    subst e
    exact h
  exact e (StableHomotopy.map₂_flip_obj t N.as.as) h

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}

omit [IsAlgClosed k] in
/-- Colours act on a fixed crystal. -/
theorem isAction_fixed {n s : ℕ} {e : Fin (n + 1) → Fin s} {B D E : SSet.{u + 1}} {p : B ⟶ E}
    {c : E ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) : SSet)}
    {q : D ⟶ (fibre (globalAutomorphicFamily.proj χ hχ) (nerveEquiv.symm (moduleObject s)) : SSet)}
    {t : heckeColours k H X n ⊗ B ⟶ D}
    (ht : ModuleFibre.IsAction χ hχ e (fst _ _) ((snd _ _ ≫ p) ≫ c) (t ≫ q)) (m : B _⦋0⦌) :
    ModuleFibre.IsAction χ hχ e (𝟙 _) (SSet.const (p.app _ m) ≫ c)
      ((lift (𝟙 _) (SSet.const m) ≫ t) ≫ q) := by
  have h := ht.precomp (lift (𝟙 _) (SSet.const m))
  have h₁ : lift (𝟙 (heckeColours k H X n)) (SSet.const m) ≫ fst _ B = 𝟙 _ := lift_fst _ _
  have h₂ : lift (𝟙 (heckeColours k H X n)) (SSet.const m) ≫ (snd _ _ ≫ p) ≫ c =
      SSet.const (p.app _ m) ≫ c := by
    rw [← Category.assoc, lift_snd_assoc, SSet.const_comp]
  have h₃ : lift (𝟙 (heckeColours k H X n)) (SSet.const m) ≫ t ≫ q =
      (lift (𝟙 _) (SSet.const m) ≫ t) ≫ q := (Category.assoc _ _ _).symm
  exact (congrArg (ModuleFibre.IsAction χ hχ e _ _) h₃).mp
    ((congrArg₂ (fun a b => ModuleFibre.IsAction χ hχ e a b _) h₁ h₂).mp h)

attribute [local instance] additiveColours RK1.hasShift_hoSheaves quasicategory_dgAlgebra

variable (hG : leftFibrations (nerveMap (HeckeChain.toBase χ hχ)))
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase.{u} (k := k) (H := H) (X := X))))

/-- **Coefficients at the zero of a section do not see the classes of lines in Hecke colours.**  The
functor `Φ` is read on pairs of bundles off the zero, for labelled kernels `K` of the colour `a`. -/
theorem map_action_eq_zero_of_hasZeros [ConnectedSpace (PrimeSpectrum H)]
    (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
    [∀ (R : Type u) [CommRing R] [Algebra k R],
      HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
    {t : heckeColours k H X 0 ⊗ (halfTwistedProd L (pointsStack X (Labels.{u} 0)) : SSet.{u + 1}) ⟶
      halfTwistedProd L (pointsStack X (Labels.{u} 0))}
    (ht : ModuleFibre.IsAction χ hχ (id : Fin 1 → Fin 1) (fst _ _)
      ((snd _ _ ≫ labelPullback L (id : Fin 1 → Fin 1)) ≫ crystalsToFibre hG 1)
        (t ≫ crystalsToFibre hG 1)) (N : HoHalfTwistedProd L (pointsStack X (Labels.{u} 0)))
    {a b : HoHeckeColours (X := X) hH 0} {r : a ⟶ b}
    {T : hoFunctor.obj (Prestack.QCoh (Prestack.point k) : SSet.{u + 1})}
    (i : T ≅ (LanglandsSpectral.unitSheaf (Prestack.point k))⟦(2 : ℤ)⟧)
    {l : LanglandsSpectral.unitSheaf (linePrestack k).deRham ⟶
      (LanglandsSpectral.hoPullback (Prestack.toPoint (linePrestack k).deRham)).obj T} {B}
    (hr : Nonempty (Arrow.mk ((hoToFiber X hH 0 ⋙ colourCrystals hL hH (wholeObj.{u} 0)
      (0 : Fin 1)).map r) ≅ Arrow.mk (((stepLine hL hH).lineOperator l).app B)))
    {S : CommAlgCat.{u} k} {x : (algSpec (.of k)).obj (op S) ⟶ X} [IsOpenImmersion x.left]
    {ℓ : SchemeTorsor (lineUnits k) (X ⊗ (algSpec (.of k)).obj (op S))} {s : SectionOfLine ℓ}
    (hz : s.HasZeros fun _ : PUnit.{u + 1} => x) [Algebra.Smooth k S]
    {σ : (rootedPairsOff L s.partToBase s.partToCurve).obj}
    [Algebra.Smooth k ((rootedPairsOff L s.partToBase s.partToCurve).p.obj σ)]
    {g j : S ⟶ (rootedPairsOff L s.partToBase s.partToCurve).p.obj σ}
    {ψ : (rootedPairsOff L s.partToBase s.partToCurve).p.obj σ} {m : ℕ}
    {y : Fin m → (rootedPairsOff L s.partToBase s.partToCurve).p.obj σ}
    (hy : IsFreeExtension j y) {C : Type*} [Category* C] [Preadditive C]
    {Φ : sheafColours (squareRootGerbe (lineOver L S)).deRham ⥤ C}
    {Ξ : DerivedCategory (ModuleCat.{u} (differentialOperators k S)) ⥤ C}
    [Ξ.PreservesZeroMorphisms]
    (hJ : ∀ {v₀ : partPoints (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
        automorphicPoints.toOperation k H X) (colourChain.{u} 0) ⟶ moduleFamily k}
      {hv₀ : IsCorrespondenceSection
        (pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k) ≫
          automorphicPoints.toOperation k H X)
        (pullback.snd (automorphicPoints.toAlgebras k H X) (toAnimated k)) (moduleFamilyProj k)
        (colourChain.{u} 0) v₀} (_ : a.as.as.1.1 = ⟨_, v₀, hv₀⟩)
      {K : sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
      (_ : IsLabelledRetract hG id hv₀ s K)
      {G : Fin 2 ⥤ sheafColours (rootedPairsOff L s.partToBase s.partToCurve).deRham}
      {Ψ : Fin 2 ⥤ sheafColours (squareRootGerbe (lineOver L S)).deRham}
      (η : G ⟶ Ψ ⋙ colourPullback (deRhamMap (fiberProductSnd _ _))),
      (∀ j, (∃ A, Nonempty (G.obj j ≅ (colourPullback (deRhamMap (fiberProductFst _ _)) ⋙
          tensorRight K).obj A)) ∧
        ∃ M : Prestack.qcohHo.obj (op (rootedPairsOff L s.partToBase s.partToCurve).deRham),
          (have := Prestack.quasicategory_qcoh
              (rootedPairsOff L s.partToBase s.partToCurve).deRham;
            ((rootedPairsOff L s.partToBase s.partToCurve).hoCentre
              (pairSign L s.partToBase s.partToCurve)).app M = 𝟙 M) ∧
                Nonempty ((toSheafColours _).obj M ≅ G.obj j)) →
      (∀ j, (colourPullback (deRhamMap (fiberProductSnd _ _))).IsUniversalArrowTo (η.app j)) →
      Nonempty (Ψ ⋙ Φ ≅ G ⋙ colourCoefficient σ g ψ ⋙ Ξ)) :
    Φ.map ((colourPullback (deRhamMap (overTuples L fun _ : Fin 1 => x))).map
      ((tupleColours L 1).map (((StableHomotopy.map₂
        (isStableCategory_fibre_automorphicFamily (X := X) hH _)
        (isStableCategory_halfTwistedProd L _) (isStableCategory_halfTwistedProd L _) t).map
          r).app N))) = 0 := by
  obtain ⟨d, hd⟩ : ∃ d : graphsComplement (fun _ : ULift.{u} (Fin 1) => x) ≅ s.part,
      d.hom ≫ lift s.partToCurve s.partToBase = graphsComplementι fun _ => x :=
    (hasZeros_comp_equiv hz (Equiv.ofUnique (ULift.{u} (Fin 1)) PUnit)).exists_iso_part
  obtain ⟨c, ⟨α⟩⟩ := (isPointEquivalence_chainRoots L
    (isStep_colourAction.{u} (id : Fin 1 → Fin 1))).exists_lift
      (labelledPairs L (z := fun _ => x) d.hom hd)
  obtain ⟨v₀, hv₀, h₀⟩ := Tori.exists_colourSection a.as.as
  have hK : IsLabelledRetract hG id hv₀ s ((colourPullback (deRhamMap c)).obj
      ((toSheafColours _).obj (hoObj (labelsChainSheaf hG id hv₀)))) :=
    isLabelledRetract_of_hasZeros hG hv₀ (z := fun _ => x) hz (d := d) (hd := hd) (c := c)
      (invTransformation α)
  have h := map_action_eq_zero hG hL
    (isCoCartesianFibration_globalAutomorphicFamily_of_reductive hH χ hχ)
    (isUniversallyLeftAdjointable_push_of_reductive hH χ hχ hG) hH (isAction_fixed ht N.as.as) i
    hr h₀ (z := fun _ => x) hd (invTransformation α) hy (hJ h₀ hK)
  exact map_app_eq_zero_of_fixed
    (tupleColours L 1 ⋙ colourPullback (deRhamMap (overTuples L fun _ => x)) ⋙ Φ) h

end SatakeTheory.MainEquivalence

end
