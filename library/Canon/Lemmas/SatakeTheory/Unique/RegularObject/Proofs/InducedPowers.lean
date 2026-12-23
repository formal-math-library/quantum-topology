import Canon.Lemmas.SatakeTheory.Unique.MappedSums
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.Proofs.InducedUnits
import Canon.Lemmas.SatakeTheory.Unique.RegularObject.ValueSections

/-!
# Representations induced several times from the tuples

Representations can be restricted to the tuples along a section, such as the trivial bundles, and
induced again.  The representations that are induced several times in this way from the structure
sheaves on tuples are a section over the operators with exterior products as values at separate
labels.  Over one label they are sums of the values of a monoidal functor, when those induced once
are and the values of the functor are sums of structure sheaves on the tuples.

## Main definitions and results

* `SatakeTheory.inducedPower`: repeated induction.
* `SatakeTheory.isFiberSum_map_of_preservesValuesAndColimits`: maps of families keep coproducts.
* `SatakeTheory.isValueSection_inducedPower`: the section of representations.
-/

universe u v₁ u₁

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat LanglandsStatement SSet LanglandsSpectral LanglandsTheory InfinityCat.vertArrows
  FactorisationOperad
open InfinityCat.SegalFibration (mapHo)
open LanglandsTheory.UnitAssociative (steps)

noncomputable section

namespace SatakeTheory

/-- A map followed by several powers of its composite with another map. -/
def inducedPower {R T : SSet.{u}} (L : R ⟶ T) (G : T ⟶ R) (n : ℕ) : T ⟶ R :=
  (fun F => F ≫ L ≫ G)^[n] G

/-- The next power. -/
theorem inducedPower_succ {R T : SSet.{u}} (L : R ⟶ T) (G : T ⟶ R) (n : ℕ) :
    inducedPower L G (n + 1) = inducedPower L G n ≫ L ≫ G :=
  Function.iterate_succ_apply' _ n G

/-- The powers can be taken on either side. -/
theorem comp_inducedPower {R T : SSet.{u}} (L : R ⟶ T) (G : T ⟶ R) (n : ℕ) :
    G ≫ L ≫ inducedPower L G n = inducedPower L G (n + 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [inducedPower_succ, ← Category.assoc L, ← Category.assoc G, ih, ← inducedPower_succ]

section

variable {A B : SSet.{u + 1}} [Quasicategory A] [Quasicategory B]
  {p : A ⟶ nerve FactorisationOperad.{u + 1}} {q : B ⟶ nerve FactorisationOperad.{u + 1}}
  [InnerFibration p] [InnerFibration q] {Φ : A ⟶ B}

/-- **Coproducts of the objects over one tuple are kept** by the maps that preserve small colimits
in the fibres. -/
theorem isFiberSum_map_of_preservesValuesAndColimits (hΦ : PreservesValuesAndColimits p q Φ)
    (hA : ∀ s, SSet.IsCocomplete.{u} (fibre p s : SSet.{u + 1})) {Y : FactorisationOperad.{u + 1}}
    {Λ : Type u} {E : Λ → ((truncation 2).obj A).HomotopyCategory}
    {K : ((truncation 2).obj A).HomotopyCategory} {κ : ∀ l, E l ⟶ K}
    (hK : (indexFunctor p).obj K = Y) (hκ : ∀ l, (indexFunctor p).IsHomLift (𝟙 Y) (κ l))
    (hs : IsFiberSum (indexFunctor p) Y κ) :
    IsFiberSum (indexFunctor q) Y fun l => (mapHo Φ).map (κ l) := by
  obtain ⟨h, -, hc⟩ := hΦ
  let s : (nerve FactorisationOperad.{u + 1}) _⦋0⦌ := nerveEquiv.symm Y
  have := quasicategory_fibre p s
  have := quasicategory_fibre q s
  have : PreservesColimitsOfShape (Discrete Λ) (mapHo (fibreMap Φ h s)) :=
    DiscreteDiagram.preservesCoproducts _ (hA s)
      (fun J hJ D d hD => (preservesSmallColimits_iff.{u} _).1 (hc s) _ (fun _ => hJ) D d hD) Λ
  exact isFiberSum_map_of_fibre h (G := fibreMap Φ h s) (Subcomplex.lift_ι _ _) hK hκ hs

end

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))} {W : Prestack k}
  (s : Over.mk (𝟙 (operationTuples X).left) ⟶ representationPoints X W)
  {σ : tupleFamily X ⟶ vertArrows (tupleFamily.proj X) (restrictToTuples s) (𝟙 _)}
  (hσ₁ : σ ≫ π₁ _ _ _ = 𝟙 _) {G : tupleFamily X ⟶ representationFamily X W}
  (hσ₀ : σ ≫ π₀ _ _ _ = G) (hσ : ∀ y, IsFinalOver (π₁ _ _ _) (σ.app _ y))
  (hG : G ≫ representationFamily.proj X W = tupleFamily.proj X)
  [hGs : ∀ Λ : Type u, PreservesColimitsOfShape (Discrete Λ)
    (mapHo (fibreMap G hG (nerveEquiv.symm (steps 1))))]
  {𝓡 : MorphismProperty FactorisationOperad.{u + 1}}
  (hj : ∀ ⦃Y : FactorisationOperad.{u + 1}⦄, IsSeparate Y →
    TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) (joinLabels Y))
  (hr : ∀ ⦃Y U : FactorisationOperad.{u + 1}⦄ (r : Y ⟶ U), 𝓡 r → IsSeparate U →
    TransportsFinal (indexFunctor (representationFamily.proj X W))
      (indexFunctor (tupleFamily.proj X)) (mapHo (restrictToTuples s)) r)
  {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]
  {F : OneLabelFunctor C (indexFunctor (representationFamily.proj X W))}
  (hO : OneLabelFunctor.IsValueSum.{u + 1, u + 1, u + 1, v₁, u₁, u} F
    ((inducedUnits G).obj (steps 1)))
  (hF : ∀ V : C, ∃ (J : Type u) (i : J → ((nerveHoFunctor (unitTuples X)).obj (steps 1) ⟶
    (mapHo (restrictToTuples s)).obj (F.toFunctor.obj V))),
      (∀ j, (indexFunctor (tupleFamily.proj X)).IsHomLift (𝟙 (steps 1)) (i j)) ∧
        IsFiberSum (indexFunctor (tupleFamily.proj X)) (steps 1) i ∧
          (Nonempty (V ≅ 𝟙_ C) → Nonempty J))

include hσ₁ hσ₀ hσ hG hGs hj hr hO hF

/-- **The representations induced several times** from the structure sheaves on tuples are a section
with sums of values at one label. -/
theorem isValueSection_inducedPower (n : ℕ) :
    OneLabelFunctor.IsValueSection.{u + 1, u + 1, u + 1, v₁, u₁, u} F 𝓡
      (nerveHoFunctor (unitTuples X ≫ inducedPower (restrictToTuples s) G n)) := by
  have hR := isCoCartesianFibration_representationFamily X W
  have hT := isCoCartesianFibration_tupleFamily X
  have := hR.1
  have := hT.1
  have := quasicategory_of_innerFibration (representationFamily.proj X W)
  have := quasicategory_of_innerFibration (tupleFamily.proj X)
  induction n with
  | zero =>
    exact
    { isExteriorSection_inducedUnits s hσ₁ hσ₀ hσ hj with
      isStronglyCocartesian := fun r h𝓡 hU =>
        isStronglyCocartesian_inducedUnits s hσ₁ hσ₀ hσ (hr r h𝓡 hU)
      isValueSum := hO }
  | succ n ih =>
    obtain ⟨c, hc⟩ := exists_natTrans_isFinalFrom (restrictToTuples_proj s) hσ₁ hσ₀ hσ
    rw [inducedPower_succ, ← Category.assoc, ← Category.assoc, ← nerveHoFunctor_comp,
      ← nerveHoFunctor_comp]
    refine ih.induced (O := (nerveHoFunctor (unitTuples X)).obj (steps 1))
      (mapHo_restrictToTuples_comp s) (keepsAt_restrictToTuples s)
      ((mapHomotopyCategory_comp_indexFunctor _ _).trans (congrArg indexFunctor hG)) c hc
      (hasSheafTuples_representationPoints X W).hasTuples
      (hasSheafTuples_operationTuples X).hasTuples hj hr
      (fun _ hK hκ hs => isFiberSum_map_of_preservesValuesAndColimits
        (preservesValuesAndColimits_restrictToTuples s)
        (isCocomplete_fibre_sheafFamily (leftFibrations_representationPoints X W)) hK hκ hs)
      (fun {Λ _ _} _ hK hκ hs => ?_) hO hF
    have := hGs Λ
    exact isFiberSum_map_of_fibre hG (G := fibreMap G hG (nerveEquiv.symm (steps 1)))
      (Subcomplex.lift_ι _ _) hK hκ hs

end SatakeTheory

end
