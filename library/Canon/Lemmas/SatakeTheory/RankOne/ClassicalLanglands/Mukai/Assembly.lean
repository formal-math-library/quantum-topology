import Canon.Lemmas.ClassicalLanglands.Mukai.Packaging
import Canon.Lemmas.InfinityCat.CatTransfer.Formulas
import Canon.Lemmas.InfinityCat.KernelInversion

/-!
# The integral functors of a biextension in a family of derived categories

Let pullbacks, pushforwards and tensor products of a family of derived categories satisfy the
axioms of a kernel theory, and let `c` be a kernel on `X × Y` for group objects `X` and `Y` that is
multiplicative in both and whose pushforwards are invertible objects at the origins.  Then the
integral functor of `c` is an equivalence, and its composite with the reverse one is inversion and
a shift.

## Main results

* `AlgebraicGeometry.Scheme.exists_integralFunctors`: the integral functors and their properties.
-/

universe u

open CategoryTheory Opposite Simplicial MonoidalCategory CartesianMonoidalCategory MonObj GrpObj
  SSet InfinityCat FourierMukai

noncomputable section

namespace SatakeTheory.RankOne.AlgebraicGeometry.Scheme

open _root_.AlgebraicGeometry _root_.AlgebraicGeometry.Scheme

variable {S : Scheme.{u}} {P : ObjectProperty (Over S)} {E : SSet.{u + 1}}
  {q : E ⟶ operatorBase P} {L : nerve (KFlatTuple P) ⟶ E}
  [CartesianMonoidalCategory P.FullSubcategory]
  [∀ X : P.FullSubcategory, Quasicategory (familyValue q X : SSet.{u + 1})]
  {W : MorphismProperty P.FullSubcategory}
  (T : KernelFunctors W fun X : P.FullSubcategory => (familyValue q X : SSet.{u + 1}))
  (hpull : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), IsFamilyPullback q f (T.pull f))
  (hpush : ∀ {X Y : P.FullSubcategory} (f : X ⟶ Y), IsFamilyPushforward q f (T.push f))
  (htensor : ∀ X : P.FullSubcategory, IsFamilyTensor q X (T.tensor X))

variable {X Y : P.FullSubcategory} [GrpObj X] [GrpObj Y] (hW : ProjectionsIn W) (hX : W μ[X])
  (hY : W μ[Y]) {c : (familyValue q (X ⊗ Y) : SSet.{u + 1}) _⦋0⦌}
  {eX eX' eY eY' : (familyValue q (𝟙_ P.FullSubcategory) : SSet.{u + 1}) _⦋0⦌}
  (hXe : ∃ a : SSet.Edge ((T.tensor (𝟙_ P.FullSubcategory)).app _ (eX, eX'))
    (T.unit (𝟙_ P.FullSubcategory)), InfinityCat.IsInvertibleEdge a)
  (hYe : ∃ a : SSet.Edge ((T.tensor (𝟙_ P.FullSubcategory)).app _ (eY, eY'))
    (T.unit (𝟙_ P.FullSubcategory)), InfinityCat.IsInvertibleEdge a)
  (bxX : ∃ a : SSet.Edge ((T.pull (μ[X] ▷ Y)).app _ c) ((T.tensor _).app _
    ((T.pull (fst X X ▷ Y)).app _ c, (T.pull (snd X X ▷ Y)).app _ c)),
    InfinityCat.IsInvertibleEdge a)
  (sigmaX : ∃ a : SSet.Edge ((T.push (fst X Y)).app _ c) ((T.push η[X]).app _ eX),
    InfinityCat.IsInvertibleEdge a)
  (bxY : ∃ a : SSet.Edge ((T.pull (X ◁ μ[Y])).app _ c) ((T.tensor _).app _
    ((T.pull (X ◁ fst Y Y)).app _ c, (T.pull (X ◁ snd Y Y)).app _ c)),
    InfinityCat.IsInvertibleEdge a)
  (sigmaY : ∃ a : SSet.Edge ((T.push (snd X Y)).app _ c) ((T.push η[Y]).app _ eY),
    InfinityCat.IsInvertibleEdge a)
  {n : ℤ}
  (hn : IsPlacedSheaf q L (SheafOfModules.unit X.obj.left.ringCatSheaf) (-n)
    ((T.pull (toUnit X)).app _ eX))

include hpull hpush htensor hW hX hY hXe hYe bxX sigmaX bxY sigmaY hn in
/-- **The integral functors of a biextension and their properties.** -/
theorem exists_integralFunctors :
    ∃ (Φ : (familyValue q X : SSet.{u + 1}) ⟶ familyValue q Y)
      (Ψ : (familyValue q Y : SSet.{u + 1}) ⟶ familyValue q X),
      IsFamilyIntegral q (fst X Y) (snd X Y) c Φ ∧
      IsFamilyIntegral q (snd X Y) (fst X Y) c Ψ ∧
      InfinityCat.IsEquivalence Φ ∧
      ∃ N T', IsFamilyPullback q ι[X] N ∧ IsFamilyShift q L n T' ∧
        InfinityCat.AreNaturallyEquivalentOver
          (SSet.stdSimplex.isTerminalObj₀.from (familyValue q X : SSet.{u + 1}))
          (Φ ≫ Ψ) (N ≫ T') :=
  ⟨T.kernelFunctor X Y c, T.kernelFunctorBack X Y c,
    isIntegralFunctor_lift (hpull _) c (htensor _) (hpush _),
    isIntegralFunctor_lift (hpull _) c (htensor _) (hpush _),
    T.isEquivalence_kernelFunctor hW hX hY c hXe hYe bxX sigmaX bxY sigmaY,
    T.pull ι[X], _, hpull _, isShiftFunctor_lift hn (htensor X),
    CatTransfer.areNaturallyEquivalentOver_from (T.inversion hW hX c eX bxX sigmaX)⟩

end SatakeTheory.RankOne.AlgebraicGeometry.Scheme
