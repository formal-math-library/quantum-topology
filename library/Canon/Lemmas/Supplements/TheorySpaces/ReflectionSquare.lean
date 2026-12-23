import Canon.Lemmas.HigherCat.SegalPasting
import Canon.Lemmas.HigherCat.VertexPower
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpaceInvariance

/-!
# The pullback of a span over the Hermitian theories

The homotopy pullback of `Map_{ℤ/2}(B, Y) → Map_{ℤ/2}(C, Y) ← Map(P, A_pos)` for a span `B ← C → P`,
whose right leg is an equivalence, is the homotopy pullback of the positive theories on `P` and of
the theories on `B`, over the Hermitian theories on `P`.

## Main definitions

* `Supplements.TheorySpaces.bulkHermitian D A`: a theory on the bulk with its Hermitian theory.

## Main statements

* `Supplements.isWeakEquivalence_hoPullbackOfComp`: a homotopy fibre product with a composite is
  an iterated homotopy fibre product.
* `Supplements.TheorySpaces.isWeakEquivalence_toHermitianSquare`: the pullback of a span is that
  over the Hermitian theories.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements

section Pasting

universe u

variable {X Y Z W : SSet.{u}} (f : X ⟶ Z) (g : Y ⟶ Z) (h : W ⟶ Y)

/-- A homotopy fibre product with a composite is an iterated one: a path from `f x` to `g (h w)`
makes of `x` and `h w` a simplex of the first fibre product, which lies over `h w`. -/
def hoPullbackOfComp : hoPullback f (h ≫ g) ⟶ hoPullback (hoPullback.snd f g) h :=
  hoPullback.lift (a := hoPullback.map (𝟙 X) h (𝟙 Z) (by simp) (by simp))
    (b := hoPullback.snd _ _) (hoPullback.map_snd _ _ _ _ _)

/-- The comparison keeps the first factor. -/
theorem hoPullbackOfComp_fst : hoPullbackOfComp f g h ≫ hoPullback.fst _ _ ≫ hoPullback.fst _ _ =
    hoPullback.fst f (h ≫ g) := by
  simp [hoPullbackOfComp]

/-- The comparison keeps the second factor. -/
theorem hoPullbackOfComp_snd : hoPullbackOfComp f g h ≫ hoPullback.snd _ _ =
    hoPullback.snd f (h ≫ g) := by
  simp [hoPullbackOfComp]

/-- The comparison is a weak equivalence. -/
theorem isWeakEquivalence_hoPullbackOfComp [SSet.KanComplex X] [SSet.KanComplex Y]
    [SSet.KanComplex Z] [SSet.KanComplex W] : IsWeakEquivalence (hoPullbackOfComp f g h) := by
  have h₁ := isWeakEquivalence_hoPullback_lift_id_left h
  have := kanComplex_hoPullback (𝟙 Y) h
  have h₂ := isWeakEquivalence_hoPullback_map (α := 𝟙 X) (isWeakEquivalence_id X) h₁ (f := f)
    (g := hoPullback.fst (𝟙 Y) h ≫ g) (f' := f) (g' := h ≫ g) (by simp) (by simp)
  have h₃ := h₂.comp (isWeakEquivalence_hoPullback_assocHom f g (𝟙 Y) h)
  have e : ∀ (s : hoPullback f g ⟶ Y) (hs : s = hoPullback.snd f g)
      (k : hoPullback f (h ≫ g) ⟶ hoPullback s h), k ≫ hoPullback.fst _ _ =
        hoPullback.map (𝟙 X) h (𝟙 Z) (by simp) (by simp) → k ≫ hoPullback.snd _ _ =
        hoPullback.snd _ _ → k ≫ hoPullback.path _ _ = hoPullback.snd _ _ ≫ h ≫ pathSpace.const Y →
      IsWeakEquivalence k → IsWeakEquivalence (hoPullbackOfComp f g h) := by
    rintro _ rfl k k₁ k₂ k₃ hk
    have : k = hoPullbackOfComp f g h := hoPullback.hom_ext (by simpa [hoPullbackOfComp] using k₁)
      (by simpa [hoPullbackOfComp] using k₂) (by simpa [hoPullbackOfComp] using k₃)
    exact this ▸ hk
  refine e _ (Category.comp_id _) _ ?_ ?_ ?_ h₃
  · refine hoPullback.hom_ext ?_ ?_ ?_ <;> simp [hoPullback.assocHom]
  · simp [hoPullback.assocHom]
  · simp [hoPullback.assocHom]

end Pasting

namespace TheorySpaces

variable (D : PositivitySpan (GSpectrum.trivial ℤˣ)) {P : SequentialSpectrum.{0}}
  (w : P ⟶ D.positive) (A : SequentialSpectrum.{0})

/-- A theory on the bulk of a span together with the Hermitian theory that it gives: a family over
`Bℤ/2` on the positive spectrum, with a homotopy between their restrictions to the middle of the
span. -/
def bulkHermitian : SSet.{0} :=
  hoPullback (equivariantMaps.map D.incl (familyEval A))
    (equivariantMaps.map D.proj (𝟙 (familyTarget A)))

instance : SSet.KanComplex (bulkHermitian D A) :=
  kanComplex_hoPullback _ _

/-- The theory on the bulk. -/
def bulkHermitian.toBulk :
    bulkHermitian D A ⟶ equivariantMaps D.bulk (barStarTwist A) :=
  hoPullback.fst _ _

/-- A theory on the bulk determines its Hermitian theory, if the right leg is an equivalence. -/
theorem isWeakEquivalence_toBulk (hD : GSpectrum.borelWeakEquivalences ℤˣ D.proj) :
    IsWeakEquivalence (bulkHermitian.toBulk D A) :=
  isWeakEquivalence_hoPullback_fst_of_isWeakEquivalence _
    (isWeakEquivalence_equivariantMaps_map _ _ hD (MorphismProperty.id_mem _ _))

/-- The Hermitian theory of a theory on the bulk, restricted to `P`. -/
def bulkHermitian.toHermitian : bulkHermitian D A ⟶
    equivariantMaps ((GSpectrum.trivial ℤˣ).obj P) (familyTarget A) :=
  hoPullback.snd _ _ ≫ equivariantMaps.map ((GSpectrum.trivial ℤˣ).map w) (𝟙 _)

/-- Restriction of positive theories along a weak equivalence is a weak equivalence. -/
theorem isWeakEquivalence_positiveMaps_restrict {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P)
    (hf : SequentialSpectrum.weakEquivalences f) :
    IsWeakEquivalence (positiveMaps.restrict f A) :=
  isWeakEquivalence_restriction f hf _

/-- The comparison of the pullback of a span with the homotopy pullback of the maps to the Hermitian
theories on `P`. -/
def toHermitianSquare : positivityPullback D A ⟶
    hoPullback (bulkHermitian.toHermitian D w A) (positiveMaps.toFamily P A) :=
  hoPullbackOfComp _ _ (positiveMaps.toFamily D.positive A) ≫
    hoPullback.map (𝟙 _) (positiveMaps.restrict w A)
      (equivariantMaps.map ((GSpectrum.trivial ℤˣ).map w) (𝟙 _)) (Category.id_comp _).symm
      (positiveMaps.restrict_toFamily w A).symm

/-- The comparison with the homotopy pullback over the Hermitian theories on `P` is a weak
equivalence, if `P` is equivalent to the positive spectrum of the span. -/
theorem isWeakEquivalence_toHermitianSquare (hw : SequentialSpectrum.weakEquivalences w) :
    IsWeakEquivalence (toHermitianSquare D w A) := by
  have := kanComplex_hoPullback (equivariantMaps.map D.incl (familyEval A))
    (equivariantMaps.map D.proj (𝟙 (familyTarget A)))
  exact (isWeakEquivalence_hoPullbackOfComp _ _ _).comp
    (isWeakEquivalence_hoPullback_map_of_isWeakEquivalence (isWeakEquivalence_id _)
      (isWeakEquivalence_positiveMaps_restrict A w hw)
      (isWeakEquivalence_equivariantMaps_map ((GSpectrum.trivial ℤˣ).map w) (𝟙 _) hw
        (MorphismProperty.id_mem _ _)) _ _)

/-- The comparison keeps the theory on the bulk. -/
theorem toHermitianSquare_toBulk : toHermitianSquare D w A ≫ hoPullback.fst _ _ ≫
    bulkHermitian.toBulk D A = hoPullback.fst _ _ := by
  refine (Category.assoc _ _ _).trans (Eq.trans ?_ (hoPullbackOfComp_fst _ _ _))
  refine congrArg (_ ≫ ·) ((Category.assoc _ _ _).symm.trans ?_)
  exact congrArg (· ≫ bulkHermitian.toBulk D A) ((hoPullback.map_fst _ _ _ _ _).trans
    (Category.comp_id _))

/-- The comparison restricts the positive theory. -/
theorem toHermitianSquare_snd : toHermitianSquare D w A ≫ hoPullback.snd _ _ =
    hoPullback.snd _ _ ≫ positiveMaps.restrict w A :=
  (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hoPullback.map_snd _ _ _ _ _)).trans
    ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (hoPullbackOfComp_snd _ _ _))))

end TheorySpaces

end Supplements
