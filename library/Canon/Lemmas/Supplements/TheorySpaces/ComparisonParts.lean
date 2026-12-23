import Canon.Lemmas.Supplements.TheorySpaces.ReflectionPullback
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonRelation
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanClasses

/-!
# The parts of the image of a stable theory

The map (8.18) of Freed–Hopkins takes a stable theory, a map `θ : MTH → Σ^{n+1} Iℤ(1)`, to a
reflection positive theory. The positive part of the image is the restriction of `θ` to
`Σ^{n-1} MTH_{n-1}`, as in (8.19), and the theory with reflection structure is the composite of the
second map of (8.1) with the twist of `θ`. As a family over `Bℤ/2` the twist is constant, and this
determines it.

## Main definitions

* `Supplements.TheorySpaces.positiveMap T`: the positive part of a reflection positive theory, as
  a map out of `Σ^{n-1} MTH_{n-1}`.

## Main statements

* `Supplements.TheorySpaces.exists_comparison_parts`: the two parts of the map (8.18).
-/

open CategoryTheory HigherCat CobordismProgram FurtherNotions.TheorySpaces SymmetryType.Stabilization
  FurtherNotions.ReflectionComparison

noncomputable section

namespace Supplements.TheorySpaces

/-! ### Hermitian theories as families -/

/-- Composition of homotopy classes of maps is associative. -/
theorem comp_assoc {W X Y Z : SSet.{0}} (a : HomotopyClass W X) (b : HomotopyClass X Y)
    (c : HomotopyClass Y Z) : HoSSet.comp (HoSSet.comp a b) c = HoSSet.comp a (HoSSet.comp b c) :=
  Category.assoc (obj := HoSSet.{0}) (W := ⟨W⟩) (X := ⟨X⟩) (Y := ⟨Y⟩) (Z := ⟨Z⟩) a b c

/-- If `t` lifts `p` along `s` and `r` followed by `b` is `c`, then `t` followed by `r` and `b`
lifts `p` followed by `c`. -/
theorem comp_comp_comp_eq {X M B E F : SSet.{0}} {s : HomotopyClass X M} {t : HomotopyClass M B}
    {p : HomotopyClass X B} (ht : HoSSet.comp s t = p) {r : HomotopyClass B E}
    {b : HomotopyClass E F} {c : HomotopyClass B F} (hc : HoSSet.comp r b = c) :
    HoSSet.comp s (HoSSet.comp (HoSSet.comp t r) b) = HoSSet.comp p c := by
  rw [comp_assoc, hc, ← comp_assoc, ht]

/-- A class of maps to the equivariant maps between two twists is determined by its family over
`Bℤ/2`. -/
theorem eq_of_hermitianFamily_eq {M : SSet.{0}} {P A : SequentialSpectrum.{0}}
    {t t' : HomotopyClass M (equivariantMaps (barStarTwist P) (barStarTwist A))}
    (h : HoSSet.comp t (HoSSet.comp (restrictClass _ (GSpectrum.barStarClass P))
        (HomotopyClass.mk (hermitianFamily P A))) =
      HoSSet.comp t' (HoSSet.comp (restrictClass _ (GSpectrum.barStarClass P))
        (HomotopyClass.mk (hermitianFamily P A)))) : t = t' := by
  have : IsIso (GSpectrum.barStarClass P) :=
    inferInstanceAs (IsIso (toDeltaGamma.hom.app ((GSpectrum.trivial ℤˣ).obj P)))
  exact (cancel_mono (Z := (⟨M⟩ : HoSSet))
    ((hoMapsInto (barStarTwist A)).map (GSpectrum.barStarClass P)).unop).1
      (HoSSet.eq_of_comp_mk_eq (isWeakEquivalence_hermitianFamily P A)
        ((comp_assoc _ _ _).trans (h.trans (comp_assoc _ _ _).symm)))

/-- The Hermitian theory of the bulk of a theory on a span is that of its positive part. -/
theorem comp_restrictClass_spanClass (D : PositivitySpan (GSpectrum.trivial ℤˣ))
    {P : SequentialSpectrum.{0}} {w : P ⟶ D.positive} (hw : SequentialSpectrum.weakEquivalences w)
    (A : SequentialSpectrum.{0}) (hD : GSpectrum.borelWeakEquivalences ℤˣ D.proj) :
    HoSSet.comp (HomotopyClass.mk (hoPullback.fst (equivariantMaps.map D.incl (familyEval A)) _))
        (HoSSet.comp (restrictClass (barStarTwist A) (spanClass D w hD))
          (HomotopyClass.mk (hermitianFamily P A))) =
      HomotopyClass.mk ((positivePart A D ≫ restriction w A) ≫ constantFamily P A) := by
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (restrictClass (barStarTwist A) (spanClass D w hD))
  obtain ⟨φ, -, h₁, h₂⟩ := exists_isWeakEquivalence_positivityPullback D w A hD hw hf
  have h₃ := (HomotopyClass.mk_comp_congr_left h₁ (f ≫ hermitianFamily P A)).symm.trans
    ((congrArg HomotopyClass.mk (Category.assoc _ _ _)).trans
      (HomotopyClass.mk_comp_congr_right φ (mk_hoPullback_fst_comp _ _)))
  rw [← hf]
  refine h₃.trans ((congrArg HomotopyClass.mk (Category.assoc _ _ _).symm).trans
    ((HomotopyClass.mk_comp_congr_left h₂ _).trans (congrArg HomotopyClass.mk ?_)))
  exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ constantFamily P A)
    ((Category.assoc _ _ _).trans ((congrArg (hoPullback.snd _ _ ≫ ·)
      (positiveMaps.restrict_toMap w A)).trans (Category.assoc _ _ _).symm)))

/-! ### The stable span -/

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The inclusion `Σ^{n-1} MTH_{n-1} → MTH` is compatible with the equivalences of the two spectra
with the loops in their shifts. -/
theorem lowerToLoopShift_comp : lowerToLoopShift T ≫
    SequentialSpectrum.loopMap (SequentialSpectrum.shiftOneMap (T.lowerToStable 0)) =
      T.lowerToStable 0 ≫ toLoopShift T := by
  have h := congrArg SequentialSpectrum.loopMap (T.suspensionMap_lowerToStable_comp_shift 0)
  exact (Category.assoc _ _ _).trans ((congrArg (SequentialSpectrum.loopUnit _ ≫ ·) h.symm).trans
    ((Category.assoc _ _ _).symm.trans ((congrArg
      (· ≫ SequentialSpectrum.loopMap T.madsenTillmannShift)
        (SequentialSpectrum.loopUnit_naturality (T.lowerToStable 0)).symm).trans
          (Category.assoc _ _ _))))

/-- The class `MTH^γ → MTH^β` of the stable span, smashed with `S^{1-σ}`. -/
def stableSpanClass : GSpectrum.BorelHomotopyClasses
    ((GSpectrum.trivial ℤˣ).obj T.madsenTillmann).gammaTwist T.reflectionLift.stableSpan.bulk :=
  (GSpectrum.toBorelHomotopyCategory ℤˣ).map (ReflectionLift.stableTwistToShift T) ≫
    (Localization.Construction.wIso _ T.reflectionLift.borelWeakEquivalences_stableSpan_proj).inv ≫
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map T.reflectionLift.stableSpan.incl

/-- After the second map of (8.1) it is the map from dimension `n` to `MTH^β`. -/
theorem toStableSpan_comp_stableSpanClass :
    (ReflectionLift.toStableSpan T).1.2 ≫ stableSpanClass T =
      (GSpectrum.toBorelHomotopyCategory ℤˣ).map T.reflectionLift.stageToStableSpan.bulk := by
  have h {C : Type 1} [Category.{1} C] {b c g q x : C} (i : c ≅ b) (p : c ≅ q) (s : g ≅ q)
      (a : x ⟶ b) : (a ≫ i.inv ≫ p.hom ≫ s.inv) ≫ s.hom ≫ p.inv ≫ i.hom = a := by simp
  exact h (C := GSpectrum.BorelHomotopyCategory.{0} ℤˣ) (Localization.Construction.wIso _
    T.reflectionLift.borelWeakEquivalences_stableSpan_incl) (Localization.Construction.wIso _
      T.reflectionLift.borelWeakEquivalences_stableSpan_proj) (Localization.Construction.wIso _
        (ReflectionLift.borelWeakEquivalences_stableTwistToShift (T := T))) _

/-- Restriction along the second map of (8.1) is restriction along the map from dimension `n` to
`MTH^β`. -/
theorem restrictClass_toStableSpan (A : SequentialSpectrum.{0}) :
    HoSSet.comp (restrictClass (barStarTwist A) (hoDelta.map (stableSpanClass T)))
        (restrictClass (barStarTwist A) (hoDelta.map (ReflectionLift.toStableSpan T).1.2)) =
      HomotopyClass.mk (equivariantMaps.map
        (deltaSpan.map T.reflectionLift.stageToStableSpan).bulk (𝟙 (barStarTwist A))) := by
  refine (restrictClass_comp _ _ _).symm.trans (Eq.trans (congrArg (restrictClass _) ?_)
    (restrictClass_map _ _))
  exact (hoDelta.map_comp _ _).symm.trans ((congrArg hoDelta.map
    (toStableSpan_comp_stableSpanClass T)).trans ((Category.id_comp _).trans rfl))

/-- The twist of a stable theory is constant as a family over `Bℤ/2`: a theory on the stable span
has the Hermitian theory of its positive part. -/
theorem comp_hermitianFamily_eq {A : SequentialSpectrum.{0}}
    {t : HomotopyClass (spectrumMaps T.madsenTillmann A)
      (equivariantMaps (deltaSpan.obj T.reflectionLift.stableSpan).bulk (barStarTwist A))}
    (ht : HoSSet.comp (HomotopyClass.mk (stablePart T.reflectionLift A)) t =
      HomotopyClass.mk (hoPullback.fst (equivariantMaps.map
        (deltaSpan.obj T.reflectionLift.stableSpan).incl (familyEval A)) _)) :
    HoSSet.comp (HoSSet.comp t (restrictClass _ (hoDelta.map (stableSpanClass T))))
        (HoSSet.comp (restrictClass _ (GSpectrum.barStarClass T.madsenTillmann))
          (HomotopyClass.mk (hermitianFamily _ A))) = HomotopyClass.mk (constantFamily _ A) := by
  have hw : SequentialSpectrum.weakEquivalences (toLoopShift T) :=
    MorphismProperty.comp_mem _ _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2 T.weakEquivalences_madsenTillmannShift)
  have h : HoSSet.comp (restrictClass (barStarTwist A) (hoDelta.map (stableSpanClass T)))
      (restrictClass _ (GSpectrum.barStarClass T.madsenTillmann)) = restrictClass _ (spanClass
        (deltaSpan.obj T.reflectionLift.stableSpan) (toLoopShift T)
          (borelWeakEquivalences_proj_deltaSpan
            T.reflectionLift.borelWeakEquivalences_stableSpan_proj)) :=
    (restrictClass_comp _ _ _).symm.trans (congrArg (restrictClass _) (spanClass_deltaSpan
      T.reflectionLift.borelWeakEquivalences_stableSpan_proj T.madsenTillmannShift).symm)
  refine (isWeakEquivalence_stablePart T.reflectionLift A _).1 ((comp_comp_comp_eq ht
    ((comp_assoc _ _ _).symm.trans (congrArg (HoSSet.comp · _) h))).trans ?_)
  exact comp_restrictClass_spanClass (deltaSpan.obj T.reflectionLift.stableSpan) hw A _

/-! ### The map (8.18) -/

/-- The positive part of a reflection positive theory, as a map from `Σ^{n-1} MTH_{n-1}` to
`Σ^{n+1} Iℤ(1)`. -/
def positiveMap : reflectionPositiveTheories T ⟶
    spectrumMaps (T.lowerSpectrum 0) (theoryTarget m andersonDual) :=
  positivePart _ (deltaSpan.obj (T.reflectionLift.span 0)) ≫ restriction (lowerToLoopShift T) _

/-- The positive part of the restriction to dimension `n` of a theory on the stable span. -/
theorem restrict_positiveMap : positivityPullback.restrict
    (deltaSpan.map T.reflectionLift.stageToStableSpan) _ ≫ positiveMap T =
      stablePart T.reflectionLift _ ≫ restriction (T.lowerToStable 0) _ := by
  have h := (restriction_comp (lowerToLoopShift T) (SequentialSpectrum.loopMap
    (SequentialSpectrum.shiftOneMap (T.lowerToStable 0))) (theoryTarget m andersonDual)).symm.trans
      ((congrArg (restriction · _) (lowerToLoopShift_comp T)).trans (restriction_comp _ _ _))
  exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restriction (lowerToLoopShift T) _)
    (restrict_positivePart _ (deltaSpan.map T.reflectionLift.stageToStableSpan))).trans
      ((Category.assoc _ _ _).trans ((congrArg (positivePart _ _ ≫ ·) h).trans
        (Category.assoc _ _ _).symm)))

/-- On the theories on the stable span the map (8.18) is restriction to dimension `n`. -/
theorem mk_stablePart_comp_comparison {Z : SSet.{0}} (g : reflectionPositiveTheories T ⟶ Z) :
    HoSSet.comp (HomotopyClass.mk (stablePart T.reflectionLift (theoryTarget m andersonDual)))
        (HoSSet.comp (comparison T) (HomotopyClass.mk g)) =
      HomotopyClass.mk (positivityPullback.restrict
        (deltaSpan.map T.reflectionLift.stageToStableSpan) _ ≫ g) := by
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (comparison T)
  rw [← hf]
  exact HomotopyClass.mk_comp_congr_left (mk_stablePart_comp T.reflectionLift hf) g

/-- **The parts of the map (8.18)**. The theory with reflection structure of the image of a stable
theory is the composite of the second map of (8.1) with the twist of the stable theory. The twist
`t` is the only class of maps that is constant as a family over `Bℤ/2`. The positive part of the
image is the restriction of the stable theory along `Σ^{n-1} MTH_{n-1} → MTH`. -/
theorem exists_comparison_parts :
    ∃ t : HomotopyClass (stableTheories T) (equivariantMaps (barStarTwist T.madsenTillmann)
        (barStarTwist (theoryTarget m andersonDual))),
      (∀ t', HoSSet.comp t' (HoSSet.comp (restrictClass _ (GSpectrum.barStarClass T.madsenTillmann))
          (HomotopyClass.mk (hermitianFamily _ _))) = HomotopyClass.mk (constantFamily _ _) ↔
            t' = t) ∧
      HoSSet.comp (comparison T)
          (HomotopyClass.mk (reflectionPositiveTheories.toReflection T)) =
        HoSSet.comp t (restrictClass _ (hoDelta.map (ReflectionLift.toStableSpan T).1.2)) ∧
      HoSSet.comp (comparison T) (HomotopyClass.mk (positiveMap T)) =
        HomotopyClass.mk (restriction (T.lowerToStable 0) (theoryTarget m andersonDual)) := by
  have hs := isWeakEquivalence_stablePart T.reflectionLift (theoryTarget m andersonDual)
  have : SSet.KanComplex (reflectionTheories T) :=
    inferInstanceAs (SSet.KanComplex (equivariantMaps _ _))
  obtain ⟨t, ht⟩ := (hs _).2 (HomotopyClass.mk (hoPullback.fst (equivariantMaps.map
    (deltaSpan.obj T.reflectionLift.stableSpan).incl (familyEval _)) _))
  replace ht : HoSSet.comp (HomotopyClass.mk _) t = _ := ht
  have h := comp_hermitianFamily_eq T ht
  refine ⟨_, fun t' => ⟨fun h' => eq_of_hermitianFamily_eq (h'.trans h.symm), fun e => e ▸ h⟩,
    (hs _).1 ?_, (hs _).1 ((mk_stablePart_comp_comparison T _).trans
      (congrArg HomotopyClass.mk (restrict_positiveMap T)))⟩
  refine (mk_stablePart_comp_comparison T _).trans (Eq.symm
    ((comp_comp_comp_eq ht (restrictClass_toStableSpan T _)).trans ?_))
  exact congrArg HomotopyClass.mk (hoPullback.map_fst _ _ _ _ _).symm

end Supplements.TheorySpaces
