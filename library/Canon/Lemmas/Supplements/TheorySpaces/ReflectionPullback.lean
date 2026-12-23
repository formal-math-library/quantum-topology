import Canon.AlgebraicTopology.StableHomotopy.ReflectionComparison
import Canon.Lemmas.Supplements.TheorySpaces.HermitianRestriction
import Canon.Lemmas.FurtherNotions.TheorySpaces.DeltaSpan

/-!
# The space of reflection positive theories as a homotopy pullback

The first map of the stabilization sequence (8.1) of Freed–Hopkins is a Borel homotopy class, so the
map (8.6) from the theories with reflection structure to the Hermitian theories is defined up to
homotopy. The space of reflection positive theories is the homotopy pullback of any map in this
class and of the map (8.4) from the positive to the Hermitian theories.

## Main definitions

* `Supplements.TheorySpaces.reflectionToHermitian T A`: the map (8.6), up to homotopy.

## Main statements

* `Supplements.TheorySpaces.exists_isWeakEquivalence_reflectionPullback`: the right square of
  (8.9) is a homotopy pullback, for any target.
* `Supplements.TheorySpaces.exists_isWeakEquivalence_reflectionPositiveTheories`: the same for the
  spaces of Freed–Hopkins.
-/

open CategoryTheory MonoidalCategory Opposite HigherCat CobordismProgram FurtherNotions.TheorySpaces
  SymmetryType.Stabilization StiefelThom

noncomputable section

namespace Supplements.TheorySpaces

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  (T : S.Stabilization)

/-- The class `Σ^{n-1} MTH_{n-1} → Σⁿ MTH_n^β ∧ S^{σ-1}` of the first map of (8.1). -/
def hermitianClass : GSpectrum.BorelHomotopyClasses ((GSpectrum.trivial ℤˣ).obj (T.lowerSpectrum 0))
    (GSpectrum.deltaTwist (T.equivariantMadsenTillmannSuspension 0)) :=
  GSpectrum.barStarClass (T.lowerSpectrum 0) ≫
    FurtherNotions.ReflectionComparison.hoDelta.map (ReflectionLift.toStableSpan T).1.1

/-- The equivalence `Σ^{n-1} MTH_{n-1} → Ω (Σ^{n-1} MTH_{n-1}[1])`. -/
def lowerToLoopShift : T.lowerSpectrum 0 ⟶ (T.lowerSpectrum 0).shiftOne.loop :=
  (T.lowerSpectrum 0).loopUnit ≫ SequentialSpectrum.loopMap
    (suspensionToShift (MilnorJoin (T.lowerGroup 0)) true (T.lowerRep 0).toMonoidHom)

/-- It is a weak equivalence. -/
theorem weakEquivalences_lowerToLoopShift :
    SequentialSpectrum.weakEquivalences (lowerToLoopShift T) :=
  SequentialSpectrum.weakEquivalences.comp_mem _ _ (SequentialSpectrum.weakEquivalences_loopUnit _)
    ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2 (weakEquivalences_suspensionToShift _))

/-- The right leg of a span is a weak equivalence after smashing with `S^{σ-1}` if it was one. -/
theorem borelWeakEquivalences_proj_deltaSpan {q : PositivitySpan GSpectrum.signLoopFunctor}
    (hq : GSpectrum.borelWeakEquivalences ℤˣ q.proj) :
    GSpectrum.borelWeakEquivalences ℤˣ (deltaSpan.obj q).proj :=
  MorphismProperty.comp_mem _ _ _
    (FurtherNotions.ReflectionComparison.borelWeakEquivalences_deltaTwist_map _ hq)
      (borelWeakEquivalences_deltaEval _)

/-- The right leg of the span of (8.1), smashed with `S^{σ-1}`, is a weak equivalence. -/
theorem borelWeakEquivalences_deltaSpan_proj : GSpectrum.borelWeakEquivalences ℤˣ
    (deltaSpan.obj (T.reflectionLift.span 0)).proj :=
  borelWeakEquivalences_proj_deltaSpan (T.reflectionLift.borelWeakEquivalences_span_proj 0)

/-- A zigzag transported by a functor, with another inverse for its middle map. -/
theorem comp_map_zigzag {C C' : Type*} [Category C] [Category C'] (F : C ⥤ C') {c s g r : C}
    {p t : C'} (i : c ≅ s) (j : F.obj c ≅ t) {v : F.obj s ⟶ t} {b : p ⟶ F.obj g} {l : g ⟶ s}
    {n : c ⟶ r} {a : p ⟶ t} (hj : j.hom = F.map i.hom ≫ v) (ha : b ≫ F.map l ≫ v = a) :
    a ≫ j.inv ≫ F.map n = b ≫ F.map (l ≫ i.inv ≫ n) := by
  have h : a ≫ j.inv = b ≫ F.map l ≫ F.map i.inv := by
    have h : F.map i.inv ≫ F.map i.hom = 𝟙 _ := by rw [← F.map_comp, i.inv_hom_id, F.map_id]
    rw [Iso.comp_inv_eq, hj, Category.assoc, Category.assoc, reassoc_of% h, ha]
  rw [← Category.assoc, h, F.map_comp, F.map_comp, Category.assoc, Category.assoc]

open FurtherNotions.ReflectionComparison in
/-- The class `P → B ∧ S^{σ-1}` of a span `B ← C → Ω^σ Q`, smashed with `S^{σ-1}`, and of a map from
`P ∧ S¹` to `Q` is the zigzag `P^γ → Ω^σ Q ← C → B`, smashed with `S^{σ-1}`. -/
theorem spanClass_deltaSpan {q : PositivitySpan GSpectrum.signLoopFunctor}
    (hq : GSpectrum.borelWeakEquivalences ℤˣ q.proj) {P : SequentialSpectrum.{0}}
    (z : P.suspension ⟶ q.positive) :
    spanClass (deltaSpan.obj q) (P.loopUnit ≫ SequentialSpectrum.loopMap z)
        (borelWeakEquivalences_proj_deltaSpan hq) =
      GSpectrum.barStarClass P ≫ hoDelta.map ((GSpectrum.toBorelHomotopyCategory ℤˣ).map
          (gammaTwistToSignLoop P ≫ GSpectrum.signLoopFunctor.map z) ≫
        (Localization.Construction.wIso q.proj hq).inv ≫
          (GSpectrum.toBorelHomotopyCategory ℤˣ).map q.incl) := by
  let Q := GSpectrum.toBorelHomotopyCategory.{0} ℤˣ
  let w := P.loopUnit ≫ SequentialSpectrum.loopMap z
  let g := gammaTwistToSignLoop P ≫ GSpectrum.signLoopFunctor.map z
  let i := Localization.Construction.wIso q.proj hq
  let j := Localization.Construction.wIso (deltaSpan.obj q).proj
    (borelWeakEquivalences_proj_deltaSpan hq)
  have hd {X Y : GSpectrum.{0} ℤˣ} (f : X ⟶ Y) :
      hoDelta.map (Q.map f) = Q.map (GSpectrum.deltaTwistFunctor.map f) :=
    (Category.id_comp _).trans rfl
  have h₁ : GSpectrum.deltaTwistFunctor.map g ≫ deltaEval q.positive =
      (targetEval P).bulk ≫ (GSpectrum.trivial ℤˣ).map (SequentialSpectrum.loopMap z) :=
    (congrArg (· ≫ _) (GSpectrum.deltaTwistFunctor.map_comp _ _)).trans
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (deltaEval_naturality z)).trans
        (Category.assoc _ _ _).symm))
  have h₂ : GSpectrum.barStarClass P ≫ hoDelta.map (Q.map g) ≫ Q.map (deltaEval q.positive) =
      Q.map ((GSpectrum.trivial ℤˣ).map w) := by
    have h₃ := (congrArg (· ≫ Q.map (deltaEval q.positive)) (hd g)).trans
      ((Q.map_comp _ _).symm.trans ((congrArg Q.map h₁).trans (Q.map_comp _ _)))
    refine (congrArg (GSpectrum.barStarClass P ≫ ·) h₃).trans
      ((Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (barStarClass_targetEval P)).trans ?_))
    exact (Q.map_comp _ _).symm
  let b : Q.obj ((GSpectrum.trivial ℤˣ).obj P) ⟶
    hoDelta.obj (Q.obj ((GSpectrum.trivial ℤˣ).obj P).gammaTwist) := GSpectrum.barStarClass P
  exact (congrArg (Q.map ((GSpectrum.trivial ℤˣ).map w) ≫ j.inv ≫ ·) (hd q.incl).symm).trans
    (comp_map_zigzag hoDelta i j (b := b) (l := Q.map g) (n := Q.map q.incl)
      (a := Q.map ((GSpectrum.trivial ℤˣ).map w))
      ((Q.map_comp _ _).trans (congrArg (· ≫ _) (hd q.proj).symm)) h₂)

/-- The class of the span is that of the first map of (8.1). -/
theorem spanClass_eq : spanClass (deltaSpan.obj (T.reflectionLift.span 0)) (lowerToLoopShift T)
    (borelWeakEquivalences_deltaSpan_proj T) = hermitianClass T :=
  spanClass_deltaSpan (T.reflectionLift.borelWeakEquivalences_span_proj 0) _

/-- The map (8.6) `I_n(H_n)^reflection → I_n(H_{n-1})^Hermitian`, up to homotopy: composition with
the first map of (8.1). -/
def reflectionToHermitian (A : SequentialSpectrum.{0}) :
    HomotopyClass (equivariantMaps (GSpectrum.deltaTwist (T.equivariantMadsenTillmannSuspension 0))
        (barStarTwist A))
      (equivariantMaps ((GSpectrum.trivial ℤˣ).obj (T.lowerSpectrum 0)) (barStarTwist A)) :=
  restrictClass _ (hermitianClass T)

/-- **The right square of (8.9)**: the pullback of the span of (8.1), with the theories on the bulk
and the positive theories on `Σ^{n-1} MTH_{n-1}`, is the homotopy pullback of the map (8.6), which
is given up to homotopy, and (8.4), with the Hermitian theories read as families by (6.43). -/
theorem exists_isWeakEquivalence_reflectionPullback {A : SequentialSpectrum.{0}}
    {f : equivariantMaps (GSpectrum.deltaTwist (T.equivariantMadsenTillmannSuspension 0))
      (barStarTwist A) ⟶
        equivariantMaps ((GSpectrum.trivial ℤˣ).obj (T.lowerSpectrum 0)) (barStarTwist A)}
    (hf : HomotopyClass.mk f = reflectionToHermitian T A) :
    ∃ φ : positivityPullback (deltaSpan.obj (T.reflectionLift.span 0)) A ⟶
        hoPullback (f ≫ hermitianFamily (T.lowerSpectrum 0) A)
          (positiveMaps.toFamily (T.lowerSpectrum 0) A), IsWeakEquivalence φ ∧
      HomotopyClass.mk (φ ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) ∧
      HomotopyClass.mk (φ ≫ hoPullback.snd _ _) =
        HomotopyClass.mk (hoPullback.snd _ _ ≫ positiveMaps.restrict (lowerToLoopShift T) A) :=
  exists_isWeakEquivalence_positivityPullback (deltaSpan.obj (T.reflectionLift.span 0))
    (lowerToLoopShift T) A (borelWeakEquivalences_deltaSpan_proj T)
    (weakEquivalences_lowerToLoopShift T)
    (hf.trans (congrArg (restrictClass _) (spanClass_eq T).symm))

/-- **The diagram (8.9)**: the space of reflection positive theories is the homotopy pullback of any
map that is, on `Σ^{n-1} MTH_{n-1}`, the map (8.6), which is given up to homotopy, and of (8.4). -/
theorem exists_isWeakEquivalence_reflectionPositiveTheories
    {f : reflectionTheories T ⟶ hermitianTheories (m + 1) (T.lowerRep 0)}
    (hf : HomotopyClass.mk (f ≫ equivariantMaps.map
      ((GSpectrum.trivial ℤˣ).map (lowerToLoopShift T)) (𝟙 _)) =
        reflectionToHermitian T (theoryTarget m andersonDual)) :
    ∃ φ : reflectionPositiveTheories T ⟶ hoPullback (f ≫ hermitianFamily _ _)
        (positiveDefiniteTheories.toHermitian (m + 1) (T.lowerRep 0)),
      IsWeakEquivalence φ ∧
        HomotopyClass.mk (φ ≫ hoPullback.fst _ _) = HomotopyClass.mk (hoPullback.fst _ _) ∧
        HomotopyClass.mk (φ ≫ hoPullback.snd _ _) = HomotopyClass.mk (hoPullback.snd _ _) := by
  let D := deltaSpan.obj (T.reflectionLift.span 0)
  let Q := GSpectrum.toBorelHomotopyCategory.{0} ℤˣ
  let Y := barStarTwist (theoryTarget m andersonDual)
  let w := lowerToLoopShift T
  have hD := borelWeakEquivalences_deltaSpan_proj T
  have h₁ : spanClass D w hD =
      Q.map ((GSpectrum.trivial ℤˣ).map w) ≫ spanClass D (𝟙 D.positive) hD :=
    congrArg (Q.map ((GSpectrum.trivial ℤˣ).map w) ≫ ·) ((Category.id_comp _).symm.trans
      (congrArg (· ≫ _) (Q.map_id _).symm))
  have h₂ : HomotopyClass.mk f = restrictClass Y (spanClass D (𝟙 D.positive) hD) :=
    HoSSet.eq_of_comp_mk_eq (isWeakEquivalence_equivariantMaps_map ((GSpectrum.trivial ℤˣ).map w)
      (𝟙 Y) (weakEquivalences_lowerToLoopShift T) (MorphismProperty.id_mem _ _))
      (hf.trans ((congrArg (restrictClass Y) ((spanClass_eq T).symm.trans h₁)).trans
        ((restrictClass_comp Y _ _).trans (congrArg (HoSSet.comp _) (restrictClass_map Y _)))))
  obtain ⟨φ, hφ, k₁, k₂⟩ := exists_isWeakEquivalence_positivityPullback D (𝟙 D.positive)
    (theoryTarget m andersonDual) hD (SequentialSpectrum.weakEquivalences.id_mem _) h₂
  exact ⟨φ, hφ, k₁, k₂.trans (congrArg HomotopyClass.mk ((congrArg (_ ≫ ·)
    (restriction_id _ _)).trans (Category.comp_id _)))⟩

end Supplements.TheorySpaces
