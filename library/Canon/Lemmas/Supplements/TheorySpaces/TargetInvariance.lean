import Canon.Lemmas.FurtherNotions.ReflectionComparison
import Canon.Lemmas.FurtherNotions.TheorySpaces.AndersonSpectrum
import Canon.Lemmas.FurtherNotions.TheorySpaces.ComparisonRelation
import Canon.Lemmas.FurtherNotions.TheorySpaces.SpanClasses
import Canon.Lemmas.StableHomotopy.Fractions

/-!
# The spaces of theories do not depend on the chosen Anderson dual

A map of spectra `A → A'` acts on the spaces of maps, of positive theories and of theories on a span
with target `A`, compatibly with restriction, and a weak equivalence of spectra acts by weak
equivalences. So the map (8.18) of Freed–Hopkins, from the stable to the reflection positive
theories, is natural in the target, and for two spectra that are `Iℤ(1)` it is the same map up to
equivalences of its source and of its target.

## Main definitions

* `Supplements.TheorySpaces.positivityPullbackMap h D`: the map of the spaces of theories on the
  span `D` that a map `h` of the targets induces.

## Main results

* `Supplements.TheorySpaces.postcomp_comparisonInto`: the map (8.18) is natural in the target.
* `Supplements.TheorySpaces.exists_isWeakEquivalence_comparison`: the map (8.18) does not depend
  on the chosen spectrum `Iℤ(1)`.
* `Supplements.TheorySpaces.exists_isComparisonClass_iff`: nor does the correspondence (8.22).
-/

universe u

open CategoryTheory Opposite HigherCat CobordismProgram FurtherNotions.TheorySpaces

noncomputable section

namespace Supplements.TheorySpaces

variable {A A' : SequentialSpectrum.{0}} (h : A ⟶ A') (P : SequentialSpectrum.{0})

/-- Composition of the maps of spectra with a map of the targets. -/
def postcomposition : spectrumMaps P A ⟶ spectrumMaps P A' :=
  (spectrumMapsFunctor.obj (op P)).map h

/-- The map `A^γ ∧ S^{σ-1} → A'^γ ∧ S^{σ-1}` of a map `A → A'` of spectra. -/
def barStarTwistMap : barStarTwist A ⟶ barStarTwist A' :=
  GSpectrum.deltaTwistFunctor.map (GSpectrum.gammaTwistFunctor.map ((GSpectrum.trivial ℤˣ).map h))

/-- The map `Ω (A ∧ S¹) → Ω (A' ∧ S¹)` of a map `A → A'` of spectra. -/
def loopSuspensionMap : ((GSpectrum.trivial ℤˣ).obj A).suspension.loop ⟶
    ((GSpectrum.trivial ℤˣ).obj A').suspension.loop :=
  GSpectrum.loopMap (GSpectrum.suspensionMap ((GSpectrum.trivial ℤˣ).map h))

/-- The evaluation `A^γ ∧ S^{σ-1} → Ω (A ∧ S¹)` is natural. -/
theorem barStarTwistMap_familyEval :
    barStarTwistMap h ≫ familyEval A' = familyEval A ≫ loopSuspensionMap h := by
  have key : ∀ n z, SequentialSpectrum.Hom.app A'.suspension.loopCounit n
      (SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap
        (SequentialSpectrum.loopMap (SequentialSpectrum.suspensionMap h))) n z) =
      SequentialSpectrum.Hom.app (SequentialSpectrum.suspensionMap h) n
        (SequentialSpectrum.Hom.app A.suspension.loopCounit n z) :=
    fun _ => Quot.ind fun _ => rfl
  exact GSpectrum.hom_ext (SequentialSpectrum.hom_ext fun n _ =>
    Path.ext (funext fun _ => key n _))

/-- The map `A → Ω (A ∧ S¹)` is natural. -/
theorem loopUnit_loopSuspensionMap :
    (GSpectrum.trivial ℤˣ).map h ≫ GSpectrum.loopUnit ((GSpectrum.trivial ℤˣ).obj A') =
      GSpectrum.loopUnit ((GSpectrum.trivial ℤˣ).obj A) ≫ loopSuspensionMap h :=
  GSpectrum.hom_ext (SequentialSpectrum.loopUnit_naturality h).symm

/-- Constant homotopy fixed points are compatible with composition. -/
theorem constantFixedPoint_map :
    constantFixedPoint P A ≫ equivariantMaps.map (𝟙 _) ((GSpectrum.trivial ℤˣ).map h) =
      postcomposition h P ≫ constantFixedPoint P A' := by
  have e : conjugationMap (𝟙 ((GSpectrum.trivial ℤˣ).obj P)) ((GSpectrum.trivial ℤˣ).map h) =
      postcomposition h P :=
    (congrArg (· ≫ postcomposition h P) (restriction_id P A)).trans (Category.id_comp _)
  ext n y
  refine Subtype.ext (Functor.HomObj.ext (funext fun c => funext fun b => ?_))
  ext p
  refine (congrArg (fun k : spectrumMaps P A ⟶ spectrumMaps P A' =>
    k.app c ((spectrumMaps P A).map b y)) e).trans ?_
  exact ConcreteCategory.congr_hom ((postcomposition h P).naturality b) y

/-- The constant families are compatible with a map of the targets. -/
theorem constantFamily_map :
    constantFamily P A ≫ equivariantMaps.map (𝟙 _) (loopSuspensionMap h) =
      postcomposition h P ≫ constantFamily P A' := by
  rw [constantFamily, constantFamily, ← Category.assoc, ← constantFixedPoint_map, Category.assoc,
    Category.assoc, ← equivariantMaps.map_comp, ← equivariantMaps.map_comp,
    loopUnit_loopSuspensionMap]

/-- The map `A_pos → A'_pos` of a map `A → A'` of spectra. -/
def positiveLinesMap : positiveLines A ⟶ positiveLines A' :=
  positiveLines.value A ≫ h ≫ (positiveLines.iso A').inv

/-- It is the given map on values. -/
theorem positiveLinesMap_value :
    positiveLinesMap h ≫ positiveLines.value A' = positiveLines.value A ≫ h :=
  rfl

/-- The map of positive theories that a map of the targets induces. -/
def positiveTheoriesMap : positiveMaps P A ⟶ positiveMaps P A' :=
  postcomposition (positiveLinesMap h) P

/-- The map of a positive theory is compatible with a map of the targets. -/
theorem positiveTheoriesMap_toMap : positiveTheoriesMap h P ≫ positiveMaps.toMap P A' =
    positiveMaps.toMap P A ≫ postcomposition h P :=
  ((spectrumMapsFunctor.obj (op P)).map_comp _ _).symm.trans
    ((congrArg (spectrumMapsFunctor.obj (op P)).map (positiveLinesMap_value h)).trans
      ((spectrumMapsFunctor.obj (op P)).map_comp _ _))

/-- The family of a positive theory is compatible with a map of the targets. -/
theorem positiveTheoriesMap_toFamily : positiveTheoriesMap h P ≫ positiveMaps.toFamily P A' =
    positiveMaps.toFamily P A ≫ equivariantMaps.map (𝟙 _) (loopSuspensionMap h) := by
  rw [positiveMaps.toFamily, positiveMaps.toFamily, Category.assoc, constantFamily_map,
    ← Category.assoc, positiveTheoriesMap_toMap, Category.assoc]

/-- Composition and restriction of maps of spectra commute. -/
theorem restriction_postcomposition {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P) :
    restriction f A ≫ postcomposition h P' = postcomposition h P ≫ restriction f A' :=
  ((spectrumMapsFunctor.map f.op).naturality h).symm

/-- Changes of the target and restriction of positive theories commute. -/
theorem restrict_positiveTheoriesMap {P P' : SequentialSpectrum.{0}} (f : P' ⟶ P) :
    positiveMaps.restrict f A ≫ positiveTheoriesMap h P' =
      positiveTheoriesMap h P ≫ positiveMaps.restrict f A' :=
  restriction_postcomposition (positiveLinesMap h) f

variable (D : PositivitySpan (GSpectrum.trivial ℤˣ))

/-- Restriction along the leg to the bulk is compatible with a map of the targets. -/
theorem map_incl_loopSuspensionMap :
    equivariantMaps.map D.incl (familyEval A) ≫ equivariantMaps.map (𝟙 _) (loopSuspensionMap h) =
      equivariantMaps.map (𝟙 _) (barStarTwistMap h) ≫
        equivariantMaps.map D.incl (familyEval A') := by
  rw [← equivariantMaps.map_comp, ← equivariantMaps.map_comp, barStarTwistMap_familyEval,
    Category.id_comp, Category.comp_id]

/-- The map of the homotopy pullbacks of a span that a map of the targets induces. -/
def positivityPullbackMap : positivityPullback D A ⟶ positivityPullback D A' :=
  hoPullback.map (equivariantMaps.map (𝟙 _) (barStarTwistMap h)) (positiveTheoriesMap h D.positive)
    (equivariantMaps.map (𝟙 _) (loopSuspensionMap h)) (map_incl_loopSuspensionMap h D) (by
      rw [Category.assoc, ← equivariantMaps.map_comm, ← Category.assoc,
        ← positiveTheoriesMap_toFamily, Category.assoc])

/-- Changes of the target and restriction along a map of spans commute. -/
theorem restrict_positivityPullbackMap {D D' : PositivitySpan (GSpectrum.trivial ℤˣ)} (f : D ⟶ D') :
    positivityPullback.restrict f A ≫ positivityPullbackMap h D =
      positivityPullbackMap h D' ≫ positivityPullback.restrict f A' := by
  refine (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).trans
    (Eq.trans ?_ (hoPullback.map_comp _ _ _ _ _ _ _ _ _ _).symm)
  congr 1
  · exact (equivariantMaps.map_comm _ _).symm
  · exact (equivariantMaps.map_comm _ _).symm

/-- The positive part of a theory on a span is compatible with a map of the targets. -/
theorem positivityPullbackMap_positivePart : positivityPullbackMap h D ≫ positivePart A' D =
    positivePart A D ≫ postcomposition h D.positive :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ positiveMaps.toMap _ A')
    (hoPullback.map_snd _ _ _ _ _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (hoPullback.snd _ _ ≫ ·) (positiveTheoriesMap_toMap h D.positive)).trans
        (Category.assoc _ _ _).symm)))

section Comparison

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift)

/-- The stable part of a theory on the stable span is compatible with a map of the targets. -/
theorem positivityPullbackMap_stablePart :
    positivityPullbackMap h (deltaSpan.obj L.stableSpan) ≫ stablePart L A' =
      stablePart L A ≫ postcomposition h T.madsenTillmann :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ restriction (toLoopShift T) A')
    (positivityPullbackMap_positivePart h _)).trans ((Category.assoc _ _ _).trans
      ((congrArg (positivePart A _ ≫ ·)
        (restriction_postcomposition h (toLoopShift T)).symm).trans (Category.assoc _ _ _).symm)))

variable {J J' : SequentialSpectrum.{0}}

/-- **The map (8.18) is natural** in the target. -/
theorem postcomp_comparisonInto (h : theoryTarget m J ⟶ theoryTarget m J') :
    HomotopyClass.postcomp _ (positivityPullbackMap h (deltaSpan.obj (L.span 0)))
        (comparisonInto L J) =
      HomotopyClass.precomp (postcomposition h T.madsenTillmann) _ (comparisonInto L J') :=
  postcomp_eq_precomp_of_comm (isWeakEquivalence_stablePart L (theoryTarget m J))
    (precomp_comparisonInto L J') (precomp_comparisonInto L J)
    (positivityPullbackMap_stablePart h L).symm
    (restrict_positivityPullbackMap h (deltaSpan.map L.stageToStableSpan))

end Comparison

section WeakEquivalence

variable (hh : SequentialSpectrum.weakEquivalences h)
include hh

/-- Composition with a weak equivalence of the targets is a weak equivalence of the spaces of maps
of spectra. -/
theorem isWeakEquivalence_postcomposition : IsWeakEquivalence (postcomposition h P) :=
  isWeakEquivalence_spectrumMapsFunctor_map P h hh

/-- The map `A^γ ∧ S^{σ-1} → A'^γ ∧ S^{σ-1}` of a weak equivalence is a weak equivalence. -/
theorem borelWeakEquivalences_barStarTwistMap :
    GSpectrum.borelWeakEquivalences ℤˣ (barStarTwistMap h) :=
  FurtherNotions.ReflectionComparison.borelWeakEquivalences_deltaTwist_map _
    (FurtherNotions.ReflectionComparison.borelWeakEquivalences_gammaTwist_map _ hh)

/-- The map `A_pos → A'_pos` of a weak equivalence is a weak equivalence. -/
theorem weakEquivalences_positiveLinesMap :
    SequentialSpectrum.weakEquivalences (positiveLinesMap h) :=
  SequentialSpectrum.weakEquivalences.comp_mem _ _
    (SequentialSpectrum.weakEquivalences.of_isIso (positiveLines.iso A).hom)
      (SequentialSpectrum.weakEquivalences.comp_mem _ _ hh
        (SequentialSpectrum.weakEquivalences.of_isIso (positiveLines.iso A').inv))

/-- A weak equivalence of the targets induces one of the spaces of positive theories. -/
theorem isWeakEquivalence_positiveTheoriesMap : IsWeakEquivalence (positiveTheoriesMap h P) :=
  isWeakEquivalence_postcomposition _ P (weakEquivalences_positiveLinesMap h hh)

/-- A weak equivalence of the targets induces one of the spaces of theories on a span. -/
theorem isWeakEquivalence_positivityPullbackMap : IsWeakEquivalence (positivityPullbackMap h D) :=
  isWeakEquivalence_hoPullback_map_of_isWeakEquivalence
    (isWeakEquivalence_equivariantMaps_map _ _ (MorphismProperty.id_mem _ _)
      (borelWeakEquivalences_barStarTwistMap h hh))
    (isWeakEquivalence_positiveTheoriesMap h D.positive hh)
    (isWeakEquivalence_equivariantMaps_map _ (loopSuspensionMap h) (MorphismProperty.id_mem _ _)
      ((SequentialSpectrum.weakEquivalences_loopMap_iff _).2
        (SequentialSpectrum.weakEquivalences_suspensionMap h hh))) _ _

end WeakEquivalence

/-- A weak equivalence of spectra gives one of their iterated suspensions. -/
theorem exists_weakEquivalences_iterate_suspension (d : ℕ) {J J' : SequentialSpectrum.{0}}
    (h : J ⟶ J') (hh : SequentialSpectrum.weakEquivalences h) :
    ∃ k : SequentialSpectrum.suspension^[d] J ⟶ SequentialSpectrum.suspension^[d] J',
      SequentialSpectrum.weakEquivalences k := by
  induction d generalizing J J' with
  | zero => exact ⟨h, hh⟩
  | succ d ih => exact ih _ (SequentialSpectrum.weakEquivalences_suspensionMap h hh)

/-- Two squares that commute up to homotopy and have one side in common are composed to one, when
the horizontal sides of the first have an inverse up to homotopy. -/
theorem postcomp_eq_precomp_of_squares {X₀ X₁ X₂ Y₀ Y₁ Y₂ : SSet.{u}} {p : X₀ ⟶ X₁} {q : Y₀ ⟶ Y₁}
    {p' : X₀ ⟶ X₂} {q' : Y₀ ⟶ Y₂} {a : X₁ ⟶ X₀} {b : Y₁ ⟶ Y₀}
    (ha : HomotopyClass.mk (a ≫ p) = HomotopyClass.mk (𝟙 X₁))
    (hb : HomotopyClass.mk (q ≫ b) = HomotopyClass.mk (𝟙 Y₀)) {c₀ : HomotopyClass X₀ Y₀}
    {c₁ : HomotopyClass X₁ Y₁} {c₂ : HomotopyClass X₂ Y₂}
    (h : HomotopyClass.postcomp _ q c₀ = HomotopyClass.precomp p _ c₁)
    (h' : HomotopyClass.postcomp _ q' c₀ = HomotopyClass.precomp p' _ c₂) :
    HomotopyClass.postcomp _ (b ≫ q') c₁ = HomotopyClass.precomp (a ≫ p') _ c₂ := by
  obtain ⟨f₀, rfl⟩ := HomotopyClass.mk_surjective c₀
  obtain ⟨f₁, rfl⟩ := HomotopyClass.mk_surjective c₁
  obtain ⟨f₂, rfl⟩ := HomotopyClass.mk_surjective c₂
  have h₁ := HomotopyClass.mk_comp_congr_left ha (f₁ ≫ b ≫ q')
  have h₂ := HomotopyClass.mk_comp_congr_right a (HomotopyClass.mk_comp_congr_left h (b ≫ q'))
  have h₃ := HomotopyClass.mk_comp_congr_right (a ≫ f₀) (HomotopyClass.mk_comp_congr_left hb q')
  have h₄ := HomotopyClass.mk_comp_congr_right a h'
  simp only [HomotopyClass.postcomp_mk, HomotopyClass.precomp_mk, Category.assoc,
    Category.id_comp] at h₁ h₂ h₃ h₄ ⊢
  exact h₁.symm.trans (h₂.symm.trans (h₃.trans h₄))

section Invariance

open SequentialSpectrum (toHomotopyCategory HomotopyClasses)
open FurtherTheory.FusionLoops.HigherCat (mapπ₀_eq_of_homotopyClass_mk_eq)

variable {m : ℕ} {H : Type} [Group H] [TopologicalSpace H] {S : SymmetryType (m + 1) H}
  {T : S.Stabilization} (L : T.ReflectionLift) {J J' : SequentialSpectrum.{0}}

/-- **The map (8.18) depends on the target only up to equivalence**: an isomorphism of two targets
in the homotopy category of spectra gives equivalences of the spaces of stable theories, which is
composition with an isomorphism on classes, and of the spaces of reflection positive theories, that
carry the one map to the other. -/
theorem exists_isWeakEquivalence_comparisonInto
    (φ : toHomotopyCategory.obj J ≅ toHomotopyCategory.obj J') :
    ∃ (ψ : toHomotopyCategory.obj (theoryTarget m J) ≅ toHomotopyCategory.obj (theoryTarget m J'))
      (a : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶
        spectrumMaps T.madsenTillmann (theoryTarget m J'))
      (b : theoriesInto L J ⟶ theoriesInto L J'),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧
        (∀ u, SSet.mapπ₀ a (componentOfClass u) = componentOfClass (u ≫ ψ.hom)) ∧
        HomotopyClass.postcomp _ b (comparisonInto L J) =
          HomotopyClass.precomp a _ (comparisonInto L J') := by
  obtain ⟨ρ, hρ⟩ := SequentialSpectrum.Roof.exists_toHom_eq φ.hom
  have : IsIso (toHomotopyCategory.map ρ.back) :=
    SequentialSpectrum.weakEquivalences.Q_inverts _ ρ.back_mem
  have hfwd : SequentialSpectrum.weakEquivalences ρ.fwd := by
    rw [SequentialSpectrum.weakEquivalences_iff_isIso, (ρ.toHom_eq_iff _).1 hρ]
    infer_instance
  obtain ⟨k, hk⟩ := exists_weakEquivalences_iterate_suspension (m + 1 + 1) ρ.back ρ.back_mem
  obtain ⟨l, hl⟩ := exists_weakEquivalences_iterate_suspension (m + 1 + 1) ρ.fwd hfwd
  have : IsIso (toHomotopyCategory.map k) := SequentialSpectrum.weakEquivalences.Q_inverts _ hk
  have : IsIso (toHomotopyCategory.map l) := SequentialSpectrum.weakEquivalences.Q_inverts _ hl
  have hak := isWeakEquivalence_postcomposition k T.madsenTillmann hk
  have hbk := isWeakEquivalence_positivityPullbackMap k (deltaSpan.obj (L.span 0)) hk
  obtain ⟨a, ha, ha'⟩ := hak.exists_homotopyInverse
  obtain ⟨b, hb, hb'⟩ := hbk.exists_homotopyInverse
  refine ⟨(asIso (toHomotopyCategory.map k)).symm ≪≫ asIso (toHomotopyCategory.map l),
    a ≫ postcomposition l _, b ≫ positivityPullbackMap l _, ?_, ?_, fun u => ?_, ?_⟩
  · exact (IsWeakEquivalence.of_comp_right hak
      ((isWeakEquivalence_of_isIso (𝟙 _)).of_homotopyClass_eq ha'.symm)).comp
        (isWeakEquivalence_postcomposition l T.madsenTillmann hl)
  · exact (IsWeakEquivalence.of_comp_right hbk
      ((isWeakEquivalence_of_isIso (𝟙 _)).of_homotopyClass_eq hb'.symm)).comp
        (isWeakEquivalence_positivityPullbackMap l _ hl)
  · have hu : SSet.mapπ₀ (postcomposition k T.madsenTillmann)
        (componentOfClass (u ≫ inv (toHomotopyCategory.map k))) = componentOfClass u := by
      refine (componentOfClass_comp_map _ k).symm.trans (congrArg componentOfClass ?_)
      rw [Category.assoc, IsIso.inv_hom_id, Category.comp_id]
    have h₁ := congrFun (mapπ₀_eq_of_homotopyClass_mk_eq ha)
      (componentOfClass (u ≫ inv (toHomotopyCategory.map k)))
    have h₂ : SSet.mapπ₀ a (componentOfClass u) =
        componentOfClass (u ≫ inv (toHomotopyCategory.map k)) := by
      rw [← hu]
      exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans (h₁.trans (SSet.mapπ₀_id_apply _))
    refine (SSet.mapπ₀_comp_apply _ _ _).trans ((congrArg _ h₂).trans
      ((componentOfClass_comp_map _ l).symm.trans (congrArg componentOfClass ?_)))
    exact Category.assoc _ _ _
  · exact postcomp_eq_precomp_of_squares ha' hb (postcomp_comparisonInto L k)
      (postcomp_comparisonInto L l)

/-- **The map (8.18) does not depend on the chosen spectrum `Iℤ(1)`**: for every spectrum `J` that
is `Iℤ(1)` the spaces of stable theories and of reflection positive theories with target `Σ^{n+1} J`
are equivalent to those of the chosen one, by equivalences that carry (8.18) to (8.18). -/
theorem exists_isWeakEquivalence_comparison (hJ : J.IsAndersonDual 0) :
    ∃ (ψ : toHomotopyCategory.obj (theoryTarget m J) ≅
        toHomotopyCategory.obj (theoryTarget m andersonDual))
      (a : spectrumMaps T.madsenTillmann (theoryTarget m J) ⟶ stableTheories T)
      (b : theoriesInto T.reflectionLift J ⟶ reflectionPositiveTheories T),
      IsWeakEquivalence a ∧ IsWeakEquivalence b ∧
        (∀ u, SSet.mapπ₀ a (componentOfClass u) = componentOfClass (u ≫ ψ.hom)) ∧
        HomotopyClass.postcomp _ b (comparisonInto T.reflectionLift J) =
          HomotopyClass.precomp a _ (comparison T) :=
  have ⟨φ⟩ := nonempty_iso_andersonDual hJ
  exists_isWeakEquivalence_comparisonInto T.reflectionLift φ

/-- **The correspondence of classes (8.22) does not depend on the chosen spectrum `Iℤ(1)`**: for
every spectrum `J` that is `Iℤ(1)`, composition with an isomorphism `Σ^{n+1} J ≅ Σ^{n+1} Iℤ(1)` and
a bijection of the reflection positive classes carry the correspondence with target `Σ^{n+1} J` to
that with the chosen target. -/
theorem exists_isComparisonClass_iff (T : S.Stabilization) (hJ : J.IsAndersonDual 0) :
    ∃ (ψ : toHomotopyCategory.obj (theoryTarget m J) ≅
        toHomotopyCategory.obj (theoryTarget m andersonDual))
      (e : SSet.π₀ (theoriesInto T.reflectionLift J) ≃ SSet.π₀ (reflectionPositiveTheories T)),
      ∀ (u : HomotopyClasses T.madsenTillmann (theoryTarget m J)) (x),
        IsImageUnder (comparisonInto T.reflectionLift J) u x ↔
          SymmetryType.Stabilization.ReflectionLift.IsComparisonClass (u ≫ ψ.hom) (e x) := by
  obtain ⟨ψ, a, b, -, hb, ha, h⟩ := exists_isWeakEquivalence_comparison (T := T) hJ
  refine ⟨ψ, Equiv.ofBijective _ hb.bijective_mapπ₀, fun u x => ?_⟩
  obtain ⟨f, hf⟩ := HomotopyClass.mk_surjective (comparisonInto T.reflectionLift J)
  obtain ⟨f', hf'⟩ := HomotopyClass.mk_surjective (comparison T)
  rw [← hf, ← hf'] at h
  have key : SSet.mapπ₀ b (SSet.mapπ₀ f (componentOfClass u)) =
      SSet.mapπ₀ f' (componentOfClass (u ≫ ψ.hom)) := by
    rw [← ha]
    exact (SSet.mapπ₀_comp_apply _ _ _).symm.trans
      ((congrFun (mapπ₀_eq_of_homotopyClass_mk_eq h) _).trans (SSet.mapπ₀_comp_apply _ _ _))
  constructor
  · rintro ⟨g, hg, rfl⟩
    refine ⟨f', hf', key.symm.trans (congrArg (SSet.mapπ₀ b) ?_)⟩
    exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (hf.trans hg.symm)) _
  · rintro ⟨g, hg, hx⟩
    refine ⟨f, hf, hb.bijective_mapπ₀.1 (key.trans (Eq.trans ?_ hx))⟩
    exact congrFun (mapπ₀_eq_of_homotopyClass_mk_eq (hf'.trans hg.symm)) _

end Invariance

end Supplements.TheorySpaces
