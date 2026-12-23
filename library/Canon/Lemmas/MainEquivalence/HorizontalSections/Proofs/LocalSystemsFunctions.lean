import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.LocalSystemsAffine
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictedFunctions
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictedLifts
import Canon.Lemmas.MainEquivalence.HorizontalSections.Proofs.RestrictedUnits
import Canon.Lemmas.SatakeTheory.Unique.TrivialPush.Proofs.PrestackProducts

/-!
# Functions on local systems

Let `f : Z ⟶ W` be an affine left fibration of prestacks and `X` a smooth proper connected curve.
Local systems on `X` with values in `Z` are affine over those with values in `W`.  Their functions
are the homology, over the Ran space of `X`, of the functions on maps to `Z` near finite subsets of
`X`, pulled back along evaluation.  The universal arrow is the restriction of functions.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `MainEquivalence.ranEvaluation_ranSpreadMap`: evaluation commutes with maps of targets.
* `MainEquivalence.bijective_mapπ₀_liftsAlong_ranEvaluation`: lifts of local systems are lifts of
  their values near finite subsets.
* `MainEquivalence.exists_isUniversalArrowTo_ranEvaluation`: functions on local systems.
-/

universe u

open CategoryTheory AlgebraicGeometry Limits MonoidalCategory InfinityCat DerivedGeometry
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral SatakeTheory.Tori

noncomputable section

/-- An equivalence over the base followed by an isomorphism. -/
theorem InfinityCat.IsEquivalenceOver.comp_iso {K A : SSet.{u}} [SSet.Quasicategory K] {a : A ⟶ K}
    {M N : Over K} {x : A ⟶ M.left} (hx : IsEquivalenceOver a M.hom x) (j : M ≅ N)
    (ha : SSet.leftFibrations a) (hM : SSet.leftFibrations M.hom) (hN : SSet.leftFibrations N.hom) :
    IsEquivalenceOver a N.hom (x ≫ j.hom.left) := by
  have := quasicategory_of_leftFibrations ha
  have := quasicategory_of_leftFibrations hM
  have := quasicategory_of_leftFibrations hN
  have : IsIso j.hom.left := ((Over.forget _).mapIso j).isIso_hom
  exact (hx.isEquivalence.comp (isEquivalence_of_isIso j.hom.left)).isEquivalenceOver
    (SSet.leftFibrations.isCoCartesianFibration ha) (SSet.leftFibrations.isCoCartesianFibration hN)
    ((Category.assoc _ _ _).trans ((congrArg (x ≫ ·) (Over.w j.hom)).trans hx.1))

namespace MainEquivalence

section

variable {k : Type u} [Field k] (X : Over (Spec (CommRingCat.of k))) {Z W : Prestack k} (f : Z ⟶ W)

/-- The values of local systems are those of the universal one. -/
theorem valueOfMaps_localSystems (W : Prestack k) : valueOfMaps (𝟙 (localSystems X W).obj)
    (IsPullback.of_hasPullback (localSystems X W).proj (schemeDeRham X).proj).w =
      Hom.points (universalMap X W) := by
  refine (congrArg (· ≫ Hom.points (universalMap X W)) (pullback.hom_ext ?_ ?_ : _ = 𝟙 _)).trans
    (Category.id_comp _)
  · exact (pullback.lift_fst _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · exact (pullback.lift_snd _ _ _).trans (Category.id_comp _).symm

/-- The base change of a map of local systems. -/
theorem baseChange_localSystemsMap :
    ((Over.pullback (ranSpace X).proj).map (localSystemsMap X f).hom).left =
      Hom.points (prod.map (localSystemsMap X f) (𝟙 (ranSpace X))) :=
  pullback.hom_ext ((pullback.lift_fst _ _ _).trans (pullback.lift_fst _ _ _).symm)
    ((pullback.lift_snd _ _ _).trans ((pullback.lift_snd _ _ _).trans (Category.comp_id _)).symm)

/-- Evaluation near finite subsets commutes with maps of targets. -/
theorem ranEvaluation_ranSpreadMap : ranEvaluation X Z ≫ ranSpreadMap X f =
    prod.map (localSystemsMap X f) (𝟙 (ranSpace X)) ≫ ranEvaluation X W := by
  refine prestackHom_ext ((congrArg CommaMorphism.left (mappingFibration.comap_postcomp
    (ranSpace X).proj (ranIncidencePoint X) f.hom)).trans ?_)
  exact congrArg (· ≫ Hom.points (ranEvaluation X W)) (baseChange_localSystemsMap X f)

end

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [LocallyOfFiniteType X.hom] [QuasiCompact X.hom]
  [GeometricallyConnected X.hom] {Z W A : Prestack k} {f : Z ⟶ W}
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  {ρ : A ⟶ ranSpread X Z} {a : A ⟶ Prestack.prod (localSystems X W) (ranSpace X)}
  (sq : IsPullback (Hom.points ρ) (Hom.points a) (Hom.points (ranSpreadMap X f))
    (Hom.points (ranEvaluation X W)))
  {c : Prestack.prod (localSystems X Z) (ranSpace X) ⟶ A}
  (hc : c ≫ a = prod.map (localSystemsMap X f) (𝟙 _)) (hc' : c ≫ ρ = ranEvaluation X Z)

include hf ha sq hc' in
/-- **Lifts of local systems** are the lifts of their values near finite subsets. -/
theorem bijective_mapπ₀_liftsAlong_ranEvaluation {T : Prestack k} (τ : T ⟶ localSystems X W)
    (hτ : SSet.leftFibrations (Hom.points τ)) :
    Function.Bijective (SSet.mapπ₀ (liftsAlong (isPullback_prodMap (localSystemsMap X f) _)
      (Hom.points c) (congrArg Hom.points hc) (isPullback_prodMap τ (ranSpace X)).w.symm)) := by
  have := animatedAlgebras.quasicategory k
  refine bijective_mapπ₀_liftsAlong_comap (ranSpace X).proj (ranIncidencePoint X)
    (z := Hom.points (prod.fst (localSystems X W) (schemeDeRham X)))
    (n := Hom.points (prod.snd (localSystems X W) (schemeDeRham X)))
    (z₁ := Hom.points (incidenceBase X (localSystems X W)))
    (n₁ := Hom.points (prod.snd (localSystems X W) _))
    (m := Hom.points (incidenceTimes X (localSystems X W)))
    (f := f.hom) (incidenceTimes_fst X _) ?_ sq (isPullback_prodMap (localSystemsMap X f) _)
    (congrArg Hom.points hc) (congrArg Hom.points hc') (isPullback_prodMap τ (ranSpace X)).w.symm
    (IsPullback.of_hasPullback _ _) ?_ Z.property W.property hf hτ ?_ ?_
  · exact pullback.lift_snd _ _ _
  · exact (isPullback_prodSnd (localSystems X W) ((functorDeRham k).map
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst))).flip
  · exact MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.{u + 1}.rlp)
      (isPullback_prodMap τ (ranSpace X)) hτ
  · let v : (Prestack.prod T (schemeDeRham X)).points ⟶ W.points :=
      Hom.points (prod.map τ (𝟙 (schemeDeRham X)) ≫ universalMap X W)
    refine bijective_mapπ₀_precomp_of_isPullback
      (m := Hom.points (incidenceTimes X T))
      (IsPullback.of_hasPullback (Hom.points f) v)
      (isPullback_prodMap τ (schemeDeRham X)).isoPullback
      (isPullback_incidenceBase_map X τ).isoPullback ?_ _ (Category.comp_id _) ?_ ?_
    · refine pullback.hom_ext ?_ ?_
      · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_fst _ _ _))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (isPullback_incidenceBase_map X τ).isoPullback_hom_fst)).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (isPullback_prodMap τ (schemeDeRham X)).isoPullback_hom_fst)).symm
        exact (incidenceTimes_fst X T).symm
      · refine ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _))).trans ?_
        refine ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _)
          (isPullback_incidenceBase_map X τ).isoPullback_hom_snd)).trans ?_
        refine Eq.trans ?_ ((Category.assoc _ _ _).trans (congrArg (_ ≫ ·)
          (isPullback_prodMap τ (schemeDeRham X)).isoPullback_hom_snd)).symm
        exact congrArg Hom.points (timesDeRham_map_comp_prodMap τ (incidenceMark X)).symm
    · refine (congrArg (fun v => _ ≫ pullback.snd _ _ ≫ v) (valueOfMaps_localSystems X W)).trans ?_
      exact ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ Hom.points (universalMap X W))
        (isPullback_prodMap τ _).isoPullback_hom_snd)).trans (Category.id_comp _).symm
    · obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_incidenceTimes X T
      refine bijective_mapπ₀_precomp_of_isAffineMorphism
        (fun _ hB => exists_affine_of_connective hB)
        (fun g => isInvertibleEdge_of_isCartesianEdge_unitAlgebras g) (incidenceTimes X T) _
        (MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.{u + 1}.rlp) _ _ hf)
        (ha.of_isPullback_over hf W.property ?_ (IsPullback.of_hasPullback _ _))
      rw [Hom.points_proj (prod.map τ (𝟙 (schemeDeRham X)) ≫ universalMap X W)]
      exact (Prestack.prod T (schemeDeRham X)).property

end

section

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} {Z W A E : Prestack k}
  {f : Z ⟶ W}

/-- Lifts near finite subsets of the values of a local system are the sections of the pullback of
`f` along the universal local system. -/
theorem exists_isEquivalenceOver_ranSections (hf : SSet.leftFibrations (Hom.points f))
    {ρ : A ⟶ ranSpread X Z} {a : A ⟶ Prestack.prod (localSystems X W) (ranSpace X)}
    (sq : IsPullback (Hom.points ρ) (Hom.points a) (Hom.points (ranSpreadMap X f))
      (Hom.points (ranEvaluation X W)))
    {q : E ⟶ Prestack.prod (localSystems X W) (schemeDeRham X)}
    (hq : SSet.leftFibrations (Hom.points q)) {t : E.points ⟶ Z.points}
    (sqE : IsPullback t (Hom.points q) (Hom.points f) (Hom.points (universalMap X W))) :
    ∃ x, IsEquivalenceOver (Hom.points a) (Hom.points (ranSectionsBase X q hq)) x := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_points (ranSpace X)
  let s := (ranSpace X).proj
  have : SSet.Quasicategory ((Over.pullback s).obj (localSystems X W).obj).left :=
    quasicategory_points (Prestack.prod (localSystems X W) (ranSpace X))
  have hP {U : Prestack k} : SSet.leftFibrations ((Over.pullback s).obj U.obj).hom :=
    MorphismProperty.pullback_snd (P := SSet.leftHornInclusions.rlp) _ _ U.property
  have hN₁ := (isPullback_prodSnd (localSystems X W) ((functorDeRham k).map
      ((markedInGraphs X).ι ≫ FunctorToTypes.prod.fst))).flip
  obtain ⟨x, hx⟩ := exists_isEquivalenceOver_lifts
    (K := (Over.pullback s).obj (localSystems X W).obj)
    (mappingFibration.comap s (ranIncidencePoint X) W.obj) sq hN₁ (hP (U := Z)) (hP (U := W))
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
      (isPullback_baseChange s f.hom) hf) (hP (U := localSystems X W))
  have e : restrictedValue s (ranIncidencePoint X) (V := W.obj) hN₁.w ≫ pullback.fst W.proj s =
      Hom.points (incidenceTimes X (localSystems X W)) ≫ Hom.points (universalMap X W) :=
    (restrictedValue_fst s (ranIncidencePoint X) (IsPullback.of_hasPullback _ _).w hN₁.w
      (incidenceTimes_fst X (localSystems X W)) (pullback.lift_snd _ _ _)).trans
        (congrArg (_ ≫ ·) (valueOfMaps_localSystems X W))
  let j : relativeSections (Hom.points (incidenceBase X (localSystems X W)))
        (restrictedValue s (ranIncidencePoint X) (V := W.obj) hN₁.w)
          ((Over.pullback s).map f.hom).left ≅
      relativeSections _ (Hom.points (incidenceTimes X (localSystems X W))) (Hom.points q) :=
    relativeSections.isoOfIsPullback (isPullback_baseChange s f.hom) ≪≫
      eqToIso (congrArg (fun g => relativeSections _ g (Hom.points f)) e) ≪≫
        (relativeSections.isoOfIsPullback sqE).symm
  exact ⟨_, hx.comp_iso j (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq
    (leftFibrations_ranSpreadMap X hf)) (relativeSections.leftFibrations_hom
      (K := (Prestack.prod (localSystems X W) (ranSpace X)).points)
      (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp)
        (isPullback_baseChange s f.hom) hf)) (leftFibrations_sectionsBase _ _ q hq)⟩

end

section

variable {k : Type u} [Field k] [CharZero k]

/-- Functions along an equivalence of prestacks over the base. -/
theorem nonempty_pushforward_unit_iso {A B D : Prestack k} {e : A ⟶ B}
    (he : InfinityCat.IsEquivalence (Hom.points e)) {a : A ⟶ D} {b : B ⟶ D} (h : e ≫ b = a) {R R'}
    (adj : colourPullback a ⊣ R) (adj' : colourPullback b ⊣ R') :
    Nonempty (R'.obj (𝟙_ _) ≅ R.obj (𝟙_ _)) := by
  have := SatakeTheory.Tori.isEquivalence_colourPullback
    (fun x => isWeakEquivalence_fibre_of_isEquivalence e he x)
  let E := (colourPullback e).asEquivalence
  have adj₁ : colourPullback a ⊣ E.inverse ⋙ R' := (adj'.comp E.toAdjunction).ofNatIsoLeft
    (InfinityCat.Operators.colourMapComp (isSymmetricMonoidalFunctor_pullback b)
      (isSymmetricMonoidalFunctor_pullback e) (isSymmetricMonoidalFunctor_pullback a)
      ((pullback_comp e b).symm.trans (congrArg _ h)))
  exact ⟨R'.mapIso (E.unitIso.app _ ≪≫ E.inverse.mapIso (Functor.Monoidal.εIso
    (colourPullback e)).symm) ≪≫ (adj₁.rightAdjointUniq adj).app _⟩

end

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {Z W A : Prestack k} {f : Z ⟶ W}
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  {ρ : A ⟶ ranSpread X Z} {a : A ⟶ Prestack.prod (localSystems X W) (ranSpace X)}
  (sq : IsPullback (Hom.points ρ) (Hom.points a) (Hom.points (ranSpreadMap X f))
    (Hom.points (ranEvaluation X W)))

include hf ha sq in
/-- Functions on lifts near finite subsets of the values of a local system extend along
enlargements of finite subsets. -/
theorem isExtendableSheaf_ranLifts {R} (adj : colourPullback a ⊣ R) :
    IsExtendableSheaf (ranEnlargements (localSystems X W) X) (R.obj (𝟙_ _)) := by
  have := animatedAlgebras.quasicategory k
  have := quasicategory_dgAlgebra k
  let v := universalMap X W
  let q := strictPullback.fst v f hf
  have sqE := (strictPullback.isPullback_points v f hf).flip
  have hq : SSet.leftFibrations (Hom.points q) :=
    MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sqE hf
  have hv : SSet.leftFibrations (Hom.points v ≫ W.proj) := by
    rw [Hom.points_proj v]
    exact (Prestack.prod (localSystems X W) (schemeDeRham X)).property
  have hq' : IsAffineMorphism (Hom.points q) := ha.of_isPullback_over hf W.property hv sqE
  obtain ⟨x, hx⟩ := exists_isEquivalenceOver_ranSections hf sq hq sqE
  have := quasicategory_points A
  have := quasicategory_points (ranSections X q hq)
  let e : A ⟶ ranSections X q hq := ObjectProperty.homMk (Over.homMk x (by
    refine (congrArg (x ≫ ·) (Hom.points_proj (ranSectionsBase X q hq)).symm).trans ?_
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) hx.1).trans (Hom.points_proj a))))
  have hr := isAffineMorphism_ranSectionsBase hq hq'
  obtain ⟨R', adj', -⟩ := exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k)
    (ranSectionsBase X q hq) (leftFibrations_sectionsBase _ _ q hq) hr
  obtain ⟨i⟩ := nonempty_pushforward_unit_iso (e := e) hx.isEquivalence (prestackHom_ext hx.1)
    adj adj'
  exact (isExtendableSheaf_ranSections X q hq hr adj').of_iso _ i

end

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {Z W A : Prestack k} {f : Z ⟶ W}
  (hf : SSet.leftFibrations (Hom.points f)) (ha : IsAffineMorphism (Hom.points f))
  {ρ : A ⟶ ranSpread X Z} {a : A ⟶ Prestack.prod (localSystems X W) (ranSpace X)}
  (sq : IsPullback (Hom.points ρ) (Hom.points a) (Hom.points (ranSpreadMap X f))
    (Hom.points (ranEvaluation X W)))

include hf ha sq in
/-- Functions on local systems with values in an affine family, for right adjoints of inverse
images. -/
theorem exists_isUniversalArrowTo_localSystemsMap {c}
    (hc : c ≫ a = prod.map (localSystemsMap X f) (𝟙 _)) (hc' : c ≫ ρ = ranEvaluation X Z) {R}
    (adj : colourPullback a ⊣ R) {Q} (adjq : colourPullback (localSystemsMap X f) ⊣ Q) :
    ∃ η : R.obj (𝟙_ _) ⟶ (colourPullback (ranBase X (localSystems X W))).obj (Q.obj (𝟙_ _)),
      (colourPullback (ranBase X (localSystems X W))).IsUniversalArrowTo η ∧
        (colourPullback (ranChange X (localSystemsMap X f))).map η ≫
            SatakeTheory.MainEquivalence.pullImage (ranChange_fst X (localSystemsMap X f)).symm
              (adjq.counit.app (𝟙_ _)) ≫ Functor.OplaxMonoidal.η (colourPullback (ranBase X _)) =
          SatakeTheory.MainEquivalence.restrictImage hc (adj.counit.app (𝟙_ _)) ≫
            Functor.OplaxMonoidal.η (colourPullback c) := by
  have hA : SSet.leftFibrations (Hom.points a) := MorphismProperty.of_isPullback
    (P := SSet.leftHornInclusions.rlp) sq (leftFibrations_ranSpreadMap X hf)
  have hA' : IsAffineMorphism (Hom.points a) :=
    (isAffineMorphism_ranSpreadMap X hf ha).of_isPullback_over (leftFibrations_ranSpreadMap X hf)
      (ranSpread X W).property (by
        rw [Hom.points_proj (ranEvaluation X W)]
        exact (Prestack.prod (localSystems X W) (ranSpace X)).property) sq
  have hπ : SSet.leftFibrations (Hom.points (localSystemsMap X f)) :=
    mappingFibration.leftFibrations_postcomp hf
  refine exists_isUniversalArrowTo_of_bijective_lifts X hπ hA hA' hc
    (isPullback_dgPointsMap_of_points (isPullback_prodMap (localSystemsMap X f) (ranSpace X))
      (Prestack.prod.map_fst _ _).symm) (fun {B} z hz => ?_) adj
      (isExtendableSheaf_ranLifts X hf ha sq adj) adjq
  exact bijective_mapπ₀_liftsAlong_dgPointsMap hπ hA (isPullback_prodMap (localSystemsMap X f) _)
    (congrArg Hom.points hc)
    (fun {T} τ hτ => ⟨_, _, _, isPullback_prodMap τ _,
      bijective_mapπ₀_liftsAlong_ranEvaluation X hf ha sq hc hc' τ hτ⟩) _ _ z hz

end

section

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k)))
  [GeometricallyConnected X.hom] [IsProper X.hom] [SmoothOfRelativeDimension 1 X.hom]
  [Nonempty X.left] {Z W : Prestack k} {f : Z ⟶ W}

/-- **Functions on local systems with values in an affine family** are the homology, over the finite
subsets of the curve, of the functions on values near finite subsets, by evaluation. -/
theorem exists_isUniversalArrowTo_ranEvaluation (hf : SSet.leftFibrations (Hom.points f))
    (ha : IsAffineMorphism (Hom.points f)) {b : qcohHo.obj (Opposite.op (ranSpread X W))}
    {β : (sheafPullback (ranSpreadMap X f)).obj b ⟶ SatakeTheory.Tori.unitSheaf (ranSpread X Z)}
    (hβ : ∀ N, Function.Bijective fun x : N ⟶ b => (sheafPullback (ranSpreadMap X f)).map x ≫ β)
    {M : qcohHo.obj (Opposite.op (localSystems X W))}
    {α : (sheafPullback (localSystemsMap X f)).obj M ⟶
      SatakeTheory.Tori.unitSheaf (localSystems X Z)}
    (hα : ∀ N, Function.Bijective fun x : N ⟶ M =>
      (sheafPullback (localSystemsMap X f)).map x ≫ α) :
    ∃ η : (sheafPullback (ranEvaluation X W)).obj b ⟶
        (sheafPullback (ranBase X (localSystems X W))).obj M,
      (sheafPullback (ranBase X (localSystems X W))).IsUniversalArrowTo η ∧
        (sheafPullback (ranChange X (localSystemsMap X f))).map η ≫
            pullFunctions (ranChange_fst X (localSystemsMap X f)).symm α =
          pullFunctions (ranEvaluation_ranSpreadMap X f) β := by
  have := quasicategory_dgAlgebra k
  have hr := leftFibrations_ranSpreadMap X hf
  have hr' := isAffineMorphism_ranSpreadMap X hf ha
  let a := strictPullback.fst (ranEvaluation X W) (ranSpreadMap X f) hr
  have sq := (strictPullback.isPullback_points (ranEvaluation X W) (ranSpreadMap X f) hr).flip
  obtain ⟨c, hc', hc⟩ :=
    SatakeTheory.exists_hom_of_isPullback sq _ _ (ranEvaluation_ranSpreadMap X f)
  obtain ⟨R, adj, -⟩ := exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k) a
    (MorphismProperty.of_isPullback (P := SSet.leftHornInclusions.rlp) sq hr)
    (hr'.of_isPullback_over hr (ranSpread X W).property (by
      rw [Hom.points_proj (ranEvaluation X W)]
      exact (Prestack.prod (localSystems X W) (ranSpace X)).property) sq)
  obtain ⟨Q, adjq, -⟩ := exists_iso_tensorRight_of_affine (isCoCartesianFamily_moduleFamilyProj k)
    (localSystemsMap X f) (mappingFibration.leftFibrations_postcomp hf)
    (isAffineMorphism_localSystemsMap hf ha)
  obtain ⟨e, he, H⟩ := exists_isUniversalArrowTo_localSystemsMap X hf ha sq hc hc' adj adjq
  obtain ⟨_, _⟩ := full_and_faithful_sheafPullback_prodFst_ranSpace X (localSystems X Z)
  have := full_colourPullback (ranBase X (localSystems X Z))
  have := faithful_colourPullback (ranBase X (localSystems X Z))
  exact exists_isUniversalArrowTo_pullFunctions (ranChange_fst X (localSystemsMap X f)).symm hc adj
    adjq he H hr hr' sq hc' (ranEvaluation_ranSpreadMap X f) hβ hα

end

end MainEquivalence

end
