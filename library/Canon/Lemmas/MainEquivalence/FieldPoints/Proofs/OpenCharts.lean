import Canon.Bridge.Proofs.DerivedGeometry.AnimatedEquivalence
import Canon.Lemmas.DerivedGeometry.BaseChange.PointSlice
import Canon.Lemmas.DerivedGeometry.PerfectStacks.Proofs.SchemeCharts
import Canon.Lemmas.DerivedGeometry.QCohSmall.BasicOpens
import Canon.Lemmas.DerivedGeometry.ZariskiRestriction.Proofs.PushforwardCriterion
import Canon.Lemmas.MainEquivalence.FieldPoints.FamilyGluing
import Canon.Lemmas.SatakeTheory.Existence.Strata.StableHomotopy

/-!
# Sheaves and direct images from affine opens

Quasi-coherent sheaves on a prestack with affine diagonal and a finite cover by affine opens are
built by extensions from direct images from these opens.

## Main results

* `SatakeTheory.MainEquivalence.exists_openCharts`: the theorem, with control of the sheaves that
  occur.
-/

universe u

open CategoryTheory CategoryTheory.Limits Pretriangulated Simplicial Opposite SSet
  MonoidalCategory InfinityCat InfinityFoundations DerivedGeometry DerivedGeometry.Prestack
  DerivedGeometry.PerfectStacks

noncomputable section

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [CharZero k]

attribute [local instance] DivisionRing.toRatAlgebra

/-- The charts of a finite affine cover commute. -/
theorem exists_affineCharts (X : Prestack k) (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj) :
    ∃ (m : ℕ) (c : Fin m → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (G : ∀ i, (underlying (modProj ((dgPoints.algebra X).app _ (c i))) : SSet.{u + 1}) ⟶ QCoh X),
      (∀ i, IsAffineOpenPoint X (c i).1.1) ∧ (∀ i, SSet.PreservesSmallColimits.{u} (G i)) ∧
      (∀ i, SSet.PreservesSmallColimits.{u} (underlyingEvaluation X (c i))) ∧
      (∀ i, Nonempty ((hoFunctor.map (underlyingEvaluation X (c i))).toFunctor ⊣
        (hoFunctor.map (G i)).toFunctor)) ∧
      (∀ i, (hoFunctor.map (G i)).toFunctor.Full) ∧
      (∀ i, (hoFunctor.map (G i)).toFunctor.Faithful) ∧
      (∀ M, (∀ i, IsZero ((hoFunctor.map (underlyingEvaluation X (c i))).toFunctor.obj M)) →
        IsZero M) ∧
      ∀ i j M, IsZero ((hoFunctor.map (underlyingEvaluation X (c j))).toFunctor.obj M) →
        IsZero ((hoFunctor.map (underlyingEvaluation X (c j))).toFunctor.obj
          ((hoFunctor.map (G i)).toFunctor.obj
            ((hoFunctor.map (underlyingEvaluation X (c i))).toFunctor.obj M))) := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  have : Quasicategory (dgPoints X : SSet.{u + 1}) := quasicategory_dgPoints X
  obtain ⟨m, c, G, hc, -, hGc, hFc, adj, hfull, hfaith, hcover, hvals⟩ :=
    exists_affine_charts hT X hdiag hcov
  refine ⟨m, c, G, hc, hGc, hFc, adj, hfull, hfaith, hcover, fun i j M hM => ?_⟩
  obtain ⟨P, hP, hmem, hinit⟩ := hc i
  obtain ⟨Q, hQ, hmem', hinit'⟩ := hc j
  obtain ⟨hcP, hcinit⟩ := isStronglyInitial_dgPoints_of_open hT hP hmem hinit
  obtain ⟨hcQ, hcinit'⟩ := isStronglyInitial_dgPoints_of_open hT hQ hmem' hinit'
  obtain ⟨w, hw, hwinit, hwv⟩ := hvals i hP hmem hinit hQ hmem' hinit'
  have hwij : w.1.1 ∈ P ∩ Q := (vertex_mem_fullSubcomplex_iff w).1 hw
  obtain ⟨e⟩ := hcinit.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwij.1⟩
  obtain ⟨e'⟩ := hcinit'.nonempty_edge ⟨w, (vertex_mem_fullSubcomplex_iff _).2 hwij.2⟩
  let : Preadditive (hoFunctor.obj
      (underlying (modProj ((dgPoints.algebra X).app _ (c j))) : SSet.{u + 1})) :=
    hoPreadditive isStableCategory_underlying_modProj
  have := hfull i
  have := hfaith i
  exact isZero_evaluation_pushforward hP (hP.inter hQ) hcinit hwinit
    (e.map (InfinityCat.fullSubcomplex _ _).ι) (adj i).some (fun b n => hwv b.as.as n) hQ hcinit'
    (e'.map (InfinityCat.fullSubcomplex _ _).ι) M hM

/-- The functor of homotopy categories of a functor of sheaves. -/
abbrev sheafMap {X Y : Prestack k} (G : (QCoh X : SSet.{u + 1}) ⟶ QCoh Y) :
    StableHomotopy (isStableCategory_qcoh X) ⥤ StableHomotopy (isStableCategory_qcoh Y) :=
  StableHomotopy.map _ _ G

/-- The restriction of sheaves to the affine of a point. -/
abbrev restrictPoint (X : Prestack k) (c : (dgPoints X : SSet.{u + 1}) _⦋0⦌) :
    StableHomotopy (isStableCategory_qcoh X) ⥤
      StableHomotopy (isStableCategory_qcoh (pointSlice X c.1.1)) :=
  sheafMap (underlyingPullback (pointSlice.toBase X c.1.1))

/-- **Sheaves are built from direct images from finitely many affine opens** by extensions.  Here
`A n` is any condition that survives `n` steps. -/
theorem exists_openCharts (X : Prestack k) (hdiag : HasAffineDiagonal X.proj)
    (hcov : HasFiniteAffineOpenCover (animatedAlgebras.piZero k) X.proj) :
    ∃ (m : ℕ) (c : Fin m → (dgPoints X : SSet.{u + 1}) _⦋0⦌)
      (G : ∀ i, (QCoh (pointSlice X (c i).1.1) : SSet.{u + 1}) ⟶ QCoh X)
      (adj : ∀ i, restrictPoint X (c i) ⊣ sheafMap (G i)),
      (∀ i, IsAffineOpenPoint X (c i).1.1) ∧ (∀ i, SSet.PreservesSmallColimits.{u} (G i)) ∧
      ∀ (P : ObjectProperty (StableHomotopy (isStableCategory_qcoh X)))
        [P.IsClosedUnderIsomorphisms] [P.ContainsZero] [P.IsTriangulatedClosed₂]
        (A : ℕ → ObjectProperty (StableHomotopy (isStableCategory_qcoh X))),
        (∀ n i F K (a : K ⟶ F) δ, Triangle.mk a ((adj i).unit.app F) δ ∈ distTriang _ →
          A n F → A (n + 1) K) →
        (∀ n i F, n < m → A n F → P ((sheafMap (G i)).obj ((restrictPoint X (c i)).obj F))) →
        ∀ M, A 0 M → P M := by
  have hT := isEquivalence_toAnimated k
  have := quasicategory_dgAlgebra k
  have hq := isCoCartesianFibration_moduleFamilyProj k
  have : Quasicategory (dgPoints X : SSet.{u + 1}) := quasicategory_dgPoints X
  obtain ⟨m, c, G, hc, hGc, hFc, adj, hfull, hfaith, hcover, hcomm⟩ :=
    exists_affineCharts X hdiag hcov
  let hX := isStableCategory_qcoh X
  let hS := fun i => isStableCategory_qcoh (pointSlice X (c i).1.1)
  let hQ := fun i => isStableCategory_underlying_modProj (k := k)
    (v := (dgPoints.algebra X).app _ (c i))
  have hE := fun i => pointSlice.isEquivalence_underlyingEvaluation X (c i) hT hq
  let T := fun i => StableHomotopy.map (hS i) (hQ i)
    (underlyingEvaluation (pointSlice X (c i).1.1) (pointSlice.identityDGPoint X (c i)))
  have : ∀ i, (T i).IsEquivalence := fun i => StableHomotopy.isEquivalence_map (hE i)
  let r := fun i => StableHomotopy.map (hQ i) hX (G i)
  let ev := fun i => StableHomotopy.map hX (hQ i) (underlyingEvaluation X (c i))
  have hev : ∀ i, ev i = restrictPoint X (c i) ⋙ T i := fun i =>
    (congrArg (StableHomotopy.map hX (hQ i))
      (pointSlice.underlyingPullback_comp_evaluation X (c i)).symm).trans
        (StableHomotopy.map_comp _ _)
  let r' := fun i => StableHomotopy.map (hS i) hX
    (underlyingEvaluation (pointSlice X (c i).1.1) (pointSlice.identityDGPoint X (c i)) ≫ G i)
  have hr : ∀ i, r' i = T i ⋙ r i := fun i => StableHomotopy.map_comp _ _
  let adj' : ∀ i, restrictPoint X (c i) ⊣ r' i := fun i =>
    ((Adjunction.comp (show ev i ⊣ r i from (adj i).some)
      (T i).asEquivalence.symm.toAdjunction).ofNatIsoLeft
        (Functor.isoWhiskerRight (eqToIso (hev i)) _ ≪≫ Functor.associator _ _ _ ≪≫
          Functor.isoWhiskerLeft _ (T i).asEquivalence.unitIso.symm ≪≫
            Functor.rightUnitor _)).ofNatIsoRight (eqToIso (hr i).symm)
  have hz : ∀ i N, IsZero ((ev i).obj N) ↔ IsZero ((restrictPoint X (c i)).obj N) := fun i N => by
    rw [hev i]
    exact ⟨fun h => .of_full_of_faithful_of_isZero (T i) _ h, fun h =>
      .of_full_of_faithful_of_isZero (T i).inv _
        (h.of_iso ((T i).asEquivalence.unitIso.app _).symm)⟩
  have hcomm' : ∀ i j M, IsZero ((restrictPoint X (c j)).obj M) →
      IsZero ((restrictPoint X (c j)).obj ((r' i).obj ((restrictPoint X (c i)).obj M))) := by
    intro i j M h
    have h' : IsZero ((ev j).obj ((r i).obj ((ev i).obj M))) := hcomm i j M ((hz j M).2 h)
    rw [hev i] at h'
    rw [hr i]
    exact (hz j _).1 h'
  have htri := fun i => StableHomotopy.exists_isTriangulated_map (hC := hX) (hD := hS i)
    (preservesSmallColimits_underlyingPullback_field (pointSlice.toBase X (c i).1.1))
  let := fun i => (htri i).choose
  have := fun i => (htri i).choose_spec
  have : ∀ i, (r' i).Full := fun i => by
    have : (r i).Full := hfull i
    rw [hr i]
    infer_instance
  have : ∀ i, (r' i).Faithful := fun i => by
    have : (r i).Faithful := hfaith i
    rw [hr i]
    infer_instance
  have := fun i => (hE i).1
  have := fun i => (hE i).2.1
  refine ⟨m, c, _, adj', hc, fun i => PresentableObj.preservesSmallColimits_comp
    (hE i).preservesSmallColimits (hGc i), fun P _ _ _ A hA hP M hM => ?_⟩
  exact CategoryTheory.Triangulated.mem_of_family adj' (fun M h => hcover M fun i =>
    (hz i M).2 (h i)) hcomm' P A hA (fun n i F hn => hP n i F (by simpa using hn)) hM

end SatakeTheory.MainEquivalence
