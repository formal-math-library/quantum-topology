import Canon.Lemmas.LanglandsSpectral.SL.CounitUniversal
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.RanRoundTripIso
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.EvaluationExtends
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.ExteriorCounits
import Canon.Lemmas.SatakeTheory.Tori.Localisation.Proofs.MarkedCouniversal
import Canon.Lemmas.StatementNotions.DerivedGeometry.BaseChange.Proofs.PerfectFibres

/-!
# Exterior products on local systems with marked points

Where the round trip of evaluation over the Ran space is the identity, sheaves on the local systems
have universal counits for evaluation.  So have their exterior products with sheaves on the tuples
of marked points, for evaluation on the finite subsets with marks.

See more: Gaitsgory, *Outline of the proof of the geometric Langlands conjecture for GL₂*, 4.3.

## Main results

* `SatakeTheory.exists_universal_ranEvaluation`: sheaves on the local systems.
* `SatakeTheory.hasUniversalCounit_exterior`: exterior products.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry InfinityCat Simplicial Opposite SSet
open DerivedGeometry.Prestack LanglandsStatement LanglandsSpectral InfinityCat.Operators
open InfinityCat.SymmetricMonoidalInfinityCategory MonoidalCategory
open scoped Cardinal

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k]

/-- **Pushforward along a map with perfect fibres** satisfies the projection formula in the monoidal
homotopy categories. -/
theorem exists_colourPullback_adjunction [SSet.Quasicategory (DGAlgebra k)] {Y Z : Prestack k}
    (f : Y ⟶ Z) (hf : ∀ (U : Prestack k) (u₀ : U ⟶ Z),
      (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
        InfinityCat.IsCompactlyGenerated.{u} (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) ∧
          ∀ x : (QCoh (fibreProduct u₀ f) : SSet.{u + 1}) _⦋0⦌, SSet.IsCardinalCompact.{u} ℵ₀ x ↔
            InfinityCat.IsDualisable (qcohProj (fibreProduct u₀ f)) x) :
    ∃ (G : sheafColours Y ⥤ sheafColours Z) (adj : LanglandsSpectral.colourPullback f ⊣ G),
      ∀ A B, IsIso (adj.projectionMapRight A B) := by
  have hq := isCoCartesianFamily_moduleFamilyProj k
  obtain ⟨G₀, ⟨a⟩, -⟩ := exists_cocontinuous_pushforward_of_perfect_fibres f hf
    (underlyingQCat (qcohMonoidal hq Y)).property (underlyingQCat (qcohMonoidal hq Z)).property
  let a' : InfinityCat.Adjunction (qcatPullback hq f) G₀ := a
  have := isLeftAdjoint_colourFunctor (Prestack.isSymmetricMonoidalFunctor_pullback hq f) a'
  exact ⟨_, CategoryTheory.Adjunction.ofIsLeftAdjoint _, fun A B => isIso_projectionMapRight _ a'
    (StatementNotions.satisfiesProjectionFormula_of_perfect_fibres hq f hf a') _ A B⟩

/-- Pullbacks along equal composites of two and of three maps are the same on objects. -/
theorem colourPullback_obj_eq_comp {V W W' Y' Z : Prestack k} {a : V ⟶ W} {b : W ⟶ Z} {a' : V ⟶ W'}
    {b' : W' ⟶ Y'} {c' : Y' ⟶ Z} (w : a ≫ b = a' ≫ b' ≫ c') (A : sheafColours Z) :
    (LanglandsSpectral.colourPullback a).obj ((LanglandsSpectral.colourPullback b).obj A) =
      (LanglandsSpectral.colourPullback a').obj ((LanglandsSpectral.colourPullback b').obj
        ((LanglandsSpectral.colourPullback c').obj A)) :=
  Subtype.ext (congrArg (fun f : _ ⟶ _ =>
    (Truncated.mapHomotopyCategory ((truncation 2).map f)).obj A.1)
      ((pullback_comp a b).symm.trans ((congrArg Prestack.pullback w).trans
        ((pullback_comp a' (b' ≫ c')).trans
          (congrArg (· ≫ Prestack.pullback a') (pullback_comp b' c'))))))

section Assembly

variable [SSet.Quasicategory (DGAlgebra k)] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)
  (hL : IsPerfectArtinStack (localSystems X W))
  (haff : ∀ (I : SurjectionIndex.{u}) (U : Prestack k)
    (u₀ : U ⟶ spreadPrestack X W (ULift.down I).carrier),
    (∃ y : (dgPoints U : SSet.{u + 1}) _⦋0⦌, IsStronglyInitial y) →
      IsAffineMorphism (dgPointsMap (pathReplacement.proj
        (fibreToProd (forgetTuple X W (ULift.down I).carrier) u₀
          (restrictToTuple X W (ULift.down I).carrier)))))
  (hq : IsCoCartesianFamily (moduleFamilyProj k))
  (hK : ∀ {Γ} (_ : Prestack.colourPullback hq (evaluationPairMap (ranEvaluation X W)) ⊣ Γ) {push'}
    (_ : push' ⊣ Prestack.colourPullback hq
      (prod.fst (prod (localSystems X W) (localSystems X W)) (ranSpace X))) {Δ}
    (_ : Prestack.colourPullback hq (prod.lift (𝟙 (localSystems X W)) (𝟙 (localSystems X W))) ⊣ Δ),
    Nonempty (push'.obj (Γ.obj (𝟙_ _)) ≅ Δ.obj (𝟙_ _)))

include hL haff hK in
/-- **Couniversal arrows over the Ran space are universal**: some arrow from an evaluation to the
pullback of a sheaf on the local systems is universal for both pullbacks. -/
theorem exists_universal_ranEvaluation [IsProper X.hom]
    (E : qcohHo.obj (op (localSystems X W))) :
    ∃ (g : qcohHo.obj (op (ranSpread X W)))
      (θ : (sheafPullback (ranEvaluation X W)).obj g ⟶
        (sheafPullback (prod.fst (localSystems X W) (ranSpace X))).obj E),
      (sheafPullback (ranEvaluation X W)).op.IsUniversalArrowTo (N := op g) θ.op ∧
        (sheafPullback (prod.fst (localSystems X W) (ranSpace X))).IsUniversalArrowTo θ := by
  obtain ⟨G, a, push, b, ⟨i⟩⟩ := exists_roundTrip_ranEvaluation X W hq hL
    (isUniversallyLeftAdjointable_prodFst_ranSpace X _) haff hK
  exact ⟨_, _, a.op.isUniversalArrowTo_unit (op ((pullbackHo (prod.fst _ _)).obj E)),
    isUniversalArrowTo_counit_of_iso a b i E⟩

variable (ι : Type u) [Finite ι]

/-- The finite subsets with marks, in the pairs of a finite subset and marks. -/
abbrev markedInclusion : prod (localSystems X W) (markedRan X ι) ⟶
    (timesDeRham (localSystems X W)).obj (subsetsAndMarks (algebraPoints X) ι) :=
  (timesDeRham (localSystems X W)).map (subsetsWithMarks (algebraPoints X) ι).ι

/-- The marks of a pair. -/
abbrev pairMarks : (timesDeRham (localSystems X W)).obj (subsetsAndMarks (algebraPoints X) ι) ⟶
    prod (localSystems X W) ((functorDeRham k).obj (marks (algebraPoints X) ι)) :=
  (timesDeRham (localSystems X W)).map FunctorToTypes.prod.snd

omit [CharZero k] [SSet.Quasicategory (DGAlgebra k)] [Finite ι] in
/-- Evaluation keeps the marks. -/
theorem markedEvaluation_marks : markedEvaluation X W ι ≫ markedSpread.toRan X W ι ≫
      (functorDeRham k).map ((subsetsWithMarks (algebraPoints X) ι).ι ≫ FunctorToTypes.prod.snd) =
    markedInclusion X W ι ≫ pairMarks X W ι ≫ prod.snd _ _ :=
  (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (markedSpread.lift_toRan _ _ _)).trans
    ((prod.map_snd (𝟙 (localSystems X W)) ((functorDeRham k).map
      ((subsetsWithMarks (algebraPoints X) ι).ι ≫ FunctorToTypes.prod.snd))).symm.trans
      ((congrArg (· ≫ prod.snd _ _) ((timesDeRham (localSystems X W)).map_comp _ _)).trans
        (Category.assoc _ _ _))))

include hL haff hK in
/-- **Exterior products have universal counits.** -/
theorem hasUniversalCounit_exterior [IsProper X.hom] [GeometricallyConnected X.hom]
    (E : sheafColours (localSystems X W))
    (K : sheafColours ((functorDeRham k).obj (marks (algebraPoints X) ι))) :
    HasUniversalCounit (LanglandsSpectral.colourPullback (markedEvaluation X W ι))
      (LanglandsSpectral.colourPullback (pairMarks X W ι) ⋙
        LanglandsSpectral.colourPullback (markedInclusion X W ι))
      ((LanglandsSpectral.colourPullback (prod.fst _ _)).obj E ⊗
        (LanglandsSpectral.colourPullback (prod.snd _ _)).obj K) := by
  obtain ⟨E, rfl⟩ := exists_underlyingToColours_obj_eq (sheafTensor (localSystems X W)) E
  obtain ⟨g, θ, hθ, hu⟩ := exists_universal_ranEvaluation X W hL haff hq hK E
  obtain ⟨G, adj, hadj⟩ := exists_colourPullback_adjunction (markedEvaluation X W ι)
    (qcoh_perfect_fibres_markedEvaluation X W hL haff ι)
  have hev := qcoh_perfect_fibres_of_affine (prod.fst (localSystems X W) (ranSpace X))
    (ranEvaluation X W) hL (isAffineMorphism_points_fibreToProd_ranEvaluation X W haff)
  have hF := isExtendableSheaf_evaluation X W hev θ hθ
  have h₁ : markedInclusion X W ι ≫ (timesDeRham (localSystems X W)).map
      (FunctorToTypes.prod.fst (G := marks (algebraPoints X) ι)) =
        prod.map (𝟙 _) (markedRan.subset X ι) :=
    ((timesDeRham (localSystems X W)).map_comp _ _).symm
  have h := isPullback_markedEvaluation X W ι
  rw [← h₁] at h
  exact hasUniversalCounit_pullback_tensor hev (leftFibrations_markedSpread_toSpread X W ι) h
    (isUniversallyLeftAdjointable_prodFst_ranSpace X _) (leftFibrations_points_prodFst _ _)
    (isPullback_timesDeRham_prod _ _ _).flip hθ hu (bijective_map_subsetsWithMarks ι hF _)
    (eqToIso (colourPullback_obj_eq_comp (markedEvaluation_marks X W ι) K)) adj hadj

end Assembly

end SatakeTheory

end
