import Canon.Lemmas.LanglandsTheory.Tori.ScalarsIsofibration
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ConstantTuples
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarFibration
import Canon.Lemmas.SatakeTheory.Tori.Scalars.ScalarsAtPoint
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SelfTransport
import Canon.Lemmas.SatakeTheory.Tori.Scalars.SpanEdges

/-!
# Base colours restricted to a rational point, as transports

Restriction of base colours to a rational point keeps coCartesian edges, and constant sheaves
restrict to their values.  So the scalars of representations whose base colours are constant sheaves
are the values of these.

## Main definitions and results

* `SatakeTheory.constantRepresentations`: constant sheaves as representations over base colours.
* `SatakeTheory.isCoCartesianEdge_basesAtPoint`: the restriction keeps coCartesian edges.
* `SatakeTheory.readConstants_basesAtPoint`: constant sheaves restrict to their values.
* `SatakeTheory.equivalent_scalarsAtPoint`: the scalars of constant base colours.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial Opposite Limits MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands CartesianMonoidalCategory LanglandsStatement
  LanglandsStatement.HeckeActionOperad LanglandsSpectral SSet

noncomputable section

namespace SatakeTheory

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  (x₀ : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X) (W : Prestack k)

variable {W} in
/-- **Restriction of base colours to a rational point keeps coCartesian edges.** -/
theorem isCoCartesianEdge_basesAtPoint
    {e : (pullback (nerveMap BaseReading.source.{u + 1}) (representationFamily.proj X W)) _⦋1⦌}
    (he : IsCoCartesianEdge
      (pullback.fst (nerveMap BaseReading.source.{u + 1}) (representationFamily.proj X W)) e) :
    IsCoCartesianEdge (scalarFamily.proj k) ((basesAtPoint x₀ W).app _ e) := by
  have : Quasicategory (DGAlgebra k) := quasicategory_dgAlgebra k
  have hm := isCoCartesianFamily_moduleFamilyProj k
  exact isCoCartesianEdge_span BaseReading.positions
    (LanglandsSpectral.leftFibrations_dgPointsOver X W)
    (LanglandsSpectral.liftsAlongOutputs_representationPoints X W)
    LanglandsTheory.leftFibrations_scalarPairs (liftsAlongOutputs_scalars k) hm.1
    (hasPartitionExtensions_of_isCoCartesianFamily hm) (baseDGPoints x₀ W)
    (baseDGPoints_toOperation x₀ W) (pullback.lift_snd _ _ _) he

variable [IsProper X.hom]

variable (X) in
/-- **Constant sheaves as representations** over base colours. -/
def constantRepresentations : scalarFamily k ⟶ representationFamily X W :=
  constantTuples X ≫ representationPullback X W

variable (X) in
/-- They lie over the base colours. -/
lemma constantRepresentations_proj : constantRepresentations X W ≫ representationFamily.proj X W =
    scalarFamily.proj k ≫ nerveMap constantColours :=
  rfl

variable (X) in
/-- The tuples of representations and their dg algebras. -/
abbrev representationTuples : pullback (representationPoints.toAlgebras X W) (toAnimated k) ⟶
    pullback (operationTuples.toAlgebras X) (toAnimated k) :=
  dgPointsOverMap (representationPoints X W).hom rfl

omit [IsProper X.hom] [CharZero k] in
variable (X) in
lemma representationTuples_toOperation :
    representationTuples X W ≫ pullback.fst _ _ ≫ operationTuples.toOperation X =
      pullback.fst _ _ ≫ representationPoints.toOperation X W :=
  (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)

omit [IsProper X.hom] [CharZero k] in
/-- A tuple of points over a chain of base colours gives one over the scalars. -/
lemma comp_keep_constant {K : SSet.{u + 1}} {n : ℕ} {σ : ComposableArrows FinPtd.{u + 1} n}
    {Z : K ⟶ partPoints (pullback.fst (operationTuples.toAlgebras X) (toAnimated k) ≫
      operationTuples.toOperation X) (σ ⋙ constantColours)}
    {z : K ⟶ partPoints (dgScalarsToOperation k) σ}
    (h₁ : Z ≫ pullback.fst _ _ ≫ nerveMap (SubOperation.keep constantEmbedding σ) =
      z ≫ pullback.fst _ _)
    (h₂ : Z ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ operationTuples.toAlgebras X =
      z ≫ pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _)
    (h₃ : Z ≫ pullback.snd _ _ ≫ pullback.snd _ _ = z ≫ pullback.snd _ _ ≫ pullback.snd _ _) :
    Z ≫ partPoints.keep constantEmbedding (constantPoints X) (constantPoints_toOperation X) σ =
      z := by
  have h := (Category.assoc _ _ _).trans
    ((congrArg (Z ≫ ·) (partPoints.keep_fst _ _ (constantPoints_toOperation X) σ)).trans h₁)
  have e := (Category.assoc _ _ _).trans
    (congrArg (Z ≫ ·) (partPoints.keep_snd _ _ (constantPoints_toOperation X) σ))
  refine pullback.hom_ext h (pullback.hom_ext (CartesianMonoidalCategory.hom_ext _ _ ?_ ?_) ?_)
  · have h' := congrArg (· ≫ nerveMap (SubOperation.toOperation σ)) h
    simpa only [Category.assoc, pullback.condition] using h'
  · rw [e]
    simp only [Category.assoc, constantPoints, pullback.lift_fst_assoc, lift_snd,
      partPoints.toKept, pullback.lift_snd_assoc]
    exact h₂
  · rw [e]
    simp only [Category.assoc, constantPoints, pullback.lift_snd, partPoints.toKept,
      pullback.lift_snd_assoc]
    exact h₃

omit [IsProper X.hom] [CharZero k] in
lemma baseDGPoints_toAlgebras : baseDGPoints x₀ W ≫ representationTuples X W ≫ pullback.fst _ _ ≫
    operationTuples.toAlgebras X = pullback.snd _ _ ≫ pullback.fst _ _ ≫ snd _ _ := by
  have h : representationTuples X W ≫ pullback.fst _ _ ≫ operationTuples.toAlgebras X =
      pullback.fst _ _ ≫ representationPoints.toAlgebras X W :=
    (pullback.lift_fst_assoc _ _ _ _).trans (Category.assoc _ _ _)
  rw [h, baseDGPoints, pullback.lift_fst_assoc, Category.assoc, basePoints_toAlgebras, lift_snd]

omit [IsProper X.hom] [CharZero k] in
lemma baseDGPoints_snd : baseDGPoints x₀ W ≫ representationTuples X W ≫ pullback.snd _ _ =
    pullback.snd _ _ ≫ pullback.snd _ _ :=
  (congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans (pullback.lift_snd _ _ _)

omit [IsProper X.hom] in
/-- The points over the parts of a chain of base colours that are read, and nothing else. -/
lemma partPoints_constant {n : ℕ} (σ : ComposableArrows FinPtd.{u + 1} n) :
    (partPoints.span BaseReading.positions (baseDGPoints x₀ W) (baseDGPoints_toOperation x₀ W)
        (σ ⋙ constantBases) ≫
      partPoints.map (representationTuples X W) (representationTuples_toOperation X W)
        (σ ⋙ constantColours)) ≫
      partPoints.keep constantEmbedding (constantPoints X) (constantPoints_toOperation X) σ =
        𝟙 (partPoints (dgScalarsToOperation k) σ) := by
  have h : (partPoints.span BaseReading.positions (baseDGPoints x₀ W)
        (baseDGPoints_toOperation x₀ W) (σ ⋙ constantBases) ≫
      partPoints.map (representationTuples X W) (representationTuples_toOperation X W)
        (σ ⋙ constantColours)) ≫ pullback.snd _ _ =
      (partPoints.toKept BaseReading.positions (σ ⋙ constantBases) ≫ baseDGPoints x₀ W) ≫
        representationTuples X W :=
    (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_snd _ _ _)).trans
      ((Category.assoc _ _ _).symm.trans (congrArg (· ≫ _) (partPoints.span_snd _ _ _ _))))
  refine comp_keep_constant ?_ ?_ ?_
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ nerveMap _)
      ((Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (pullback.lift_fst _ _ _)).trans
        (partPoints.span_fst _ _ _ _)))).trans ?_)
    exact (Category.assoc _ _ _).trans ((Category.comp_id _).trans (Category.id_comp _).symm)
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    simp only [Category.assoc, baseDGPoints_toAlgebras]
    exact pullback.lift_snd_assoc _ _ _ _
  · refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) h).trans
      (Eq.trans ?_ (Category.id_comp _).symm))
    simp only [Category.assoc, baseDGPoints_snd]
    exact pullback.lift_snd_assoc _ _ _ _

variable (X) in
/-- Constant sheaves, whose base colours are read. -/
def readConstants : scalarFamily k ⟶
    pullback (nerveMap BaseReading.source.{u + 1}) (representationFamily.proj X W) :=
  pullback.lift (scalarFamily.proj k ≫ nerveMap constantBases) (constantRepresentations X W)
    ((Category.assoc _ _ _).trans (constantRepresentations_proj X W).symm)

variable (X) in
lemma readConstants_fst : readConstants X W ≫ pullback.fst _ _ =
    scalarFamily.proj k ≫ nerveMap constantBases :=
  pullback.lift_fst _ _ _

variable (X) in
lemma readConstants_snd : readConstants X W ≫ pullback.snd _ _ = constantRepresentations X W :=
  pullback.lift_snd _ _ _

/-- **Constant sheaves restrict to their values.** -/
theorem readConstants_basesAtPoint : readConstants X W ≫ basesAtPoint x₀ W = 𝟙 _ := by
  refine NatTrans.ext (funext fun d => ConcreteCategory.hom_ext _ _ fun ⟨σ, s⟩ => ?_)
  refine (correspondenceFamily.span_app BaseReading.positions (moduleFamilyProj k)
    (baseDGPoints x₀ W) (baseDGPoints_toOperation x₀ W) (pullback.lift_snd _ _ _)
    ((readConstants X W).app d ⟨σ, s⟩) (σ ⋙ constantBases)
    (ConcreteCategory.congr_hom (NatTrans.congr_app (readConstants_fst X W) d) ⟨σ, s⟩) _
    (ConcreteCategory.congr_hom (NatTrans.congr_app (readConstants_snd X W) d) ⟨σ, s⟩)).trans ?_
  refine congrArg (Sigma.mk σ) (Subtype.ext ?_)
  exact (Category.assoc _ _ _).symm.trans ((Category.assoc _ _ _).symm.trans
    ((congrArg (· ≫ s.1) (partPoints_constant x₀ W σ)).trans (Category.id_comp _)))

variable {W} in
/-- **The scalars of representations whose base colours are constant sheaves** are the values of
these. -/
theorem equivalent_scalarsAtPoint {K : SSet.{u + 1}} {t : K ⟶ nerve HeckeActionOperad.{u + 1}}
    {s : K ⟶ scalarFamily k} (hs : s ≫ scalarFamily.proj k = t ≫ nerveMap scalarPart)
    {v : K ⟶ pullback (representationFamily.proj X W) (nerveMap coloursWithBase.{u + 1})}
    (ht : v ≫ pullback.snd _ _ = t)
    (h : IsTransportOf (representationFamily.proj X W) dropColours t (v ≫ pullback.fst _ _)
      (s ≫ constantRepresentations X W)) :
    AreNaturallyEquivalentOver (scalarFamily.proj k) (v ≫ scalarsAtPoint x₀ W) s := by
  have h₁ : IsTransportOf (pullback.fst (nerveMap BaseReading.source.{u + 1})
      (representationFamily.proj X W)) dropReading t (v ≫ toScalarBases X W)
        (s ≫ readConstants X W) := by
    refine .of_isPullback (IsPullback.of_hasPullback _ _).flip ?_ ?_ ?_
    · rw [Category.assoc, toScalarBases, pullback.lift_snd, Category.assoc, readConstants_snd]
      exact h
    · rw [Category.assoc, toScalarBases, pullback.lift_fst, reassoc_of% ht]
    · rw [Category.assoc, readConstants_fst, reassoc_of% hs]
      rfl
  have h₂ := h₁.comp_right (basesAtPoint_proj x₀ W) fun _ => isCoCartesianEdge_basesAtPoint x₀
  have h₃ : AreNaturallyEquivalentOver (scalarFamily.proj k)
      ((v ≫ toScalarBases X W) ≫ basesAtPoint x₀ W) ((s ≫ readConstants X W) ≫ basesAtPoint x₀ W) :=
    IsTransportOf.equivalent_of_id (F := scalarPart) (isCoCartesianFibration_scalarFamily k) h₂
  rwa [Category.assoc, Category.assoc, readConstants_basesAtPoint, Category.comp_id] at h₃

end SatakeTheory
