import Canon.Lemmas.InfinityCat.PullbackHomotopyIndex
import Canon.Lemmas.InfinityCat.Segal.PullbackEdges
import Canon.Lemmas.LanglandsSpectral.SL.Proofs.PullbackColours
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Mates.OperatorColours
import Canon.Lemmas.SatakeTheory.Unique.Representations.Proofs.Functor

/-!
# Sheaves on a prestack as sheaves over one label

Sheaves on a prestack give sheaves over one label on the spaces of tuples with a point of it,
monoidally.

## Main definitions and results

* `SatakeTheory.CoarseFunctor.toChainObjects`: objects over steps, as chains with objects over them.
* `SatakeTheory.CoarseFunctor.exists_familyFunctor`: the monoidal functor of their values in a family.
* `SatakeTheory.CoarseFunctor.exists_sheafFunctor`: the case of sheaves.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Limits Simplicial MonoidalCategory InfinityCat
  DerivedGeometry LanglandsStatement CartesianMonoidalCategory SSet LanglandsSpectral
  FactorisationOperad Operators SymmetricMonoidalInfinityCategory
open SSet.Truncated (mapHomotopyCategory)

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Edges

variable {D D' : Type u} [Category.{0} D] [Category.{0} D'] {ι : D ⥤ D'} {A B : SSet.{u}}
  {p : A ⟶ nerve D} {q : B ⟶ nerve D'} {Φ : A ⟶ B} (hΦ : Φ ≫ q = p ≫ nerveMap ι)
include hΦ

/-- The image of an edge whose class lifts an arrow. -/
theorem app_map_edge {a b : A _⦋0⦌} (e : Edge a b) {R S : D} (f : R ⟶ S)
    (h : (indexFunctor p).IsHomLift f (Truncated.HomotopyCategory.homMk e.toTruncated)) :
    q.app _ (e.map Φ).edge = ComposableArrows.mk₁ (ι.map f) := by
  subst_hom_lift (indexFunctor p) f (Truncated.HomotopyCategory.homMk e.toTruncated)
  refine (ConcreteCategory.congr_hom (NatTrans.congr_app hΦ _) e.edge).trans ?_
  rw [← InfinityCat.nerveMap_app_mk₁, indexFunctor_map]
  exact (congrArg ((nerveMap ι).app _) (mk₁_arrowBelow p e)).symm

end Edges

section Family

variable {W : SSet.{u + 1}} {ω : W ⟶ nerve FactorisationOperation.{u + 1}} {V : W.Subcomplex}
  (hV : ∀ {n : ℕ} {σ : ComposableArrows FactorisationOperad.{u + 1} n},
    (∀ i b, (σ.obj i).colour b = FactorisationColour.whole 0 true) →
      σ ∈ (chainsInto ω V).obj (op ⦋n⦌))
  (C : SymmetricMonoidalInfinityCategory.{u + 1})

/-- The chains of operators of steps. -/
def stepChains :
    nerve stepOperators.{u + 1}.FullSubcategory ⟶ (chainsInto ω V : SSet.{u + 1}) where
  app _ := ↾fun F => ⟨F ⋙ stepOperators.ι, hV fun i b => (F.obj i).property b⟩
  naturality _ _ _ := rfl

/-- Chains of steps with objects over them. -/
abbrev stepObjects : SSet.{u + 1} :=
  pullback (projNerve C) (nerveMap (stepOperators.{u + 1}.ι ⋙ toFinPtd))

/-- Chains of steps with objects over them, as chains of operators with objects over them. -/
def toChainObjects : stepObjects C ⟶ chainObjects ω V C.proj :=
  pullback.lift (pullback.snd (projNerve C) _ ≫ stepChains hV) (pullback.fst (projNerve C) _)
    ((Category.assoc _ _ _).trans pullback.condition.symm)

variable {A : SSet.{u + 1}} [Quasicategory A]
  {a : A ⟶ nerve FactorisationOperad.{u + 1}} (E : chainObjects ω V C.proj ⟶ A)
  (hE : E ≫ a = chainObjects.toChain C.proj ≫ (chainsInto ω V).ι)
  (hEc : ∀ x : (chainObjects ω V C.proj) _⦋1⦌,
    IsCoCartesianEdge C.proj ((chainObjects.toObject C.proj).app _ x) →
      IsCoCartesianEdge a (E.app _ x))
  (ha : HasStepTuples (indexFunctor a))
include hV hE hEc ha

/-- **Objects of a symmetric monoidal infinity-category give objects over one label** of a family to
which chains of steps with objects over them map. -/
theorem exists_familyFunctor :
    ∃ F : OneLabelFunctor (Colours (isOperatorCategory_homotopyIndex C)) (indexFunctor a),
      ∀ U : Colours (isOperatorCategory_homotopyIndex C), ∃ x : (chainObjects ω V C.proj) _⦋0⦌,
        ((chainObjects.toChain _).app _ x).1 = wholeVertex 0 ∧
        (chainObjects.toObject _).app _ x = U.1.as.as ∧
        F.toFunctor.obj U = Truncated.HomotopyCategory.mk (E.app _ x) := by
  have hC := C.isSymmetricMonoidal.isCoCartesianFibration
  have : Quasicategory C.total :=
    have := hC.1
    quasicategory_of_innerFibration C.proj
  have hq : IsCoCartesianFibration
      (pullback.snd (projNerve C) (nerveMap (stepOperators.{u + 1}.ι ⋙ toFinPtd))) :=
    .of_isPullback (.of_hasPullback _ _) hC
  have : Quasicategory (stepObjects C) :=
    have := hq.1
    quasicategory_of_innerFibration
      (pullback.snd (projNerve C) (nerveMap (stepOperators.{u + 1}.ι ⋙ toFinPtd)))
  have h₁ : toChainObjects hV C ≫ chainObjects.toChain C.proj =
    pullback.snd (projNerve C) _ ≫ stepChains hV := pullback.lift_fst _ _ _
  have h₂ : toChainObjects hV C ≫ chainObjects.toObject C.proj =
    pullback.fst (projNerve C) _ := pullback.lift_snd _ _ _
  have hE' : (toChainObjects hV C ≫ E) ≫ a =
      pullback.snd (projNerve C) _ ≫ nerveMap stepOperators.ι := by
    rw [Category.assoc, hE, reassoc_of% h₁]
    rfl
  obtain ⟨F, hF⟩ := exists_colourFunctor (isOperatorCategory_homotopyIndex C)
    (isPullbackFunctor_homotopy (projNerve C) (stepOperators.{u + 1}.ι ⋙ toFinPtd)) ha
    (mapHomotopyCategory ((truncation 2).map (toChainObjects hV C ≫ E)))
    (fun {_ _} f {x y} φ hφ => by
      obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
      obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
      obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
      exact isHomLift_homMk _ (e.map _) _ (app_map_edge hE' e f hφ))
    (fun {_ _} f {x y} φ hφ => by
      obtain ⟨x, rfl⟩ := Truncated.HomotopyCategory.mk_surjective x
      obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective y
      obtain ⟨e, rfl⟩ := TwoCells.exists_homMk_eq φ
      refine IsCoCartesianEdge.isStronglyCocartesian_homMk (e := e.map _) (hEc _ ?_) _
        (app_map_edge hE' e f hφ.toIsHomLift)
      exact (congrArg (IsCoCartesianEdge C.proj) (ConcreteCategory.congr_hom
        (NatTrans.congr_app h₂ _) e.edge)).mpr (hC.isCoCartesianEdge_app_of_isPullback
          (.of_hasPullback (projNerve C) _)
            (SegalFibration.isCoCartesianEdge_of_isStronglyCocartesian hq e f)))
  refine ⟨F, fun U => ?_⟩
  obtain ⟨⟨⟨t, ht⟩, hU⟩, hx⟩ := hF U
  obtain ⟨y, rfl⟩ := Truncated.HomotopyCategory.mk_surjective t
  refine ⟨(toChainObjects hV C).app _ y, ?_, ?_, hx⟩
  · refine (congrArg Subtype.val (ConcreteCategory.congr_hom (NatTrans.congr_app h₁ _) y)).trans ?_
    exact ComposableArrows.ext₀ (congrArg ObjectProperty.FullSubcategory.obj ht)
  · exact (ConcreteCategory.congr_hom (NatTrans.congr_app h₂ _) y).trans
      (congrArg (fun a => a.as.as) hU)

end Family

section Sheaves

variable {k : Type u} [Field k] [CharZero k] (X : Over (Spec (CommRingCat.of k))) (W : Prestack k)

variable {W} in
/-- An object over one label is the sheaf `E` on `W`, pulled back along the value at the label. -/
def IsSheafAtLabel (E : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌)
    (O : (representationFamily X W) _⦋0⦌) : Prop :=
  ∃ h : O.1 = wholeVertex 0, AreNaturallyEquivalentOver (moduleFamilyProj k)
    (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
    (markedEvaluation X W 0 ≫ Prestack.sectionMap _ ((Prestack.underlyingPullback
      (ObjectProperty.homMk (LanglandsTheory.powerEval W 1 0))).app _ E))

/-- **Sheaves on `W` give sheaves over one label** on the spaces of tuples with a point of `W`,
monoidally: evaluation at the label pulls them back. -/
theorem exists_sheafFunctor : ∃ F : OneLabelFunctor (sheafColours W)
    (indexFunctor (representationFamily.proj X W)), ∀ (U : sheafColours W)
      (E : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌), Prestack.sheafClass E = toSkeleton U →
        ∃ O : (representationFamily X W) _⦋0⦌,
          F.toFunctor.obj U = Truncated.HomotopyCategory.mk O ∧ IsSheafAtLabel X E O := by
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have := quasicategory_valuedSheaves X W
  have hp := isCoCartesianFibration_moduleFamilyProj k
  have hq := (Prestack.isSymmetricMonoidal_qcoh W).isCoCartesianFibration
  have ht := hasTuples_valuedSheaves X W
  obtain ⟨F, hF⟩ := exists_familyFunctor (fun h => mem_chainsInto_oneLabelPart h) (sheafTensor W)
    (valueSheaves (onlyValue_proj X W) hp hq) rfl
    (isCoCartesianEdge_evaluatedFamily _ _ hp _ _ _ (leftFibrations_valuedPoints X W)
      (liftsAlongOutputs_valuedPoints X W) (hasPartitionExtensions_moduleFamilyProj k))
    ht.hasStepTuples
  refine ⟨F.map (pullFromValues_comp_indexFunctor X W) (keepsAt_pullFromValues X W) ht
    (hasTuples_representationFamily X W), fun U E hE => ?_⟩
  obtain ⟨x, h, hx, hO⟩ := hF U
  let E₀ : (Prestack.QCoh W : SSet.{u + 1}) _⦋0⦌ := ⟨U.1.as.as,
    (vertex_mem_fibre_iff (Prestack.qcohProj W) (NFin.pt.{u + 1} 1) _).2
      (nerveEquiv.injective U.2)⟩
  obtain ⟨⟨σ, s⟩, hO, h, e⟩ : ∃ O : (sheafFamily (valuedTuples.toOperation X W)
      (valuedTuples.toAlgebras X W)) _⦋0⦌, F.toFunctor.obj U = Truncated.HomotopyCategory.mk O ∧
      ∃ h : O.1 = wholeVertex 0, AreNaturallyEquivalentOver (moduleFamilyProj k)
        (eqToHom (congrArg (partPoints _) h.symm) ≫ O.2.1)
        (partPoints.toPart (mem_chainsInto_oneLabelPart (σ := wholeVertex 0) fun _ _ => rfl) ≫
          dgValue _ (onlyValue_proj X W) ≫ Prestack.sectionMap W E₀) :=
    ⟨_, hO, h, areNaturallyEquivalentOver_valueSheaves hp hq (onlyValue_proj X W)
      (fun h => mem_chainsInto_oneLabelPart h) h hx⟩
  obtain rfl : σ = wholeVertex 0 := h
  refine ⟨(pullFromValues X W).app _ ⟨_, s⟩,
    congrArg (mapHomotopyCategory ((truncation 2).map (pullFromValues X W))).obj hO, rfl, ?_⟩
  have e' : AreNaturallyEquivalentOver (moduleFamilyProj k) s.1
      (partPoints.toPart (mem_chainsInto_oneLabelPart (σ := wholeVertex 0) fun _ _ => rfl) ≫
        dgValue _ (onlyValue_proj X W) ≫ Prestack.sectionMap W E) :=
    CatTransfer.areNaturallyEquivalentOver_trans hp
      ((congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) (Category.id_comp s.1)).mp e)
      (CatTransfer.areNaturallyEquivalentOver_comp_left _
        (CatTransfer.areNaturallyEquivalentOver_comp_left _
          (areNaturallyEquivalentOver_sectionMap hE.symm)))
  rw [sectionMap_pullback, ← Category.assoc, markedEvaluation_powerEval, Category.assoc,
    Category.assoc]
  exact (congrArg (AreNaturallyEquivalentOver (moduleFamilyProj k) · _) ((Category.id_comp _).trans
    (congrArg (wholeValues X W ≫ ·) (Category.id_comp s.1).symm))).mpr
      (CatTransfer.areNaturallyEquivalentOver_comp_left (wholeValues X W) e')

end Sheaves

end SatakeTheory.CoarseFunctor
