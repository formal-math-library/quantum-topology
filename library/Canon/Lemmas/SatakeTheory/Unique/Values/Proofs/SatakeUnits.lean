import Canon.Lemmas.SatakeTheory.Existence.OneLabel.Functor.Proofs.IdleCuts
import Canon.Lemmas.SatakeTheory.Existence.Rigidity.Proofs.TransportedUnits
import Canon.Lemmas.SatakeTheory.Existence.Values.Apart.Proofs.SeparateClasses
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.UnitRestriction
import Canon.Lemmas.SatakeTheory.HeckeUnit.Proofs.UnitColourProved
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique
import Canon.Lemmas.SatakeTheory.Unique.Proofs.EquivalentModules
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.OpenChains
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.StepCrystals

/-!
# The value of a Satake functor at the trivial representation

A Satake functor takes the trivial representation over one step to the unit: its crystal vanishes
off the chains whose bundles agree and is the structure sheaf on the trivial chains.

## Main results

* `SatakeTheory.LocalHecke.isChainUnit_unitRepresentations`: the trivial representations.
* `SatakeTheory.LocalHecke.isChainUnit_satake`: the unit of the category of representations.
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory DerivedGeometry
  InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsTheory LanglandsSpectral
open DerivedGeometry.ClassicalPrestack (deRhamMap ofFunctor ofFunctorMap)
open DerivedGeometry.Prestack (sheafClass pullbackClass pullbackClass_sheafClass
  pullbackClass_pullbackClass sheafClass_eq_iff)
open LanglandsTheory.UnitAssociative (steps unitImage_app_fst)
open LanglandsStatement.FactorisationOperation (identity)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)
open SatakeTheory.OneLabel (ZeroOver)
open LanglandsTheory.Kashiwara (avoiding)

noncomputable section

namespace SatakeTheory

section

variable {k : Type u} [Field k] [CharZero k] {E E' P Q : ClassicalPrestack k}
  {s : E'.toBasedCategory ⥤ᵇ E.toBasedCategory} {G : E.toBasedCategory ⥤ᵇ P.toBasedCategory}
  {c : E'.toBasedCategory ⥤ᵇ Q.toBasedCategory} {d : Q.toBasedCategory ⥤ᵇ E'.toBasedCategory}
  {t : Q.toBasedCategory ⥤ᵇ P.toBasedCategory}

/-- A crystal is the structure sheaf along a map when its pullback is so along a section. -/
theorem pullbackClass_eq_one_of_square {M : (Prestack.QCoh P.deRham : SSet.{u + 1}) _⦋0⦌}
    {N : (Prestack.QCoh E.deRham : SSet.{u + 1}) _⦋0⦌} (e : hoObj N ≅ (hoPullback G).obj (hoObj M))
    (α : s.comp G ⟶ c.comp t) (hd : d.comp c = .id _)
    (h : sheafClass ((Prestack.underlyingPullback (deRhamMap s)).app _ N) = 1) :
    pullbackClass (deRhamMap t) (sheafClass M) = 1 := by
  have := Prestack.quasicategory_qcoh P.deRham
  have h₁ := sheafClass_app_eq (areNaturallyEquivalent_underlyingPullback_deRhamMap α) M
  have h₂ : sheafClass ((Prestack.underlyingPullback (deRhamMap (s.comp G))).app _ M) = 1 := by
    refine Eq.trans ?_ ((pullbackClass_sheafClass _ N).trans h)
    rw [sheafClass_eq_iff.2 ⟨e⟩]
    exact ((pullbackClass_sheafClass _ M).symm.trans (pullbackClass_pullbackClass (deRhamMap s)
      (deRhamMap G) _).symm).trans (congrArg _ (pullbackClass_sheafClass _ M))
  have e : t = (d.comp c).comp t := by rw [hd]; rfl
  rw [e]
  exact (pullbackClass_pullbackClass (deRhamMap d) (deRhamMap (c.comp t)) _).symm.trans
    ((congrArg _ ((pullbackClass_sheafClass _ _).trans (h₁.symm.trans h₂))).trans (map_one _))

end

namespace LocalHecke

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))

/-- The tuples of the colour with one cluster are all tuples of points. -/
def ofColourTuples (X : Over (Spec (CommRingCat.of k))) (n : ℕ) :
    (ofFunctor (colourTuples X (heckeColour.{u} n))).toBasedCategory ⥤ᵇ
      (pointsStack X (ULift.{u} (Fin (n + 1)))).toBasedCategory :=
  ofFunctorMap
    { app _ := ↾fun x i => x.1 i.down
      naturality _ _ _ := rfl }

omit [CharZero k] in
/-- The chain of a point with trivial modification has bundles that agree. -/
theorem grassmannianChains_mem_agreeing {A : (grassmannianGerbe k H X 0).obj}
    (hA : A ∈ UnitLocus.unitLocus k H X 0) :
    (grassmannianChains hL 0).obj A ∈ agreeing hL Set.univ := by
  refine agreeing_endNodes_subset (ρ := identity (heckeColour.{u} 0))
    (fun _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _) rfl ?_
  rintro _ rfl
  have hn := LoopFamilies.nodeAt_endNodes A.obj.operation_eq.symm rfl A.obj.isHecke
  exact hn.1.symm ▸ hn.2.symm ▸ UnitLocus.cutsExtend_of_isTrivialModification hA

variable [ConnectedSpace (PrimeSpectrum H)] (hH : HopfAlgebra.IsReductive k H)

include hH in
/-- **All chains of one step are points of the Grassmannian**, smooth locally. -/
theorem coversLocus_grassmannianChains : CoversLocus (grassmannianChains hL 0) Set.univ where
  mem _ _ := trivial
  exists_smooth a _ _ p := by
    obtain ⟨y, m, ⟨s⟩, hm, hp⟩ := exists_smooth_framesIn hL (V := ⊤) ⟨a, fun _ _ _ => trivial⟩ p
    exact ⟨(toGrassmannian hL hH 0).obj ⟨y.obj, s⟩, m.hom, hm, hp⟩

attribute [local instance] Tori.flat_hopfGroup Tori.locallyOfFinitePresentation_hopfGroup

variable [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : HopfAlgebra.BorelTorus k H Λ} {A : Type u} [CommRing A] [HopfAlgebra k A]
  {Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ)} {BG : Prestack k}
  {η : classifyingPoints k A ⟶ BG.obj}
  {S : representationFamily X BG ⟶ (automorphicFamily k H X : SSet.{u + 1})}
  (hS : HasSatakeValues P Pd η S)

include hS in
/-- **The value at the trivial representations is the unit**: its crystal vanishes off the chains
whose bundles agree and is the structure sheaf on the trivial chains. -/
theorem isChainUnit_unitRepresentations {y : (twistedIndex k H X).Fiber (steps 1)}
    (hy : y.1 = HomotopyCategory.mk (S.app _
      ((unitRepresentations X BG).app (op ⦋0⦌) (ComposableArrows.mk₀ (steps 1))))) :
    IsChainUnit hL hH ((stepCrystals hL).obj y).as.as := by
  have hU := hS.hasUnitValues
  obtain ⟨y, hy'⟩ := y
  obtain rfl : y = _ := hy
  have hq := isCoCartesianFibration_localHeckeSheaves (X := X) hH
  have := hq.1
  let Y := FactorisationOperad.single (heckeColour.{u} 0)
  let M := S.app _ ((unitRepresentations X BG).app (op ⦋0⦌) (ComposableArrows.mk₀ Y))
  let x : (fibre (sheafFamily.proj (automorphicPoints.toOperation k H X)
      (automorphicPoints.toAlgebras k H X)) (nerveEquiv.symm Y) : SSet.{u + 1}) _⦋0⦌ :=
    ⟨M.1, (vertex_mem_fibre_iff _ _ _).2
      (nerveEquiv.injective (hy'.trans (Equiv.apply_symm_apply _ _).symm))⟩
  let K := (colourCrystal hL hH Y (alone (heckeColour.{u} 0))).app _ x
  obtain ⟨e⟩ : Nonempty (hoObj K ≅ (stepCrystals hL).obj ⟨_, hy'⟩) :=
    sheafClass_eq_iff.1 ((sheafClass_colourCrystal_eq hL hH (M := M) (x := x) rfl hy'
      (alone (heckeColour.{u} 0))).trans (sheafClass_stepCrystals hL ⟨_, hy'⟩).symm)
  have hx := unitImage_app_fst hU
  obtain ⟨f⟩ := nonempty_grassmannianRestriction_iso hL hH x hx
  have htriples := UnitAssociative.hasInjectiveTriples_of_hasUnitValues hU hH
  refine IsChainUnit.of_iso ⟨?_, ?_⟩ e
  · have h : ZeroOver (avoiding _ (UnitLocus.unitLocus k H X 0))
        (hoObj (grassmannianRestriction x.1 hx)) := fun y hy n =>
      UnitAssociative.forall_homologyVanishes_offUnit_of_hasUnitValues hU hH htriples y hy n
    exact ZeroOver.of_coversLocus (coversLocus_grassmannianChains hL hH)
      (fun _ he => grassmannianChains_mem_agreeing hL he) (h.of_iso f)
  · have hW := leftFibrations_localPoints hL
    have h := HeckeUnit.sheafClass_unitCrystal_unitImage hU hH htriples
      (UnitAssociative.hasUnitTriples_of_hasUnitValues hU hH)
      (sheafClass_mul_self_unitCrystal_of_values hH hU (exists_isHomLift_of_leftFibrations hL)
        (existsUnique_factor_of_leftFibrations hL) hW
        (UnitAssociative.isInvertibleEdge_valueEdgeAt_unitImage
          (exists_isHomLift_of_leftFibrations hL) (existsUnique_factor_of_leftFibrations hL) hW hH
          hU htriples))
    obtain ⟨α⟩ := nonempty_unitSection_chains hL hH (n := 0) (X := X)
    exact pullbackClass_eq_one_of_square f α (d := ofColourTuples X 0) rfl h

variable (hη : IsClassifyingStack k A η)
  {R : OneLabelFunctor (FDComod.{u, u} k A) (indexFunctor (representationFamily.proj X BG))}
  (hR : ∀ V : FDComod.{u, u} k A, ∃ v : (representationFamily X BG) _⦋0⦌,
    R.toFunctor.obj V = HomotopyCategory.mk v ∧
      IsGivenByRepresentation X η 0 (PowerRepresentation.ofComodule V) v)
  {hT : mapHomotopyCategory ((truncation 2).map S) ⋙ twistedIndex k H X =
    indexFunctor (representationFamily.proj X BG)} {hk hP hQ}

include hη hR hS in
/-- **A Satake functor keeps the unit.** -/
theorem isChainUnit_satake : IsChainUnit hL hH
    ((stepCrystals hL).obj ((R.map hT hk hP hQ).toFiber.obj (𝟙_ _))).as.as := by
  obtain ⟨v, hv, hv'⟩ := hR (𝟙_ _)
  have hu := isGivenByRepresentation_unitRepresentations X η 0
    (PowerRepresentation.ofComodule (𝟙_ (FDComod.{u, u} k A))) (Module.finrank_self k)
    fun _ _ => rfl
  obtain ⟨e, he⟩ := exists_iso_of_isGivenByRepresentation hη hu hv'
  let f := (mapHomotopyCategory ((truncation 2).map S)).mapIso e
  have hf : (twistedIndex k H X).IsHomLift (𝟙 (steps 1)) f.hom := Hecke.isHomLift_map hT he
  let y : (twistedIndex k H X).Fiber (steps 1) := ⟨_, IsHomLift.domain_eq _ (𝟙 (steps 1)) f.hom⟩
  let y' : (twistedIndex k H X).Fiber (steps 1) := ⟨_, IsHomLift.codomain_eq _ (𝟙 (steps 1)) f.hom⟩
  let i : y ≅ y' := ⟨⟨_, hf⟩, ⟨_, IsHomLift.lift_id_inv _ _ f⟩, Subtype.ext f.hom_inv_id,
    Subtype.ext f.inv_hom_id⟩
  have h : y' = (R.map hT hk hP hQ).toFiber.obj (𝟙_ _) :=
    Subtype.ext (congrArg (mapHomotopyCategory ((truncation 2).map S)).obj hv).symm
  exact h ▸ (isChainUnit_unitRepresentations hL hH hS (y := y) rfl).of_iso
    ((stepCrystals hL).mapIso i)

end LocalHecke

end SatakeTheory
