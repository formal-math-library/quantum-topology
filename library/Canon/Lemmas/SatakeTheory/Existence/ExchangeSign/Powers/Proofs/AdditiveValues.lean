import Canon.Lemmas.Comodule.Abelian
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.Proofs.NegatedClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.FixedClasses
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.Proofs.SectionEdgeValues
import Canon.Lemmas.SatakeTheory.Existence.Middle.Proofs.MiddleTuples
import Canon.Lemmas.SatakeTheory.Unique.OneLabelUnique

/-!
# Values of maps on a class are additive

Over a tuple with one position the objects of a family of sheaves on correspondences are the sheaves
at the position.  So the endomorphisms of such an object that keep a non-zero class at a test point
fix an element of an additive functor, and those of a representation have one value under an
additive map.

## Main results

* `SatakeTheory.isEquivalence_sectionsToFiber`: sections over a tuple are the objects over it.
* `SatakeTheory.IsClassAt.hasFixedElement`: endomorphisms that keep a class.
* `SatakeTheory.OneLabelFunctor.exists_additiveValue`: values of maps of representations.
-/

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  InfinityCat DerivedGeometry LanglandsStatement LanglandsSpectral LanglandsTheory
open AlgebraicGeometry (IsSmoothProjectiveCurve)
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory mapHomotopyCategory)

noncomputable section

namespace SatakeTheory

section Fibres

variable {k : Type u} [Field k] {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
  {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {a : W ⟶ animatedAlgebras k} {R : O}

variable (ω a R) in
/-- Sections over a tuple as objects over it. -/
@[reducible] def sectionsToFiber :
    ((truncation 2).obj (sheavesOver ω a (ComposableArrows.mk₀ R))).HomotopyCategory ⥤
      (InfinityCat.indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
        (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).Fiber R :=
  mapHomotopyCategory ((truncation 2).map (toFibre _ _ _ (ComposableArrows.mk₀ R))) ⋙
    fibreToFiber _ (ComposableArrows.mk₀ R)

/-- Objects over a tuple come from sections over it. -/
theorem exists_sectionsToFiber_obj_eq (A : (InfinityCat.indexFunctor (correspondenceFamily.proj
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k))).Fiber R) :
    ∃ v, (sectionsToFiber ω a R).obj (HomotopyCategory.mk v) = A := by
  obtain ⟨A, hA⟩ := A
  obtain ⟨x, rfl⟩ := HomotopyCategory.mk_surjective A
  obtain ⟨v, hv⟩ := exists_toFibre_eq (σ₀ := ComposableArrows.mk₀ R)
    ⟨x, (vertex_mem_fibre_iff (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k)) (ComposableArrows.mk₀ R) x).2
        (nerveEquiv.injective hA)⟩
  obtain rfl : (toFamily _ _ _ (ComposableArrows.mk₀ R)).app _ v = x := congrArg Subtype.val hv
  exact ⟨v, rfl⟩

variable [CharZero k] [Quasicategory (correspondenceFamily (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k))]

variable (ω a R) in
/-- **Sections over a tuple are the objects over it.** -/
theorem isEquivalence_sectionsToFiber [InnerFibration (correspondenceFamily.proj
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k))] :
    (sectionsToFiber ω a R).IsEquivalence := by
  have : Quasicategory (tupleFibre (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (moduleFamilyProj k) (ComposableArrows.mk₀ R)) :=
      quasicategory_fibre _ _
  have := quasicategory_dgAlgebra k
  have := quasicategory_tensor_NFin (DGAlgebra k)
  have h := isEquivalence_hoFunctor_map (LanglandsTheory.LevelFibre.isEquivalence_toFibre
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k)
      (ComposableArrows.mk₀ R) (isCoCartesianFibration_moduleFamilyProj k))
  exact @Functor.isEquivalence_trans _ _ _ _ _ _ _ _ h (isEquivalence_fibreToFiber
    (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k)) (ComposableArrows.mk₀ R))

variable {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π} {b : Fin (π.obj R).card} {z : T}
  {g : o.obj z ⟶ operationAt (𝟙 R) b} {ξ η : ClassTuple k}

omit [CharZero k] [Quasicategory _] in
/-- Classes of a sheaf at one test point have one vertex. -/
theorem IsClassAt.vertex_eq {V : SSet.{u + 1}} {ν : V ⟶ nerve (Operation π)}
    {β : V ⟶ DGAlgebra k} {G : nerve (OperationTest o) ⟶ V}
    {hG : G ≫ ν = smallNerveMap (Comma.snd _ _)} {A : SheafHo ν β}
    (hξ : IsClassAt hG A g ξ) (hη : IsClassAt hG A g η) : ξ.vertex = η.vertex := by
  obtain ⟨s, hs, hA, h⟩ := hξ
  obtain ⟨s', hs', hA', h'⟩ := hη
  obtain rfl : s = s' := congrArg Subtype.val (eq_of_heq (Sigma.mk.inj (hA.symm.trans hA')).2)
  exact h.trans h'.symm

variable (hW : SSet.leftFibrations (lift ω a))
  {G : nerve (OperationTest o) ⟶ pullback a (toAnimated k)}
  (hG : G ≫ pullback.fst a (toAnimated k) ≫ ω = smallNerveMap (Comma.snd _ _))
  {α : nerve T ⟶ DGAlgebra k}
  (hα : G ≫ pullback.snd a (toAnimated k) = nerveMap (Comma.fst o (𝟭 _)) ≫ α)
  (hb : ∀ s, b = s)

include hW hα hb

/-- Endomorphisms of a section over a tuple with one position that keep a non-zero class fix an
element. -/
theorem hasFixedElement_sectionsToFiber {v : (sheavesOver ω a (ComposableArrows.mk₀ R)) _⦋0⦌}
    (hη : IsClassAt hG ((sectionsToFiber ω a R).obj (HomotopyCategory.mk v)).1 g η)
    (h0 : η.IsNonzero) :
    HasFixedElement.{u} fun φ : (HomotopyCategory.mk v :
        ((truncation 2).obj (sheavesOver ω a (ComposableArrows.mk₀ R))).HomotopyCategory) ⟶
        HomotopyCategory.mk v =>
      ArrowValue hG (𝟙 R) ((sectionsToFiber ω a R).map φ).1 b g (fun _ => η) η := by
  have := (isStableCategory_vertexSections (pullback.fst a (toAnimated k) ≫ ω)
    (pullback.snd a (toAnimated k)) (ComposableArrows.mk₀ R)).quasicategory
  let s := positionSheaf hW (ComposableArrows.mk₀ R) b
  obtain ⟨P, hP⟩ := exists_positionPoint hG g
  obtain ⟨B, hB⟩ : ∃ B, (Prestack.dgPoints.algebra _).app _ ((toPositionPrestack
      (σ₀ := ComposableArrows.mk₀ R) hW b).app _ P) = algebraVertex B :=
    ⟨_, CoherentNerve.eq_ofNerve_zero _⟩
  have : (hoFunctor.map s).toFunctor.IsEquivalence := by
    have := isIso_valueAt (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k))
      (moduleFamilyProj k) (ComposableArrows.mk₀ R) hb
    have : IsIso s := IsIso.comp_isIso
    exact isEquivalence_hoFunctor_map (InfinityCat.isEquivalence_of_isIso _)
  have key (γ : SSet.Edge v v) {ξ ξ' : ClassTuple k}
      (h : Takes (valueEdgeAt hB (γ.map s)) ξ ξ') :
      ArrowValue hG (𝟙 R) ((sectionsToFiber ω a R).map (HomotopyCategory.homMk γ.toTruncated)).1
        b g (fun _ => ξ) ξ' :=
    arrowValue_toFamily hG g γ _ ((valueEdgeAt_positionSheaf hW γ hB).trans (hP ▸ rfl))
      ⟨γ.map (toFamily _ _ (moduleFamilyProj k) (ComposableArrows.mk₀ R)), rfl, rfl⟩ h
  have hv : η.vertex = valueVertexAt hB (s.app _ v) := by
    obtain ⟨ξ', h⟩ := exists_takes (valueEdgeAt hB ((SSet.Edge.id v).map s))
      (ξ := ⟨_, fun _ => ⟨0, 0⟩⟩) rfl
    have h' := (key _ h).isClassAt_input (congrFun (positionMap_id π R) b)
    rw [show g ≫ toInputAt (congrFun (positionMap_id π R) b) = g from
      (congrArg (g ≫ ·) (Operation.Hom.ext rfl rfl)).trans (Category.comp_id g)] at h'
    exact hη.vertex_eq h'
  refine ((hasFixedElement_valueEdgeAt hB hv h0).map (hoFunctor.map s).toFunctor).mono
    fun φ hφ => ?_
  obtain ⟨γ, rfl⟩ := TwoCells.exists_homMk_eq φ
  obtain ⟨η', h⟩ := exists_takes (valueEdgeAt hB (γ.map s)) hv
  obtain rfl := ArrowValue.unique hG hα hφ (key γ h)
  exact ⟨_, rfl, h⟩

/-- **Endomorphisms of an object over a tuple with one position that keep a non-zero class** fix an
element. -/
theorem IsClassAt.hasFixedElement [InnerFibration (correspondenceFamily.proj
    (pullback.fst a (toAnimated k) ≫ ω) (pullback.snd a (toAnimated k)) (moduleFamilyProj k))]
    {A : (InfinityCat.indexFunctor (correspondenceFamily.proj (pullback.fst a (toAnimated k) ≫ ω)
      (pullback.snd a (toAnimated k)) (moduleFamilyProj k))).Fiber R}
    (hη : IsClassAt hG A.1 g η) (h0 : η.IsNonzero) :
    HasFixedElement.{u} fun φ : A ⟶ A => ArrowValue hG (𝟙 R) φ.1 b g (fun _ => η) η := by
  have := isEquivalence_sectionsToFiber ω a R
  obtain ⟨v, rfl⟩ := exists_sectionsToFiber_obj_eq A
  exact (hasFixedElement_sectionsToFiber hW hG hα hb hη h0).of_isEquivalence (sectionsToFiber ω a R)

end Fibres

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (AlgebraicGeometry.Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : Type u} [CommRing A] [HopfAlgebra k A]
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))

/-- **Values of maps on a class are additive.**  The endomorphisms of a representation whose images
keep a class that is not zero have one value under an additive map. -/
theorem OneLabelFunctor.exists_additiveValue (hH : HopfAlgebra.IsReductive k H)
    (hα : G ≫ LocalHecke.localAlgebras k H X =
      nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
        ReducedTest.algebras (RootedChainPoint.toBase k H X))
    (F : OneLabelFunctor (FDComod.{u, u} k A) (InfinityCat.indexFunctor (sheafFamily.proj
      (automorphicPoints.toOperation k H X) (automorphicPoints.toAlgebras k H X))))
    [PreservesFiniteCoproducts F.toFiber] {V : FDComod.{u, u} k A}
    {z : ReducedTest (RootedChainPoint.toBase k H X)}
    {g : (chainOperation k H X).obj z ⟶ operationAt (𝟙 (steps 1)) (0 : Fin 1)} {η : ClassTuple k}
    (hη : IsClassAt hG (F.toFunctor.obj V) g η) (h0 : η.IsNonzero) :
    ∃ (M : Type u) (_ : AddCommGroup M) (_ : IsAddTorsionFree M) (ψ : (V ⟶ V) →+ M) (y : M),
      y ≠ 0 ∧ ∀ f : V ⟶ V, ArrowValue hG (𝟙 (steps 1)) (F.toFunctor.map f) (0 : Fin 1) g
        (fun _ => η) η → ψ f = y := by
  have : Quasicategory (correspondenceFamily (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  have : InnerFibration (correspondenceFamily.proj (localOperations k H X)
    (LocalHecke.localAlgebras k H X) (moduleFamilyProj k)) :=
      (isCoCartesianFibration_localHeckeSheaves (X := X) hH).1
  have : HasFiniteBiproducts (FDComod.{u, u} k A) := Abelian.hasFiniteBiproducts
  have h := IsClassAt.hasFixedElement (leftFibrations_localPoints (leftFibrations_chains hH).1)
    hG hα (g := g) (fun s => Subsingleton.elim (α := Fin 1) _ s) (A := F.toFiber.obj V) hη h0
  exact (h.map F.toFiber).exists_additiveMap

end SatakeTheory
