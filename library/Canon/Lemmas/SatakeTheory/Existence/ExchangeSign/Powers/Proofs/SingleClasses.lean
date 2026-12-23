import Canon.Lemmas.SatakeTheory.Existence.ClassValues.Proofs.UniversalArrows
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Powers.SingleValues

/-!
# Classes at one of some steps

At one of some steps all classes are values of universal arrows to this step.

## Main results

* `SatakeTheory.exists_singleValues`: classes at all steps with one value.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry Limits Simplicial Opposite ClassicalLanglands
  InfinityCat DerivedGeometry DerivedGeometry.Koszul LanglandsStatement
  LanglandsStatement.FactorisationOperad LanglandsTheory
open LanglandsSpectral hiding localAlgebras
open LanglandsTheory.UnitAssociative (steps spaceOperations spaceAlgebras)
open SatakeTheory.StepsPart (step single toStep)
open SSet (Quasicategory)

namespace SatakeTheory

/-- Values of sheaves at a position have a position. -/
theorem IsClassAt.nonempty_position {O : Type (u + 1)} [Category.{0} O] {π : O ⥤ FinPtd.{u + 1}}
    {R : O} {k : Type u} [CommRing k] {T : Type (u + 1)} [Category.{u} T] {o : T ⥤ Operation π}
    {W : SSet.{u + 1}} {ω : W ⟶ nerve (Operation π)} {β : W ⟶ DGAlgebra k}
    {G : nerve (OperationTest o) ⟶ W} {hG : G ≫ ω = smallNerveMap (Comma.snd _ _)}
    {A : SheafHo ω β} {a : Fin (π.obj R).card} {z : T} {g : o.obj z ⟶ operationAt (𝟙 R) a}
    {ξ : ClassTuple k} (h : IsClassAt hG A g ξ) :
    Nonempty (Fin (vertexTuple ξ.vertex).index.card) := by
  obtain ⟨s, hs, -, h⟩ := h
  rw [h]
  have ha : a ∈ (levelPart (ComposableArrows.mk₀ R) 0 a).leaves :=
    SubOperation.mem_leaves.2 (positionMap_le_refl (σ := ComposableArrows.mk₀ R) (j := 0) a)
  rw [← map_valuePosition hG hs ⟨z, levelPart (ComposableArrows.mk₀ R) 0 a, g⟩] at ha
  obtain ⟨p, -, -⟩ := Finset.mem_map.1 ha
  exact ⟨p⟩

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {R : CommAlgCat.{u} k} {𝒦 : StepsPart.{u + 1} ⥤ RootedChainPoint.{u, u + 1} k H X}
  (h𝒦 : ∀ {x y : StepsPart.{u + 1}} (e : x ⟶ y), (RootedChainPoint.toBase k H X).IsHomLift
    (Prod.mkHom e.operation (𝟙 R)) (𝒦.map e))
  {G : (nerve (OperationTest (ReducedTest.operation (RootedChainPoint.toBase k H X))) :
    SSet.{u + 1}) ⟶ dgPointsOver (automorphicPoints.toAlgebras k H X)}
  {hG : G ≫ spaceOperations k H X = smallNerveMap (Comma.snd _ _)}
  {Z B : SheafHo (spaceOperations k H X) (spaceAlgebras k H X)} {l : ℕ}

/-- **Classes at all steps with one value** under universal arrows to the steps. -/
theorem exists_singleValues (hH : HopfAlgebra.IsReductive k H)
    (hα : G ≫ spaceAlgebras k H X =
      nerveMap (Comma.fst (ReducedTest.operation (RootedChainPoint.toBase k H X)) (𝟭 _)) ≫
        ReducedTest.algebras (RootedChainPoint.toBase k H X))
    {φ : Fin l → (Z ⟶ B)} (hφ : ∀ i, (indexFunctor (correspondenceFamily.proj
      (spaceOperations k H X) (spaceAlgebras k H X) (moduleFamilyProj k))).IsStronglyCocartesian
        (singleStep i) (φ i))
    {x : ClassTuple k} (hx : IsClassAt hG B (R := steps 1) (partMark h𝒦 (step (0 : Fin 1))) x)
    {n : ℤ} (hn : ∀ q, (x.cls q).1 = n) :
    ∃ ξ : Fin l → ClassTuple k,
      (∀ i, IsClassAt hG Z (R := steps l) (partMark h𝒦 (step i)) (ξ i)) ∧
      (∀ i q, ((ξ i).cls q).1 = n) ∧ ∀ i, SingleValue h𝒦 hG i (φ i) ξ x := by
  have : Quasicategory (correspondenceFamily (spaceOperations k H X)
    (spaceAlgebras k H X) (moduleFamilyProj k)) := quasicategory_localHeckeSheaves hH
  have hj {i j : Fin l} : (singleStep.{u + 1} i).index j = some (0 : Fin 1) ↔ j = i :=
    (index_selectSteps _).trans eq_comm
  have key (i : Fin l) : ∃ y, IsClassAt hG Z (R := steps l) (partMark h𝒦 (step i)) y ∧
      (∀ q, (y.cls q).1 = n) ∧
        ∀ ξ : Fin l → ClassTuple k, ξ i = y → SingleValue h𝒦 hG i (φ i) ξ x := by
    obtain ⟨η, hη, -⟩ := hx.existsUnique_movesTo hα (ReducedTest.keepsAlgebra_map (h𝒦 _))
      (map_partMark h𝒦 (StepsPart.toOne i))
    obtain ⟨ζ, hζ⟩ := exists_arrowValue_of_isClassAt hH hα (hφ i) (a := i) (b := (0 : Fin 1))
      (fun _ => hj) hη.source
    obtain ⟨y, hy⟩ := (hζ.isClassAt_input (hj.2 rfl)).exists_movesTo
      ((ReducedTest.ofObject _).map (𝒦.map (toStep (single i) (hj.2 rfl)))) (map_partMark h𝒦 _)
    have hv (ξ : Fin l → ClassTuple k) (hξ : ξ i = y) : SingleValue h𝒦 hG i (φ i) ξ x :=
      ⟨ζ, η, hζ, fun (a : Fin l) ha => by
        obtain rfl : a = i := hj.1 ha
        exact ⟨_, hξ ▸ hy⟩, _, hη⟩
    obtain ⟨s, hs, -, h⟩ := hζ
    obtain ⟨e, he⟩ := h.exists_degree hG hs
    have hd := hy.degree_iff.2 (he i (hj.2 rfl))
    obtain ⟨p⟩ := hx.nonempty_position
    have hp := (hn p).symm.trans (((hv (fun _ => y) rfl).degree (e := fun _ => e i)
      (fun _ _ => hd) (I := {i}) (fun (a : Fin l) => Finset.mem_singleton.trans hj.symm) p).trans
        (Finset.sum_singleton _ _))
    exact ⟨y, hy.target, hp ▸ hd, hv⟩
  choose ξ hξ hn h using key
  exact ⟨ξ, hξ, hn, fun i => h i ξ rfl⟩

end SatakeTheory
