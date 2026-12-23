import Canon.Lemmas.LanglandsTheory.Hecke.Proofs.BackLiftEquivalence
import Canon.Lemmas.LanglandsTheory.UnitAssociative.SpaceEdges
import Canon.Lemmas.SatakeTheory.Existence.ExchangeSign.Exchange.Proofs.NegatedClasses

/-!
# Chains of test points with parts of their operations

The test points of chains with roots have, for each part of their operation, a chain over the part
and the reduced algebra, and maps to smaller parts of one test point go to maps of chains over the
identity of algebras.

## Main results

* `SatakeTheory.algebra_test`: the algebras.
* `SatakeTheory.isMapOver_test`: maps to smaller parts.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Koszul ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral

namespace SatakeTheory

open LocalHecke

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X}
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)

omit [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] in
/-- The reduced algebras of the resolution of a map. -/
theorem reducedChainOf_resolvedPoints {A B : CommAlgCat.{u} k} (φ : A ⟶ B) :
    reducedChainOf ((resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ)) =
      ComposableArrows.mk₁ ((resolvedReduction k).map φ) := by
  have key {A B C : SSet.{u + 1}} {f : A ⟶ B} {g : B ⟶ C} {h : A ⟶ C} (e : f ≫ g = h) {d}
    (x : A.obj d) : g.app d (f.app d x) = h.app d x := e ▸ rfl
  have h₁ := key (resolvedPoints_reducedPiZero k) (d := op ⦋1⦌) (ComposableArrows.mk₁ φ)
  have h₂ := key (f := toAnimated k) (g := animatedAlgebras.reducedPiZero k) rfl
    ((resolvedPoints k).app (op ⦋1⦌) (ComposableArrows.mk₁ φ))
  have h₃ := nerveMap_app_mk₁ (resolvedReduction k) φ
  exact h₂.trans (h₁.trans h₃)

include hG hα hP in
/-- The chains of test points with parts lie over the parts and the reduced algebras. -/
theorem map_test_toBase {t t' : OperationTest (chainOperation k H X)} (f : t ⟶ t') :
    (ComposableArrows.mk₁ (P.map f) ⋙ RootedChainPoint.toBase k H X :
        ComposableArrows (FactorisationOperation.{u + 1} × CommAlgCat.{u} k) 1) =
      (ComposableArrows.mk₁ f.right).prod'
        (ComposableArrows.mk₁ ((resolvedReduction k).map f.left.right)) := by
  have hc : chainsOf (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) = ComposableArrows.mk₁ (P.map f) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hP (op ⦋1⦌)) _).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have ho : operationsOf (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) =
      ComposableArrows.mk₁ f.right :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋1⦌)) _).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have ha : reducedChainOf (algebrasOf (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f))) =
      ComposableArrows.mk₁ ((resolvedReduction k).map f.left.right) := by
    refine (congrArg reducedChainOf
      (ConcreteCategory.congr_hom (NatTrans.congr_app hα (op ⦋1⦌)) _)).trans ?_
    refine Eq.trans (congrArg reducedChainOf ?_) (reducedChainOf_resolvedPoints f.left.right)
    exact congrArg ((resolvedPoints k).app _)
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  rw [← hc, ← ho, ← ha]
  exact chainsOf_base _

include hG hα hP in
/-- The reduced algebra of the chain of a test point with a part. -/
theorem algebra_test (t : OperationTest (chainOperation k H X)) :
    (P.obj t).chain.algebra = (resolvedReduction k).obj t.left.right :=
  congrArg (fun c : ComposableArrows (FactorisationOperation.{u + 1} × CommAlgCat.{u} k) 1 =>
    (c.obj 0).2) (map_test_toBase hG hα hP (𝟙 t))

include hG hα hP in
/-- Maps to smaller parts of one test point go to maps over the identity of algebras. -/
theorem isMapOver_test {z : ReducedTest (RootedChainPoint.toBase k H X)}
    {ρ ρ' : FactorisationOperation.{u + 1}} {g : (chainOperation k H X).obj z ⟶ ρ}
    {g' : (chainOperation k H X).obj z ⟶ ρ'}
    (f : (⟨z, ρ, g⟩ : OperationTest (chainOperation k H X)) ⟶ ⟨z, ρ', g'⟩)
    (hf : f.left.right = 𝟙 z.right) :
    IsMapOver (RootedChainPoint.toBase k H X) f.right (P.map f) := by
  have e := map_test_toBase hG hα hP f
  have ea := algebra_test hG hα hP ⟨z, ρ, g⟩
  have eb := algebra_test hG hα hP ⟨z, ρ', g'⟩
  refine ⟨congrArg (fun c : ComposableArrows (FactorisationOperation.{u + 1} × CommAlgCat.{u} k) 1
    => (c.obj 0).1) e, congrArg (fun c : ComposableArrows
      (FactorisationOperation.{u + 1} × CommAlgCat.{u} k) 1 => (c.obj 1).1) e, ea.trans eb.symm, ?_⟩
  refine (Functor.congr_hom e (homOfLE (Fin.zero_le (1 : Fin 2)))).trans (Prod.ext ?_ ?_)
  · simp only [prod_comp_fst, eqToHom_fst]
    rfl
  · simp only [prod_comp_snd, eqToHom_snd]
    refine (congrArg (eqToHom _ ≫ · ≫ eqToHom _)
      ((congrArg (resolvedReduction k).map hf).trans ((resolvedReduction k).map_id _))).trans ?_
    exact (congrArg (eqToHom _ ≫ ·) (Category.id_comp _)).trans (eqToHom_trans _ _)

end SatakeTheory
