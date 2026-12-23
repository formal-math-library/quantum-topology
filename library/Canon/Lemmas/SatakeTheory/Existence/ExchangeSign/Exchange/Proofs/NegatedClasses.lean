import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ObjectClasses
import Canon.Lemmas.SatakeTheory.Existence.ClassValues.ReducedTests
import Canon.Lemmas.SatakeTheory.LocalHecke.Proofs.ColourSections

/-!
# Classes of half-twisted sheaves and signs of roots

Edges of modules that are homotopic to negation take every class to its negative.  So a
half-twisted sheaf has classes at chains with roots that change their sign with the root.

## Main results

* `SatakeTheory.takes_of_isNegationEdge`: edges homotopic to negation.
* `SatakeTheory.MovesTo.eq_neg`: changing the sign of the root.
-/

noncomputable section

universe u

open CategoryTheory Limits Simplicial Opposite MonoidalCategory CartesianMonoidalCategory SSet
  AlgebraicGeometry InfinityCat DerivedGeometry DerivedGeometry.Koszul ClassicalLanglands
  LanglandsStatement LanglandsTheory LanglandsTheory.Hecke LanglandsSpectral

namespace SatakeTheory

open LocalHecke

section Edges

variable {k : Type u} [CommRing k] {a b : (moduleFamily k) _⦋0⦌} {ξ : ClassTuple k}

/-- The map of tuples of the edge of negation is negation. -/
theorem levelEdgeMap_negEdge {N : SSet.Edge a a}
    (hN : N.edge = SemifreeTuple.negEdge (tupleOf a)) :
    levelEdgeMap N = (tupleOf a).negLevel (op ⦋0⦌) := by
  have h : moduleEdgeMap (SemifreeTuple.negEdge (tupleOf a)) = (tupleOf a).negLevel (op ⦋0⦌) :=
    congrArg (fun g : (show (moduleTuples k).Obj from tupleOf a) ⟶ tupleOf a => g.1.app (op ⦋0⦌))
      (CoherentNerve.underlying_ofOrderFunctor_map_edgePath (CoherentNerve.down.{u} 1 ⋙
        ComposableArrows.mk₁ (tupleOf a).negHom) ⟨0⟩ ⟨1⟩ (Fin.zero_le (1 : Fin 2)))
  have key := eqToHom_conj_of_heq (congrArg vertexTuple N.src_eq).symm
    (congrArg vertexTuple N.tgt_eq) rfl rfl
    ((congr_arg_heq moduleEdgeMap hN).trans (heq_of_eq h))
  exact key.trans (by simp)

/-- Negation takes every class to its negative. -/
theorem takes_negEdge {N : SSet.Edge a a} (hN : N.edge = SemifreeTuple.negEdge (tupleOf a))
    (hξ : ξ.vertex = a) : Takes N ξ (ξ.smul (1 : ℤ).negOnePow) := by
  obtain ⟨_, x⟩ := ξ
  subst hξ
  refine ⟨x, rfl, congrArg _ (funext fun j => ?_)⟩
  rw [levelEdgeMap_negEdge hN]
  choose e y hy using fun c => (x c).exists_eq_mk
  obtain rfl := funext hy
  rw [degreeValue_mk, DegreeClass.smul_mk]
  refine DegreeClass.mk_eq ?_ ((congrArg (· ∈ _) (sub_eq_zero.2 ?_)).mpr (zero_mem _))
  · exact ((Finset.sum_congr (ModuleTuple.fibre_id j) fun _ _ => rfl).trans
      (Finset.sum_singleton e j)).symm
  · rw [Int.negOnePow_one]
    exact neg_one_zsmul _

/-- **Edges homotopic to negation** take every class to its negative. -/
theorem takes_of_isNegationEdge [Algebra ℚ k] {R : (DGAlgebra k) _⦋0⦌} {f : SSet.Edge a b}
    (hf : Prestack.IsNegationEdge R a f.edge) (hξ : ξ.vertex = a) :
    Takes f ξ (ξ.smul (1 : ℤ).negOnePow) := by
  obtain ⟨σ, -, h₂, h₁, h₀⟩ := hf
  have h₁₀ : (moduleFamily k).δ 1 ((moduleFamily k).δ 1 σ) = a :=
    (SSet.δ_comp_δ_self_apply (i := (1 : Fin 2)) σ).trans
      ((congrArg ((moduleFamily k).δ 1) h₂).trans f.src_eq)
  have h₀₀ : (moduleFamily k).δ 0 ((moduleFamily k).δ 1 σ) = a :=
    (SSet.δ_comp_δ_self_apply (i := (0 : Fin 2)) σ).symm.trans
      ((congrArg ((moduleFamily k).δ 0) h₀).trans (SSet.δ_comp_σ_self_apply 0 a))
  obtain rfl : b = a := f.tgt_eq.symm.trans ((congrArg ((moduleFamily k).δ 0) h₂.symm).trans
    ((SSet.δ_comp_δ_apply (i := (0 : Fin 2)) (j := 1) (Fin.zero_le 1) σ).trans
      ((congrArg ((moduleFamily k).δ 1) h₀).trans (SSet.δ_comp_σ_succ_apply 0 a))))
  let N : SSet.Edge b b := .mk _ h₁₀ h₀₀
  have hN : N.edge = SemifreeTuple.negEdge (tupleOf b) := h₁
  let T : SSet.Edge.CompStruct f (SSet.Edge.id b) N := .mk σ h₂ h₀ rfl
  obtain ⟨η, hη⟩ := exists_takes f hξ
  have hi : (levelEdgeMap f).indexHom = 𝟙 _ := by
    have := levelEdgeMap_comp_indexHom T
    rwa [levelEdgeMap_id, levelEdgeMap_negEdge hN, Category.comp_id] at this
  have key := hη.comp T (fun l v => by rw [hi]; exact crossing_id_eq_zero _ _) (takes_id hη.target)
  rwa [key.unique (takes_negEdge hN hξ)] at hη

end Edges

/-- An arrow over a degenerate edge is one over an identity. -/
theorem map_eq_id_of_comp_eq_σ {C D : Type*} [Category* C] [Category* D] {F : C ⥤ D} {c : C}
    {f : c ⟶ c} {y : (nerve D) _⦋0⦌} (h : ComposableArrows.mk₁ f ⋙ F = (nerve D).σ 0 y) :
    F.map f = 𝟙 _ := by
  obtain ⟨b, rfl⟩ := ComposableArrows.mk₀_surjective y
  rw [nerve.σ₀_mk₀_eq] at h
  obtain rfl : F.obj c = b := Functor.congr_obj h 0
  exact (Functor.congr_hom h (homOfLE (Fin.zero_le 1))).trans
    ((Category.id_comp _).trans (Category.comp_id _))

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]

variable (k H X) in
/-- The operations of chains with roots as test points. -/
@[reducible] def chainOperation :
    ReducedTest (RootedChainPoint.toBase k H X) ⥤ FactorisationOperation.{u + 1} :=
  ReducedTest.operation (RootedChainPoint.toBase k H X)

variable {P : OperationTest (chainOperation k H X) ⥤ RootedChainPoint.{u, u + 1} k H X}
  (m : Comma.fst (chainOperation k H X) (𝟭 _) ⋙ Comma.fst _ _ ⟶ P)
  {G : (nerve (OperationTest (chainOperation k H X)) : SSet.{u + 1}) ⟶
    dgPointsOver (automorphicPoints.toAlgebras k H X)}
  (hG : G ≫ localOperations k H X = smallNerveMap (Comma.snd _ _))
  (hα : G ≫ localAlgebras k H X = nerveMap (Comma.fst (chainOperation k H X) (𝟭 _)) ≫
    ReducedTest.algebras (RootedChainPoint.toBase k H X))
  (hP : G ≫ pullback.fst _ _ ≫ automorphicPoints.toChains k H X = nerveMap P)
  (hm : ∀ z, ∃ h : ((RootedChainPoint.toBase k H X).obj (P.obj z)).1 = z.right,
    ((RootedChainPoint.toBase k H X).map (m.app z)).1 = z.hom ≫ eqToHom h.symm)

section Loop

variable (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  {R : FactorisationOperad.{u + 1}} {a : Fin R.index.card} (ha : (R.colour a).isHecke = true)
  {c : ReducedTest (RootedChainPoint.toBase k H X)}
  {g : (chainOperation k H X).obj c ⟶ ⟨R, R, 𝟙 R, a⟩}
  {f : (⟨c, _, g⟩ : OperationTest (chainOperation k H X)) ⟶ ⟨c, _, g⟩}
  (hf : RootedChainPoint.IsNegation (A := c.left) f.left.left)

include hm hL ha hf in
/-- A change of sign is moved to changes of sign at the parts of Hecke kind. -/
theorem isNegation_map_test (hq : (RootedChainPoint.toBase k H X).map (P.map f) = 𝟙 _) :
    RootedChainPoint.IsNegation (P.map f) := by
  obtain ⟨h₀, hm₀⟩ := hm ⟨c, _, g⟩
  obtain ⟨D⟩ := nonempty_rootSet_of_hom_eq_id R a ha
  obtain ⟨i, hi⟩ := (RootSet.comap g D).nonempty
  obtain ⟨hk, x, hx, hix, -⟩ := id hi
  obtain rfl : a = x := (Option.some_injective _ (D.subset_heckeInputs hx).2).symm
  have := hf.2.1
  have hn : f.left.left = markNeg c.left i := eq_markNeg_of_isNegation hf fun D' => by
    rw [Subsingleton.elim D' (RootSet.comap g D)]
    exact ⟨i, hi, rfl⟩
  have key : m.app _ ≫ P.map f = m.app _ ≫ markNeg (P.obj ⟨c, _, g⟩) a := by
    refine (m.naturality f).symm.trans ?_
    refine Eq.trans ?_ (markNeg_naturality_of_operation (m.app ⟨c, _, g⟩) rfl h₀ g
      (hm₀.trans (Category.id_comp _).symm) hk hix)
    exact congrArg (· ≫ m.app _) hn
  rw [(existsUnique_factor_of_leftFibrations hL (m.app ⟨c, _, g⟩) (m.app _ ≫ markNeg _ a) (𝟙 _)
    ((Category.comp_id _).trans (((RootedChainPoint.toBase k H X).map_comp _ _).trans
      (Category.comp_id _)).symm)).unique ⟨hq, key⟩ ⟨toBase_map_markNeg _ _, rfl⟩]
  have h : (P.obj ⟨c, _, g⟩).chain.operation = ⟨R, R, 𝟙 R, a⟩ := h₀
  have : Subsingleton (RootSet (P.obj ⟨c, _, g⟩).chain.operation) :=
    (congrArg (fun ρ => Subsingleton (RootSet ρ)) h).mpr (subsingleton_rootSet_of_hom_eq_id R a)
  exact isNegation_markNeg ((congrArg (fun ρ => Nonempty (RootSet ρ)) h).mpr ⟨D⟩)
    (hasMark_of_hom_eq_id h)

include hG hα hP hm hL ha hf in
/-- A change of sign gives a loop that changes the sign of the root of each part of Hecke kind. -/
theorem isNegationLoop_test (h₁ : f.right = 𝟙 _) (h₂ : f.left.right = 𝟙 _) :
    IsNegationLoop (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f)) := by
  have hR : (localAlgebras k H X).app (op ⦋1⦌) (G.app _ (ComposableArrows.mk₁ f)) =
      (DGAlgebra k).σ 0 ((ReducedTest.algebras (RootedChainPoint.toBase k H X)).app _
        (nerveEquiv.symm c)) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hα (op ⦋1⦌)) _).trans ?_
    refine Eq.trans ?_ (SSet.σ_naturality_apply (resolvedPoints k) 0
      (nerveEquiv.symm c.right))
    refine congrArg ((resolvedPoints k).app _) ?_
    refine Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm
    exact ComposableArrows.ext₁ rfl rfl
      (h₂.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hop : (localOperations k H X).app (op ⦋1⦌) (G.app _ (ComposableArrows.mk₁ f)) =
      (nerve FactorisationOperation.{u + 1}).σ 0 (nerveEquiv.symm ⟨R, R, 𝟙 R, a⟩) := by
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app hG (op ⦋1⦌)) _).trans ?_
    refine Eq.trans ?_ (nerve.σ₀_mk₀_eq _).symm
    exact ComposableArrows.ext₁ rfl rfl
      (h₁.trans ((Category.id_comp _).trans (Category.comp_id _)).symm)
  have hbase : (automorphicPoints k H X).hom.app (op ⦋1⦌) ((pullback.fst
      (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
      (G.app _ (ComposableArrows.mk₁ f))) = (nerve FactorisationOperation.{u + 1} ⊗
        animatedAlgebras k).σ 0 (nerveEquiv.symm ⟨R, R, 𝟙 R, a⟩, (toAnimated k).app _
          ((ReducedTest.algebras (RootedChainPoint.toBase k H X)).app _
            (nerveEquiv.symm c))) := by
    refine Prod.ext hop ?_
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
      (f := automorphicPoints.toAlgebras k H X) (g := toAnimated k)) (op ⦋1⦌)) _).trans ?_
    exact (congrArg ((toAnimated k).app _) hR).trans (SSet.σ_naturality_apply _ 0 _)
  have hchain : (automorphicPoints.toChains k H X).app (op ⦋1⦌) ((pullback.fst
      (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
      (G.app _ (ComposableArrows.mk₁ f))) = ComposableArrows.mk₁ (P.map f) :=
    (ConcreteCategory.congr_hom (NatTrans.congr_app hP (op ⦋1⦌)) _).trans
      (ComposableArrows.ext₁ rfl rfl ((Category.id_comp _).trans (Category.comp_id _)).symm)
  refine ⟨eq_σ_δ_of_eq_σ hbase, eq_σ_δ_of_eq_σ hR, _, P.map f,
    isNegation_map_test m hm hL ha hf ?_, hchain⟩
  have e := ConcreteCategory.congr_hom (NatTrans.congr_app (pullback.condition
    (f := reducedChains (k := k)) (g := nerveMap (RootedChainPoint.toBase k H X))) (op ⦋1⦌))
    ((pullback.fst (automorphicPoints.toAlgebras k H X) (toAnimated k)).app _
      (G.app (op ⦋1⦌) (ComposableArrows.mk₁ f)))
  exact map_eq_id_of_comp_eq_σ
    ((congrArg (· ⋙ RootedChainPoint.toBase k H X) hchain).symm.trans (e.symm.trans
      ((congrArg ((reducedChains (k := k)).app _) hbase).trans (SSet.σ_naturality_apply _ 0 _))))

end Loop

include hα hP hm in
/-- **Changing the sign of the root** takes every class of a half-twisted sheaf to its negative. -/
theorem MovesTo.eq_neg (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
    {R : FactorisationOperad.{u + 1}} {A : SheafHo (localOperations k H X) (localAlgebras k H X)}
    (hA : IsHalfTwisted (A.as.as : (localHeckeSheaves k H X) _⦋0⦌))
    {C : RootedChainPoint.{u, u + 1} k H X} {n : C ⟶ C} (hn : RootedChainPoint.IsNegation n)
    {a : Fin R.index.card} (ha : (R.colour a).isHecke = true)
    {g g' : (chainOperation k H X).obj ((ReducedTest.ofObject _).obj C) ⟶ operationAt (𝟙 R) a}
    {w : (chainOperation k H X).map ((ReducedTest.ofObject _).map n) ≫ g' = g}
    {ξ η : ClassTuple k} (h : MovesTo hG A (R := R) ((ReducedTest.ofObject _).map n) w ξ η) :
    η = ξ.smul (1 : ℤ).negOnePow := by
  have e : (RootedChainPoint.toBase k H X).map n = 𝟙 _ := by
    obtain ⟨-, -, h, -⟩ := hn
    exact Prod.ext (congrArg ChainPoint.Hom.operation h) (congrArg ChainPoint.Hom.map h)
  obtain rfl : g' = g := by
    rw [← w]
    exact (Category.id_comp g').symm.trans (congrArg (fun p => p.1 ≫ g') e.symm)
  obtain ⟨s, hs, hA', h⟩ := h
  rw [hA'] at hA
  let f := pointMap (o := chainOperation k H X) (x := levelPart (ComposableArrows.mk₀ R) 0 a)
    (g := g') (g' := g') ((ReducedTest.ofObject (RootedChainPoint.toBase k H X)).map n) w
  have key := hA (testPath hG f).edge
    (eq_σ_δ_of_eq_σ ((fst_testPath hG f).trans (nerve.σ₀_mk₀_eq _).symm)) ?_
  · rw [(testPath hG f).src_eq] at key
    exact h.unique (takes_of_isNegationEdge (f := testEdge hG s f) key h.source)
  · have key := isNegationLoop_test m hG hα hP hm hL ha
      (f := (PartTest.toOperationTest (chainOperation k H X) (ComposableArrows.mk₀ R)).map f) hn rfl
      (congrArg Prod.snd e)
    refine (congrArg IsNegationLoop ?_).mpr key
    refine (ConcreteCategory.congr_hom (NatTrans.congr_app
      (testPoints_snd hG (ComposableArrows.mk₀ R)) (op ⦋1⦌)) (ComposableArrows.mk₁ f)).trans ?_
    exact congrArg (G.app (op ⦋1⦌)) (ComposableArrows.ext₁ rfl rfl
      ((Category.id_comp _).trans (Category.comp_id _)).symm)

end SatakeTheory
