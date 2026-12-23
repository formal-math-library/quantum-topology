import Canon.Models.ChainFactorization.CubeCentre
import Canon.Models.ChainFactorization.CountingCentre
import Canon.Lemmas.FurtherTheory.DefectTriples.CoCartesianPairs
import Canon.Lemmas.FurtherTheory.DefectTriples.IntervalValues

/-!
# The two models of centres on products of intervals and cubes

On products of unions of intervals with unions of cubes the action of an algebra on itself in a
join-semilattice is the algebra of the same value over the cubes of one dimension more, and a
counting action in the natural numbers is the algebra of zeros.

## Main results

* `FurtherTheory.selfActionMap_comp_pre_intervalModules`.
* `FurtherTheory.countActionMaps_comp_pre_intervalModules`.
-/

universe u

open CategoryTheory MonoidalCategory MonoidalClosed CartesianMonoidalCategory Opposite Simplicial
open SSet InfinityCat FactorizationHomology ChainFactorization

noncomputable section

namespace FurtherTheory

variable {L : Type u} [SemilatticeSup L] [OrderBot L] {d : ℕ}

open Classical in
/-- On products of unions of intervals and of cubes, the action of an algebra on itself is the
algebra of its value at one cube over the little cubes of one dimension more. -/
theorem weightedMap_eq_cubesProduct
    (B : (FunTensor (cubeFamilies.proj.{u} d) (JoinFam.proj L) : SSet.{u}) _⦋0⦌)
    {b : L} (hb : oneCubeValue B = b) :
    (intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
        weightedMap B isSelection_univ =
      cubesProduct (Nat.add_comm 1 d) ≫ cubeAlgebraMap (d + 1) b := by
  have hproj : ((intervalModules ▷ (cubeFamilies.{u} d : SSet.{u})) ≫
        weightedMap B isSelection_univ) ≫ JoinFam.proj L =
      (cubesProduct (Nat.add_comm 1 d) ≫ cubeAlgebraMap (d + 1) b) ≫
        JoinFam.proj L := by
    rw [Category.assoc, weightedMap_comp_proj, Category.assoc,
      (isSymMonFunctor_cubeAlgebraMap b).1, cubesProduct_comp_proj,
      ← intervalModules_comp_moduleEnvelope]
    rfl
  refine JoinFam.hom_ext hproj ?_
  rintro ⟨x, s⟩
  obtain ⟨p, c, rfl⟩ := exists_eq_cubesVertex x
  obtain ⟨m, k, rfl⟩ := exists_eq_cubesVertex s
  have hm : (baseSet (cubeFamilies.proj.{u} d) (cubesVertex k)).card = m :=
    congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _)
  let X : ModuleFamily.{u} :=
    ⟨p, leftModuleOperad.Pair.mk (∑ i, c i) ∅, fun a => (finSigmaFinEquiv.symm a).1⟩
  let z : Fin (p * m) → ℕ := fun z => c (finProdFinEquiv.symm z).1 * k (finProdFinEquiv.symm z).2
  let v : ((cubeFamilies.{u} 1 : SSet.{u}) ⊗ (cubeFamilies.{u} d : SSet.{u})) _⦋0⦌ :=
    (cubesVertex c, cubesVertex k)
  have hl : JoinFam.vertexFam ((((intervalModules ▷
      (cubeFamilies.{u} d : SSet.{u})) ≫ weightedMap B isSelection_univ)).app _ v) =
      JoinFam.vertexFam ((actionMap (selfAction B)).app _
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌), cubesVertex k)) := by
    rw [show actionMap (selfAction B) = weightedMap B isSelection_univ from
      (homVertexEquiv _ _).symm_apply_apply _,
      ← intervalModules_app_cubesVertex c]
    rfl
  have hr : JoinFam.vertexFam ((cubesProduct (Nat.add_comm 1 d) ≫
      cubeAlgebraMap (d + 1) b).app _ v) =
      JoinFam.vertexFam ((algebraFunctor (cubeAlgebra (d + 1) b)).app _ (cubesVertex z)) := by
    rw [algebraFunctor_cubeAlgebra,
      ← cubesProduct_app_cubesVertex (Nat.add_comm 1 d) c k]
    rfl
  have hcr : (JoinFam.vertexFam ((cubesProduct (Nat.add_comm 1 d) ≫
      cubeAlgebraMap (d + 1) b).app _ v)).card = p * m := by
    rw [hr]
    exact (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) (cubesVertex z))
        (isSymMonFunctor_algebraFunctor (cubeAlgebra (d + 1) b)).1)).trans
      (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card) (FrOp.proj_app_vertex _))
  have hcl : (JoinFam.vertexFam ((((intervalModules ▷
      (cubeFamilies.{u} d : SSet.{u})) ≫ weightedMap B isSelection_univ)).app _ v)).card = p * m :=
    (congrArg (fun y : ComposableArrows FinPtd.{u} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌) v) hproj)).trans hcr
  refine ComposableArrows.ext₀ (JoinFam.ext_memOr hcl hcr ⊥ fun j => ?_)
  change JoinFam.memOr (JoinFam.vertexFam _) ⊥ j = JoinFam.memOr (JoinFam.vertexFam _) ⊥ j
  rw [hl, hr]
  obtain ⟨⟨i, a⟩, rfl⟩ := finProdFinEquiv.surjective j
  refine Eq.trans ?_ (cubeValue_eq (cubeAlgebra (d + 1) b) z _).symm
  rw [oneCubeValue_cubeAlgebra, ← hb,
    show z (finProdFinEquiv (i, a)) = c i * k a from
      congrArg (fun q : Fin p × Fin m => c q.1 * k q.2) (Equiv.symm_apply_apply _ (i, a))]
  have hi : hasPoint (fun _ => Set.univ) X i ↔ 0 < c i :=
    ⟨fun ⟨j, _, hj⟩ => (exists_interval_index c i).1 ⟨j, Fin.ext hj⟩, fun h =>
      let ⟨j, hj⟩ := (exists_interval_index c i).2 h
      ⟨j, Set.mem_univ _, congrArg Fin.val hj⟩⟩
  have gen : ∀ (n : ℕ) (hn : (baseSet (cubeFamilies.proj.{u} d) (cubesVertex k)).card = n)
      (a : Fin n), JoinFam.memOr (JoinFam.vertexFam ((actionMap (selfAction B)).app _
        ((ComposableArrows.mk₀ X : (nerve ModuleFamily.{u}) _⦋0⦌),
          cubesVertex k))) ⊥ (finProdFinEquiv (i, a)) =
        if hasPoint (fun _ => Set.univ) X i then algebraValue B (cubesVertex k) a else ⊥ := by
    rintro n rfl a
    exact actionValue_weightedAction (cubesVertex k) isSelection_univ X i a
  refine (gen m hm a).trans ?_
  rw [show algebraValue B (cubesVertex k) a = cubeValue B k a from rfl, cubeValue_eq]
  simp only [hi, ← ite_and, Nat.mul_pos_iff_of_pos_left, Nat.pos_iff_ne_zero, mul_ne_zero_iff]

/-- Restricted to products of unions of intervals and of cubes, the actions of the algebras on
themselves are the images of the algebras. -/
theorem selfActionMap_comp_pre_intervalModules :
    selfActionMap L d ≫ (MonoidalClosed.pre
        (intervalModules ▷ (cubeFamilies.{u} d : SSet.{u}))).app _ =
      centreMap L d ≫ (core _).ι ≫
        (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L)).ι ≫
          (MonoidalClosed.pre (cubesProduct (Nat.add_comm 1 d))).app _ := by
  have h : centreMap L d ≫ (core _).ι ≫
      (FunTensor (cubeFamilies.proj.{u} (d + 1)) (JoinFam.proj L)).ι =
      discreteMap fun B => (cubeAlgebra (d + 1) (oneCubeValue B)).1 := by
    refine Eq.trans ?_ (discreteMap_comp
      (fun B => cubeAlgebra (d + 1) (oneCubeValue B)) (FunTensor _ _).ι)
    rfl
  rw [selfActionMap, discreteMap_comp, ← Category.assoc (core _).ι, ← Category.assoc, h,
    discreteMap_comp]
  refine congrArg discreteMap (funext fun B => JoinFam.symm_injective ?_)
  exact ((congrArg ((intervalModules ▷ _) ≫ ·)
    ((homVertexEquiv _ _).symm_apply_apply _)).trans (weightedMap_eq_cubesProduct B rfl)).trans
      (congrArg (cubesProduct (Nat.add_comm 1 d) ≫ ·)
        (algebraFunctor_cubeAlgebra _).symm)

/-- On unions of intervals and families of cubes the centre action of an algebra is the zero
algebra on their products. -/
theorem intervalModules_countMap {d : ℕ}
    (B : (FunTensor (cubeFamilies.proj.{0} d) (SumFam.proj ℕ) : SSet.{0}) _⦋0⦌) :
    (intervalModules ▷ (cubeFamilies.{0} d : SSet.{0})) ≫ countMap B =
      cubesProduct (Nat.add_comm 1 d) ≫
        zeroMap (cubeFamilies.proj.{0} (d + 1)) := by
  have hproj : ((intervalModules ▷ (cubeFamilies.{0} d : SSet.{0})) ≫ countMap B) ≫
      SumFam.proj ℕ = (cubesProduct (Nat.add_comm 1 d) ≫
        zeroMap (cubeFamilies.proj.{0} (d + 1))) ≫ SumFam.proj ℕ := by
    rw [Category.assoc, countMap_comp_proj, Category.assoc,
      show zeroMap (cubeFamilies.proj.{0} (d + 1)) ≫ SumFam.proj ℕ = cubeFamilies.proj (d + 1)
        from rfl, cubesProduct_comp_proj,
      ← intervalModules_comp_moduleEnvelope]
    rfl
  refine NerveOver.hom_ext (SumFam.index ℕ) hproj ?_
  rintro ⟨x, s⟩
  obtain ⟨p, c, rfl⟩ := exists_eq_cubesVertex x
  refine ComposableArrows.ext₀ ?_
  let X : ModuleFamily.{0} :=
    ⟨p, leftModuleOperad.Pair.mk (∑ i, c i) ∅, fun a => (finSigmaFinEquiv.symm a).1⟩
  have gen : ∀ (P Q : SumFam ℕ), P.card = Q.card → (∀ i, P.mem i = 0) → (∀ i, Q.mem i = 0) →
      P = Q := by
    rintro ⟨n, x⟩ ⟨_, y⟩ rfl hx hy
    exact congrArg (SumFam.mk _) (funext fun i => (hx i).trans (hy i).symm)
  refine gen _ _ ?_ ?_ (fun _ => rfl)
  · exact congrArg (fun y : ComposableArrows FinPtd.{0} 0 => (y.obj 0).card)
      (congrArg (fun φ => φ.app (op ⦋0⦌)
        (((cubesVertex c, s)) : ((cubeFamilies.{0} 1 : SSet.{0}) ⊗
          (cubeFamilies.{0} d : SSet.{0})) _⦋0⦌)) hproj)
  · change ∀ z, (((countMap B).app _ (intervalModules.app _ (cubesVertex c), s) :
      ComposableArrows (SumFam ℕ) 0).obj 0).mem z = 0
    rw [intervalModules_app_cubesVertex c]
    intro z
    have h0 : ∀ i, ModuleFamily.markedCount X i = 0 := fun i =>
      (congrArg Set.ncard (Set.eq_empty_of_forall_notMem fun _ h => h.1.elim)).trans
        (Set.ncard_empty _)
    exact mul_eq_zero_of_left (h0 _) _

/-- The action that makes `zeroAlgebra 1` the centre of `pointAlgebra`. -/
theorem intervalModules_countAction :
    IsCentre (cubeFamilies.proj.{0} 0) (SumFam.proj ℕ) pointAlgebra (countAction pointAlgebra) ∧
      (intervalModules ▷ (cubeFamilies.{0} 0 : SSet.{0})) ≫
        (homVertexEquiv _ _).symm (countAction pointAlgebra).1 =
          cubesProduct (Nat.add_comm 1 0) ≫
            (homVertexEquiv _ _).symm (zeroAlgebra 1).1 := by
  refine ⟨isCentre_countAction _ (isCoCartesianFibration_cubeFamilies.{0} 0).1, ?_⟩
  refine Eq.trans ?_ ((intervalModules_countMap pointAlgebra).trans ?_)
  · exact congrArg ((intervalModules ▷ _) ≫ ·)
      ((homVertexEquiv _ _).symm_apply_apply _)
  · exact congrArg (cubesProduct (Nat.add_comm 1 0) ≫ ·)
      ((homVertexEquiv _ _).symm_apply_apply _).symm

/-- Restricted to products of unions of intervals and of cubes the counting actions are the
algebras of zeros. -/
theorem countActionMaps_comp_pre_intervalModules :
    countActionMaps d ≫ (MonoidalClosed.pre
        (intervalModules ▷ (cubeFamilies.{0} d : SSet.{0}))).app _ =
      zeroHochschild d ≫ natAlgebrasIncl (d + 1) ≫
        (MonoidalClosed.pre (cubesProduct (Nat.add_comm 1 d))).app _ := by
  have hc : zeroHochschild d ≫ natAlgebrasIncl (d + 1) =
      SSet.const (zeroAlgebra (d + 1)).1 := by
    ext Δ t
    rfl
  rw [← Category.assoc, hc]
  refine MonoidalClosed.uncurry_injective ?_
  rw [MonoidalClosed.uncurry_pre_app, MonoidalClosed.uncurry_pre_app,
    show (zeroAlgebra (d + 1)).1 = homVertexEquiv _ _ (zeroMap (cubeFamilies.proj.{0} (d + 1)))
      from rfl, JoinFam.uncurry_const, whiskerRight_fst_assoc]
  refine NerveOver.hom_ext (SumFam.index ℕ) ?_ ?_
  · change _ ≫ SumFam.proj ℕ = _ ≫ SumFam.proj ℕ
    rw [Category.assoc, uncurry_countActionMaps_comp_proj, whiskerRight_fst_assoc,
      Category.assoc, Category.assoc,
      show zeroMap (cubeFamilies.proj.{0} (d + 1)) ≫ SumFam.proj ℕ = cubeFamilies.proj (d + 1)
        from rfl, cubesProduct_comp_proj,
      ← intervalModules_comp_moduleEnvelope]
    rfl
  · rintro ⟨z, t⟩
    refine (symm_app_apply (countActionMaps d) _ t).symm.trans ?_
    rw [countActionMaps_app]
    exact congrArg (fun φ => φ.app _ z)
      ((congrArg ((intervalModules ▷ _) ≫ ·)
        ((homVertexEquiv _ _).symm_apply_apply _)).trans (intervalModules_countMap t.1))

end FurtherTheory
