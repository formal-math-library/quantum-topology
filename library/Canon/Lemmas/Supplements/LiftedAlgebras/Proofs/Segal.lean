import Canon.Lemmas.HigherCat.Proofs.MoritaGammaMonoidal
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.Restrictions
import Canon.Lemmas.Supplements.LiftedAlgebras.Proofs.SegalOver
import Canon.Lemmas.Supplements.PresentableMorita.Proofs.LastDirection
import Canon.Published2.SegalGamma.MonoidalUple

/-!
# Lifted algebras form a symmetric monoidal uple Segal space

Lifted algebras, bimodules and so on form a symmetric monoidal uple Segal space, and the map that
forgets the points is a Kan fibration.  It is an equivalence where an algebra direction is constant.

## Main results

* `Supplements.IsMonoidalFibration.isNUpleSegal_liftedAlgebras`
* `Supplements.IsMonoidalFibration.isWeakEquivalence_segal_liftedAlgebras`
* `Supplements.IsMonoidalFibration.fibration_forget`
* `Supplements.IsMonoidalFibration.isWeakEquivalence_forget`
-/

universe u

open CategoryTheory Simplicial MonoidalCategory CartesianMonoidalCategory Opposite Limits
open HigherCat HigherCat.Bridge InfinityCat HomotopicalAlgebra SSet.modelCategoryQuillen

noncomputable section

namespace Supplements

/-- In the direction of the maps of algebras the uple space of algebras with a property is the
classifying diagram of the infinity-category of these algebras. -/
theorem nonempty_slice_predUple_last_iso {n : ℕ} {C : SSet.{u}} {p : C ⟶ NDelta.{u} n}
    {P : ∀ I : Fin n → SimplexCategory, (NDelta.over.{u} I ⟶ C) → Prop} (hP : PredStable p P)
    (K : Fin (n + 1) → SimplexCategory) :
    Nonempty ((predUple hP).slice (Fin.last n) K ≅
      classifyingDiagram (predAlg p P ((initFunctor n).obj K) : SSet.{u})) :=
  nonempty_slice_last_iso (predUpleIncl hP) (predAlg p P) (fun K => ⟨mono_predIncl p P K, rfl⟩) K

/-- A line in a direction of the shapes. -/
theorem sliceFunctor_castSucc_comp_init {n : ℕ} (i : Fin n) (K : Fin (n + 1) → SimplexCategory) :
    HigherCat.sliceFunctor i.castSucc K ⋙ initFunctor n =
      HigherCat.sliceFunctor i ((initFunctor n).obj K) := Functor.pi_ext _ _ fun t => by
  by_cases ht : t = i
  · subst ht
    exact (sliceFunctor_comp_eval_self t.castSucc K).trans (sliceFunctor_comp_eval_self t _).symm
  · exact (sliceFunctor_comp_eval_of_ne (fun h => ht (Fin.castSucc_injective n h)) K).trans
      (sliceFunctor_comp_eval_of_ne ht ((initFunctor n).obj K)).symm

/-- The maps of a constant diagram are isomorphisms. -/
theorem isIso_map_of_eq_const {C D : Type*} [Category* C] [Category* D] {G : C ⥤ D} {X : D}
    (hG : G = (Functor.const C).obj X) {a b : C} (f : a ⟶ b) : IsIso (G.map f) := by
  subst hG
  exact inferInstanceAs (IsIso (𝟙 X))

/-- The parts of an interval divide the cells of the shapes of a line. -/
theorem exists_partition_of_eq {n : ℕ} (k : SegalGamma) (i : Fin n) (K : Fin n → SimplexCategory)
    (p q : ℕ) {G : SimplexCategory ⥤ (Fin n → SimplexCategory)}
    (hG : G = HigherCat.sliceFunctor i K) :
    (∀ j, DeltaN.IsInert ((DeltaN.lift.{u} n).map (G.map (intervalPart p q j)))) ∧
      IsInertPartition fun j => cellsMap.{u} (𝟙 k) (G.map (intervalPart p q j)) := by
  subst hG
  exact ⟨isInert_intervalPart i K p q, isInertPartition_intervalPart k i K p q⟩

namespace IsMonoidalFibration

variable {V W : SSet.{u}} {q : V ⟶ NFin.{u}} {w : W ⟶ V} (h : IsMonoidalFibration q w) {n : ℕ}
  (hn : 1 ≤ n)

/-- Chains of lifted algebras are chains of composite algebras with lifts of the parts of the shape.
-/
theorem isHomotopyPullback_forget (k : SegalGamma) {r : ℕ} {K : Fin (n + 1) → SimplexCategory}
    {K' : Fin r → Fin (n + 1) → SimplexCategory} (g : ∀ i, K' i ⟶ K)
    (hl : ∀ i, IsIso (g i (Fin.last n)))
    (hg : ∀ i, DeltaN.IsInert ((DeltaN.lift.{u} n).map ((initFunctor n).map (g i))))
    (hfg : IsInertPartition fun i => cellsMap.{u} (𝟙 k) ((initFunctor n).map (g i))) :
    IsHomotopyPullback (Pi.lift fun i => ((h.liftedAlgebras hn).obj k).map (g i).op)
      (((h.forget hn).app k).app (op K))
      (Limits.Pi.map fun i => ((h.forget hn).app k).app (op (K' i)))
      (Pi.lift fun i => ((h.algebras hn).obj k).map (g i).op) := by
  have (i : Fin r) := h.quasicategory_lifted k ((initFunctor n).obj (K' i))
  have (i : Fin r) := h.quasicategory_composite k ((initFunctor n).obj (K' i))
  have (i : Fin r) : IsIso (SSet.stdSimplex.{u}.map (g i (Fin.last n))) :=
    have := hl i
    Functor.map_isIso SSet.stdSimplex.{u} _
  exact (isCartesianSquare_restrAlg h hn (fun i => (initFunctor n).map (g i)) hg
    hfg).isHomotopyPullback_piLift fun i => SSet.stdSimplex.{u}.map (g i (Fin.last n))

/-- The spaces of chains of lifted algebras are Kan complexes. -/
theorem kanComplex_liftedAlgebras (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((h.liftedAlgebras hn).obj k).obj K) :=
  have := innerFibration_deltaPower_proj (n := n) h.total k
  kanComplex_predUple_obj (h.predStable_isLifted hn k) K

/-- The spaces of chains of composite algebras are Kan complexes. -/
theorem kanComplex_algebras (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    SSet.KanComplex (((h.algebras hn).obj k).obj K) :=
  have := innerFibration_deltaPower_proj (n := n) h.base k
  kanComplex_predUple_obj ((exists_predStable_deltaPower h.base hn h.good).1 k) K

/-- Where an algebra direction is constant there are no points to choose. -/
theorem isWeakEquivalence_forget (k : SegalGamma) (K : Fin (n + 1) → SimplexCategory) (i : Fin n)
    (hi : K i.castSucc = ⦋0⦌) : IsWeakEquivalence (((h.forget hn).app k).app (op K)) := by
  have hr : IsInertPartition fun j : Fin 0 => cellsMap.{u} (𝟙 k)
      ((initFunctor n).map (j.elim0 : K ⟶ K)) := by
    refine ⟨fun j => j.elim0, fun j => ?_⟩
    have hc : DeltaN.numCells ((initFunctor n).obj K) = 0 :=
      Finset.prod_eq_zero (Finset.mem_univ i) (congrArg SimplexCategory.len hi)
    have hj : (j : ℕ) < (FinPtd.ofGamma.{u}.obj k).card * DeltaN.numCells ((initFunctor n).obj K) :=
      j.2
    rw [hc, mul_zero] at hj
    exact absurd hj (Nat.not_lt_zero _)
  have := h.kanComplex_liftedAlgebras hn k (op K)
  have := h.kanComplex_algebras hn k (op K)
  exact ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
    (isWeakEquivalence_pi_map fun j : Fin 0 => j.elim0)).1 ((isHomotopyPullback_flip_iff _ _ _ _).1
      (h.isHomotopyPullback_forget hn k (fun j : Fin 0 => (j.elim0 : K ⟶ K))
        (fun j => j.elim0) (fun j => j.elim0) hr))).2

/-- Composite algebras in the sense of the library. -/
theorem isAlgGamma_algebras : IsAlgGamma q n (h.algebras hn) :=
  isAlgGamma_predFamily q (exists_predStable_deltaPower h.base hn h.good).1
    (exists_predStable_deltaPower h.base hn h.good).2

/-- Composite algebras form a symmetric monoidal uple Segal space. -/
theorem isSymmetricMonoidalUple_algebras :
    Published2.SegalGamma.IsSymmetricMonoidalUple (h.algebras hn) := by
  have hpq : IsDeltaOfSymmetric q (pullback.snd q (NDelta.cut.{u} n)) :=
    ⟨_, IsPullback.of_hasPullback _ _⟩
  have := hpq.innerFibration h.base
  obtain ⟨Y, hY, hs, hp, -⟩ := Bridge.exists_isAlgGamma_of_comparison h.base
    (Rectification.isCategoricalEquivalence_gammaToRelative h.base.isCoCartesianFibration n) hpq
    (fun _ D r hr => h.good D r (hpq.of_isUnderlyingMonoidal hr)) hn
  obtain ⟨e⟩ := hY.exists_natIso (h.isAlgGamma_algebras hn)
  refine ⟨fun k => (hs k).of_iso (e.app k), fun m K => ?_⟩
  have he : (Pi.lift fun β : Fin m => ((h.algebras hn).map (SegalGamma.segalMorphism m β)).app K) =
      (e.inv.app (m : SegalGamma)).app K ≫
        (Pi.lift fun β : Fin m => (Y.map (SegalGamma.segalMorphism m β)).app K) ≫
          Limits.Pi.map fun _ => (e.hom.app (1 : ℕ)).app K := Pi.hom_ext _ _ fun β => by
    rw [Category.assoc, Category.assoc, Limits.Pi.map_π, Pi.lift_π_assoc, Pi.lift_π,
      ← NatTrans.comp_app, ← NatTrans.comp_app, e.hom.naturality, e.inv_hom_id_app_assoc]
  rw [he]
  exact (isWeakEquivalence_of_isIso _).comp ((hp m K).comp (isWeakEquivalence_of_isIso _))

/-- **Lifted algebras form an uple Segal space.** -/
theorem isNUpleSegal_liftedAlgebras (k : SegalGamma) :
    IsNUpleSegal ((h.liftedAlgebras hn).obj k) := by
  have hY := (h.isSymmetricMonoidalUple_algebras hn).1 k
  intro i K
  refine Fin.lastCases ?_ (fun i => ?_) i
  · have := h.quasicategory_lifted k ((initFunctor n).obj K)
    exact (nonempty_slice_predUple_last_iso (h.predStable_isLifted hn k) K).elim fun e =>
      (isSegalSpace_classifyingDiagram (h.lifted k ((initFunctor n).obj K))).of_iso e.symm
  refine isSegalSpace_of_isHomotopyPullback_parts (Functor.whiskerLeft
    (HigherCat.sliceFunctor i.castSucc K).op ((h.forget hn).app k))
    (fun m => h.kanComplex_liftedAlgebras hn k _) (hY i.castSucc K)
    (h.isWeakEquivalence_forget hn k _ i ?_) fun p q => ?_
  · exact Functor.congr_obj (sliceFunctor_comp_eval_self i.castSucc K) ⦋0⦌
  · obtain ⟨hg, hfg⟩ := exists_partition_of_eq k i _ p q (sliceFunctor_castSucc_comp_init i K)
    exact h.isHomotopyPullback_forget hn k
      (fun j => (HigherCat.sliceFunctor i.castSucc K).map (intervalPart p q j))
      (fun j => isIso_map_of_eq_const (sliceFunctor_comp_eval_of_ne (Fin.castSucc_lt_last i).ne' K)
        (intervalPart p q j)) hg hfg

/-- **The lifted algebras of a tuple are the tuples of lifted algebras.** -/
theorem isWeakEquivalence_segal_liftedAlgebras (m : ℕ)
    (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) : IsWeakEquivalence (Pi.lift fun β : Fin m =>
      ((h.liftedAlgebras hn).map (SegalGamma.segalMorphism m β)).app K) := by
  let I := (initFunctor n).obj K.unop
  have := h.quasicategory_lifted (1 : ℕ) I
  have := h.quasicategory_composite (1 : ℕ) I
  have sq := (isCartesianSquare_gammaAlg h hn (SegalGamma.segalMorphism m)
    (isInertPartition_segalMorphism m I)).isHomotopyPullback_piLift
      (K := SSet.stdSimplex.{u}.obj (K.unop (Fin.last n))) fun _ => 𝟙 _
  simp only [MonoidalClosed.pre_id, NatTrans.id_app, Category.comp_id] at sq
  exact ((isHomotopyPullback_iff_of_isWeakEquivalence_right _ _ _
    ((h.isSymmetricMonoidalUple_algebras hn).2 m K)).1 sq).2

/-- Forgetting points is a Kan fibration for each shape. -/
theorem fibration_forgetAlg (k : SegalGamma) (I : Fin n → SimplexCategory) (A : SSet.{u}) :
    Fibration (coreMap ((ihom A).map (h.forgetAlg k I))) := by
  let v := identityPlace.{u} k I
  have := h.quasicategory_base
  have := h.quasicategory_composite k I
  have hs := (isIsofibration_of_isCoCartesianFibration h.fibration).of_isPullback
    (IsPullback.of_hasPullback w (pointAt v : composite q k I ⟶ V))
  have := hs.1
  rw [← pullback.lift_snd (f := w) (pointAt v) (h.forgetAlg k I)
    (h.forgetAlg_comp_pointAt k I v).symm, Functor.map_comp, coreMap_comp,
    SSet.modelCategoryQuillen.fibration_iff]
  refine J.rlp.comp_mem _ _ (fun _ _ i hi => ?_) ((SSet.modelCategoryQuillen.fibration_iff _).1
    (fibration_coreMap_ihom_map_of_isIsofibration hs A))
  exact rlp_coreMap _ (Canon.rlp_monomorphisms_ihom_map
    (h.rlp_lift_pointAt k I (isStronglyInitial_identityPlace k I)) A) i (J_le_monomorphisms _ hi)

/-- Forgetting points is a Kan fibration. -/
theorem fibration_forget (k : SegalGamma) (K : (Fin (n + 1) → SimplexCategory)ᵒᵖ) :
    Fibration (((h.forget hn).app k).app K) :=
  h.fibration_forgetAlg k _ _

end IsMonoidalFibration

end Supplements

end
