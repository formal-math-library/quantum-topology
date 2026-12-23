import Canon.Lemmas.MainEquivalence.MovingDivisors.Proofs.FittedChains

/-!
# Maps of the chains of pairs of bundles

Maps of pairs of bundles with roots are maps of their chains, in one way, over every map of the
operations that keeps the ends of the steps and sends points to points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.KeepsStep`: maps of operations that send one step to another.
* `SatakeTheory.MainEquivalence.exists_isFittedHom`: maps of pairs are maps of chains.
* `SatakeTheory.MainEquivalence.IsFittedHom.unique`, `SatakeTheory.MainEquivalence.IsFittedHom.comp`:
  they are unique, and composites of such maps are such maps.
-/

noncomputable section

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory AlgebraicGeometry Opposite
open ClassicalLanglands LanglandsStatement MainEquivalence LanglandsSpectral
open DerivedGeometry (ClassicalPrestack)
open DerivedGeometry.ClassicalPrestack
open SatakeTheory.HeckeKernel SatakeTheory.ModuleFibre LanglandsTheory.Hecke
open AlgebraicGeometry.SchemeTorsor (MapOver)

namespace SatakeTheory.MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  {H : Type u} [CommRing H] [HopfAlgebra k H] {L : StackLine (bunStack X (hopfGroup k H))}
  {S : CommAlgCat.{u} k} {U : Over (Spec (CommRingCat.of k))}
  {p : U ⟶ (algSpec (.of k)).obj (op S)} {v : U ⟶ X} {ι ι' ι'' : Type u} [Fintype ι] [Fintype ι']
  [Fintype ι''] {ρ ρ' ρ'' : ModuleOperation.{u + 1}} {l : ι → Fin ρ.tgt.size}
  {l' : ι' → Fin ρ'.tgt.size} {l'' : ι'' → Fin ρ''.tgt.size}

variable {h : IsStep l} {h' : IsStep l'} {h'' : IsStep l''} {y y' y'' : (rootedPairsOff L p v).obj}
  {x : Fin ρ.tgt.size → (testScheme y.fst.point.fst.algebra ⟶ X)}
  {x' : Fin ρ'.tgt.size → (testScheme y'.fst.point.fst.algebra ⟶ X)}
  {x'' : Fin ρ''.tgt.size → (testScheme y''.fst.point.fst.algebra ⟶ X)} (F : FittedChain h y x)
  (F' : FittedChain h' y' x') (F'' : FittedChain h'' y'' x'')

omit [IsAlgClosed k] in
theorem cut_lift_eq {w : ρ ⟶ ρ'} {c : GlobalCut ρ'} {d : GlobalCut ρ} (hc : c.lift w = d)
    {a : (curveFibre X (hopfGroup k H) ρ).obj} {b : (curveFibre X (hopfGroup k H) ρ').obj} :
    cutAt a d =
      (cutAt b c).lift (eqToHom (operation_eq a) ≫ w ≫ eqToHom (operation_eq b).symm) := by
  rw [cutAt, cutAt, lift_lift, Category.assoc, Category.assoc, eqToHom_trans, eqToHom_refl,
    Category.comp_id, ← lift_lift, hc]

omit [IsAlgClosed k] in
theorem node_lift_eq {w : ρ ⟶ ρ'} {c : GlobalNode ρ'} {d : GlobalNode ρ} (hc : c.lift w = d)
    {a : (curveFibre X (hopfGroup k H) ρ).obj} {b : (curveFibre X (hopfGroup k H) ρ').obj} :
    nodeAt a d =
      (nodeAt b c).lift (eqToHom (operation_eq a) ≫ w ≫ eqToHom (operation_eq b).symm) := by
  rw [nodeAt, nodeAt, ← GlobalNode.lift_comp, Category.assoc, Category.assoc, eqToHom_trans,
    eqToHom_refl, Category.comp_id, GlobalNode.lift_comp, hc]

/-- Maps of operations that send the ends of a step to those of another and points to points. -/
structure KeepsStep (l : ι → Fin ρ.tgt.size) (l' : ι' → Fin ρ'.tgt.size) (w : ρ ⟶ ρ') : Prop where
  start_lift : (GlobalCut.start ρ').lift w = GlobalCut.start ρ
  finish_lift : (finish ρ').lift w = finish ρ
  offNode_lift : (offNode l').lift w = offNode l

omit [Fintype ι] in
/-- The identity does. -/
theorem KeepsStep.id (l : ι → Fin ρ.tgt.size) : KeepsStep l l (𝟙 ρ) where
  start_lift := lift_id _
  finish_lift := lift_id _
  offNode_lift := GlobalNode.lift_id _

omit [Fintype ι] [Fintype ι'] [Fintype ι''] in
/-- Composites do. -/
theorem KeepsStep.comp {w : ρ ⟶ ρ'} {w' : ρ' ⟶ ρ''} (h : KeepsStep l l' w)
    (h' : KeepsStep l' l'' w') : KeepsStep l l'' (w ≫ w') where
  start_lift := by rw [← lift_lift, h'.start_lift, h.start_lift]
  finish_lift := by rw [← lift_lift, h'.finish_lift, h.finish_lift]
  offNode_lift := by rw [GlobalNode.lift_comp, h'.offNode_lift, h.offNode_lift]

omit [Fintype ι] [Fintype ι'] in
/-- Maps in which no colours act do if they send the points to the points. -/
theorem KeepsStep.of_range {w : ρ ⟶ ρ'} (h₀ : ∀ a, w.pre.act a = none)
    (h₁ : ∀ b, w.post.act b = none)
    (h : Set.range (fun i => ModuleOperation.labelMap w (l' i)) = Set.range l) :
    KeepsStep l l' w := by
  have e : ModuleOperation.inputsOver w ∅ = ∅ := by
    refine Set.eq_empty_of_forall_notMem fun a => ?_
    rintro ⟨-, ha | ⟨x, -, hx⟩⟩
    · rw [h₀] at ha
      exact nomatch ha
    · exact hx
  have e' : ModuleOperation.inputsOver w (ModuleOperation.actingInputs ρ') =
      ModuleOperation.actingInputs ρ := by
    refine Set.Subset.antisymm (fun a ha => ha.1) fun a ha => ⟨ha, Or.inr ?_⟩
    have ha' := ha.1
    rw [ModuleOperation.fac_hom w] at ha'
    rcases (HeckeActionOperad.isSome_compAct w.pre (ρ'.hom.comp w.post) a).1 ha' with
      hp | ⟨x, hx, hx'⟩
    · rw [h₀] at hp
      exact nomatch hp
    rcases (HeckeActionOperad.isSome_compAct ρ'.hom w.post x).1 hx' with hp | ⟨y, -, hy⟩
    · exact ⟨x, hx, hp, w.pre.points.hecke_of_meets hx ha.2⟩
    · rw [h₁] at hy
      exact nomatch hy
  exact ⟨Subtype.ext (GlobalNode.ext e (Set.image_empty _)),
    Subtype.ext (GlobalNode.ext e' (Set.image_empty _)),
    GlobalNode.ext e ((Set.range_comp _ _).symm.trans h)⟩

instance (y : (rootedPairsOff L p v).obj) : IsIso (toOffModified y) :=
  isIso_of_isIso_map (Z := bunStack X (hopfGroup k H)) (toOffModified y)
    (inferInstanceAs (IsIso ((partialBundles p (hopfGroup k H)).p.map (agreement y))))

/-- **Maps of pairs are maps of their chains**, over maps of operations that move the points. -/
theorem exists_isFittedHom [Mono (lift v p)] {w : ρ ⟶ ρ'} {μ : y ⟶ y'}
    (hk : KeepsStep l l' w)
    (hx : ∀ j, x' j = testHom (BunPoint.Hom.map μ.fst.point.fst) ≫ x (ModuleOperation.labelMap w j))
    (hw : ∃ o : graphsComplement (fun i => x (ModuleOperation.labelMap w (l' i))) ⟶
      familyPullback p (y.fst.point.snd.2 ≫ y.fst.point.iso.inv),
        o ≫ familyPullbackToCurve v _ = graphsComplementι _) :
    ∃ f, IsFittedHom F F' w μ f := by
  obtain ⟨o, ho⟩ := hw
  let a := (forgetCurveRoots L ρ).obj F.chain
  let b := (forgetCurveRoots L ρ').obj F'.chain
  let θ : a.1.operation ⟶ b.1.operation := eqToHom F.operation ≫ w ≫ eqToHom F'.operation.symm
  let l₂ : ι' → Fin a.1.operation.tgt.size := fun i =>
    ModuleOperation.labelMap θ (labelAt b (l' i))
  have hl (j) : ModuleOperation.labelMap θ (labelAt b j) =
      labelAt a (ModuleOperation.labelMap w j) := by
    have e : θ ≫ eqToHom (operation_eq b) = eqToHom (operation_eq a) ≫ w := by
      simp [θ]
    exact congrArg (fun f => ModuleOperation.labelMap f j) e
  have hM : nodeAt a (offNode l) = (nodeAt b (offNode l')).lift θ := node_lift_eq hk.offNode_lift
  have hr : (nodeAt a (offNode l)).punctured ⊆ Set.range l₂ := by
    rw [hM]
    rintro _ ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩
    exact ⟨i, rfl⟩
  obtain ⟨m₁, k₁, k₂, k₃⟩ := F.exists_relabelled (o := o) (ho := ho) (l' := l₂)
    (fun i => (congrArg a.1.points (hl (l' i))).trans (F.points_eq _)) rfl
    (cutAt_le_nodeAt a (start_le_offNode l)) (cutAt_le_nodeAt a h.finish_le_offNode) hr
  obtain ⟨m₂, n, k₄, k₅, k₆⟩ := exists_offModificationMap (o := o) (ho := ho) (o' := F'.part)
    (ho' := F'.part_comp) μ fun i => hx (l' i)
  have i₁ : IsIso m₁ :=
    isIso_of_isIso_map (Z := heckeStack X (hopfGroup k H) ι') m₁ (isIso_of_eqToHom_map k₁)
  have i₂ : IsIso F.first := isIso_of_isIso_map (Z := squareRootGerbe L) F.first
    (isIso_of_eqToHom_map ((congrArg BunPoint.Hom.map k₂).trans k₁))
  obtain ⟨m, hm⟩ : ∃ m, m₁ ≫ m = m₂ ≫ F'.point := ⟨inv m₁ ≫ m₂ ≫ F'.point,
    IsIso.hom_inv_id_assoc m₁ _⟩
  obtain ⟨u₀, hu₀⟩ : ∃ u₀, F.first ≫ u₀ = (rootOver L).map μ.fst ≫ F'.first :=
    ⟨inv F.first ≫ (rootOver L).map μ.fst ≫ F'.first, IsIso.hom_inv_id_assoc F.first _⟩
  have g₀ : (heckeSource X (hopfGroup k H) ι').map m₁ ≫ (heckeSource X (hopfGroup k H) ι').map m =
      (heckeSource X (hopfGroup k H) ι').map m₂ ≫
        (heckeSource X (hopfGroup k H) ι').map F'.point := by
    rw [← Functor.map_comp, hm, Functor.map_comp]
  have c₀ : F.first.point ≫ u₀.point = μ.fst.point.fst ≫ F'.first.point :=
    congrArg SquareRootPoint.Hom.point hu₀
  have d₀ : F.first.point ≫ (heckeSource X (hopfGroup k H) ι').map m =
      μ.fst.point.fst ≫ F'.first.point :=
    ((congrArg (· ≫ (heckeSource X (hopfGroup k H) ι').map m) k₂).trans g₀).trans
      (congrArg₂ (· ≫ ·) k₄ F'.first_point.symm)
  have i₃ : IsIso F.first.point := isIso_of_isIso_map (Z := bunStack X (hopfGroup k H))
    F.first.point (isIso_of_eqToHom_map ((congrArg BunPoint.Hom.map k₂).trans k₁))
  have e₀ : u₀.point = (heckeSource X (hopfGroup k H) ι').map m :=
    (cancel_epi F.first.point).1 (c₀.trans d₀.symm)
  have g₁ : (heckeModified X (hopfGroup k H) ι').map m₁ ≫
        (heckeModified X (hopfGroup k H) ι').map m =
      (heckeModified X (hopfGroup k H) ι').map m₂ ≫
        (heckeModified X (hopfGroup k H) ι').map F'.point := by
    rw [← Functor.map_comp, hm, Functor.map_comp]
  have i₄ : IsIso F.modified := isIso_of_isIso_map (Z := bunStack X (hopfGroup k H)) F.modified
    (isIso_of_eqToHom_map ((congrArg BunPoint.Hom.map k₃).trans k₁))
  have i₅ : IsIso F.second.point := by
    rw [F.second_point]
    infer_instance
  have i₆ : IsIso F.second := isIso_of_isIso_map (Z := squareRootGerbe L) F.second
    (inferInstanceAs (IsIso ((bunStack X (hopfGroup k H)).p.map F.second.point)))
  obtain ⟨u₁, hu₁⟩ : ∃ u₁, F.second ≫ u₁ = (rootOver L).map μ.snd ≫ F'.second :=
    ⟨inv F.second ≫ (rootOver L).map μ.snd ≫ F'.second, IsIso.hom_inv_id_assoc F.second _⟩
  have c₁ : F.second.point ≫ u₁.point = μ.snd.point.fst ≫ F'.second.point :=
    congrArg SquareRootPoint.Hom.point hu₁
  have d₁ : F.modified ≫ (heckeModified X (hopfGroup k H) ι').map m = n ≫ F'.modified :=
    ((congrArg (· ≫ (heckeModified X (hopfGroup k H) ι').map m) k₃).trans g₁).trans
      (congrArg₂ (· ≫ ·) k₅.symm F'.modified_eq.symm)
  have d₂ : F.second.point ≫ (heckeModified X (hopfGroup k H) ι').map m =
      μ.snd.point.fst ≫ F'.second.point := by
    rw [F.second_point, F'.second_point, Category.assoc, ← reassoc_of% k₆]
    exact congrArg (toOffModified y ≫ ·) d₁
  have e₁ : u₁.point = (heckeModified X (hopfGroup k H) ι').map m :=
    (cancel_epi F.second.point).1 (c₁.trans d₂.symm)
  have e : eqToHom F.algebra_eq ≫ HeckePoint.Hom.map m =
      BunPoint.Hom.map μ.fst.point.fst ≫ eqToHom F'.algebra_eq :=
    (congrArg (· ≫ HeckePoint.Hom.map m) k₁.symm).trans ((congrArg HeckePoint.Hom.map hm).trans
      (congrArg₂ (· ≫ ·) (congrArg BunPoint.Hom.map k₄) F'.map_point))
  have e' : testHom (eqToHom F'.algebra_eq) ≫ testHom (BunPoint.Hom.map μ.fst.point.fst) =
      testHom (HeckePoint.Hom.map m) ≫ testHom (eqToHom F.algebra_eq) :=
    (PuncturedDiscData.testHom_comp _ _).symm.trans ((congrArg testHom e.symm).trans
      (PuncturedDiscData.testHom_comp _ _))
  have hp (i) : b.1.points i = testHom (HeckePoint.Hom.map m) ≫
      a.1.points (ModuleOperation.labelMap θ i) := by
    obtain ⟨j, rfl⟩ := labelAt_surjective b i
    rw [hl]
    refine (F'.points_eq j).trans ((congrArg (_ ≫ ·) (hx j)).trans (Eq.trans ?_
      (congrArg (_ ≫ ·) (F.points_eq _)).symm))
    exact (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) e').trans (Category.assoc _ _ _))
  obtain ⟨f, hf, hf₀, hf₁⟩ := exists_rootedHom_of_pointHom (A := F.chain.1) (B := F'.chain.1)
    (h'.of_eq F'.operation) θ (start_lift_eqToHom F'.operation) (finish_lift_eqToHom F'.operation)
    (offNode_lift_eqToHom F'.operation) (cut_lift_eq hk.start_lift)
    (cut_lift_eq hk.finish_lift) hM m hp (fun _ => rfl)
    e₀ e₁
  exact ⟨f, hf, fun e => (congrArg (F.first ≫ ·) (hf₀ e)).trans hu₀,
    fun e => (congrArg (F.second ≫ ·) (hf₁ e)).trans hu₁⟩

omit [IsAlgClosed k] in
theorem FittedChain.isIso_first : IsIso F.first :=
  isIso_of_isIso_map (Z := squareRootGerbe L) F.first
    (isIso_of_eqToHom_map ((congrArg BunPoint.Hom.map F.first_point).trans F.map_point))

omit [IsAlgClosed k] in
theorem FittedChain.isIso_second : IsIso F.second := by
  have h₁ : IsIso F.modified := isIso_of_isIso_map (Z := bunStack X (hopfGroup k H)) F.modified
    (isIso_of_eqToHom_map ((congrArg BunPoint.Hom.map F.modified_eq).trans F.map_point))
  have h₂ : IsIso F.second.point := by
    rw [F.second_point]
    infer_instance
  exact isIso_of_isIso_map (Z := squareRootGerbe L) F.second
    (inferInstanceAs (IsIso ((bunStack X (hopfGroup k H)).p.map F.second.point)))

variable {F F' F''} {w : ρ ⟶ ρ'} {w' : ρ' ⟶ ρ''} {μ : y ⟶ y'} {μ' : y' ⟶ y''}
  {f g : F.chain.1 ⟶ F'.chain.1} {f' : F'.chain.1 ⟶ F''.chain.1}

/-- They are unique. -/
theorem IsFittedHom.unique (hf : IsFittedHom F F' w μ f) (hg : IsFittedHom F F' w μ g)
    (hk : KeepsStep l l' w) : f = g := by
  have i₁ := F.isIso_first
  have i₂ := F.isIso_second
  have k₀ := (cut_lift_eq hk.start_lift (a := (forgetCurveRoots L ρ).obj F.chain)
    (b := (forgetCurveRoots L ρ').obj F'.chain))
  have k₁ := (cut_lift_eq hk.finish_lift (a := (forgetCurveRoots L ρ).obj F.chain)
    (b := (forgetCurveRoots L ρ').obj F'.chain))
  refine rootedHom_ext (A := F.chain.1) (B := F'.chain.1) (h'.of_eq F'.operation)
    (hf.operation.trans hg.operation.symm) (start_lift_eqToHom F'.operation)
    (finish_lift_eqToHom F'.operation) (k₀.trans (congrArg (fun o => GlobalCut.lift o _)
      hf.operation.symm)) (k₀.trans (congrArg (fun o => GlobalCut.lift o _) hg.operation.symm))
    (k₁.trans (congrArg (fun o => GlobalCut.lift o _) hf.operation.symm))
    (k₁.trans (congrArg (fun o => GlobalCut.lift o _) hg.operation.symm))
    ((cancel_epi F.first).1 ((hf.first _).trans (hg.first _).symm))
    ((cancel_epi F.second).1 ((hf.second _).trans (hg.second _).symm))

omit [IsAlgClosed k] in
/-- Identities are such maps. -/
theorem IsFittedHom.id : IsFittedHom F F (𝟙 ρ) (𝟙 y) (𝟙 F.chain.1) where
  operation := by simp; rfl
  first _ := (Category.comp_id F.first).trans (Category.id_comp F.first).symm
  second _ := (Category.comp_id F.second).trans (Category.id_comp F.second).symm

omit [IsAlgClosed k] in
/-- Composites are such maps. -/
theorem IsFittedHom.comp (hf : IsFittedHom F F' w μ f) (hf' : IsFittedHom F' F'' w' μ' f')
    (hk : KeepsStep l l' w) (hk' : KeepsStep l' l'' w') :
    IsFittedHom F F'' (w ≫ w') (μ ≫ μ') (f ≫ f') where
  operation := by
    refine (congrArg₂ (· ≫ ·) hf.operation hf'.operation).trans ?_
    simp
  first e := by
    have k₁ := (cut_lift_eq hk.start_lift (a := (forgetCurveRoots L ρ).obj F.chain)
      (b := (forgetCurveRoots L ρ').obj F'.chain)).trans
        (congrArg (fun o => GlobalCut.lift o _) hf.operation.symm)
    have k₂ := (cut_lift_eq hk'.start_lift (a := (forgetCurveRoots L ρ').obj F'.chain)
      (b := (forgetCurveRoots L ρ'').obj F''.chain)).trans
        (congrArg (fun o => GlobalCut.lift o _) hf'.operation.symm)
    refine (congrArg (F.first ≫ ·) (RootedGlobalChain.Hom.comp_root f f' e k₁ k₂)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf.first k₁)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hf'.first k₂)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F''.first)
      ((rootOver L).map_comp μ.fst μ'.fst).symm)
  second e := by
    have k₁ := (cut_lift_eq hk.finish_lift (a := (forgetCurveRoots L ρ).obj F.chain)
      (b := (forgetCurveRoots L ρ').obj F'.chain)).trans
        (congrArg (fun o => GlobalCut.lift o _) hf.operation.symm)
    have k₂ := (cut_lift_eq hk'.finish_lift (a := (forgetCurveRoots L ρ').obj F'.chain)
      (b := (forgetCurveRoots L ρ'').obj F''.chain)).trans
        (congrArg (fun o => GlobalCut.lift o _) hf'.operation.symm)
    refine (congrArg (F.second ≫ ·) (RootedGlobalChain.Hom.comp_root f f' e k₁ k₂)).trans ?_
    refine (Category.assoc _ _ _).symm.trans ((congrArg (· ≫ _) (hf.second k₁)).trans ?_)
    refine (Category.assoc _ _ _).trans ((congrArg (_ ≫ ·) (hf'.second k₂)).trans ?_)
    exact (Category.assoc _ _ _).symm.trans (congrArg (· ≫ F''.second)
      ((rootOver L).map_comp μ.snd μ'.snd).symm)

omit [IsAlgClosed k] in
/-- The map of algebras is that of the pairs. -/
theorem IsFittedHom.map_eq (hf : IsFittedHom F F' w μ f)
    (hk : KeepsStep l l' w) :
    eqToHom F.algebra_eq ≫ GlobalChain.Hom.map (RootedGlobalChain.Hom.chain f) =
      BunPoint.Hom.map μ.fst.point.fst ≫ eqToHom F'.algebra_eq := by
  have k₁ := (cut_lift_eq hk.start_lift (a := (forgetCurveRoots L ρ).obj F.chain)
    (b := (forgetCurveRoots L ρ').obj F'.chain)).trans
      (congrArg (fun o => GlobalCut.lift o _) hf.operation.symm)
  have k₂ := congrArg (fun m => BunPoint.Hom.map (SquareRootPoint.Hom.point m)) (hf.first k₁)
  have k₃ : BunPoint.Hom.map F.first.point = eqToHom F.algebra_eq :=
    (congrArg BunPoint.Hom.map F.first_point).trans F.map_point
  have k₄ : BunPoint.Hom.map F'.first.point = eqToHom F'.algebra_eq :=
    (congrArg BunPoint.Hom.map F'.first_point).trans F'.map_point
  have k₅ := congrArg BunPoint.Hom.map (RootedGlobalChain.Hom.root_point f k₁)
  exact (congrArg₂ (· ≫ ·) k₃.symm k₅.symm).trans (k₂.trans (congrArg (_ ≫ ·) k₄))

end SatakeTheory.MainEquivalence

end
