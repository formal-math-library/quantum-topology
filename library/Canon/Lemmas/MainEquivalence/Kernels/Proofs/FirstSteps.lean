import Canon.Lemmas.MainEquivalence.Kernels.Proofs.KernelPoles
import Canon.Lemmas.MainEquivalence.Kernels.Proofs.PairChains
import Canon.Lemmas.MainEquivalence.Parabolic.Proofs.ChainPoles

/-!
# The poles of the first of two steps

The first two bundles of a chain by which two colours act in turn are those of a chain by which the
first colour acts.  So where the kernel of the first colour does not vanish, the first bundle is a
modification of the second one with the poles of this kernel.

## Main definitions and results

* `MainEquivalence.cutModification`: one bundle of a chain as a modification of another one.
* `MainEquivalence.hasPolesLE_cutModification_iff`: its poles do not change along maps of chains.
* `MainEquivalence.HasKernelPoles.exists_firstStep`: the poles of the first step.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsTheory LanglandsTheory.Hecke
  LanglandsSpectral LanglandsStatement LanglandsStatement.HeckeActionOperad ModuleOperation
  SatakeTheory.CoarseFunctor SatakeTheory.HeckeKernel SatakeTheory.MainEquivalence SatakeTheory.ModuleFibre
open DerivedGeometry.Prestack (SheafClasses)

namespace MainEquivalence

section Labels

variable {k : Type u} [Field k] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {G : Over (Spec (CommRingCat.of k))} [GrpObj G]

instance isIso_map_id (A : GlobalChain.{u, u + 1} X G) : IsIso (GlobalChain.Hom.id A).map :=
  inferInstanceAs (IsIso (𝟙 A.algebra))

variable {σ : ModuleOperation.{u + 1}} (M : GlobalNode σ) (v : (curveFibre X G σ).obj)

/-- Points of a chain at a node have different labels. -/
theorem stepLabel_injective : Function.Injective (stepLabel M v) := by
  obtain ⟨v, rfl⟩ := v
  exact fun i j h => ULift.ext _ _ (Subtype.ext h)

/-- They are the labels of the node. -/
theorem range_stepLabel : Set.range (stepLabel M v) = M.punctured := by
  refine Set.Subset.antisymm (Set.range_subset_iff.2 (stepLabel_mem M v)) fun j hj => ?_
  obtain ⟨v, rfl⟩ := v
  exact ⟨⟨⟨j, congrArg GlobalNode.punctured (GlobalNode.lift_id M) ▸ hj⟩⟩, rfl⟩

end Labels

variable {k H I : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H] [Fintype I]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Cuts

variable {A B : GlobalChain.{u, u + 1} X (hopfGroup k H)} {d c : GlobalCut A.operation}
  {N : GlobalNode A.operation} {l : I → Fin A.operation.tgt.size}

/-- **One bundle of a chain as a modification of another one**, off some labels. -/
def cutModification (hd : d.1 ≤ N) (hc : c.1 ≤ N) (hl : N.punctured ⊆ Set.range l) :
    Modification A.algebra (fun i ↦ A.points (l i)) (A.cutBundle c.1 c.2).torsor :=
  bottomModification (GlobalChain.Hom.id A) (GlobalChain.Hom.id A) d c N (hc.trans N.lift_id.ge)
    (hd.trans N.lift_id.ge) (𝟙 A.algebra) (Category.id_comp _) (fun i ↦ A.points (l i))
    fun i hi => by
      obtain ⟨j, rfl⟩ := hl hi
      have h : inv (GlobalChain.Hom.id A).map = 𝟙 A.algebra :=
        IsIso.inv_eq_of_hom_inv_id (Category.id_comp _)
      exact ⟨j, h ▸ congrArg (· ≫ _) (algHomEquivSpec_eq_testHom _).symm⟩

/-- The poles do not change along maps of chains over isomorphisms of algebras. -/
theorem hasPolesLE_cutModification_iff {hd : d.1 ≤ N} {hc : c.1 ≤ N}
    {hl : N.punctured ⊆ Set.range l} (φ : GlobalChain.Hom A B) [IsIso φ.map]
    {d' c' : GlobalCut B.operation} {N' : GlobalNode B.operation}
    {l' : I → Fin B.operation.tgt.size} {hd' : d'.1 ≤ N'} {hc' : c'.1 ≤ N'}
    {hl' : N'.punctured ⊆ Set.range l'} (hdd : d.1 ≤ d'.1.lift φ.operation)
    (hcc : c.1 ≤ c'.1.lift φ.operation) (hN : N ≤ N'.lift φ.operation)
    (h : ∀ i, l i = labelMap φ.operation (l' i)) {m : ℕ} {C : Fin m → Fin m → H}
    (hC : FDComod.IsComatrix (k := k) C) {a : I → ℤ} :
    HasPolesLE a C (cutModification hd hc hl).off ↔
      HasPolesLE a C (cutModification hd' hc' hl').off :=
  have e : φ.comp (GlobalChain.Hom.id B) = (GlobalChain.Hom.id A).comp φ :=
    (Category.comp_id (show A ⟶ B from φ)).trans (Category.id_comp (show A ⟶ B from φ)).symm
  hasPolesLE_bottomModification_iff φ φ φ hdd hcc hN e e
    (fun i => (φ.points_eq (l' i)).trans (by rw [h])) hC

end Cuts

section Operations

variable {L : StackLine (bunStack X (hopfGroup k H))} {ρ σ : ModuleOperation.{u + 1}}

/-- The same for a chain over an operation. -/
abbrev cutModificationAt (a : (curveFibre X (hopfGroup k H) ρ).obj) {D E : GlobalCut ρ}
    {N : GlobalNode ρ} {l : I → Fin ρ.tgt.size} (hD : D.1 ≤ N) (hE : E.1 ≤ N)
    (hl : N.punctured ⊆ Set.range l) : Modification a.1.algebra
      (fun i ↦ a.1.points (labelAt a (l i))) (a.1.cutBundle (cutAt a E).1 (cutAt a E).2).torsor :=
  cutModification (cutAt_le_nodeAt a hD) (cutAt_le_nodeAt a hE) (nodeAt_punctured_subset a hl)

variable {m : ℕ} {C : Fin m → Fin m → H} (hC : FDComod.IsComatrix (k := k) C) {p : I → ℤ}
  {D E : GlobalCut ρ} {N : GlobalNode ρ} {l : I → Fin ρ.tgt.size} {hD : D.1 ≤ N} {hE : E.1 ≤ N}
  {hl : N.punctured ⊆ Set.range l}

include hC

/-- The poles do not change along maps of chains over an operation. -/
theorem hasPolesLE_cutModificationAt_iff {a b : (curveFibre X (hopfGroup k H) ρ).obj} (φ : a ⟶ b)
    [IsIso (GlobalChain.Hom.map φ.1)] : HasPolesLE p C (cutModificationAt a hD hE hl).off ↔
      HasPolesLE p C (cutModificationAt b hD hE hl).off :=
  hasPolesLE_cutModification_iff φ.1 (congrArg Subtype.val (cutAt_lift φ D)).le
    (congrArg Subtype.val (cutAt_lift φ E)).le (nodeAt_lift φ N).le (fun i => labelAt_eq φ (l i))
    hC

/-- The poles do not change along maps of operations. -/
theorem hasPolesLE_transport_iff {o : ρ ⟶ σ} {D' E' : GlobalCut σ} {N' : GlobalNode σ}
    {l' : I → Fin σ.tgt.size} {hD' : D'.1 ≤ N'} {hE' : E'.1 ≤ N'}
    {hl' : N'.punctured ⊆ Set.range l'} (hDD : D = D'.lift o) (hEE : E = E'.lift o)
    (hNN : N = N'.lift o) (hll : ∀ i, l i = labelMap o (l' i)) (a : (rootedCurveFibre L ρ).obj) :
    HasPolesLE p C (cutModificationAt ((forgetCurveRoots L ρ).obj a) hD hE hl).off ↔
      HasPolesLE p C (cutModificationAt ((forgetCurveRoots L σ).obj
        ((rootedCurveTransport L o).obj a)) hD' hE' hl').off := by
  have : IsIso (toTransport L o a).chain.map :=
    isIso_of_eqToHom_map (map_algebra_transportHom L o a)
  exact hasPolesLE_cutModification_iff (toTransport L o a).chain
    (congrArg Subtype.val (cutAt_toTransport L hDD a)).le
    (congrArg Subtype.val (cutAt_toTransport L hEE a)).le
    ((congrArg (nodeAt _) hNN).trans (nodeAt_toTransport L N' a)).le
    (fun i => (congrArg (labelAt _) (hll i)).trans (labelAt_labelMap L o a (l' i))) hC

/-- The poles of one step do not change along maps of operations. -/
theorem hasPolesLE_step_iff {o : ρ ⟶ σ} {l' : I → Fin σ.tgt.size} (h : IsStep l) (h' : IsStep l')
    (hs : GlobalCut.start ρ = (GlobalCut.start σ).lift o) (hf : finish ρ = (finish σ).lift o)
    (hl : ∀ i, l i = labelMap o (l' i)) (a : (rootedCurveFibre L ρ).obj) :
    HasPolesLE p C (cutModificationAt ((forgetCurveRoots L ρ).obj a) (start_le_offNode l)
        h.finish_le_offNode subset_rfl).off ↔
      HasPolesLE p C (cutModificationAt ((forgetCurveRoots L σ).obj
        ((rootedCurveTransport L o).obj a)) (start_le_offNode l') h'.finish_le_offNode
          subset_rfl).off :=
  hasPolesLE_transport_iff hC hs hf (offNode_eq_lift hs hl) hl a

/-- The first bundle of a chain, as a modification of that at the start of a part. -/
theorem hasPolesLE_stepModification_iff {o : ρ ⟶ σ} {M : GlobalNode σ} (hM : M.inputs = ∅)
    (hM' : (GlobalCut.start ρ).1 ≤ M.lift o) (a : (curveFibre X (hopfGroup k H) ρ).obj)
    {p : StepLabel M ((curveTransport X (hopfGroup k H) o).obj a) → ℤ}
    {l : StepLabel M ((curveTransport X (hopfGroup k H) o).obj a) → Fin ρ.tgt.size}
    (hl : ∀ i, l i = labelMap o (stepLabel M _ i)) (hEE : E = (GlobalCut.start σ).lift o)
    (hE : E.1 ≤ offNode l) :
    HasPolesLE p C (stepModification hM hM' (show (sliceTotal (curveTransport X (hopfGroup k H) o)
        ((curveTransport X (hopfGroup k H) o).obj a)).obj from ⟨a, 𝟙 _⟩)).off ↔
      HasPolesLE p C (cutModificationAt a (start_le_offNode l) hE subset_rfl).off := by
  subst hEE
  let y : (sliceTotal (curveTransport X (hopfGroup k H) o)
    ((curveTransport X (hopfGroup k H) o).obj a)).obj := ⟨a, 𝟙 _⟩
  have ho : GlobalChain.Hom.operation (stepSource y) = eqToHom (operation_eq a) ≫ o ≫
      eqToHom (operation_eq ((curveTransport X (hopfGroup k H) o).obj a)).symm :=
    congrArg Prod.fst (map_transportHom (curveBase X (hopfGroup k H)) curveBase_exists_lift o a)
  have := isIso_stepSource_map y
  have hN : offNode l ≤ M.lift o := by
    refine ⟨?_, hM'.2⟩
    rintro _ ⟨i, rfl⟩
    exact ⟨_, (range_stepLabel M _).le ⟨i, rfl⟩, (hl i).symm⟩
  have h₁ : (GlobalChain.Hom.id a.1).comp (stepSource y) =
      (GlobalChain.Hom.id a.1).comp (stepSource y) := rfl
  have h₂ : (stepSource y).comp (stepTarget y).1 =
      (GlobalChain.Hom.id a.1).comp (stepSource y) :=
    (Category.comp_id (show a.1 ⟶ _ from stepSource y)).trans (Category.id_comp _).symm
  refine (hasPolesLE_bottomModification_iff (GlobalChain.Hom.id a.1) (stepSource y) (stepSource y)
    (GlobalNode.lift_id _).ge (congrArg Subtype.val (cutAt_transportHom o (.start σ) a)).le
    ((GlobalNode.lift_monotone _ hN).trans (nodeAt_transportHom o a M).le) h₁ h₂ (fun i => ?_)
    hC).symm
  have h₃ : labelAt a (l i) = labelMap (GlobalChain.Hom.operation (stepSource y)) i.down.1 := by
    rw [ho, hl]
    rfl
  exact ((stepSource y).points_eq i.down.1).trans (congrArg (fun j => _ ≫ a.1.points j) h₃.symm)

end Operations

/-- The second of two colours starts where the first one ends. -/
theorem start_lift_secondOfPair {n r t s : ℕ} (q : Fin (n + r + 1 + 1) → Fin (t + 1))
    (hq : Function.Surjective q) (e : Fin (t + 1) → Fin s) :
    (GlobalCut.start _).lift (secondOfPair.{u} q hq e) =
      (finish _).lift (keptOfPair.{u} q hq e) := by
  refine Subtype.ext (GlobalNode.ext (Set.ext fun a => and_congr_right fun ha => ⟨fun h => ?_,
    fun h => ?_⟩) ((Set.image_empty _).trans (Set.image_empty _).symm))
  · exact Or.inr ⟨a, rfl, h.resolve_right fun ⟨_, _, h⟩ => h, ha.2⟩
  · obtain h | ⟨b, hb, h⟩ := h
    · exact nomatch h
    · obtain rfl := Option.some_injective _ hb
      exact Or.inl h.1

variable [CharZero k] {L : StackLine (bunStack X (hopfGroup k H))} {n r t s : ℕ}
  {q : Fin (n + r + 1 + 1) → Fin (t + 1)} {hq : Function.Surjective q} {e : Fin (t + 1) → Fin s}

/-- **The poles of the first step** by which two colours act in turn. -/
theorem HasKernelPoles.exists_firstStep {p : Fin s → ℤ} {m : ℕ} {c : Fin m → Fin m → H}
    (hc : FDComod.IsComatrix (k := k) c)
    {f : SheafClasses (labelsActionFibre L (e ∘ q ∘ leftLabel n r)).deRham}
    (h : HasKernelPoles p c f) {z : (pairFibre L q hq e).obj}
    (hz : IsField ((pairFibre L q hq e).p.obj z))
    (hf : ¬ VanishesAt f ((firstOfPair L q hq e).obj z)) :
    let a := (forgetCurveRoots L _).obj z
    ∃ (I : Type u) (_ : Fintype I) (l : I → Fin s), Function.Injective l ∧
      Set.range l = Set.range (e ∘ q ∘ leftLabel n r) ∧ ∃ h₁ h₂ hN, HasPolesLE (fun i ↦ p (l i)) c
        (bottomModification (GlobalChain.Hom.id a.1) (GlobalChain.Hom.id a.1)
          (cutAt a (GlobalCut.start _)) (cutAt a ((GlobalCut.start _).lift (secondOfPair q hq e)))
          (nodeAt a (offNode l)) h₁ h₂ (𝟙 a.1.algebra) (Category.id_comp _)
          (fun i ↦ a.1.points (labelAt a (l i))) hN).off := by
  let l₀ := e ∘ q ∘ leftLabel n r
  let ρ := mapOperation (colourAction.{u + 1} n l₀)
  let Y := (firstOfPair L q hq e).obj z
  let v := (curveTransport X (hopfGroup k H) (toLastPart ρ)).obj ((forgetCurveRoots L _).obj Y)
  let l := stepLabel (reachedNode ρ) v
  have hl : Set.range l = Set.range l₀ :=
    Set.Subset.antisymm (Set.range_subset_iff.2 (exists_eq_stepLabel v)) (Set.range_subset_iff.2
      fun i => (range_stepLabel _ v).ge ⟨(0 : Fin 1), ⟨rfl, rfl⟩, l₀, rfl, i, rfl⟩)
  refine ⟨_, inferInstance, l, stepLabel_injective _ v, hl, ?_⟩
  have hY : IsField ((labelsActionFibre L l₀).p.obj Y) :=
    ((firstOfPair L q hq e).w_obj z).symm ▸ hz
  have h₀ := h hY hf (v := v) (y := ⟨(forgetCurveRoots L _).obj Y, 𝟙 _⟩) rfl
  have hE : (GlobalCut.start (lastPart ρ)).lift (toLastPart ρ) = finish ρ :=
    Subtype.ext (GlobalNode.ext (inputs_lift_toLastPart ρ _) (Set.image_empty _))
  have hs {τ : ModuleOperation.{u + 1}} {l' : ULift.{u} (Fin (n + 1)) → Fin τ.tgt.size}
      {l : StepLabel (reachedNode ρ) v → Fin τ.tgt.size} (h : IsStep l')
      (e : Set.range l' = Set.range l) : IsStep l :=
    ⟨h.exists_actingInputs.imp fun a h => ⟨h.1, fun j => (h.2 j).trans (e ▸ Iff.rfl)⟩⟩
  have hr : Set.range (fun i : ULift.{u} (Fin (n + 1)) => l₀ i.down) = Set.range l :=
    (Equiv.ulift.surjective.range_comp l₀).trans hl.symm
  have hs₁ : IsStep (ρ := ρ) l := hs (isStep_colourAction l₀) hr
  have hs₂ : IsStep (ρ := jointAction (keepFirst.{u + 1} n r) l₀) l :=
    hs (isStep_keepFirst r l₀) hr
  have hs₃ : IsStep (ρ := mapOperation (actBeside.{u} r l₀)) l := hs (isStep_actBeside r l₀) hr
  have h₁ : HasPolesLE (fun i ↦ p (l i)) c (cutModificationAt ((forgetCurveRoots L _).obj Y)
      (start_le_offNode (ρ := ρ) l) hs₁.finish_le_offNode subset_rfl).off :=
    (hasPolesLE_stepModification_iff hc rfl (isLeastOverStart_reachedNode ρ).start_le
      ((forgetCurveRoots L _).obj Y) (fun _ => rfl) hE.symm hs₁.finish_le_offNode).1 h₀
  have h₂ := (hasPolesLE_step_iff hc (o := toJoinAction (keepFirst.{u + 1} n r) l₀) hs₂ hs₁
    (start_eq_lift _ fun _ => rfl) (finish_eq_lift _ fun _ => rfl) (fun _ => rfl)
    ((firstAlone L q hq e).obj z)).2 h₁
  have h₃ := (hasPolesLE_step_iff hc (o := forgetKept.{u} r l₀) hs₂ hs₃
    (start_eq_lift _ fun _ => rfl) (finish_eq_lift _ fun _ => rfl) (fun _ => rfl)
    ((firstAlone L q hq e).obj z)).1 h₂
  let φ := (forgetCurveRoots L _).map ((firstAloneHom L q hq e).app z)
  have : IsIso (GlobalChain.Hom.map φ.1) := by
    have := (firstAloneHom L q hq e).isHomLift' z
    change IsIso ((rootedCurveFibre L _).p.map ((firstAloneHom L q hq e).app z))
    rw [IsHomLift.fac' (rootedCurveFibre L _).p (𝟙 ((pairFibre L q hq e).p.obj z))]
    infer_instance
  have h₄ := (hasPolesLE_cutModificationAt_iff hc φ).1 h₃
  have hN : offNode (ρ := jointAction (pairJoin.{u} q hq) e) l =
      (offNode (ρ := mapOperation (actBeside.{u} r l₀)) l).lift (keptOfPair q hq e) :=
    offNode_eq_lift (start_eq_lift _ fun _ => rfl) fun _ => rfl
  have h₅ := (hasPolesLE_transport_iff hc (o := keptOfPair.{u} q hq e) (D := .start _)
    (E := (GlobalCut.start _).lift (secondOfPair q hq e)) (N := offNode l) (l := l)
    (hD := start_le_offNode (ρ := jointAction (pairJoin.{u} q hq) e) l)
    (hE := by
      rw [start_lift_secondOfPair, hN]
      exact GlobalNode.lift_monotone _ hs₃.finish_le_offNode)
    (hl := subset_rfl) (start_eq_lift _ fun _ => rfl) (start_lift_secondOfPair q hq e) hN
    (fun _ => rfl) z).2 h₄
  exact ⟨_, _, _, h₅⟩

end MainEquivalence
