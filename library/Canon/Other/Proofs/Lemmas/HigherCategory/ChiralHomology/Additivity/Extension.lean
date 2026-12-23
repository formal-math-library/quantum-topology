import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CellSection
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollagePart
import Canon.Other.Proofs.Lemmas.HigherCategory.ChiralHomology.Additivity.CollagePoint

/-!
# The extension over the collage

A section on partial grids extends over the collage, stage by stage, to a map into the opposite
relative nerve which lies over the pointed sets and sends inert legs to coCartesian edges.

## Main results

* `Canon.PartialGrid.exists_collageMap`
-/

open CategoryTheory MonoidalCategory Simplicial Opposite

universe u

namespace Canon.PartialGrid

open RelativeExtension RelativeJoin

variable {n : ℕ} {S : SymmetricMonoidalQuasicategory.{u}}
  {Ψ : SSet.uliftFunctor.{u, 0}.obj (nerve (PartialGrid n)ᵒᵖ) ⟶ valueSpace S}

instance quasicategory_valueDiagram (c : Discrete PUnit.{1}) :
    SSet.Quasicategory ((valueDiagram S).obj c) :=
  quasicategory_valueSpace S

/-- Chains of partial grids are known in the collage. -/
theorem gridsIncl_app_injective (m : SimplexCategoryᵒᵖ) :
    Function.Injective ((gridsIncl n).app m) := fun _ _ h ↦
  eq_of_comp_incl_eq (congrArg (fun x ↦ x.1.2) h :)

/-- Chains of partial grids have no discs at the end. -/
theorem short_gridsIncl {k : ℕ} {m : SimplexCategoryᵒᵖ} (τ : (nerve (PartialGrid n)ᵒᵖ).obj m) :
    Short (IsUpGrid.{u} n) k (m := m) ⟨(gridsIncl n).app m τ⟩ :=
  fun _ _ e ↦ nomatch e

/-- A map on partial grids over their occupied cells is the first stage. -/
theorem exists_stage_zero
    (hbase : Ψ ≫ RelativeNerve.reversedBase S.diagram =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (occupied n).op)) :
    ∃ Φ : Stage n S 0, IsStage Ψ Φ := by
  choose g hg using fun {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m)
    (h : Short (IsUpGrid.{u} n) 0 σ) ↦ exists_gridsIncl σ.down fun j ↦
      h j (Nat.le_of_lt_succ j.isLt)
  have hgm : ∀ {m m' : SimplexCategoryᵒᵖ} (f : m ⟶ m') σ h h',
      g ((upCollage.{u} n).map f σ) h' = (nerve (PartialGrid n)ᵒᵖ).map f (g σ h) :=
    fun {m m'} f σ h h' ↦ by
      have e₁ := hg ((upCollage.{u} n).map f σ) h'
      have e₂ : ((upCollage.{u} n).map f σ).down = (collage n : SSet.{0}).map f σ.down := rfl
      have e₃ := NatTrans.naturality_apply (gridsIncl n) f (g σ h)
      rw [hg σ h] at e₃
      exact gridsIncl_app_injective _ (e₁.trans (e₂.trans e₃.symm))
  let Φ : Stage n S 0 :=
    { val := fun _ {m} x h ↦ Ψ.app m ⟨g (under x) h⟩
      val_map := fun {_ m m'} f x h h' ↦ by
        refine (congrArg (Ψ.app m') (congrArg ULift.up ?_)).trans
          (NatTrans.naturality_apply Ψ f ⟨g (under x) h⟩)
        exact hgm f (under x) h h'
      val_push := fun _ _ _ _ ↦ rfl }
  refine ⟨Φ, fun {m} τ h ↦ congrArg (Ψ.app m) (congrArg ULift.up
    (gridsIncl_app_injective m (hg _ h))), fun {m} σ h ↦ ?_, fun _ _ h ↦ absurd h (by decide)⟩
  have e₁ := ConcreteCategory.congr_hom (NatTrans.congr_app hbase m) ⟨g σ h⟩
  have e₂ := ConcreteCategory.congr_hom (NatTrans.congr_app (gridsIncl_collageBase n) m) (g σ h)
  have e₃ := congrArg ((collageBase n).app m) (hg σ h)
  exact e₁.trans (congrArg ULift.up (e₂.symm.trans e₃))

/-- A vertex has one disc at most. -/
theorem short_succ_vertex {k : ℕ} (v : (upCollage.{u} n) _⦋0⦌) :
    Short (IsUpGrid.{u} n) (k + 1) (m := op ⦋0⦌) v := fun i hi ↦ by
  change (i : ℕ) + (k + 1) ≤ 0 at hi
  omega

/-- An edge has two discs at most. -/
theorem short_of_two_le {k : ℕ} (hk : 2 ≤ k) (e : (upCollage.{u} n) _⦋1⦌) :
    Short (IsUpGrid.{u} n) k (m := op ⦋1⦌) e := fun i hi ↦ by
  change (i : ℕ) + k ≤ 1 at hi
  omega

/-- A section lies over the pointed sets if it does at vertices and edges. -/
theorem base_of_vertices_edges {k : ℕ} (Φ : Stage n S (k + 1))
    (h₀ : ∀ v, (RelativeNerve.reversedBase S.diagram).app _ (Φ.valAt v (short_succ_vertex v)) =
      ⟨(collageBase n).app (op ⦋0⦌) v.down⟩)
    (h₁ : ∀ (e : (upCollage.{u} n) _⦋1⦌) (h : Short (IsUpGrid.{u} n) (k + 1) (m := op ⦋1⦌) e),
      (RelativeNerve.reversedBase S.diagram).app _ (Φ.valAt e h) =
        ⟨(collageBase n).app (op ⦋1⦌) e.down⟩)
    {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m)
    (h : Short (IsUpGrid.{u} n) (k + 1) σ) :
    (RelativeNerve.reversedBase S.diagram).app m (Φ.valAt σ h) =
      ⟨(collageBase n).app m σ.down⟩ := by
  obtain ⟨⟨_ | l⟩⟩ := m
  · exact h₀ σ
  refine ULift.ext _ _ ((Nerve.strictSegal SegalGammaᵒᵖ).spineInjective (SSet.Path.ext' fun i ↦ ?_))
  let g : (⦋1⦌ : SimplexCategory) ⟶ ⦋l + 1⦌ := SimplexCategory.mkOfSucc i
  have hs : Short (IsUpGrid.{u} n) (k + 1) ((upCollage.{u} n).map g.op σ) := fun j hj ↦ by
    change (j : ℕ) + (k + 1) ≤ 1 at hj
    obtain rfl : k = 0 := by omega
    obtain rfl : j = 0 := Fin.ext (show (j : ℕ) = 0 by omega)
    refine (congrArg (IsUpGrid.{u} n) (map_vertexMap (X := upCollage.{u} n) g σ 0)).mpr
      (h i.castSucc ?_)
    show (i : ℕ) + 1 ≤ l + 1
    omega
  have e := h₁ _ hs
  rw [Φ.valAt_map g.op σ h hs, NatTrans.naturality_apply] at e
  exact (congrArg ULift.down e).trans (NatTrans.naturality_apply (collageBase n) g.op σ.down)

/-- Over a simplex starting at discs a stage has a cell whose apex lies over the pointed sets. -/
theorem exists_cell (hn : 1 ≤ n) {k : ℕ} {Φ : Stage n S k} (hΦ : IsStage Ψ Φ)
    (hleg : ∀ e : (nerve (PartialGrid n)ᵒᵖ) _⦋1⦌,
      SegalGamma.IsInert ((occupied n).map (e : ComposableArrows _ 1).hom.unop) →
        RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Ψ.app (op ⦋1⦌) ⟨e⟩)))
    (ρ : (upCollage.{u} n) _⦋k⦌) (hρ : ¬ IsUpGrid n (firstVertex ρ)) :
    ∃ C : Cell Φ ρ, (RelativeNerve.reversedBase S.diagram).app _ C.apex =
      ⟨(collageBase n).app (op ⦋k⦌) ρ.down⟩ := by
  by_cases hD : ∀ j, (upCollage.{u} n).map (collapseAt j).op ρ ≠ ρ
  · obtain ⟨s, hs, hs'⟩ :=
      exists_inertSection (n := n) (chainBelow ρ).right (Nat.one_le_iff_ne_zero.1 hn)
    obtain ⟨i, hi, hi₁, hi', hbase⟩ := exists_part ρ hρ s hs hs'
    obtain ⟨h, z, hbd, hright, hz, -, hzb, -⟩ := exists_cellSection hΦ hleg ρ i hbase
    obtain ⟨C, hC, -⟩ := nonempty_cell_of_part Φ hD i
      (fun D ↦ rlp_reindex_of_comp_toFirst i hi' D) h z hbd hright hz
    exact ⟨C, hC ▸ hzb⟩
  · push Not at hD
    obtain ⟨j, hj⟩ := hD
    obtain ⟨C⟩ := nonempty_cell_of_degenerate Φ hj
    refine ⟨C, ?_⟩
    rw [C.apex_fixed hj, hΦ.base_topValue]
    exact congrArg (fun v : (upCollage.{u} n) _⦋k⦌ ↦ (⟨(collageBase n).app (op ⦋k⦌) v.down⟩ :
      (SSet.uliftFunctor.{u, 0}.obj (nerve SegalGammaᵒᵖ)) _⦋k⦌)) hj

/-- Over a set of discs the first stage has a cell over the pointed sets whose inert legs are
coCartesian. -/
theorem exists_firstCell (hn : 1 ≤ n) {Φ : Stage n S 0} (hΦ : IsStage Ψ Φ)
    (hleg : ∀ e : (nerve (PartialGrid n)ᵒᵖ) _⦋1⦌,
      SegalGamma.IsInert ((occupied n).map (e : ComposableArrows _ 1).hom.unop) →
        RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Ψ.app (op ⦋1⦌) ⟨e⟩)))
    (x : (upCollage.{u} n) _⦋0⦌) (hx : ¬ IsUpGrid n (firstVertex x)) :
    ∃ C : Cell Φ x,
      (RelativeNerve.reversedBase S.diagram).app _ C.apex =
          ⟨(collageBase n).app (op ⦋0⦌) x.down⟩ ∧
        ∀ κ : (overSimplex (IsUpGrid.{u} n) x : SSet.{u}).obj (op ⦋0⦌),
          (RelativeNerve.reversedBase S.diagram).app _ (C.fill.app (op ⦋0⦌) κ) =
              ⟨(collageBase n).app (op ⦋1⦌) κ.1.down⟩ ∧
            (IsInertLeg κ.1.down →
              RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (C.fill.app (op ⦋0⦌) κ))) := by
  obtain ⟨m, rfl⟩ : ∃ m, x = discsPoint.{u} n m := ⟨_, eq_discsPoint x fun h ↦ hx h⟩
  obtain ⟨s, hs, hs'⟩ := exists_rightAnodyne_inertSlice n m
  have hs₀ : (s ≫ (inertSlice n m).ι) ≫ toPointedMaps n m =
      nerveMap (ObjectProperty.ι _).op := (Category.assoc _ _ _).trans hs
  have hg : SSet.rightAnodyne (SSet.uliftFunctor.{u, 0}.map (s ≫ (inertSlice n m).ι) ≫
      fromGridSlice.{u} n m) :=
    (SSet.rightAnodyne.cancel_right_of_respectsIso _ _).2 (SSet.rightAnodyne_uliftFunctor_map
      (SSet.rightAnodyne.comp_mem _ _ hs'
        (rightAnodyne_inertSlice m (Nat.one_le_iff_ne_zero.1 hn))))
  obtain ⟨h, z, hbd, hright, hz, hb, hzb, hl⟩ := exists_cellSection hΦ hleg
    (discsPoint.{u} n m) _ (collageBase_fromGridSlice (s ≫ (inertSlice n m).ι) hs₀)
  have : Mono (SSet.uliftFunctor.{u, 0}.map (s ≫ (inertSlice n m).ι) ≫
      fromGridSlice.{u} n m) := SSet.rightAnodyne_le_monomorphisms _ hg
  obtain ⟨C, hC, hC'⟩ := nonempty_cell_of_part Φ (fun j ↦ j.elim0) _
    (fun D ↦ SSet.coconeSpace_o.rlp_reindex _ hg D) h z hbd hright hz
  have hA : ∀ {a : SimplexCategory} κ, C.fill.app (op a) ((SSet.uliftFunctor.{u, 0}.map
      (s ≫ (inertSlice n m).ι) ≫ fromGridSlice.{u} n m).app (op a) κ) = h.app (op a) κ :=
    fun {a} κ ↦ ConcreteCategory.congr_hom (NatTrans.congr_app hC' (op a)) κ
  have hz' := hC ▸ hzb
  refine ⟨C, hz', fun κ ↦ ⟨hΦ.base_fill C _ hg (fun κ ↦ ?_) hz' κ,
    hΦ.isCocartesianEdge_fill C s hs (fun U ↦ ?_) κ⟩⟩
  · rw [hA]
    exact hb κ
  · refine (congrArg (fun v ↦ RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv v))
      ((?_ : _ = h.app (op ⦋0⦌) U).trans (hA U).symm)).mp (hl U)
    refine (congrArg (fun θ ↦ (valueSpace S).map (Quiver.Hom.op θ) _) ?_).trans
      ((valueSpace S).map_id_apply _ _)
    exact RelativeJoin.hom_ext fun i ↦ by fin_cases i <;> rfl

/-- A stage extends to one with one more disc at the end. -/
theorem exists_stage_succ (hn : 1 ≤ n) {k : ℕ} {Φ : Stage n S k} (hΦ : IsStage Ψ Φ)
    (hleg : ∀ e : (nerve (PartialGrid n)ᵒᵖ) _⦋1⦌,
      SegalGamma.IsInert ((occupied n).map (e : ComposableArrows _ 1).hom.unop) →
        RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Ψ.app (op ⦋1⦌) ⟨e⟩))) :
    ∃ Φ' : Stage n S (k + 1), IsStage Ψ Φ' ∧ ∀ {c : Discrete PUnit.{1}} {m : SimplexCategoryᵒᵖ}
      (x : (over (toPoint.{u} n) c : SSet.{u}).obj m) (h : Short (IsUpGrid.{u} n) k (under x)),
        Φ'.val c x (h.mono (Nat.le_succ k)) = Φ.val c x h := by
  obtain _ | k := k
  · choose C hC using exists_firstCell hn hΦ hleg
    obtain ⟨Φ', h₀, hfill, hapex⟩ := exists_extend C
    have hkeep : ∀ {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m)
        (h : Short (IsUpGrid.{u} n) 0 σ),
        Stage.valAt Φ' σ (h.mono (Nat.zero_le 1)) = Φ.valAt σ h :=
      fun σ h ↦ h₀ (overPoint σ) h
    have hedge : ∀ (e : (upCollage.{u} n) _⦋1⦌) (h : Short (IsUpGrid.{u} n) 1 (m := op ⦋1⦌) e),
        (RelativeNerve.reversedBase S.diagram).app _ (Stage.valAt Φ' e h) =
            ⟨(collageBase n).app (op ⦋1⦌) e.down⟩ ∧
          (IsInertLeg e.down →
            RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Stage.valAt Φ' e h))) := by
      intro e h
      by_cases h' : Short (IsUpGrid.{u} n) 0 (m := op ⦋1⦌) e
      · refine ⟨(congrArg _ (hkeep _ h')).trans (hΦ.base _ h'), fun hl ↦ absurd hl.2.1 ?_⟩
        exact h' 1 le_rfl
      let x : (upCollage.{u} n) _⦋0⦌ := (upCollage.{u} n).map (rightIncl 0 ⦋0⦌).op e
      have hx : ¬ IsUpGrid n (firstVertex x) := fun hx ↦ h' fun i _ ↦ by
        fin_cases i
        · exact h 0 le_rfl
        · refine (congrArg (IsUpGrid.{u} n) ?_).mp hx
          refine (map_vertexMap (X := upCollage.{u} n) (rightIncl 0 ⦋0⦌) e 0).trans ?_
          rfl
      let κ : (overSimplex (IsUpGrid.{u} n) x : SSet.{u}).obj (op ⦋0⦌) :=
        ⟨e, rfl, fun i ↦ by
          obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
          exact h 0 le_rfl⟩
      have hval : Stage.valAt Φ' e h = (C x hx).fill.app (op ⦋0⦌) κ :=
        (Stage.val_eq_valAt Φ' (joinEl (toPoint n) (IsUpGrid n) x κ) _).symm.trans
          (hfill x hx κ)
      rw [hval]
      exact (hC x hx).2 κ
    refine ⟨Φ', ⟨fun τ h ↦
        (hkeep ⟨(gridsIncl n).app _ τ⟩ (short_gridsIncl τ)).trans (hΦ.onGrids τ _), ?_,
      fun e h _ he ↦ (hedge ⟨e⟩ h).2 he⟩, h₀⟩
    refine base_of_vertices_edges Φ' (fun v ↦ ?_) fun e h ↦ (hedge e h).1
    by_cases hv : IsUpGrid n (firstVertex v)
    · have hv' : Short (IsUpGrid.{u} n) 0 (m := op ⦋0⦌) v := fun i _ ↦ by
        obtain rfl : i = 0 := Subsingleton.elim (α := Fin 1) _ _
        exact hv
      exact (congrArg _ (hkeep _ hv')).trans (hΦ.base _ hv')
    · refine (congrArg _ ?_).trans (hC v hv).1
      exact (Stage.val_eq_valAt Φ' (topEl (toPoint n) v) _).symm.trans (hapex v hv)
  · choose C hC using exists_cell hn hΦ hleg
    obtain ⟨Φ', h₀, -, hapex⟩ := exists_extend C
    have hkeep : ∀ {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m)
        (h : Short (IsUpGrid.{u} n) (k + 1) σ),
        Stage.valAt Φ' σ (h.mono (Nat.le_succ _)) = Φ.valAt σ h :=
      fun σ h ↦ h₀ (overPoint σ) h
    refine ⟨Φ', ⟨fun τ h ↦
        (hkeep ⟨(gridsIncl n).app _ τ⟩ (short_gridsIncl τ)).trans (hΦ.onGrids τ _), ?_,
      fun e h _ he ↦ ?_⟩, h₀⟩
    · refine base_of_vertices_edges Φ' (fun v ↦ ?_) fun e h ↦ ?_
      · exact (congrArg _ (hkeep _ (short_succ_vertex v))).trans (hΦ.base _ _)
      · by_cases h' : Short (IsUpGrid.{u} n) (k + 1) (m := op ⦋1⦌) e
        · exact (congrArg _ (hkeep _ h')).trans (hΦ.base _ h')
        obtain rfl : k = 0 := Nat.le_zero.1 (not_lt.1 fun hk ↦ h' (short_of_two_le (by omega) e))
        have he : ¬ IsUpGrid n (firstVertex e) := fun he ↦ h' fun i hi ↦ by
          obtain rfl : i = 0 := Fin.ext (show (i : ℕ) = 0 by
            change (i : ℕ) + 1 ≤ 1 at hi
            omega)
          exact he
        refine (congrArg _ ?_).trans (hC e he)
        exact (Stage.val_eq_valAt Φ' (topEl (toPoint n) e) _).symm.trans (hapex e he)
    · have h' := (short_of_isInertLeg.{u} he).mono (Nat.le_add_left 1 k)
      exact (congrArg (fun v ↦ RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv v))
        (hkeep _ h')).mpr (hΦ.legs e h' (Nat.le_add_left 1 k) he)

/-- A section on partial grids with coCartesian inert edges extends over the collage, over the
pointed sets and with coCartesian inert legs. -/
theorem exists_collageMap (hn : 1 ≤ n) (B : NerveSection (nerveMap (occupied n)) S.diagram)
    (hB : ∀ e : (nerve (PartialGrid n)) _⦋1⦌,
      SegalGamma.IsInert ((occupied n).map (e : ComposableArrows _ 1).hom) →
        SSet.IsEquivalenceEdge_o (SSet.Edge.mk' (B.app e))) :
    ∃ Φ : SSet.uliftFunctor.{u, 0}.obj (collage n : SSet.{0}) ⟶ (relativeNerve S.diagram).op,
      Φ ≫ RelativeNerve.reversedBase S.diagram = SSet.uliftFunctor.{u, 0}.map (collageBase n) ∧
      SSet.uliftFunctor.{u, 0}.map (gridsIncl n) ≫ Φ = revMap (RelativeNerve.sectionEquiv B).1 ∧
      ∀ e, IsInertLeg e →
        RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv (Φ.app (op ⦋1⦌) ⟨e⟩)) := by
  let T := RelativeNerve.sectionEquiv B
  have hT : T.1 ≫ RelativeNerve.baseNerve S.diagram =
      SSet.uliftFunctor.{u, 0}.map (nerveMap (occupied n)) := by
    ext m x
    exact ULift.ext _ _ (T.2 m x)
  have hleg : ∀ e : (nerve (PartialGrid n)ᵒᵖ) _⦋1⦌,
      SegalGamma.IsInert ((occupied n).map (e : ComposableArrows _ 1).hom.unop) →
        RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv ((revMap T.1).app (op ⦋1⦌) ⟨e⟩)) :=
    fun e he ↦ by
    let e' : (nerve (PartialGrid n)) _⦋1⦌ := reverseChain (e : ComposableArrows _ 1)
    have h₁ := (RelativeNerve.isEquivalenceEdge_lastValue_iff (T.1.app _ ⟨e'⟩)
      (Functor.congr_obj (T.2 _ ⟨e'⟩) _)).1
    refine h₁ (SSet.isEquivalenceEdge_of_edge_eq ?_ (hB e' he))
    exact congrArg (fun t : NerveSection (nerveMap (occupied n)) S.diagram ↦ t.app e')
      (RelativeNerve.sectionEquiv.left_inv B).symm
  obtain ⟨Φ₀, hΦ₀⟩ := exists_stage_zero (Ψ := revMap T.1)
    (RelativeNerve.revMap_reversedBase (occupied n) T.1 hT)
  let St := fun k ↦ {Φ : Stage n S k // IsStage (revMap T.1) Φ}
  have hnext : ∀ k (s : St k), ∃ s' : St (k + 1), ∀ {c : Discrete PUnit.{1}}
      {m : SimplexCategoryᵒᵖ} (x : (over (toPoint.{u} n) c : SSet.{u}).obj m)
      (h : Short (IsUpGrid.{u} n) k (under x)),
        s'.1.val c x (h.mono (Nat.le_succ k)) = s.1.val c x h := fun k s ↦
    (exists_stage_succ hn s.2 hleg).elim fun Φ h ↦ ⟨⟨Φ, h.1⟩, h.2⟩
  choose next hnext using hnext
  let s : ∀ k, St k := Nat.rec ⟨Φ₀, hΦ₀⟩ fun k ih ↦ next k ih
  obtain ⟨Φ, hΦ⟩ := exists_union (fun k ↦ (s k).1) fun k ↦ hnext k (s k)
  have hbig : ∀ {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m),
      Short (IsUpGrid.{u} n) (m.unop.len + 1) σ := fun {m} σ i hi ↦ by omega
  have hval : ∀ {m : SimplexCategoryᵒᵖ} (σ : (upCollage.{u} n).obj m) k
      (h : Short (IsUpGrid.{u} n) k σ),
      Φ.val ⟨PUnit.unit⟩ (overPoint σ) trivial = (s k).1.valAt σ h :=
    fun σ k h ↦ hΦ k (overPoint σ) h
  refine ⟨{ app := fun m ↦ ↾fun σ ↦ Φ.val ⟨PUnit.unit⟩ (overPoint σ) trivial
            naturality := fun m m' g ↦ ?_ }, ?_, ?_, fun e he ↦ ?_⟩
  · ext σ
    exact (Φ.val_congr (eq_overPoint _).symm trivial trivial).trans
      (Φ.val_map g (overPoint σ) trivial trivial)
  · ext m σ
    exact (congrArg _ (hval σ _ (hbig σ))).trans ((s _).2.base σ (hbig σ))
  · ext m τ
    exact (hval _ 0 (short_gridsIncl τ.down)).trans ((s 0).2.onGrids τ.down _)
  · exact (congrArg (fun v ↦ RelativeNerve.IsCocartesianEdge (SSet.opObjEquiv v))
      (hval ⟨e⟩ 1 (short_of_isInertLeg he))).mpr ((s 1).2.legs e _ le_rfl he)

end Canon.PartialGrid
