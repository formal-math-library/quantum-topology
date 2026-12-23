import Canon.Other.Proofs.HigherCategory.Bordism.PBord
import Canon.Other.Proofs.HigherCategory.SegalSpace.SymmetricMonoidalLoops
import Canon.Other.Proofs.Lemmas.HigherCategory.Bordism.Straightened

/-!
# A family with empty boundary as a family of prisms

A family of bordisms which lies in the gaps between its intervals in the first `d` directions
becomes empty along every map collapsing one of these directions, but its grid keeps its
intervals. On a string of arrows under its index the vertices whose composite collapses such a
direction form a final segment; moving the grid towards that of a fixed empty family by the mass
of these vertices gives prisms compatible with restrictions, equal to the family on the strings
without collapse and to the empty family on the others.

## Main definitions

* `Canon.Bordism.BordismFamily.HasEmptyBoundary`, `Canon.Bordism.BordismFamily.empty`.
* `Canon.Bordism.collapseMass`: the mass of the collapsed vertices.
* `Canon.Bordism.weightedPrism`, `Canon.Bordism.prismFamily`: the family of prisms.

## Main results

* `Canon.Bordism.weightedPrism_mapIndex`, `Canon.Bordism.weightedPrism_precomp`.
-/

open CategoryTheory MonoidalCategory Simplicial Opposite Set
open CartesianMonoidalCategory (fst snd)

noncomputable section

namespace Canon.Bordism

namespace BordismFamily

variable {n m m' : ℕ} {k k' : Fin n → ℕ} {l : ℕ} {a b : SimplexCategory}

/-- The family over a grid all of whose parts are empty. -/
def empty (m : ℕ) (I : IntervalGrid k l) : BordismFamily n m k l where
  intervals := I
  part _ := ∅
  isBordismFamily _ :=
    { mem_box := fun _ h ↦ h.elim
      exists_chart := ⟨0, fun _ h ↦ h.elim, IsFibrewiseSubmanifold.empty⟩
      isClosed := fun p hp ↦ by simp at hp
      proper := fun K _ _ ↦ by simp
      bounded := by simp
      submersive := fun _ h ↦ h.elim }
  disjoint _ _ _ := disjoint_bot_left

/-- A family whose parts are empty is the empty family on its grid. -/
theorem eq_empty {σ : BordismFamily n m k l} (h : ∀ β, σ.part β = ∅) :
    σ = empty m σ.intervals :=
  BordismFamily.ext rfl (funext h)

/-- Reindexing the empty family gives the empty family on the reindexed grid. -/
theorem reindex_empty (I : IntervalGrid k b.len) (φ : Fin m → Option (Fin m'))
    (g : ∀ i, Fin (k' i + 1) →o Fin (k i + 1)) (f : a ⟶ b) :
    (empty m I).reindex φ g f = empty m' (I.reindex g f) :=
  eq_empty fun _ ↦ eq_empty_iff_forall_notMem.2 fun _ ⟨_, _, _, h⟩ ↦ h

end BordismFamily

section

variable {d r : ℕ}

/-- The family lies in the gaps between its intervals in the first `d` directions. -/
def BordismFamily.HasEmptyBoundary {n m : ℕ} {k : Fin (d + n) → ℕ} {l : ℕ}
    (w : BordismFamily (d + n) m k l) : Prop :=
  ∀ β, ∀ p ∈ w.part β, ∀ (i : Fin d) j,
    p.1.2 (Fin.castAdd n i) ∉ Icc ((w.intervals (Fin.castAdd n i)).lo j p.2)
      ((w.intervals (Fin.castAdd n i)).hi j p.2)

/-- A map of indices collapses one of the first `d` directions. -/
def IsCollapsed {j j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (a : j ⟶ j') : Prop :=
  MultiSimplicialSpace.CollapsesOuter (k := d) (n := r) a.2.unop

/-- Collapsing persists under composition. -/
theorem IsCollapsed.comp {j j' j'' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} {a : j ⟶ j'}
    (h : IsCollapsed a) (b : j' ⟶ j'') : IsCollapsed (a ≫ b) := by
  obtain ⟨i, e, he⟩ := h
  refine ⟨i, e, ?_⟩
  show b.2.unop (Fin.castAdd r i) ≫ a.2.unop (Fin.castAdd r i) = _
  rw [he]
  rfl

variable {j : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} {p : ℕ}
  (σ : ComposableArrows (SegalGamma × (MultiSimplex (d + r))ᵒᵖ) p) (a : j ⟶ σ.left)

/-- The composite to the vertex `i`. -/
abbrev toVertex (i : Fin (p + 1)) : j ⟶ σ.obj i :=
  a ≫ σ.map (homOfLE (Fin.zero_le i))

/-- Once the composite to a vertex collapses, so do those to the later vertices. -/
theorem isCollapsed_toVertex_mono {i i' : Fin (p + 1)} (hi : i ≤ i')
    (h : IsCollapsed (toVertex σ a i)) : IsCollapsed (toVertex σ a i') := by
  have he : toVertex σ a i' = toVertex σ a i ≫ σ.map (homOfLE hi) := by
    rw [toVertex, toVertex, Category.assoc, ← σ.map_comp]
    rfl
  exact he ▸ h.comp _

open scoped Classical in
/-- The mass of the vertices whose composite collapses one of the first `d` directions. -/
def collapseMass : C(TopologicalSimplex p, unitInterval) where
  toFun y := ⟨∑ i, if IsCollapsed (toVertex σ a i) then y.1 i else 0,
    Finset.sum_nonneg fun i _ ↦ by split <;> simp [y.2.1 i],
    (Finset.sum_le_sum fun i _ ↦ show _ ≤ y.1 i by split <;> simp [y.2.1 i]).trans_eq y.2.2⟩
  continuous_toFun := by
    refine Continuous.subtype_mk (continuous_finsetSum _ fun i _ ↦ ?_) _
    split
    · exact (continuous_apply i).comp continuous_subtype_val
    · exact continuous_const

/-- The mass vanishes if the last vertex is not collapsed. -/
theorem collapseMass_of_not (h : ¬ IsCollapsed (toVertex σ a (Fin.last p))) :
    collapseMass σ a = ContinuousMap.const _ 0 := by
  classical
  ext y
  show (∑ i, if IsCollapsed (toVertex σ a i) then y.1 i else 0) = (0 : ℝ)
  exact Finset.sum_eq_zero fun i _ ↦
    if_neg fun hi ↦ h (isCollapsed_toVertex_mono σ a (Fin.le_last i) hi)

/-- The mass is whole if the first vertex is collapsed. -/
theorem collapseMass_of_first (h : IsCollapsed a) :
    collapseMass σ a = ContinuousMap.const _ 1 := by
  classical
  ext y
  show (∑ i, if IsCollapsed (toVertex σ a i) then y.1 i else 0) = (1 : ℝ)
  exact (Finset.sum_congr rfl fun i _ ↦ if_pos (h.comp _)).trans y.2.2

open scoped Classical in
/-- The mass of the points with a property after pushing weights forward. -/
theorem sum_ite_linearMap {ι ι' : Type*} [Fintype ι] [Fintype ι'] (P : ι' → Prop) (g : ι → ι')
    (y : ι → ℝ) : (∑ i, if P i then FunOnFinite.linearMap ℝ ℝ g y i else 0) =
      ∑ i, if P (g i) then y i else 0 := by
  simp only [FunOnFinite.linearMap_apply_apply]
  rw [← Finset.sum_fiberwise Finset.univ g fun i' ↦ if P (g i') then y i' else 0]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  by_cases hi : P i
  · rw [if_pos hi]
    exact Finset.sum_congr rfl fun i' hi' ↦ by rw [(Finset.mem_filter.1 hi').2, if_pos hi]
  · rw [if_neg hi]
    exact (Finset.sum_eq_zero fun i' hi' ↦ by rw [(Finset.mem_filter.1 hi').2, if_neg hi]).symm

/-- Along a face the mass is that of the shorter string. -/
theorem collapseMass_map {q : ℕ} (θ : (⦋q⦌ : SimplexCategory) ⟶ ⦋p⦌) :
    (collapseMass σ a).comp (TopologicalSimplex.map θ) =
      collapseMass (InjectiveReplacement.restrict σ θ)
        (a ≫ InjectiveReplacement.firstMap σ θ) := by
  classical
  have hv : ∀ i, IsCollapsed (toVertex (InjectiveReplacement.restrict σ θ)
      (a ≫ InjectiveReplacement.firstMap σ θ) i) ↔
        IsCollapsed (toVertex σ a (θ.toOrderHom i)) := fun i ↦ by
    refine iff_of_eq (congrArg IsCollapsed ?_)
    rw [toVertex, toVertex, Category.assoc]
    exact congrArg (a ≫ ·) (σ.map_comp _ _).symm
  ext y
  show (∑ i, if IsCollapsed (toVertex σ a i) then
      (FunOnFinite.linearMap ℝ ℝ θ.toOrderHom y.1) i else 0) =
    ∑ i, if IsCollapsed (toVertex (InjectiveReplacement.restrict σ θ)
      (a ≫ InjectiveReplacement.firstMap σ θ) i) then y.1 i else 0
  simp only [hv]
  exact sum_ite_linearMap (fun i ↦ IsCollapsed (toVertex σ a i)) θ.toOrderHom y.1

/-- The maps of interval indices under a map of indices. -/
abbrev indexMap {j j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (a : j ⟶ j') (i : Fin (d + r)) :
    Fin ((j'.2.unop i).len + 1) →o Fin ((j.2.unop i).len + 1) :=
  (a.2.unop i).toOrderHom

variable {b : SimplexCategory}
  (w : BordismFamily (d + r) j.1.card (fun i ↦ (j.2.unop i).len) b.len)
  (e : BordismFamily (d + r) 0 (fun _ : Fin (d + r) ↦ 0) 0)

/-- The grid of `e` at any index over any simplex. -/
def constantGrid (j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ) (L : SimplexCategory) :
    IntervalGrid (fun i ↦ (j'.2.unop i).len) L.len :=
  e.intervals.reindex (fun i ↦ (MultiSimplex.toZero j'.2.unop i).toOrderHom)
    (SimplexCategory.const L ⦋0⦌ 0)

open scoped Classical in
/-- The value of the prism at a simplex of the product. -/
def prismValue {L : SimplexCategory} (f : L ⟶ b) (u : C(TopologicalSimplex L.len, unitInterval))
    {j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (c : j ⟶ j') :
    BordismFamily (d + r) j'.1.card (fun i ↦ (j'.2.unop i).len) L.len :=
  if IsCollapsed c then
    BordismFamily.empty _ ((w.intervals.reindex (indexMap c) f).combine (constantGrid e j' L) u)
  else w.reindex c.1.toFun (indexMap c) f

/-- The values of the prism commute with maps of simplices. -/
theorem reindex_prismValue {L L' : SimplexCategory} (g : L' ⟶ L) (f : L ⟶ b)
    (u : C(TopologicalSimplex L.len, unitInterval))
    {j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (c : j ⟶ j') :
    (prismValue w e f u c).reindex some (fun _ ↦ OrderHom.id) g =
      prismValue w e (g ≫ f) (u.comp (TopologicalSimplex.map g)) c := by
  unfold prismValue
  split
  · rw [BordismFamily.reindex_empty]
    congr 1
    funext i
    ext t s <;>
      simp [IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.combine,
        IntervalFamily.combine, constantGrid, TopologicalSimplex.map_comp] <;>
      refine Or.inl (congrArg _ ?_) <;>
      exact (ContinuousMap.congr_fun (TopologicalSimplex.map_comp g _) s).symm
  · rw [BordismFamily.reindex_reindex]
    congr 1
    · funext β
      cases c.1.toFun β <;> rfl
    · funext i
      exact OrderHom.comp_id _

/-- Along a map collapsing a direction a family with empty boundary becomes empty. -/
theorem reindex_eq_empty (hw : w.HasEmptyBoundary) {L : SimplexCategory} (f : L ⟶ b)
    {j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} {c : j ⟶ j'} (hc : IsCollapsed c) :
    w.reindex c.1.toFun (indexMap c) f =
      BordismFamily.empty _ (w.intervals.reindex (indexMap c) f) := by
  obtain ⟨i, t, ht⟩ := hc
  refine BordismFamily.eq_empty fun β ↦ eq_empty_iff_forall_notMem.2 ?_
  rintro q ⟨hbox, γ, -, hq⟩
  refine hw γ _ hq i t ?_
  have h := hbox (Fin.castAdd r i)
  have hv : ∀ v, indexMap c (Fin.castAdd r i) v = t := fun v ↦ by
    show (c.2.unop (Fin.castAdd r i)).toOrderHom v = t
    rw [ht]; rfl
  simp only [IntervalGrid.reindex, IntervalFamily.reindex, hv, Function.comp_apply, timeParam,
    mem_Ioo] at h
  exact ⟨h.1.le, h.2.le⟩

/-- The constant grids at all indices correspond under reindexing. -/
theorem constantGrid_reindex {j' j'' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (ψ : j' ⟶ j'')
    (L : SimplexCategory) :
    (constantGrid e j' L).reindex (indexMap ψ) (𝟙 L) = constantGrid e j'' L := by
  rw [constantGrid, constantGrid, IntervalGrid.reindex_reindex, Category.id_comp]
  rfl

/-- Pushing a prism value along an arrow. -/
theorem map_prismValue (hw : w.HasEmptyBoundary) {L : SimplexCategory} (f : L ⟶ b)
    (u : C(TopologicalSimplex L.len, unitInterval))
    {j' j'' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (c : j ⟶ j') (ψ : j' ⟶ j'')
    (hu : ¬ IsCollapsed c → u = ContinuousMap.const _ 0) :
    (prismValue w e f u c).reindex ψ.1.toFun (indexMap ψ) (𝟙 L) =
      prismValue w e f u (c ≫ ψ) := by
  have hr : (w.reindex c.1.toFun (indexMap c) f).reindex ψ.1.toFun (indexMap ψ) (𝟙 L) =
      w.reindex (c ≫ ψ).1.toFun (indexMap (c ≫ ψ)) f := by
    rw [BordismFamily.reindex_reindex, Category.id_comp]
    rfl
  unfold prismValue
  by_cases hc : IsCollapsed c
  · rw [if_pos hc, if_pos (hc.comp ψ), BordismFamily.reindex_empty, ← constantGrid_reindex e ψ L]
    congr 1
    funext i
    ext t s <;>
      simp [IntervalGrid.reindex, IntervalFamily.reindex, IntervalGrid.combine,
        IntervalFamily.combine, indexMap]
  · rw [if_neg hc, hr]
    split_ifs with h
    · rw [reindex_eq_empty w hw f h, hu hc]
      congr 1
      funext i
      ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine]
    · rfl

/-- The family of prisms of a family with empty boundary, the grid moving by the mass of the
collapsed vertices scaled by a weight on the parameters. -/
def weightedPrism (hw : w.HasEmptyBoundary) (ρ : C(TopologicalSimplex b.len, unitInterval)) :
    InjectiveReplacement.Family (PBord (d + r)) j (SSet.stdSimplex.obj b) := by
  refine ⟨fun q τ c ↦
    { app := fun L ↦ ↾fun x ↦ prismValue w e (SSet.stdSimplex.objEquiv x.1)
        (ρ.comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1)) *
          (collapseMass τ c).comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.2)))
        (toVertex τ c (Fin.last q))
      naturality := fun L L' g ↦ ConcreteCategory.hom_ext _ _ fun x ↦ by
        refine Eq.trans ?_ (reindex_prismValue w e g.unop _ _ _).symm
        rw [ContinuousMap.mul_comp, ContinuousMap.comp_assoc, ContinuousMap.comp_assoc,
          ← TopologicalSimplex.map_comp, ← TopologicalSimplex.map_comp]
        rfl }, fun p q τ c θ ↦ ?_⟩
  · refine SSet.hom_ext fun L ↦ ConcreteCategory.hom_ext _ _ fun x ↦ ?_
    let c' := c ≫ InjectiveReplacement.firstMap τ θ
    let β := SSet.stdSimplex.objEquiv x.2
    let ρ' := ρ.comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1))
    show prismValue w e (SSet.stdSimplex.objEquiv x.1)
        (ρ' * (collapseMass τ c).comp (TopologicalSimplex.map (β ≫ θ)))
        (toVertex τ c (Fin.last q)) =
      BordismFamily.reindex (prismValue w e (SSet.stdSimplex.objEquiv x.1)
        (ρ' * (collapseMass (InjectiveReplacement.restrict τ θ) c').comp
          (TopologicalSimplex.map β))
        (toVertex (InjectiveReplacement.restrict τ θ) c' (Fin.last p)))
        _ _ (𝟙 _)
    have he : toVertex (InjectiveReplacement.restrict τ θ) c' (Fin.last p) ≫
        InjectiveReplacement.lastMap τ θ =
          toVertex τ c (Fin.last q) := by
      simp only [toVertex, c', Category.assoc]
      refine congrArg (c ≫ ·) ?_
      exact ((congrArg (τ.map _ ≫ ·) (τ.map_comp _ _).symm).trans (τ.map_comp _ _).symm)
    rw [map_prismValue w e hw _ _ _ _ fun h ↦ by
      rw [collapseMass_of_not _ _ h, ContinuousMap.const_comp]; ext s; simp, he,
      TopologicalSimplex.map_comp, ← ContinuousMap.comp_assoc, collapseMass_map]

/-- The family of prisms of a family with empty boundary. -/
abbrev prismFamily (hw : w.HasEmptyBoundary) :
    InjectiveReplacement.Family (PBord (d + r)) j (SSet.stdSimplex.obj b) :=
  weightedPrism w e hw (ContinuousMap.const _ 1)

/-- The prisms of the image under a map of indices which neither collapses nor revives a
direction. -/
theorem weightedPrism_mapIndex (hw : w.HasEmptyBoundary)
    (ρ : C(TopologicalSimplex b.len, unitInterval))
    {j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} (g : j ⟶ j')
    (hw' : (w.reindex g.1.toFun (indexMap g) (𝟙 b)).HasEmptyBoundary)
    (hg : ∀ (j'' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ) (c : j' ⟶ j''),
      IsCollapsed (g ≫ c) ↔ IsCollapsed c) :
    (weightedPrism w e hw ρ).mapIndex g =
      weightedPrism (w.reindex g.1.toFun (indexMap g) (𝟙 b)) e hw' ρ := by
  classical
  refine InjectiveReplacement.Family.ext' fun q τ c ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have hv : ∀ i, toVertex τ (g ≫ c) i = g ≫ toVertex τ c i := fun i ↦ Category.assoc _ _ _
  have hm : collapseMass τ (g ≫ c) = collapseMass τ c := by
    ext y
    show (∑ i, if IsCollapsed (toVertex τ (g ≫ c) i) then y.1 i else 0) =
      ∑ i, if IsCollapsed (toVertex τ c i) then y.1 i else 0
    exact Finset.sum_congr rfl fun i _ ↦ by rw [hv]; simp only [hg]
  show prismValue w e _ _ _ = prismValue _ e _ _ _
  rw [hm, hv]
  unfold prismValue
  simp only [hg]
  split
  · congr 1
    congr 1
    exact ((IntervalGrid.reindex_reindex _ _ _ _ _).trans (by rw [Category.comp_id]; rfl)).symm
  · rw [BordismFamily.reindex_reindex, Category.comp_id]
    rfl

/-- The prisms of a restriction along the parameters. -/
theorem weightedPrism_precomp (hw : w.HasEmptyBoundary)
    (ρ : C(TopologicalSimplex b.len, unitInterval)) {b' : SimplexCategory} (f : b' ⟶ b)
    (hw' : (w.reindex some (fun _ ↦ OrderHom.id) f).HasEmptyBoundary) :
    (weightedPrism w e hw ρ).precomp (SSet.stdSimplex.map f) =
      weightedPrism (w.reindex some (fun _ ↦ OrderHom.id) f) e hw'
        (ρ.comp (TopologicalSimplex.map f)) := by
  refine InjectiveReplacement.Family.ext' fun q τ c ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  show prismValue w e (SSet.stdSimplex.objEquiv x.1 ≫ f)
      (ρ.comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.1 ≫ f)) *
        (collapseMass τ c).comp (TopologicalSimplex.map (SSet.stdSimplex.objEquiv x.2))) _ =
    prismValue _ e _ _ _
  rw [TopologicalSimplex.map_comp, ← ContinuousMap.comp_assoc]
  unfold prismValue
  split
  · congr 1
    congr 1
    exact (IntervalGrid.reindex_reindex _ _ _ _ _).symm
  · rw [BordismFamily.reindex_reindex]
    rfl

/-- Along collapsed maps with the same maps of indices the prisms have the same image. -/
theorem weightedPrism_mapIndex_eq (hw : w.HasEmptyBoundary)
    (ρ : C(TopologicalSimplex b.len, unitInterval))
    {j' : SegalGamma × (MultiSimplex (d + r))ᵒᵖ} {c c' : j ⟶ j'} (hc : IsCollapsed c)
    (h : c.2 = c'.2) :
    (weightedPrism w e hw ρ).mapIndex c = (weightedPrism w e hw ρ).mapIndex c' := by
  classical
  have hc' : IsCollapsed c' := by unfold IsCollapsed; rw [← h]; exact hc
  refine InjectiveReplacement.Family.ext' fun q τ a ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  have hm : collapseMass τ (c ≫ a) = collapseMass τ (c' ≫ a) := by
    rw [collapseMass_of_first _ _ (hc.comp _), collapseMass_of_first _ _ (hc'.comp _)]
  have hv : (toVertex τ (c ≫ a) (Fin.last q)).2 = (toVertex τ (c' ≫ a) (Fin.last q)).2 := by
    show (c.2 ≫ a.2) ≫ _ = (c'.2 ≫ a.2) ≫ _
    rw [h]
  show prismValue w e _ _ _ = prismValue w e _ _ _
  unfold prismValue
  rw [hm, if_pos ((hc.comp _).comp _), if_pos ((hc'.comp _).comp _)]
  unfold indexMap
  rw [hv]

/-- Equal families with equal weights have equal prisms. -/
theorem weightedPrism_congr {w' : BordismFamily (d + r) j.1.card (fun i ↦ (j.2.unop i).len) b.len}
    {hw : w.HasEmptyBoundary} {hw' : w'.HasEmptyBoundary}
    {ρ ρ' : C(TopologicalSimplex b.len, unitInterval)} (h : w = w') (hρ : ρ = ρ') :
    weightedPrism w e hw ρ = weightedPrism w' e hw' ρ' := by
  subst h hρ
  rfl

/-- With weight zero the prisms are the constant family. -/
theorem weightedPrism_zero (hw : w.HasEmptyBoundary) :
    weightedPrism w e hw (ContinuousMap.const _ 0) =
      ((InjectiveReplacement.unit (PBord (d + r))).app j).app (op b) w := by
  refine InjectiveReplacement.Family.ext' fun q τ c ↦ SSet.hom_ext fun L ↦
    ConcreteCategory.hom_ext _ _ fun x ↦ ?_
  let f := SSet.stdSimplex.objEquiv x.1
  show prismValue w e f _ (toVertex τ c (Fin.last q)) =
    (w.reindex some (fun _ ↦ OrderHom.id) f).reindex _ (indexMap (toVertex τ c (Fin.last q))) (𝟙 _)
  rw [BordismFamily.reindex_reindex, Category.id_comp]
  refine Eq.trans ?_ (congrArg (fun φ ↦ w.reindex φ _ f)
    (funext fun β ↦ (Option.bind_some _ _).symm))
  unfold prismValue
  split_ifs with hc
  · show _ = w.reindex (toVertex τ c (Fin.last q)).1.toFun (indexMap (toVertex τ c (Fin.last q))) f
    rw [reindex_eq_empty w hw f hc, ContinuousMap.const_comp]
    congr 1
    funext i
    ext t s <;> simp [IntervalGrid.combine, IntervalFamily.combine]
  · rfl

end

end Canon.Bordism
