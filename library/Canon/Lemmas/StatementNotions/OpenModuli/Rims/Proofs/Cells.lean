/-
The functor of the system of discs respects rims.
-/
import Canon.Lemmas.FurtherNotions.CircleCap.Rims.Summand
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.StripCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.UnionLists
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.ShapeRims
import Canon.Lemmas.StatementNotions.OpenModuli.Rims.Sieves
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Joins

/-!
# Rims and the functor of the system of discs

The system of discs sends the chain of a list of discs and edges to chains of surfaces that are
glued as the list says. So it respects the rims.

## Main results

* `StatementNotions.OpenModuli.mem_shapedChains`: the values of lists.
* `StatementNotions.OpenModuli.functor_map_proj`: the projection to the lists with a property
  corresponds to that to the surfaces that are glued as such lists say.
* `StatementNotions.OpenModuli.functor_map_rimsProj`: the case of lists with given rims.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace ChainFactorization.Disc

open CellList CellItem

variable {L : Type u} (g : Disc L)

/-- The slots of the open boundaries of a generating disc. -/
def slot : Fin (openBoundary g.source).numOpen ⊕ Fin (openBoundary g.target).numOpen → ℕ :=
  Sum.elim Fin.val fun o => g.source.length + o.val

/-- The slot of `e'` follows that of `e`. -/
def Follows (e e' : Fin (openBoundary g.source).numOpen ⊕ Fin (openBoundary g.target).numOpen) :
    Prop :=
  g.slot e' = g.slot e + 1 ∨ g.slot e' = 0 ∧ g.slot e + 1 = g.source.length + g.target.length

/-- **A generating disc** is a disc whose open boundaries follow one another as their slots. -/
theorem isDiscs_cell
    {π : Equiv.Perm (Fin (openBoundary g.source).numOpen ⊕ Fin (openBoundary g.target).numOpen)}
    (h : ∀ e e', g.Follows e e' → π e = e') : g.cell.IsDiscs π (g.cell.filterMap freeLabel) := by
  have hl := g.isNodal_cell
  have hend {e a} (ha : g.cell.HasEnd e a) : a = g.slot e := by
    rcases e with o | o <;> simp [HasEnd, cell] at ha <;> exact ha.symm
  refine hl.isDiscs rfl (fun a b => by simp [cell]) fun {e e' a} ha hb => h e e' ?_
  have hlt : g.slot e + 1 ≤ g.source.length + g.target.length := by
    rcases e with o | o
    · exact o.2.trans_le (Nat.le_add_right _ _)
    · exact Nat.add_lt_add_left o.2 _
  have hw : disc (g.branes.zipIdx.map fun p => (p.2, some p.1)) ∈ g.cell := List.mem_cons_self
  have h1 := next_getElem hl.nodup_slots hw (i := g.slot e) (by simpa [g.length_branes] using hlt)
  rw [List.getElem_map, List.getElem_zipIdx, List.getElem_map, List.getElem_zipIdx] at h1
  simp only [zero_add, List.length_map, List.length_zipIdx, g.length_branes] at h1
  rw [← hend ha, hend hb, hend ha] at h1
  obtain h2 | h2 := hlt.lt_or_eq
  · exact .inl (h1.trans (Nat.mod_eq_of_lt h2))
  · exact .inr ⟨h1.trans (h2 ▸ Nat.mod_self _), h2⟩

end ChainFactorization.Disc

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily TheoryCalabiYau DGSymmetricMonoidalCategory

variable {L : Type u}

section Parts

variable (T : OrientationTheory L) {α β γ : OpenBoundary L}

/-- The simplices of surfaces with a property that does not depend on the parameter. -/
def surfacePart {Q : SurfaceFamily α.1 β.1 0 → Prop} (hQ : ∀ X, Q X → Q (X.comap id)) :
    ((fillingFlags T).hom α β).simplices.Subcomplex where
  obj c := {σ | ∃ x : FlaggedFamily T α.1 β.1 0 (Fin (c.unop.len + 1)), Q x.surface ∧
    flagClass x = σ}
  map θ := by
    rintro _ ⟨x, hx, rfl⟩
    exact ⟨x.pull id θ.unop.toOrderHom, hQ _ hx, (map_flagClass θ.unop x).symm⟩

/-- The simplices of surfaces that are glued as a list says. -/
def shapePart (l : CellList α.1 β.1) : ((fillingFlags T).hom α β).simplices.Subcomplex :=
  surfacePart T (Q := fun X => ∃ q, X.HasShape l q) fun _ ⟨q, h⟩ => ⟨q, h.comap id⟩

/-- The simplices of unions of discs whose open boundaries have the same order as in a list. -/
def discsPart (l : CellList α.1 β.1) : ((fillingFlags T).hom α β).simplices.Subcomplex :=
  surfacePart T (Q := fun X => (∀ x : X.carrier, SimplyConnectedSpace (connectedComponent x)) ∧
    ∃ s, l.IsDiscs X.next.symm s) fun X h => ⟨h.1, X.next_comap id ▸ h.2⟩

variable {T} {K : Type u} [CommRing K] {d : ℤ} {α' β' : OpenBoundary L}

theorem partChains_discsPart_le (l : CellList α.1 β.1) :
    partChains K d (discsPart T l) ≤ partChains K d (shapePart T l) := by
  refine Submodule.span_le.2 ?_
  rintro _ ⟨n, _, ⟨x, ⟨hx, s, h⟩, rfl⟩, rfl⟩
  exact chain_mem_partChains ⟨x, exists_hasShape_of_isDiscs h hx, rfl⟩

/-- Composites are glued as the composites of lists. -/
theorem cross_comp_mem {l : CellList α.1 β.1} {r : CellList β.1 γ.1} (hl : l.IsNodal)
    (hr : r.IsNodal) {x : ((fillingFlags T).hom α β).Chains K d}
    {y : ((fillingFlags T).hom β γ).Chains K d} (hx : x ∈ partChains K d (shapePart T l))
    (hy : y ∈ partChains K d (shapePart T r)) : ((fillingFlags T).comp α β γ).cross K d y x ∈
      partChains K d (shapePart T (CellList.openGlue l r)) := by
  refine OrientedPairing.cross_mem_partChains _ ?_ hy hx
  rintro n _ _ ⟨y, ⟨q', hy⟩, rfl⟩ ⟨x, ⟨q, hx⟩, rfl⟩
  obtain ⟨z, i, j, hz⟩ := FlaggedFamily.exists_isComposite x y
  exact ⟨z, hz.1.exists_hasShape hx hy hl hr, (comp_flagClass hz).symm⟩

/-- Unions of unions of discs. -/
theorem cross_union_mem {l : CellList α.1 β.1} {r : CellList α'.1 β'.1}
    {x : ((fillingFlags T).hom α β).Chains K d} {y : ((fillingFlags T).hom α' β').Chains K d}
    (hx : x ∈ partChains K d (discsPart T l)) (hy : y ∈ partChains K d (discsPart T r)) :
    ((fillingFlags T).union α β α' β').cross K d x y ∈
      partChains K d (discsPart T (α := α.union α') (β := β.union β') (l.disjointUnion r)) := by
  refine OrientedPairing.cross_mem_partChains _ ?_ hx hy
  rintro n _ _ ⟨x, ⟨hx, s, hl⟩, rfl⟩ ⟨y, ⟨hy, s', hr⟩, rfl⟩
  obtain ⟨z, i, j, hz⟩ := FlaggedFamily.exists_isUnion x y
  exact ⟨z, ⟨hz.1.simplyConnectedSpace hx hy, _, isDiscs_disjointUnion hl hr
    (fun e => z.surface.next.symm_apply_eq.2 ((congrArg _
      (x.surface.next.apply_symm_apply e).symm).trans (hz.1.next_left _).symm))
    fun e => z.surface.next.symm_apply_eq.2 ((congrArg _
      (y.surface.next.apply_symm_apply e).symm).trans (hz.1.next_right _).symm)⟩,
    (union_flagClass hz).symm⟩

end Parts

section Generators

variable {K : Type u} [Field K] {d : ℤ} {g : Disc L}
  {Q : SurfaceFamily (openBoundary g.source) (openBoundary g.target) 0 → Prop}

/-- The values of the small discs. -/
theorem smallDisc_mem_surfacePart (hg : Universal.IsSmall g)
    (h2 : g.source.length + g.target.length ≤ 2) (hQ : ∀ X, Q X → Q (X.comap id))
    (h : ∀ X : SurfaceFamily (openBoundary g.source) (openBoundary g.target) 0,
      SimplyConnectedSpace X.carrier → (∀ e e', g.Follows e e' → X.next e' = e) → Q X) :
    Universal.smallDisc K d g ∈ partChains K d (surfacePart (orientationTheory L)
      (α := Universal.seqBoundary g.source) (β := Universal.seqBoundary g.target) hQ) := by
  obtain ⟨x, hx, h'⟩ := Universal.exists_smallDisc_eq (K := K) (d := d) hg
  refine (congrArg (· ∈ partChains K d _) h').mpr
    (chain_mem_partChains ⟨x, h _ hx fun e e' he => ?_, rfl⟩)
  by_cases hne : e' = e
  · subst hne
    refine Fintype.card_le_one_iff.1 ?_ _ _
    rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin]
    show g.source.length + g.target.length ≤ 1
    unfold Disc.Follows at he
    omega
  · exact x.surface.next_eq_of_ne h2 hne

/-- **The values of the generating discs** are chains of discs with the same order of the open
boundaries. -/
theorem disc_mem_surfacePart (hQ : ∀ X, Q X → Q (X.comap id))
    (h : ∀ X : SurfaceFamily (openBoundary g.source) (openBoundary g.target) 0,
      SimplyConnectedSpace X.carrier → (∀ e e', g.Follows e e' → X.next e' = e) → Q X) :
    (Universal.contraction L K d).disc g ∈ partChains K d (surfacePart (orientationTheory L)
      (α := Universal.seqBoundary g.source) (β := Universal.seqBoundary g.target) hQ) := by
  rcases g with ⟨P, hP⟩ | p | ⟨p, q⟩ | ⟨p, q⟩
  · refine (Submodule.span_le (p := partChains K d _)).2 ?_
      ((Universal.contraction L K d).mult_mem P hP)
    rintro _ ⟨n, _, ⟨x, hx, -, rfl⟩, rfl⟩
    refine chain_mem_partChains ⟨x, h _ hx.simplyConnectedSpace fun e e' he => hx.next_eq ?_, rfl⟩
    unfold Disc.Follows at he
    have hN : ((Disc.mult P hP).target.length) = 1 := rfl
    rcases e with ⟨i, hi⟩ | ⟨i, hi⟩ <;> rcases e' with ⟨j, hj⟩ | ⟨j, hj⟩
    all_goals
      simp only [Disc.slot, sideMark, openBoundary, hN, Sum.elim_inl, Sum.elim_inr, Sum.isRight_inl,
        Sum.isRight_inr, Sum.isLeft_inl, Sum.isLeft_inr, one_ne_zero, false_and, if_false, if_true,
        Bool.false_eq_true] at hi hj he ⊢
      omega
  · exact smallDisc_mem_surfacePart (g := .unit p) trivial one_le_two hQ h
  · exact smallDisc_mem_surfacePart (g := .pairing p q) trivial le_rfl hQ h
  · exact smallDisc_mem_surfacePart (g := .copairing p q) trivial le_rfl hQ h

theorem disc_mem_discsPart (g : Disc L) : (Universal.contraction L K d).disc g ∈
    partChains K d (discsPart (orientationTheory L) (α := Universal.seqBoundary g.source)
      (β := Universal.seqBoundary g.target) g.cell) :=
  disc_mem_surfacePart _ fun X hX h => ⟨fun z => by
    rw [PreconnectedSpace.connectedComponent_eq_univ z]
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace,
      _, g.isDiscs_cell fun e e' he => X.next.symm_apply_eq.2 (h e e' he).symm⟩

variable [CharZero K] (D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d)
  {X Y Z : Open K d L}

/-- The values of strips are chains of strips. -/
theorem functor_map_relabelHom_mem (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    D.functor.map (relabelHom e : X ⟶ Y) ∈ partChains K d (discsPart (orientationTheory L)
      (α := boundaryType X) (β := boundaryType Y)
        (CellList.relabelling _ _ e.closed e.intervals)) := by
  obtain ⟨s, hs, es⟩ := Universal.exists_strips_eq_vertex (T := orientationTheory L) (K := K)
    (d := d) (X := Universal.baseObj X) (Y := Universal.baseObj Y) e
  have hn := hs.1.next_eq
  exact (congrArg (· ∈ partChains K d _) ((D.value_relabelHom e).trans es)).mpr
    (chain_mem_partChains ⟨s, ⟨fun x => (hs.1.components x).1, 0,
      CellList.isDiscs_relabelling X.property e
        (fun o => s.surface.next.symm_apply_eq.2 (hn o).2.symm)
        fun o => s.surface.next.symm_apply_eq.2 (hn o).1.symm⟩, rfl⟩)

variable (X Y) in
/-- The sums of lists whose values are chains of surfaces that are glued as the lists say. -/
def shapedChains : Submodule K (X ⟶ Y) :=
  Submodule.span K {φ | ∃ l : CellList X.obj.boundary Y.obj.boundary, l.IsNodal ∧
    φ = ObjectProperty.homMk (chainClass K d l) ∧ D.functor.map φ ∈ partChains K d
      (shapePart (orientationTheory L) (α := boundaryType X) (β := boundaryType Y) l)}

theorem relabelHom_mem_shapedChains (e : BoundaryIso X.obj.boundary Y.obj.boundary) :
    relabelHom e ∈ shapedChains D X Y :=
  Submodule.subset_span ⟨_, CellList.isNodal_relabelling _ _ e.closed e.intervals e.src_eq
    e.tgt_eq, rfl, partChains_discsPart_le _ (functor_map_relabelHom_mem D e)⟩

variable {D}

theorem comp_mem_shapedChains {φ : X ⟶ Y} {ψ : Y ⟶ Z} (hφ : φ ∈ shapedChains D X Y)
    (hψ : ψ ∈ shapedChains D Y Z) : φ ≫ ψ ∈ shapedChains D X Z := by
  induction hφ using Submodule.span_induction with
  | zero => exact Limits.zero_comp (f := ψ) ▸ zero_mem _
  | add φ φ' _ _ h h' => exact Preadditive.add_comp _ _ _ φ φ' ψ ▸ add_mem h h'
  | smul k φ _ h => exact Linear.smul_comp _ _ _ k φ ψ ▸ Submodule.smul_mem _ k h
  | mem φ h =>
    obtain ⟨l, hl, hφ, h⟩ := h
    induction hψ using Submodule.span_induction with
    | zero => exact Limits.comp_zero (f := φ) ▸ zero_mem _
    | add ψ ψ' _ _ h h' => exact Preadditive.comp_add _ _ _ φ ψ ψ' ▸ add_mem h h'
    | smul k ψ _ h => exact Linear.comp_smul _ _ _ φ k ψ ▸ Submodule.smul_mem _ k h
    | mem ψ h' =>
      obtain ⟨r, hr, hψ, h'⟩ := h'
      refine Submodule.subset_span ⟨CellList.openGlue l r, hl.openGlue Y.property hr, ?_, ?_⟩
      · subst hφ hψ
        exact InducedCategory.hom_ext ((glueChain_chainClass hl hr).trans
          (glueSum_eq_chainClass K d Y.property l r))
      · have e : D.functor.map (φ ≫ ψ) = ((fillingFlags (orientationTheory L)).comp (boundaryType X)
          (boundaryType Y) (boundaryType Z)).cross K d (D.functor.map ψ) (D.functor.map φ) :=
          D.value_comp φ ψ
        rw [e]
        exact cross_comp_mem (α := boundaryType X) (β := boundaryType Y) (γ := boundaryType Z) hl hr
          h h'

/-- A generating disc beside intervals. -/
theorem discHom_mem_shapedChains {g : Disc L} (hg : D.disc g ∈ partChains K d
      (discsPart (orientationTheory L) (α := Universal.seqBoundary g.source)
        (β := Universal.seqBoundary g.target) g.cell)) (a : List (L × L)) :
    discHom g a ∈ shapedChains D (openObject (a ++ g.source)) (openObject (a ++ g.target)) := by
  have h : discHom g a = appendInv a g.source ≫
      tensorHom (𝟙 (openObject a : Open K d L)) (discCell g) ≫ appendHom a g.target := by
    rw [← appendHom_discHom, ← Category.assoc, appendInv_appendHom, Category.id_comp]
  rw [h]
  refine comp_mem_shapedChains (relabelHom_mem_shapedChains D _)
    (comp_mem_shapedChains ?_ (relabelHom_mem_shapedChains D _))
  let e := BoundaryIso.refl (openBoundary a)
  let l := CellList.relabelling (openBoundary a) (openBoundary a) e.closed e.intervals
  let α := Universal.seqBoundary a
  let σ := Universal.seqBoundary g.source
  let τ := Universal.seqBoundary g.target
  let φ : (openObject a : Open K d L) ⟶ openObject a := relabelHom e
  have h1 : D.functor.map (tensorHom φ (discCell g)) ∈ partChains K d
      (discsPart (orientationTheory L) (α := α.union σ) (β := α.union τ)
        (l.disjointUnion g.cell)) := by
    have h2 := cross_union_mem (α := α) (β := α) (α' := σ) (β' := τ) (l := l)
      (functor_map_relabelHom_mem D (X := openObject a) (Y := openObject a) e)
      ((congrArg (· ∈ partChains K d _) (D.functor_map_discCell g)).mpr
        (Submodule.smul_mem _ (g.weight : K) hg))
    exact (congrArg (· ∈ partChains K d _) (D.value_tensorHom φ (discCell g))).mpr h2
  have h2 := (CellList.isNodal_relabelling _ _ e.closed _ e.src_eq e.tgt_eq).disjointUnion
    g.isNodal_cell
  have h3 := tensorHom_chainClass (K := K) (d := d) (X := openObject a) (Y := openObject a)
    (X' := openObject g.source) (Y' := openObject g.target) l g.cell
  rw [← relabelHom_refl]
  refine Submodule.subset_span ⟨l.disjointUnion g.cell, h2, h3, ?_⟩
  exact partChains_discsPart_le _ h1

/-- **Every chain of open surfaces** is a sum of lists whose values are chains of surfaces that are
glued as the lists say. -/
theorem mem_shapedChains (φ : X ⟶ Y) :
    φ ∈ shapedChains (Universal.contraction L K d).discSystem X Y := by
  induction φ using Universal.open_induction with
  | zero => exact zero_mem _
  | add h h' => exact add_mem h h'
  | smul r h => exact Submodule.smul_mem _ r h
  | comp h h' => exact comp_mem_shapedChains h h'
  | @perm a b σ =>
    exact relabelHom_mem_shapedChains (X := openObject a) (Y := openObject b) _ σ.boundaryIso
  | disc g a => exact discHom_mem_shapedChains (disc_mem_discsPart g) a

end Generators

/-- The simplices of surfaces in a part. -/
theorem flagClass_mem_fillingClasses_iff {T : OrientationTheory L} {α β : OpenBoundary L} {n : ℕ}
    {P : ModuliPart α.1 β.1} {x : FlaggedFamily T α.1 β.1 0 (Fin (n + 1))} :
    (P.fillingClasses T).mem (flagClass x) ↔ P.mem x.surface :=
  ((P.flagged T).components.restrict simplexPreord).mem_classes_iff (x := x)

section Projections

open FurtherNotions.CircleCap

variable {K : Type u} [Field K] [CharZero K] {d : ℤ} {X Y : Open K d L}

/-- **The functor of the system of discs respects parts** that properties of lists describe. -/
theorem functor_map_proj (P : ModuliPart X.obj.boundary Y.obj.boundary)
    {Q : CellList X.obj.boundary Y.obj.boundary → Prop} (hQ : IsInvariant Q)
    (hP : ∀ {l : CellList X.obj.boundary Y.obj.boundary} {n : ℕ}
      {S : SurfaceFamily X.obj.boundary Y.obj.boundary n} {q}, l.IsNodal → S.HasShape l q →
        (P.mem S ↔ Q l)) (φ : X ⟶ Y) :
    (Universal.contraction L K d).discSystem.functor.map
        (ObjectProperty.homMk (hQ.proj K d φ.hom) : X ⟶ Y) =
      (P.fillingClasses (α := boundaryType X) (β := boundaryType Y) (orientationTheory L)).proj K d
        ((Universal.contraction L K d).discSystem.functor.map φ) := by
  let A := P.fillingClasses (α := boundaryType X) (β := boundaryType Y) (orientationTheory L)
  let F := DerivedExtension.mapLinear (Universal.contraction L K d).discSystem.functor X Y
  let p : (X ⟶ Y) →ₗ[K] (X ⟶ Y) := (fullHom _ X Y).symm.toLinearMap ∘ₗ hQ.proj K d ∘ₗ
    (fullHom _ X Y).toLinearMap
  refine LinearMap.eqOn_span (f := F ∘ₗ p) (g := A.proj K d ∘ₗ F) ?_ (mem_shapedChains φ)
  rintro _ ⟨l, hl, rfl, h⟩
  show F (p (ObjectProperty.homMk (chainClass K d l))) =
    A.proj K d (F (ObjectProperty.homMk (chainClass K d l)))
  by_cases hJ : Q l
  · rw [show p (ObjectProperty.homMk (chainClass K d l)) = _ from
      ObjectProperty.hom_ext _ (hQ.proj_chainClass hl hJ)]
    refine Cone.partChains_eq (f := .id) (g := A.proj K d) ?_ h
    rintro n _ ⟨x, ⟨q, hx⟩, rfl⟩
    exact (OrientedSimplicialSet.Part.proj_chain
      (flagClass_mem_fillingClasses_iff.2 ((hP hl hx).2 hJ))).symm
  · rw [show p (ObjectProperty.homMk (chainClass K d l)) = 0 from
      ObjectProperty.hom_ext _ (hQ.proj_chainClass_of_not hl hJ), map_zero]
    refine Cone.partChains_eq (f := 0) (g := A.proj K d) ?_ h
    rintro n _ ⟨x, ⟨q, hx⟩, rfl⟩
    exact (OrientedSimplicialSet.Part.proj_chain_of_not
      (mt flagClass_mem_fillingClasses_iff.1 (mt (hP hl hx).1 hJ))).symm

/-- **The functor of the system of discs respects rims.** -/
theorem functor_map_rimsProj (J : Set (Fin Y.obj.boundary.numOpen)) (φ : X ⟶ Y) :
    (Universal.contraction L K d).discSystem.functor.map
        (ObjectProperty.homMk (rimsProj K d X.obj.boundary J φ.hom) : X ⟶ Y) =
      ((fillingRims (orientationTheory L) (β := boundaryType Y) J).part (boundaryType X)).proj K d
        ((Universal.contraction L K d).discSystem.functor.map φ) :=
  functor_map_proj (rimsPart _ J) isInvariant_hasRims (fun hl h => h.hasRims_iff hl) φ

end Projections

end StatementNotions.OpenModuli
