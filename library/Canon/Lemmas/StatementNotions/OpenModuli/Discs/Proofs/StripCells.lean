/-
Strips and copairings as discs with values.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Cuts.Proofs.Decompose
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Dissection
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.DiscContraction

/-!
# The values of strips

Strips have one filling system only. So their values under a system of discs are cells if they are
multiples of the chains of strips. This holds for the strips that rename open boundaries, and for
the copairings of the system that comes from the contraction of the chains of discs.

## Main results

* `StatementNotions.OpenModuli.DiscCells.exists_of_vertex`: surfaces with one filling system.
* `StatementNotions.OpenModuli.DiscCells.exists_strips`
* `StatementNotions.OpenModuli.DiscCells.exists_copairing`
-/

open CategoryTheory Simplicial ChainFactorization TheoryCalabiYau Set Manifold

universe u

noncomputable section

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u} {α β : OpenClosedBoundary L}

/-- Strips that rename open boundaries are discs with two open boundaries. -/
theorem isDiscs_relabelling (hα : α.numClosed = 0) (e : BoundaryIso α β)
    {π : Equiv.Perm (Fin α.numOpen ⊕ Fin β.numOpen)} (h : ∀ o, π (.inl o) = .inr (e.intervals o))
    (h' : ∀ o, π (.inr (e.intervals o)) = .inl o) :
    (relabelling α β e.closed e.intervals).IsDiscs π 0 := by
  have hl := isNodal_relabelling _ _ e.closed e.intervals e.src_eq e.tgt_eq
  have hα' : List.finRange α.numClosed = [] := List.finRange_eq_nil_iff.2 hα
  have hin : ∀ o a, openIn o a ∈ relabelling α β e.closed e.intervals → a = 2 * (2 * o.val) := by
    intro o a
    simp +contextual [relabelling, hα']
  have hout : ∀ o a, openOut (e.intervals o) a ∈ relabelling α β e.closed e.intervals →
      a = 2 * (2 * o.val + 1) := by
    intro o a
    simp +contextual [relabelling, hα']
  have hw : ∀ o : Fin α.numOpen, disc [(2 * (2 * o.val), some (α.tgt o)),
      (2 * (2 * o.val + 1), some (α.src o))] ∈ relabelling α β e.closed e.intervals :=
    fun o => List.mem_append_left _ (List.mem_flatMap.2 ⟨o, List.mem_finRange o, by simp⟩)
  refine ⟨hl, fun a b => ?_, fun x a b ha hb => ?_, ?_⟩
  · simp [relabelling]
  · rcases x with o | o
    · rw [h] at hb
      rw [hin o a ha, hout o b hb]
      exact next_getElem hl.nodup_slots (hw o) (i := 0) (by simp)
    · obtain ⟨o, rfl⟩ := e.intervals.surjective o
      rw [h'] at hb
      rw [hout o a ha, hin o b hb]
      simpa using next_getElem hl.nodup_slots (hw o) (i := 1) (by simp)
  · simp [relabelling, freeLabel, List.filterMap_flatMap, List.filterMap_cons]

/-- A disc with two outgoing boundaries. -/
theorem isDiscs_copairing (p q : L)
    {π : Equiv.Perm (Fin (openBoundary ([] : List (L × L))).numOpen ⊕
      Fin (openBoundary [(p, q), (q, p)]).numOpen)}
    (h : π (.inr (0 : Fin 2)) = .inr (1 : Fin 2)) (h' : π (.inr (1 : Fin 2)) = .inr (0 : Fin 2)) :
    ((Disc.copairing p q).cellBeside [] : CellList (openBoundary [])
      (openBoundary [(p, q), (q, p)])).IsDiscs π 0 := by
  let l : CellList (openBoundary []) (openBoundary [(p, q), (q, p)]) :=
    [disc [(1, some p), (3, some q)], openOut (0 : Fin 2) 1, openOut (1 : Fin 2) 3]
  have hl : l.IsNodal := (Disc.copairing p q).isNodal_cellBeside []
  have hmem : ∀ x ∈ l, x = disc [(1, some p), (3, some q)] ∨
      ∃ k : Fin 2, x = openOut k (2 * k.val + 1) := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl rfl
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inr ⟨0, rfl⟩
    · exact .inr ⟨1, List.mem_singleton.1 hx⟩
  have hout : ∀ (k : Fin 2) a, l.HasEnd (.inr k) a → a = 2 * k.val + 1 := fun k a hk => by
    rcases hmem _ hk with hk | ⟨k', hk⟩ <;> cases hk
    rfl
  have hn := fun i hi => next_getElem hl.nodup_slots List.mem_cons_self (i := i) hi
  refine (⟨hl, fun a b hab => ?_, fun x a b ha hb => ?_, rfl⟩ : l.IsDiscs π 0)
  · rcases hmem _ hab with hk | ⟨k', hk⟩ <;> cases hk
  · rcases x with x | x
    · exact x.elim0
    · rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) x with rfl | rfl
      · rw [hout 0 a ha, hout 1 b ((congrArg (l.HasEnd · b) h).mp hb)]
        exact hn 0 (by simp)
      · rw [hout 1 a ha, hout 0 b ((congrArg (l.HasEnd · b) h').mp hb)]
        exact (hn 1 (by simp)).trans (by simp)

end ChainFactorization.CellList

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily Finsupp

section Cell

variable {P : Type u} [PartialOrder P] [Subsingleton P] {K : Type u} [Field K] [CharZero K]
  {dim : P → ℕ}

/-- In the nerve of one element all chains that are not zero are cells. -/
theorem IsCell.of_subsingleton (h : HasSphericalLinks K dim) (b : P)
    {x : (ofSSet (nerve P)).Chains K 0} (hx : x ≠ 0) : IsCell dim b x := by
  obtain ⟨k, rfl⟩ := exists_eq_smul_chain b x
  refine ⟨hx, single [] k, mem_linkCycles.2 ⟨single_mem_supported K k ⟨.nil, by simp⟩,
    single_mem_supported K k ?_, by simp [listBoundary, faces]⟩, ?_⟩
  · by_contra h0
    obtain ⟨c, hc, -⟩ := h.exists_isAcyclicSet b (Ne.symm h0)
    exact hc.ne (Subsingleton.elim _ _)
  · rw [map_smul, toLists_chain K (σ := (ComposableArrows.mk₀ b : (nerve P) _⦋0⦌))
      (SSet.nondegenerate_zero _ ▸ trivial), List.ofFn_succ, List.ofFn_zero, smul_single,
      smul_eq_mul, mul_one, listCone_single]
    rfl

end Cell

namespace SurfaceFamily

variable {L : Type u} {α β : OpenClosedBoundary L} {n : ℕ} {X : SurfaceFamily α β n}
  {e : BoundaryIso α β}

/-- The components of thin strips. -/
theorem IsStrip.components (h : IsStrip e X) (x : X.carrier) :
    SimplyConnectedSpace (connectedComponent x) ∧ (X.endsAt x).Nonempty := by
  let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
  obtain ⟨k, z, rfl⟩ := h.2 b x
  have hk := (X.isCollar_incoming k).isEmbeddingFamily.isOpenEmbedding b
  have h1 : IsClopen (range (X.incoming k b)) := by
    refine ⟨isOpen_compl_iff.1 ?_, hk.isOpen_range⟩
    have h2 : (range (X.incoming k b))ᶜ = ⋃ l : {l // l ≠ k}, range (X.incoming l b) := by
      ext y
      constructor
      · intro hy
        obtain ⟨l, hl⟩ := h.2 b y
        exact mem_iUnion.2 ⟨⟨l, fun hlk => hy (hlk ▸ hl)⟩, hl⟩
      · rintro hy ⟨w, rfl⟩
        obtain ⟨l, v, hv⟩ := mem_iUnion.1 hy
        exact X.incoming_ne l k l.2 b v w hv
    rw [h2]
    exact isOpen_iUnion fun l =>
      ((X.isCollar_incoming l).isEmbeddingFamily.isOpenEmbedding b).isOpen_range
  have h3 : connectedComponent (X.incoming k b z) = range (X.incoming k b) :=
    (h1.connectedComponent_subset ⟨z, rfl⟩).antisymm
      ((isPreconnected_range hk.continuous).subset_connectedComponent ⟨z, rfl⟩)
  refine ⟨?_, .inl k, (mem_endsAt_iff b z).2 mem_connectedComponent⟩
  rw [h3]
  exact hk.isEmbedding.toHomeomorph.symm.toHomotopyEquiv.simplyConnectedSpace

/-- The order of the open boundaries of thin strips. -/
theorem IsStrip.next_eq (h : IsStrip e X) (k : Fin α.numOpen) :
    X.next (.inl k) = .inr (e.intervals k) ∧ X.next (.inr (e.intervals k)) = .inl k :=
  ⟨next_eq_iff.2 (h.side_eq k false).symm, next_eq_iff.2 (h.side_eq k true)⟩

/-- In a disc with two open boundaries each follows the other one. -/
theorem next_eq_of_ne (X : SurfaceFamily α β n) [SimplyConnectedSpace X.carrier]
    (h : α.numOpen + β.numOpen ≤ 2) {e e' : Fin α.numOpen ⊕ Fin β.numOpen} (he : e ≠ e') :
    X.next e = e' := by
  by_contra h1
  have h2 := (isCycleOn_next (X := X)).apply_ne (Finset.univ_nontrivial_iff.2 ⟨e, e', he⟩)
    (Finset.mem_univ e)
  have h3 := Fintype.two_lt_card_iff.2 ⟨e, e', X.next e, he, h2.symm, Ne.symm h1⟩
  rw [Fintype.card_sum, Fintype.card_fin, Fintype.card_fin] at h3
  omega

end SurfaceFamily

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- **Surfaces with one filling system** have chains that are cells. -/
theorem exists_isCell_of_joined {α β : OpenBoundary L}
    {x y : FlaggedFamily (orientationTheory L) α.1 β.1 0 (Fin (0 + 1))}
    (h : (flagSystem (orientationTheory L)).joined α β (.of (Fin (0 + 1))) x y)
    [Subsingleton y.surface.Fillings] :
    ∃ c : (ofSSet (nerve (ULift.{u} y.surface.Fillings))).Chains K 0,
      (y.surface.allFillings y.orientation).chains (α := α) (β := β) K d c =
        chain K d (flagClass x) ∧ ∀ dim A, HasSphericalLinks K dim → IsCell dim A c := by
  let A : y.surface.Fillings := ⟨_, y.isFilling_flag 0⟩
  have hA : y.surface.constFilling (α := α) (γ := β) A y.orientation (Fin (0 + 1)) = y :=
    FlaggedFamily.ext_flag rfl rfl fun i => congrArg y.flag (Subsingleton.elim (α := Fin 1) _ _)
  let z : (ofSSet (nerve (ULift.{u} y.surface.Fillings))).Chains K 0 :=
    chain K 0 (X := ofSSet (nerve _)) (n := 0) (ComposableArrows.mk₀ (ULift.up A))
  have hz : z ≠ 0 := fun h0 => one_ne_zero (single_eq_zero.1 ((toLists_chain K
    (σ := (ComposableArrows.mk₀ (ULift.up A) : (nerve (ULift.{u} y.surface.Fillings)) _⦋0⦌))
      (SSet.nondegenerate_zero _ ▸ trivial)).symm.trans ((congrArg _ h0).trans (map_zero _))))
  obtain ⟨c, hc, h1⟩ := exists_chains_eq_smul (K := K) (d := d) (α := α) (γ := β) A y.orientation hz
  rw [hA, ← flagClass_eq.2 h] at h1
  refine ⟨c⁻¹ • z, ?_, fun dim A hdim => .of_subsingleton hdim _ (smul_ne_zero (inv_ne_zero hc) hz)⟩
  rw [map_smul, h1, smul_smul, inv_mul_cancel₀ hc, one_smul]

variable {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X Y : Open K d L}

/-- **Surfaces with one filling system**: if the value of a list is the chain of a union of discs
with two open boundaries, then it is a cell. -/
theorem DiscCells.exists_of_vertex {l : CellList (boundaryType X).1 (boundaryType Y).1}
    {x : FlaggedFamily (orientationTheory L) (boundaryType X).1 (boundaryType Y).1 0 (Fin (0 + 1))}
    (hx : ∀ p : x.surface.carrier,
      SimplyConnectedSpace (connectedComponent p) ∧ (x.surface.endsAt p).Nonempty)
    (h2 : ∀ e, x.surface.next (x.surface.next e) = e) (hl : l.IsDiscs x.surface.next.symm 0)
    {k : K} (hk : k ≠ 0) (h : D.functor.map (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) =
      k • Universal.vertex (X := Universal.baseObj X) (Y := Universal.baseObj Y) x) :
    ∃ W : DiscCells D X Y, W.free = 0 ∧ W.surface.next = x.surface.next := by
  have huniv : ∀ {S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0}, (∀ p : S.carrier,
      SimplyConnectedSpace (connectedComponent p) ∧ (S.endsAt p).Nonempty) →
        (∀ e, S.next (S.next e) = e) → ∀ {A}, S.IsFilling A → A = univ := fun hS h2 _ hA =>
    univ_subset_iff.1 (leastArcs_eq_univ_of_next_next hS h2 ▸ hA.leastArcs_subset)
  obtain ⟨y, hxy, hy, hyc, hn, hf⟩ := exists_joined_isThick_of_components (x := x)
    (R := Set.Nonempty) hx fun k => (huniv hx h2 (x.isFilling_flag k)).trans
      (leastArcs_eq_univ_of_next_next hx h2).symm
  have h2' : ∀ e, y.surface.next (y.surface.next e) = e := fun e => by rw [hn, h2]
  have : Subsingleton y.surface.Fillings :=
    ⟨fun A A' => Subtype.ext ((huniv hyc h2' A.2).trans (huniv hyc h2' A'.2).symm)⟩
  obtain ⟨c, hc, h1⟩ := exists_isCell_of_joined (K := K) (d := d) (α := boundaryType X)
    (β := boundaryType Y) hxy
  refine ⟨{
    list := l
    surface := y.surface
    free := 0
    orientation := y.orientation
    cell := k • c
    isDiscs_list := hn ▸ hl
    isDiscs_surface := ⟨fun p => (hyc p).1, rfl, 0, Fin.elim0, fun k => k.elim0,
      fun p => ⟨fun h => ((hyc p).2.ne_empty h).elim, fun ⟨k, _⟩ => k.elim0⟩, rfl⟩
    isThick_surface := hy
    functor_map := ?_
    isCell_cell := fun dim B hdim _ => (h1 dim ⟨B⟩ hdim).smul hk
    }, rfl, hn⟩
  rw [map_smul, hc]
  exact h

/-- **Strips** between incoming and outgoing boundaries with their values. -/
theorem DiscCells.exists_strips (f : BoundaryIso X.obj.boundary Y.obj.boundary) :
    ∃ W : DiscCells D X Y, W.free = 0 ∧ ∀ o, W.surface.next (.inl o) = .inr (f.intervals o) ∧
      W.surface.next (.inr (f.intervals o)) = .inl o := by
  obtain ⟨s, hs, es⟩ := Universal.exists_strips_eq_vertex (T := orientationTheory L) (K := K)
    (d := d) (X := Universal.baseObj X) (Y := Universal.baseObj Y) f
  have hn := hs.1.next_eq
  have h2 : ∀ e, s.surface.next (s.surface.next e) = e := by
    rintro (o | o)
    · exact (congrArg _ (hn o).1).trans (hn o).2
    · obtain ⟨o, rfl⟩ := f.intervals.surjective o
      exact (congrArg _ (hn o).2).trans (hn o).1
  obtain ⟨W, hW, hW'⟩ := exists_of_vertex (D := D) (X := X) (Y := Y) hs.1.components h2
    (CellList.isDiscs_relabelling X.property f
      (fun o => s.surface.next.symm_apply_eq.2 (hn o).2.symm)
      fun o => s.surface.next.symm_apply_eq.2 (hn o).1.symm) one_ne_zero
    ((D.value_relabelHom f).trans (es.trans (one_smul K _).symm))
  exact ⟨W, hW, fun o => hW' ▸ hn o⟩

/-- **The copairing** of an interval with the opposite one. -/
theorem DiscCells.exists_copairing (p q : L) :
    ∃ W : DiscCells (Universal.contraction L K d).discSystem (openObject [])
        (openObject [(p, q), (q, p)]), W.free = 0 ∧
      W.surface.next (.inr (0 : Fin 2)) = .inr (1 : Fin 2) ∧
        W.surface.next (.inr (1 : Fin 2)) = .inr (0 : Fin 2) := by
  obtain ⟨x, hx, h⟩ := Universal.exists_smallDisc_eq (K := K) (d := d) (g := .copairing p q) trivial
  let y : FlaggedFamily (orientationTheory L) (boundaryType (openObject [] : Open K d L)).1
    (boundaryType (openObject [(p, q), (q, p)] : Open K d L)).1 0 (Fin (0 + 1)) := x
  have hy : SimplyConnectedSpace y.surface.carrier := hx
  have hc : ∀ z : y.surface.carrier, SimplyConnectedSpace (connectedComponent z) ∧
      (y.surface.endsAt z).Nonempty := fun z => by
    have hz := PreconnectedSpace.connectedComponent_eq_univ z
    refine ⟨?_, .inr (0 : Fin 2), (mem_endsAt_iff ((ExtendedSimplex.chart 0).symm 0)
      (middlePoint 0)).2 (hz ▸ mem_univ _)⟩
    rw [hz]
    exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
  have h01 : y.surface.next (.inr (0 : Fin 2)) = .inr (1 : Fin 2) :=
    y.surface.next_eq_of_ne le_rfl fun h => by cases h
  have h10 : y.surface.next (.inr (1 : Fin 2)) = .inr (0 : Fin 2) :=
    y.surface.next_eq_of_ne le_rfl fun h => by cases h
  have hv := ((Universal.contraction L K d).discSystem.functor_map_discHom (.copairing p q)
    []).trans ((congrArg₂ (· • ·) Int.cast_one (Universal.beside_nil _)).trans
      (congrArg ((1 : K) • ·) h))
  obtain ⟨W, hW, hW'⟩ := exists_of_vertex (D := (Universal.contraction L K d).discSystem) hc
    (Sum.forall.2 ⟨fun m => m.elim0, Fin.forall_fin_two.2 ⟨by rw [h01, h10], by rw [h10, h01]⟩⟩)
    (CellList.isDiscs_copairing p q (y.surface.next.symm_apply_eq.2 h10.symm)
      (y.surface.next.symm_apply_eq.2 h01.symm)) one_ne_zero hv
  exact ⟨W, hW, hW' ▸ h01, hW' ▸ h10⟩

end StatementNotions.OpenModuli
