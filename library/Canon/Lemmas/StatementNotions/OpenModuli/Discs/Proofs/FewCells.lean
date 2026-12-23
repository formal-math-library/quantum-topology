/-
Discs with at most three open boundaries with their values.
-/
import Canon.Lemmas.ChainFactorization.AnnulusFreeness.HomPresentation
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.StripCells
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Joins

/-!
# The values of discs with at most three open boundaries

Discs with at most three open boundaries have one filling system only. So their values under the
system of discs that comes from the contraction of the chains of discs are cells.

## Main results

* `StatementNotions.OpenModuli.exists_isCell_of_le_three`: the chains of such discs.
* `StatementNotions.OpenModuli.DiscCells.exists_freeDisc`: the disc without open boundaries.
* `StatementNotions.OpenModuli.DiscCells.exists_closedDisc_of_le_two`,
  `StatementNotions.OpenModuli.exists_isCell_closedDisc_of_length_eq`: closed discs.
-/

open CategoryTheory Simplicial ChainFactorization TheoryCalabiYau Set Manifold

universe u

noncomputable section

namespace ChainFactorization.CellList

open CellItem

variable {L : Type u}

/-- The pairing is a disc with two incoming boundaries. -/
theorem isDiscs_pairing (p q : L) {π : Equiv.Perm (Fin (openBoundary [(p, q), (q, p)]).numOpen ⊕
      Fin (openBoundary ([] : List (L × L))).numOpen)}
    (h : π (.inl (0 : Fin 2)) = .inl (1 : Fin 2)) (h' : π (.inl (1 : Fin 2)) = .inl (0 : Fin 2)) :
    (Disc.pairing p q).cell.IsDiscs π 0 := by
  let l : CellList (openBoundary [(p, q), (q, p)]) (openBoundary []) :=
    [disc [(0, some q), (1, some p)], openIn (0 : Fin 2) 0, openIn (1 : Fin 2) 1]
  have hl : l.IsNodal := (Disc.pairing p q).isNodal_cell
  have hmem : ∀ x ∈ l, x = disc [(0, some q), (1, some p)] ∨ ∃ k : Fin 2, x = openIn k k.val :=
    fun x hx => by
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inl rfl
      rcases List.mem_cons.1 hx with rfl | hx
      · exact .inr ⟨0, rfl⟩
      · exact .inr ⟨1, List.mem_singleton.1 hx⟩
  have hin : ∀ (k : Fin 2) a, l.HasEnd (.inl k) a → a = k.val := fun k a hk => by
    rcases hmem _ hk with hk | ⟨k', hk⟩ <;> cases hk
    rfl
  have hn := fun i hi => next_getElem hl.nodup_slots List.mem_cons_self (i := i) hi
  refine (⟨hl, fun a b hab => ?_, fun x a b ha hb => ?_, rfl⟩ : l.IsDiscs π 0)
  · rcases hmem _ hab with hk | ⟨k', hk⟩ <;> cases hk
  · rcases x with x | x
    · rcases (show ∀ x : Fin 2, x = 0 ∨ x = 1 by decide) x with rfl | rfl
      · rw [hin 0 a ha, hin 1 b ((congrArg (l.HasEnd · b) h).mp hb)]
        exact hn 0 (by simp)
      · rw [hin 1 a ha, hin 0 b ((congrArg (l.HasEnd · b) h').mp hb)]
        exact (hn 1 (by simp)).trans (by simp)
    · exact x.elim0

variable {K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- A unit that feeds the pairing is a disc with one incoming boundary. -/
theorem exists_counit (p : L) : ∃ l : CellList (openBoundary [(p, p)]) (openBoundary []),
    (∀ π, l.IsDiscs π 0) ∧ ∃ ε : ℤˣ, (ObjectProperty.homMk (chainClass K d l) :
        (openObject [(p, p)] : Open K d L) ⟶ openObject []) =
      ((ε : ℤ) : K) • joinHom (.unit p) (.pairing p p) [] [(p, p)] rfl := by
  obtain ⟨hj, hs⟩ := joinHom_hom (K := K) (d := d) (.unit p) (.pairing p p) [] [(p, p)] rfl
  let l₀ : CellList (openBoundary [(p, p)]) (openBoundary []) :=
    [disc [(1, some p), (3, some p)], disc [(2, some p)], edge 1 2, openIn (0 : Fin 1) 3]
  have h₀ : l₀.IsNodal := hs
  have h₁ := UpToSign.absorb (K := K) (d := d) (R := [disc [(2, some p)]]) (y := 2) h₀
    (.cons _ ((List.Perm.swap _ _ _).trans (.cons _ (.swap _ _ _)))) (.inl rfl) (.inr rfl)
      (List.mem_singleton_self 3)
  let l : CellList (openBoundary [(p, p)]) (openBoundary []) :=
    [openIn (0 : Fin 1) 2, disc [(2, some p)]]
  have hl : l.IsNodal := h₁.1
  obtain ⟨-, ε, hε⟩ : UpToSign K d l l₀ := h₁.symm h₀
  refine ⟨l, fun π => ⟨hl, fun a b hab => ?_, fun x a b ha hb => ?_, rfl⟩, ε, ?_⟩
  · simp [l] at hab
  · have hin : ∀ x a, l.HasEnd x a → a = 2 := by
      rintro (x | x) a hx
      · rcases List.mem_cons.1 hx with hx | hx
        · cases hx
          rfl
        · cases List.mem_singleton.1 hx
      · exact x.elim0
    rw [hin x a ha, hin _ b hb]
    exact (next_getElem hl.nodup_slots (List.mem_cons_of_mem _ List.mem_cons_self) (i := 0)
      (by simp)).trans (by simp)
  · exact InducedCategory.hom_ext (hε.trans (congrArg _ hj.symm))

/-- Two units that feed the pairing are a disc without open boundaries. -/
theorem isDiscs_freeDisc (p : L) : (∀ π, IsDiscs (α := openBoundary []) (β := openBoundary [])
      [freeDisc p] π {p}) ∧ ∃ ε : ℤˣ, (ObjectProperty.homMk (chainClass K d [freeDisc p]) :
          (openObject [] : Open K d L) ⟶ openObject []) = ((ε : ℤ) : K) •
        discCell (.unit p) ≫ (joinHom (.unit p) (.pairing p p) [] [(p, p)] rfl :
          (openObject [(p, p)] : Open K d L) ⟶ openObject []) := by
  obtain ⟨hj, hs⟩ := joinHom_hom (K := K) (d := d) (.unit p) (.pairing p p) [] [(p, p)] rfl
  have h₀ := (Disc.unit p).isNodal_cell.openGlue rfl hs
  have hc := glueChain_openGlue (K := K) (d := d) rfl (Disc.unit p).isNodal_cell hs
  let l₀ : CellList (openBoundary ([] : List (L × L))) (openBoundary []) :=
    [disc [(3, some p), (7, some p)], disc [(5, some p)], edge 3 5, disc [(0, some p)], edge 7 0]
  have h₀ : l₀.IsNodal := h₀
  have h₁ := UpToSign.absorb (K := K) (d := d) (R := [disc [(5, some p)], disc [(0, some p)]])
    (x := edge 7 0) (y := 5) h₀ (.cons _ ((List.Perm.swap _ _ _).trans (.cons _
      ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _))))) (.inl rfl) (.inr rfl)
      List.mem_cons_self
  have h₂ : UpToSign K d l₀ [disc [(0, some p)], edge 5 0, disc [(5, some p)]] :=
    h₁.trans (.of_perm h₁.1 ((List.Perm.cons _ (.swap _ _ _)).trans (.swap _ _ _)))
  have h₃ := h₂.trans (.of_relation (c := 1) h₂.1 (by
    simpa using CellRelation.absorbUnitPair (d := d) [] [] 5 0 p (some p) rfl))
  obtain ⟨-, ε, hε⟩ := h₃.symm h₀
  refine ⟨fun π => ⟨h₃.1, fun a b hab => ?_, fun x => ?_, rfl⟩, ε, ?_⟩
  · simp at hab
  · rcases x with x | x <;> exact x.elim0
  · exact InducedCategory.hom_ext (hε.trans (congrArg _ (hc.symm.trans
      (congrArg (glueChain K d _ _ _ _) hj.symm))))

end ChainFactorization.CellList

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily

variable {L : Type u}

/-- Discs with at most three open boundaries have only one filling system. -/
theorem SurfaceFamily.subsingleton_fillings {α β : OpenClosedBoundary L} {n : ℕ}
    (X : SurfaceFamily α β n) [SimplyConnectedSpace X.carrier] (h : α.numOpen + β.numOpen ≤ 3) :
    Subsingleton X.Fillings := by
  have h1 : X.leastArcs = univ := by
    rcases isEmpty_or_nonempty (Fin α.numOpen ⊕ Fin β.numOpen) with h0 | h0
    · refine eq_univ_of_forall fun c => ?_
      obtain ⟨γ, rfl⟩ := ZerothHomotopy.mk_surjective c
      have h2 := PreconnectedSpace.connectedComponent_eq_univ (γ.1 0)
      exact .inl ⟨⟨γ.1 0, γ.2.1⟩, ArcClass.mk_eq_mk_of_parts rfl (mk_eq_mk_of_endsAt_eq_empty
        (x := ⟨γ.1 0, γ.2.1⟩) (y := ⟨γ.1 1, γ.2.2⟩)
        (h2 ▸ (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace) (eq_empty_of_isEmpty _)
          (h2 ▸ mem_univ _))⟩
    · exact leastArcs_eq_univ h
  have h2 : ∀ A : X.Fillings, A.1 = univ := fun A =>
    univ_subset_iff.1 (h1 ▸ A.2.leastArcs_subset)
  exact ⟨fun A B => Subtype.ext ((h2 A).trans (h2 B).symm)⟩

variable {K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- **Discs with at most three open boundaries**: the chain of such a disc is a cell of a thick disc
with the same order of open boundaries and the same branes. -/
theorem exists_isCell_of_le_three {α β : OpenBoundary L} (h : α.1.numOpen + β.1.numOpen ≤ 3)
    (x : FlaggedFamily (orientationTheory L) α.1 β.1 0 (Fin (0 + 1)))
    [SimplyConnectedSpace x.surface.carrier] :
    ∃ (S : SurfaceFamily α.1 β.1 0) (o : (orientationTheory L).Or S)
      (c : (ofSSet (nerve (ULift.{u} S.Fillings))).Chains K 0), S.IsThick ∧
        SimplyConnectedSpace S.carrier ∧ S.next = x.surface.next ∧
          (∀ p, ∃ q, S.label q = x.surface.label p) ∧
            (S.allFillings o).chains (α := α) (β := β) K d c = chain K d (flagClass x) ∧
              ∀ dim A, HasSphericalLinks K dim → IsCell dim A c := by
  obtain ⟨y, hy, hxy⟩ := exists_joined_isThick (isSmooth_orientationTheory L) x
  obtain ⟨h1, h2, h3⟩ := (FlaggedFamily.iff_of_joined (Q := fun y =>
    SimplyConnectedSpace y.surface.carrier ∧ y.surface.next = x.surface.next ∧
      ∀ p, ∃ q, y.surface.label q = x.surface.label p) (fun {n x' y' φ} h hx => by
    have h' := h.choose.isSmoothIso
    let b : ExtendedSimplex n := (ExtendedSimplex.chart n).symm 0
    have := hx.1
    refine ⟨((h'.isEmbeddingFamily.isOpenEmbedding b).isEmbedding.toHomeomorphOfSurjective
      (h'.surjective b)).symm.toHomotopyEquiv.simplyConnectedSpace, h'.next_eq.trans hx.2.1,
        fun p => ?_⟩
    obtain ⟨q, hq⟩ := hx.2.2 p
    exact ⟨⟨φ b q, (h'.isEmbeddingFamily.mem_boundary_iff b).2 q.2⟩,
      (h'.isSmoothEmbedding.2.2 b q _ rfl).trans hq⟩) (fun x' θ => and_congr .rfl (and_congr
        (by rw [show (x'.pull θ .id).surface.next = _ from next_comap x'.surface θ]) .rfl))
          hxy).1 ⟨‹_›, rfl, fun p => ⟨p, rfl⟩⟩
  have := y.surface.subsingleton_fillings h
  obtain ⟨c, hc, hc'⟩ := exists_isCell_of_joined (K := K) (d := d) hxy
  exact ⟨y.surface, y.orientation, c, hy, h1, h2, h3, hc, hc'⟩

namespace SurfaceFamily

variable {α β : OpenClosedBoundary L} (S : SurfaceFamily α β 0) [SimplyConnectedSpace S.carrier]

/-- Connected surfaces with open boundaries have no discs without them. -/
theorem isDiscs_next_of_nonempty [Nonempty (Fin α.numOpen ⊕ Fin β.numOpen)] :
    S.IsDiscs S.next 0 := by
  have h (p : S.carrier) := PreconnectedSpace.connectedComponent_eq_univ p
  refine ⟨fun p => h p ▸ (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace, rfl, 0,
    Fin.elim0, fun k => k.elim0, fun p => ⟨fun h0 => ?_, fun ⟨k, _⟩ => k.elim0⟩, rfl⟩
  exact (h0.le ((mem_endsAt_iff (e := Classical.arbitrary _) ((ExtendedSimplex.chart 0).symm 0)
    (middlePoint 0)).2 (h p ▸ mem_univ _))).elim

/-- Connected surfaces without open boundaries are one disc. -/
theorem isDiscs_next_of_isEmpty [IsEmpty (Fin α.numOpen ⊕ Fin β.numOpen)]
    (p : (𝓡∂ 2).boundary S.carrier) : S.IsDiscs S.next {S.label p} := by
  have h (p : S.carrier) := PreconnectedSpace.connectedComponent_eq_univ p
  exact ⟨fun p => h p ▸ (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace, rfl, 1,
    fun _ => p, fun _ _ _ => Subsingleton.elim _ _,
      fun p' => ⟨fun _ => ⟨0, h p.1 ▸ mem_univ _⟩, fun _ => eq_empty_of_isEmpty _⟩, rfl⟩

end SurfaceFamily

variable {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X Y : Open K d L}

/-- If the value of a list is the chain of a disc with at most three open boundaries, then it is a
cell. -/
theorem DiscCells.exists_of_le_three {s : Multiset L}
    (h : (boundaryType X).1.numOpen + (boundaryType Y).1.numOpen ≤ 3)
    {l : CellList (boundaryType X).1 (boundaryType Y).1}
    {x : FlaggedFamily (orientationTheory L) (boundaryType X).1 (boundaryType Y).1 0 (Fin (0 + 1))}
    [SimplyConnectedSpace x.surface.carrier]
    (hs : ∀ S : SurfaceFamily (boundaryType X).1 (boundaryType Y).1 0,
      SimplyConnectedSpace S.carrier → (∀ p, ∃ q, S.label q = x.surface.label p) →
        S.IsDiscs S.next s) (hl : l.IsDiscs x.surface.next.symm s)
    {k : K} (hk : k ≠ 0) (hx : D.functor.map (ObjectProperty.homMk (chainClass K d l) : X ⟶ Y) =
      k • Universal.vertex (X := Universal.baseObj X) (Y := Universal.baseObj Y) x) :
    ∃ W : DiscCells D X Y, W.free = s ∧ W.surface.next = x.surface.next := by
  obtain ⟨S, o, c, hS, h1, h2, h3, hc, hc'⟩ := exists_isCell_of_le_three (K := K) (d := d)
    (α := boundaryType X) (β := boundaryType Y) h x
  refine ⟨{
    list := l
    surface := S
    free := s
    orientation := o
    cell := k • c
    isDiscs_list := h2 ▸ hl
    isDiscs_surface := hs S h1 h3
    isThick_surface := hS
    functor_map := ?_
    isCell_cell := fun dim B hdim _ => (hc' dim ⟨B⟩ hdim).smul hk
    }, rfl, h2⟩
  rw [map_smul, hc]
  exact hx

section Values

open Universal

/-- The value of a unit that feeds the pairing. -/
theorem exists_vertex_counit (p : L) :
    ∃ x : FlaggedFamily (orientationTheory L) (openBoundary [(p, p)]) (openBoundary []) 0
        (Fin (0 + 1)), SimplyConnectedSpace x.surface.carrier ∧
      (contraction L K d).discSystem.functor.map (joinHom (.unit p) (.pairing p p) [] [(p, p)] rfl :
          (openObject [(p, p)] : Open K d L) ⟶ openObject []) =
        vertex (X := sequence [(p, p)]) (Y := sequence []) x := by
  have h := (isVertex_unit (K := K) (d := d) (fun _ _ => none) (fun _ _ => none) p).between_comp
    (c := []) (e := [(p, p)]) (((isVertex_pairing (K := K) (d := d) (fun _ s => s) p p).map
      (Option.some_injective Bool)).of_agree (agree_same_comp (show ([] ++ [(p, p)]) ++ [(p, p)] =
        (Disc.pairing p p).source from rfl) _)) fun k s k' s' h => by
          rcases k with k | k <;> rcases k' with k' | k' <;> cases h
  obtain ⟨x, hx, e⟩ := h
  refine ⟨x, hx.isPolygon.simplyConnectedSpace,
    ((contraction L K d).discSystem.functor_map_joinHom _ _ _ _ _).trans ?_⟩
  exact (congrArg₂ (· • ·) Int.cast_one e).trans (one_smul K _)

/-- The value of two units that feed the pairing. -/
theorem exists_vertex_freeDisc (p : L) :
    ∃ x : FlaggedFamily (orientationTheory L) (openBoundary []) (openBoundary []) 0 (Fin (0 + 1)),
      SimplyConnectedSpace x.surface.carrier ∧ (∃ q, x.surface.label q = p) ∧
        (contraction L K d).discSystem.functor.map (discCell (.unit p) ≫
          (joinHom (.unit p) (.pairing p p) [] [(p, p)] rfl :
            (openObject [(p, p)] : Open K d L) ⟶ openObject [])) =
          vertex (X := sequence []) (Y := sequence []) x := by
  obtain ⟨x, hx, ex⟩ := exists_smallDisc_eq (K := K) (d := d) (g := .unit p) trivial
  obtain ⟨y, hy, ey⟩ := exists_vertex_counit (K := K) (d := d) p
  obtain ⟨z, i, j, h, ez⟩ := exists_comp_vertex (K := K) (d := d) (X := sequence [])
    (Y := sequence [(p, p)]) (Z := sequence []) x y
  obtain ⟨h, -⟩ := h
  have h1 := h.isGluedAt (.refl x.surface.carrier) (.refl y.surface.carrier)
    (x₀ := .inr (0 : Fin 1)) (y₀ := .inl (0 : Fin 1)) (f := Sum.elim Fin.elim0 Fin.elim0)
    (fun b u => .inl ⟨u, rfl⟩) (fun b w => .inl ⟨w, rfl⟩) (0 : Fin 1) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ _ _ _ => Subsingleton.elim (α := Fin 1) _ _)
    (fun e => by rcases e with e | e <;> exact e.elim0) fun k hk hk' => by
      rcases k with (k | k) | (k | k)
      exacts [k.elim0, (hk (congrArg _ (congrArg _ (Subsingleton.elim (α := Fin 1) _ _)))).elim,
        (hk' (congrArg _ (congrArg _ (Subsingleton.elim (α := Fin 1) _ _)))).elim, k.elim0]
  have e0 : (contraction L K d).discSystem.functor.map (discCell (.unit p)) =
      vertex (X := sequence []) (Y := sequence [(p, p)]) x :=
    ((contraction L K d).discSystem.functor_map_discCell (.unit p)).trans
      ((congrArg₂ (· • ·) Int.cast_one ex).trans (one_smul K _))
  have key : ∀ {f : (sequence [] : OrientedCategory.ChainCategory _ K d) ⟶ sequence [(p, p)]} {g},
    f = vertex x → g = vertex y → f ≫ g = vertex z := fun hf hg => by rw [hf, hg, ez]
  refine ⟨z, h1.simplyConnectedSpace, ?_, (DiscSystem.value_comp _ _).trans (key e0 ey)⟩
  let b : ExtendedSimplex 0 := (ExtendedSimplex.chart 0).symm 0
  obtain ⟨-, q, -, -, hq⟩ := x.surface.exists_mk_eq_side b (.inr (0 : Fin 1)) false
  exact ⟨⟨i b q, (h.left.isEmbeddingFamily.mem_boundary_iff b).2 q.2⟩,
    (h.left.isSmoothEmbedding.2.2 b q _ rfl).trans (label_eq_of_mk_eq_side hq)⟩

/-- **The free disc**: two units that feed the pairing. -/
theorem DiscCells.exists_freeDisc (p : L) :
    ∃ W : DiscCells (contraction L K d).discSystem (openObject []) (openObject []),
      W.free = {p} := by
  obtain ⟨x, hx, ⟨q, hq⟩, ex⟩ := exists_vertex_freeDisc (K := K) (d := d) p
  obtain ⟨hl, ε, hε⟩ := CellList.isDiscs_freeDisc (K := K) (d := d) p
  have : IsEmpty (Fin (boundaryType (openObject [] : Open K d L)).1.numOpen ⊕
    Fin (boundaryType (openObject [] : Open K d L)).1.numOpen) := ⟨Sum.rec Fin.elim0 Fin.elim0⟩
  obtain ⟨W, hW, -⟩ := exists_of_le_three (D := (contraction L K d).discSystem) (X := openObject [])
    (Y := openObject []) (x := x) (Nat.zero_le 3) (fun S hS h => by
      obtain ⟨q', hq'⟩ := h q
      exact (hq'.trans hq) ▸ S.isDiscs_next_of_isEmpty q') (hl _) (k := ((ε : ℤ) : K))
        (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp)
        ((congrArg _ hε).trans ((DiscSystem.value_smul _ _).trans (congrArg _ ex)))
  exact ⟨W, hW⟩

/-- **Closed discs with one or two open boundaries.** -/
theorem DiscCells.exists_closedDisc_of_le_two {P : List L} (hP : P ≠ []) (h : P.length ≤ 2) :
    ∃ W : DiscCells (contraction L K d).discSystem
        (openObject (ChainFactorization.arcs P ++ [TheoryCalabiYau.closing P hP])) (openObject []),
      W.free = 0 ∧ ∀ k k', k'.1 = (k.1 + 1) % P.length → W.surface.next (.inl k') = .inl k := by
  match P, hP, h with
  | [p], _, _ =>
    obtain ⟨x, hx, ex⟩ := exists_vertex_counit (K := K) (d := d) p
    obtain ⟨l, hl, ε, hε⟩ := CellList.exists_counit (K := K) (d := d) p
    have : Nonempty (Fin (boundaryType (openObject [(p, p)] : Open K d L)).1.numOpen ⊕
      Fin (boundaryType (openObject [] : Open K d L)).1.numOpen) := ⟨.inl (0 : Fin 1)⟩
    obtain ⟨W, hW, -⟩ := exists_of_le_three (D := (contraction L K d).discSystem)
      (X := openObject [(p, p)]) (Y := openObject []) (x := x) (show 1 + 0 ≤ 3 by decide)
      (fun S hS _ => S.isDiscs_next_of_nonempty) (hl _) (k := ((ε : ℤ) : K))
        (by rcases Int.units_eq_one_or ε with rfl | rfl <;> simp)
        ((congrArg _ hε).trans ((DiscSystem.value_smul _ _).trans (congrArg _ ex)))
    refine ⟨W, hW, fun k k' _ => ?_⟩
    rcases hk : W.surface.next (.inl k') with m | m
    exacts [hk.trans (congrArg Sum.inl (Subsingleton.elim (α := Fin 1) m k)), m.elim0]
  | [p, q], _, _ =>
    obtain ⟨x, hx, ex⟩ := exists_smallDisc_eq (K := K) (d := d) (g := .pairing p q) trivial
    have : Nonempty (Fin (boundaryType (openObject [(p, q), (q, p)] : Open K d L)).1.numOpen ⊕
      Fin (boundaryType (openObject [] : Open K d L)).1.numOpen) := ⟨.inl (0 : Fin 2)⟩
    have h2 : ∀ k k' : Fin 2, k ≠ k' → x.surface.next (.inl k) = .inl k' := fun k k' hk =>
      x.surface.next_eq_of_ne le_rfl fun h => hk (Sum.inl_injective h)
    obtain ⟨W, hW, hW'⟩ := exists_of_le_three (D := (contraction L K d).discSystem)
      (X := openObject [(p, q), (q, p)]) (Y := openObject []) (x := x) (show 2 + 0 ≤ 3 by decide)
      (fun S hS _ => S.isDiscs_next_of_nonempty) (CellList.isDiscs_pairing p q
        (x.surface.next.symm_apply_eq.2 (h2 1 0 (by decide)).symm)
          (x.surface.next.symm_apply_eq.2 (h2 0 1 (by decide)).symm)) one_ne_zero
        (((contraction L K d).discSystem.functor_map_discCell (.pairing p q)).trans
          (congrArg₂ (· • ·) Int.cast_one ex))
    refine ⟨W, hW, fun k k' hk => hW' ▸ h2 k' k fun h => ?_⟩
    rw [h] at hk
    change k.1 = (k.1 + 1) % 2 at hk
    omega

/-- **Closed discs with three open boundaries**: the product that feeds the pairing. -/
theorem exists_isCell_closedDisc_of_length_eq {P : List L} (h : P.length = 3) (hP : P ≠ []) :
    ∃ (X : SurfaceFamily (openBoundary (ChainFactorization.arcs P ++
          [(P.getLast hP, P.head hP)])) (openBoundary []) 0) (o : (orientationTheory L).Or X)
        (c : (ofSSet (nerve (ULift.{u} X.Fillings))).Chains K 0), X.IsThick ∧
      SimplyConnectedSpace X.carrier ∧
        (∀ k l, l.1 = (k.1 + 1) % P.length → X.next (.inl l) = .inl k) ∧
          Universal.closedDisc (contraction L K d).disc P h.ge hP =
              (X.allFillings o).chains (α := seqBoundary _) (β := seqBoundary _) K d c ∧
            ∀ dim (A : X.Fillings), HasSphericalLinks K dim → A.1 = X.leastArcs →
              IsCell dim ⟨A⟩ c := by
  obtain ⟨p, q, r, rfl⟩ := List.length_eq_three.1 h
  obtain ⟨x, hx, ex⟩ := isVertex_closedDisc (K := K) (d := d) p q r le_rfl
  have := hx.isPolygon.simplyConnectedSpace
  obtain ⟨S, o, c, hS, h1, h2, -, hc, hc'⟩ := exists_isCell_of_le_three (K := K) (d := d)
    (α := seqBoundary [(p, q), (q, r), (r, p)]) (β := seqBoundary []) (show 3 + 0 ≤ 3 by decide) x
  refine ⟨S, o, c, hS, h1, fun k l hk => ?_, ?_, fun dim A hdim _ => hc' dim ⟨A⟩ hdim⟩
  · refine (Equiv.congr_fun h2 (.inl l)).trans (hx.isPolygon.next_eq (e' := .inl k) ?_)
    show (l.1 + 0) % 3 = (k.1 + 1) % 3
    rw [hk, add_zero]
    exact Nat.mod_mod _ 3
  · refine Eq.trans ?_ (ex.trans hc.symm)
    exact congrArg (Universal.closing (smallDisc K d)) ((contraction L K d).mult_of_length_eq h)

end Values

end StatementNotions.OpenModuli
