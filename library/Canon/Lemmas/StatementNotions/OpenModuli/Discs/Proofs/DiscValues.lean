/-
The values of discs.
-/
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.ClosedCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.FullyFaithful
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Relabelling
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.StripCells
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.UnionCells

/-!
# The values of discs

The system of discs that comes from the contraction of the chains of discs sends every list of discs
of one of the two kinds of `HasDiscCells` to a cell of filling systems: such a list consists of
discs without outgoing boundaries or of strips, up to renaming the open boundaries.

## Main definitions

* `StatementNotions.OpenModuli.HasDiscCellsAt`: the values of the discs at some open boundaries.

## Main results

* `StatementNotions.OpenModuli.hasDiscCells`: the values of all lists of discs.
* `StatementNotions.OpenModuli.isQuasiFullyFaithful_discSystem`: the functor of this system of discs
  to the chains of the moduli of surfaces with filling systems is quasi-fully-faithful.
-/

open CategoryTheory Simplicial ChainFactorization Set Manifold

universe u

noncomputable section

namespace StatementNotions.OpenModuli

open OrientedSimplicialSet SurfaceFamily TheoryCalabiYau DGSymmetricMonoidalCategory

attribute [local instance] inhabitedExtendedSimplex

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- Discs of closed paths with their values. -/
theorem DiscCells.exists_closedPath [CharZero K] (P : List L) (hP : P ≠ []) :
    ∃ W : DiscCells (Universal.contraction L K d).discSystem
        (openObject (ChainFactorization.arcs P ++ [closing P hP])) (openObject []),
      W.free = 0 ∧ ∀ k k', k'.1 = (k.1 + 1) % P.length → W.surface.next (.inl k') = .inl k := by
  obtain h | h := Nat.lt_or_ge P.length 3
  · exact exists_closedDisc_of_le_two hP (Nat.le_of_lt_succ h)
  · obtain ⟨X, o, c, hX, hX', hn, hv, hc⟩ := exists_isCell_closedDisc (K := K) (d := d) P h hP
    exact exists_closedDisc P h hP hX hn hv hc

/-- The discs of the permutation `ρ` at the open boundaries in `E` and the discs without open
boundaries with the branes `s` have the expected value. -/
def HasDiscCellsAt (D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d)
    (X Y : Open K d L) (ρ : Equiv.Perm (Fin X.obj.boundary.numOpen ⊕ Fin Y.obj.boundary.numOpen))
    (E : Set (Fin X.obj.boundary.numOpen ⊕ Fin Y.obj.boundary.numOpen)) (s : Multiset L) : Prop :=
  ∃ (X' Y' : Open K d L) (W : DiscCells D X' Y')
    (a : Fin X'.obj.boundary.numOpen → Fin X.obj.boundary.numOpen)
    (b : Fin Y'.obj.boundary.numOpen → Fin Y.obj.boundary.numOpen),
    a.Injective ∧ b.Injective ∧
    (∀ k, X'.obj.boundary.src k = X.obj.boundary.src (a k)) ∧
    (∀ k, X'.obj.boundary.tgt k = X.obj.boundary.tgt (a k)) ∧
    (∀ k, Y'.obj.boundary.src k = Y.obj.boundary.src (b k)) ∧
    (∀ k, Y'.obj.boundary.tgt k = Y.obj.boundary.tgt (b k)) ∧
    (∀ e, Sum.map a b (W.surface.next e) = ρ (Sum.map a b e)) ∧
    range (Sum.map a b) = E ∧ W.free = s

variable {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} {X Y : Open K d L}
  {ρ : Equiv.Perm (Fin X.obj.boundary.numOpen ⊕ Fin Y.obj.boundary.numOpen)}
  {E E' : Set (Fin X.obj.boundary.numOpen ⊕ Fin Y.obj.boundary.numOpen)} {s s' : Multiset L}

namespace HasDiscCellsAt

theorem exists_discCells (h : HasDiscCellsAt D X Y ρ univ s) :
    ∃ W : DiscCells D X Y, W.free = s ∧ W.surface.next = ρ := by
  obtain ⟨X', Y', W, a, b, ha, hb, h1, h2, h3, h4, h5, h6, rfl⟩ := h
  have h7 := range_eq_univ.1 h6
  have ha' : Function.Surjective a := fun k => by
    obtain ⟨e | e, he⟩ := h7 (.inl k)
    · exact ⟨e, Sum.inl_injective he⟩
    · simp at he
  have hb' : Function.Surjective b := fun k => by
    obtain ⟨e | e, he⟩ := h7 (.inr k)
    · simp at he
    · exact ⟨e, Sum.inr_injective he⟩
  let f : BoundaryIso X'.obj.boundary X.obj.boundary :=
    ⟨finCongr (X'.property.trans X.property.symm), .ofBijective a ⟨ha, ha'⟩, fun k => (h1 k).symm,
      fun k => (h2 k).symm⟩
  let g : BoundaryIso Y'.obj.boundary Y.obj.boundary :=
    ⟨finCongr (Y'.property.trans Y.property.symm), .ofBijective b ⟨hb, hb'⟩, fun k => (h3 k).symm,
      fun k => (h4 k).symm⟩
  obtain ⟨V, hV, hV'⟩ := W.exists_relabel_left f.symm
  obtain ⟨U, hU, hU'⟩ := V.exists_relabel_right g
  refine ⟨U, hU.trans hV, Equiv.ext fun e => ?_⟩
  obtain ⟨e, rfl⟩ := h7 e
  have h8 (e) : Sum.map a b e = (Equiv.refl _).sumCongr g.intervals
      (f.intervals.sumCongr (Equiv.refl _) e) := by rcases e with k | k <;> rfl
  rw [← h5, h8, hU', Equiv.permCongr_apply, Equiv.symm_apply_apply, hV']
  exact (congrArg _ ((Equiv.permCongr_apply _ _ _).trans (congrArg _ (congrArg _
    ((f.intervals.sumCongr (Equiv.refl _)).symm_apply_apply e))))).trans (h8 _).symm

theorem union
    (h : HasDiscCellsAt D X Y ρ E s) (h' : HasDiscCellsAt D X Y ρ E' s') (hE : Disjoint E E') :
    HasDiscCellsAt D X Y ρ (E ∪ E') (s + s') := by
  obtain ⟨X₁, Y₁, W₁, a, b, ha, hb, h1, h2, h3, h4, h5, rfl, rfl⟩ := h
  obtain ⟨X₂, Y₂, W₂, a', b', ha', hb', h1', h2', h3', h4', h5', rfl, rfl⟩ := h'
  obtain ⟨W, hW, h6, h6'⟩ := W₁.exists_union W₂
  have h7 (e) : Sum.map (Fin.append a a') (Fin.append b b')
      (Sum.map (Fin.castAdd _) (Fin.castAdd _) e) = Sum.map a b e := by
    rcases e with k | k <;> simp
  have h7' (e) : Sum.map (Fin.append a a') (Fin.append b b')
      (Sum.map (Fin.natAdd _) (Fin.natAdd _) e) = Sum.map a' b' e := by
    rcases e with k | k <;> simp
  have hne (e e') : Sum.map a b e ≠ Sum.map a' b' e' :=
    fun he => disjoint_left.1 hE ⟨e, rfl⟩ ⟨e', he.symm⟩
  have hl {m m' n : ℕ} {u : Fin m → L} {u' : Fin m' → L} {v : Fin n → L} {a : Fin m → Fin n}
      {a' : Fin m' → Fin n} (h : ∀ k, u k = v (a k)) (h' : ∀ k, u' k = v (a' k)) (k) :
      Fin.append u u' k = v (Fin.append a a' k) := by
    induction k using Fin.addCases with
    | left k => rw [Fin.append_left, Fin.append_left, h]
    | right k => rw [Fin.append_right, Fin.append_right, h']
  refine ⟨_, _, W, Fin.append a a', Fin.append b b', Fin.append_injective_iff.2 ⟨ha, ha',
    fun i j h => hne (.inl i) (.inl j) (congrArg _ h)⟩, Fin.append_injective_iff.2 ⟨hb, hb',
      fun i j h => hne (.inr i) (.inr j) (congrArg _ h)⟩, hl h1 h1', hl h2 h2', hl h3 h3',
        hl h4 h4', fun e => ?_, ?_, hW⟩
  · obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_sumMap_eq e
    · exact (congrArg _ (h6 e)).trans ((h7 _).trans ((h5 e).trans (congrArg ρ (h7 e).symm)))
    · exact (congrArg _ (h6' e)).trans ((h7' _).trans ((h5' e).trans (congrArg ρ (h7' e).symm)))
  · refine subset_antisymm (range_subset_iff.2 fun e => ?_)
      (union_subset (range_subset_iff.2 fun e => ⟨_, h7 e⟩)
        (range_subset_iff.2 fun e => ⟨_, h7' e⟩))
    obtain ⟨e, rfl⟩ | ⟨e, rfl⟩ := exists_sumMap_eq e
    · exact .inl ⟨e, (h7 e).symm⟩
    · exact .inr ⟨e, (h7' e).symm⟩

/-- The open boundaries of a part are closed under the permutation. -/
theorem mapsTo (h : HasDiscCellsAt D X Y ρ E s) : MapsTo ρ E E := by
  obtain ⟨X', Y', W, a, b, -, -, -, -, -, -, h, rfl, -⟩ := h
  rintro _ ⟨e, rfl⟩
  exact ⟨_, h e⟩

/-- If there is a part at each open boundary, the discs have the expected value. -/
theorem of_forall
    (h : HasDiscCellsAt D X Y ρ ∅ s)
    (h' : ∀ e, ∃ E, e ∈ E ∧ (∀ x ∈ E, ∃ n, ρ^[n] x = e) ∧ HasDiscCellsAt D X Y ρ E 0) :
    HasDiscCellsAt D X Y ρ univ s := by
  suffices H : ∀ T : Finset (Fin X.obj.boundary.numOpen ⊕ Fin Y.obj.boundary.numOpen),
      ∃ E : Set _, ↑T ⊆ E ∧ HasDiscCellsAt D X Y ρ E s by
    obtain ⟨E, hE, h⟩ := H Finset.univ
    rw [Finset.coe_univ, univ_subset_iff] at hE
    rwa [hE] at h
  intro T
  induction T using Finset.induction with
  | empty => exact ⟨∅, by simp, h⟩
  | insert e T he ih =>
    obtain ⟨E, hE, h1⟩ := ih
    by_cases heE : e ∈ E
    · exact ⟨E, by simp [insert_subset_iff, heE, hE], h1⟩
    obtain ⟨E', he', hE', h2⟩ := h' e
    refine ⟨E' ∪ E, ?_, zero_add s ▸ h2.union h1 (disjoint_left.2 fun x hx hx' => heE ?_)⟩
    · rw [Finset.coe_insert]
      exact insert_subset (.inl he') (hE.trans subset_union_right)
    · obtain ⟨n, rfl⟩ := hE' x hx
      exact h1.mapsTo.iterate n hx'

/-- A pair of open boundaries that are joined by a strip. -/
theorem pair (hρ : ∀ e, ρ e ≠ e ∧ ρ (ρ e) = e) (hX : ∀ o, (ρ (.inl o)).isRight)
    (hl : ∀ e, Sum.elim X.obj.boundary.src Y.obj.boundary.tgt e =
      Sum.elim X.obj.boundary.tgt Y.obj.boundary.src (ρ e)) (e) :
    HasDiscCellsAt (Universal.contraction L K d).discSystem X Y ρ {e, ρ e} 0 := by
  have key (o) : HasDiscCellsAt (Universal.contraction L K d).discSystem X Y ρ
      {.inl o, ρ (.inl o)} 0 := by
    obtain ⟨o', ho⟩ := Sum.isRight_iff.1 (hX o)
    have ho' : ρ (.inr o') = .inl o := by rw [← ho, (hρ _).2]
    have h1 := hl (.inl o)
    have h2 := hl (.inr o')
    rw [ho] at h1
    rw [ho'] at h2
    obtain ⟨W, hW, h⟩ := DiscCells.exists_strips (.refl (openObject (K := K) (d := d)
      [(X.obj.boundary.src o, X.obj.boundary.tgt o)]).obj.boundary)
    have h0 : ∀ k : Fin 1, k = 0 := fun k => Subsingleton.elim _ _
    refine ⟨_, _, W, fun _ => o, fun _ => o', fun k l _ => (h0 k).trans (h0 l).symm,
      fun k l _ => (h0 k).trans (h0 l).symm, fun k => ?_, fun k => ?_, fun k => ?_, fun k => ?_,
        fun e => ?_, ?_, hW⟩
    · obtain rfl := h0 k
      rfl
    · obtain rfl := h0 k
      rfl
    · obtain rfl := h0 k
      exact h1
    · obtain rfl := h0 k
      exact h2.symm
    · rcases e with k | k
      · exact (congrArg _ (h k).1).trans ho.symm
      · exact (congrArg _ (h k).2).trans ho'.symm
    · rw [ho]
      refine subset_antisymm (range_subset_iff.2 ?_) ?_
      · rintro (k | k)
        exacts [.inl rfl, .inr rfl]
      · rintro _ (rfl | rfl)
        exacts [⟨.inl ⟨0, one_pos⟩, rfl⟩, ⟨.inr ⟨0, one_pos⟩, rfl⟩]
  rcases e with o | o
  · exact key o
  · rcases ho : ρ (.inr o) with o' | o'
    · have := key o'
      rw [← ho, (hρ _).2] at this
      rwa [pair_comm, ← ho]
    · have ho' : ρ (.inr o') = .inr o := by rw [← ho, (hρ _).2]
      have hne : o ≠ o' := fun h => (hρ (.inr o)).1 (ho.trans (congrArg _ h.symm))
      have h1 := hl (.inr o)
      have h2 := hl (.inr o')
      rw [ho] at h1
      rw [ho'] at h2
      obtain ⟨W, hW, h3, h4⟩ := DiscCells.exists_copairing (K := K) (d := d)
        (Y.obj.boundary.src o) (Y.obj.boundary.tgt o)
      have h0 : ∀ k : Fin 2, k = 0 ∨ k = 1 := by decide
      refine ⟨_, _, W, fun k => k.elim0, fun k => if k.1 = 0 then o else o', fun k => k.elim0,
        fun k l h => ?_, fun k => k.elim0, fun k => k.elim0, fun k => ?_, fun k => ?_, fun e => ?_,
          ?_, hW⟩
      · obtain rfl | rfl := h0 k <;> obtain rfl | rfl := h0 l
        exacts [rfl, (hne h).elim, (hne h.symm).elim, rfl]
      · obtain rfl | rfl := h0 k
        exacts [rfl, h1]
      · obtain rfl | rfl := h0 k
        exacts [rfl, h2.symm]
      · rcases e with k | k
        · exact k.elim0
        obtain rfl | rfl := h0 k
        exacts [(congrArg _ h3).trans ho.symm, (congrArg _ h4).trans ho'.symm]
      · refine subset_antisymm (range_subset_iff.2 ?_) ?_
        · rintro (k | k)
          · exact k.elim0
          obtain rfl | rfl := h0 k
          exacts [.inl rfl, .inr rfl]
        · rintro _ (rfl | rfl)
          exacts [⟨.inr ⟨0, two_pos⟩, rfl⟩, ⟨.inr ⟨1, one_lt_two⟩, rfl⟩]

/-- The open boundaries of a disc without outgoing boundaries. -/
theorem cycle [CharZero K] (hY : Y.obj.boundary.numOpen = 0)
    (hl : ∀ e, Sum.elim X.obj.boundary.src Y.obj.boundary.tgt e =
      Sum.elim X.obj.boundary.tgt Y.obj.boundary.src (ρ e)) (e) :
    ∃ E, e ∈ E ∧ (∀ x ∈ E, ∃ n, ρ^[n] x = e) ∧
      HasDiscCellsAt (Universal.contraction L K d).discSystem X Y ρ E 0 := by
  have hY' : IsEmpty (Fin Y.obj.boundary.numOpen) := ⟨fun k => (hY ▸ k).elim0⟩
  let g := Equiv.sumEmpty (Fin X.obj.boundary.numOpen) (Fin Y.obj.boundary.numOpen)
  have hg (x) : Sum.inl (g x) = x := g.symm_apply_apply x
  let N := Function.minimalPeriod ρ.symm e
  have hN : 0 < N :=
    Function.minimalPeriod_pos_of_mem_periodicPts (ρ.symm.injective.mem_periodicPts e)
  let P := List.ofFn fun k : Fin N => X.obj.boundary.src (g (ρ.symm^[k] e))
  have hPN : P.length = N := List.length_ofFn
  have hP0 : P ≠ [] := List.ne_nil_of_length_pos (hPN ▸ hN)
  obtain ⟨W, hW, h⟩ := DiscCells.exists_closedPath (K := K) (d := d) P hP0
  have hlen : (ChainFactorization.arcs P ++ [closing P hP0]).length = N := by
    rw [← hPN]
    simp [ChainFactorization.arcs]
    omega
  have hs (k : ℕ) (hk : k < P.length) : P[k] = X.obj.boundary.src (g (ρ.symm^[k] e)) := by
    simp [P]
  have ht (k : ℕ) : X.obj.boundary.src (g (ρ.symm^[k + 1] e)) =
      X.obj.boundary.tgt (g (ρ.symm^[k] e)) := by
    have h1 := hl (ρ.symm^[k + 1] e)
    rw [Function.iterate_succ_apply', ρ.apply_symm_apply, ← Function.iterate_succ_apply' ρ.symm,
      ← hg (ρ.symm^[k + 1] e), ← hg (ρ.symm^[k] e)] at h1
    exact h1
  have hm (k : ℕ) : ρ.symm^[k % P.length] e = ρ.symm^[k] e := by
    rw [hPN]
    exact Function.iterate_mod_minimalPeriod_eq
  refine ⟨range fun k : Fin N => ρ.symm^[k] e, ⟨⟨0, hN⟩, rfl⟩, ?_, _, _, W,
    fun k => g (ρ.symm^[k] e), fun k => k.elim0, fun k l h => Fin.ext ?_, fun k => k.elim0,
      fun k => ?_, fun k => ?_, fun k => k.elim0, fun k => k.elim0, ?_, ?_, hW⟩
  · rintro _ ⟨k, rfl⟩
    exact ⟨k, Function.LeftInverse.iterate ρ.apply_symm_apply k e⟩
  · exact Function.iterate_injOn_Iio_minimalPeriod (k.2.trans_eq hlen) (l.2.trans_eq hlen)
      (g.injective h)
  · have hk : k.1 < P.length := k.2.trans_eq (hlen.trans hPN.symm)
    exact (congrArg Prod.fst (getElem_closedPath P hP0 k k.2 hk)).trans (hs k hk)
  · have hk : k.1 < P.length := k.2.trans_eq (hlen.trans hPN.symm)
    refine (congrArg Prod.snd (getElem_closedPath P hP0 k k.2 hk)).trans ((hs _ _).trans ?_)
    rw [hm]
    exact ht k
  · rintro (k' | k)
    · have hk' : k'.1 < N := k'.2.trans_eq hlen
      obtain ⟨k, hk⟩ : ∃ k : Fin N, k'.1 = (k.1 + 1) % P.length := by
        rw [hPN]
        obtain h0 | h0 := Nat.eq_zero_or_pos k'.1
        · exact ⟨⟨N - 1, by omega⟩, by rw [h0, Nat.sub_add_cancel hN, Nat.mod_self]⟩
        · exact ⟨⟨k' - 1, by omega⟩, by rw [Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hk']⟩
      refine (congrArg _ (h ⟨k, k.2.trans_eq hlen.symm⟩ k' hk)).trans ?_
      rw [Sum.map_inl, Sum.map_inl, hg, hg, hk, hm, Function.iterate_succ_apply',
        ρ.apply_symm_apply]
    · exact k.elim0
  · refine subset_antisymm (range_subset_iff.2 ?_) (range_subset_iff.2 fun k => ?_)
    · rintro (k | k)
      · exact ⟨⟨k, k.2.trans_eq hlen⟩, (hg _).symm⟩
      · exact k.elim0
    · exact ⟨.inl ⟨k, k.2.trans_eq hlen.symm⟩, hg _⟩

/-- Discs without open boundaries. -/
theorem empty (s : Multiset L) :
    HasDiscCellsAt (Universal.contraction L K d).discSystem X Y ρ ∅ s := by
  have key {s : Multiset L} (W : DiscCells (Universal.contraction L K d).discSystem
      (openObject []) (openObject [])) (h : W.free = s) :
      HasDiscCellsAt (Universal.contraction L K d).discSystem X Y ρ ∅ s :=
    ⟨_, _, W, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
      fun k => k.elim0, fun k => k.elim0, fun k => k.elim0, fun k => k.elim0,
        by rintro (k | k) <;> exact k.elim0,
          range_eq_empty_iff.2 ⟨by rintro (k | k) <;> exact k.elim0⟩, h⟩
  induction s using Multiset.induction with
  | empty =>
    obtain ⟨W, hW, -⟩ := DiscCells.exists_strips
      (.refl (openObject (K := K) (d := d) (L := L) []).obj.boundary)
    exact key W hW
  | cons p s ih =>
    obtain ⟨W, hW⟩ := DiscCells.exists_freeDisc (K := K) (d := d) p
    have := (key W hW).union ih (disjoint_empty _)
    rwa [union_empty, Multiset.singleton_add] at this

end HasDiscCellsAt

/-- **All discs have the expected values.** -/
theorem hasDiscCells [CharZero K] : HasDiscCells (Universal.contraction L K d).discSystem := by
  intro X Y l π s hl h
  have hb (e) : Sum.elim X.obj.boundary.src Y.obj.boundary.tgt e =
      Sum.elim X.obj.boundary.tgt Y.obj.boundary.src (π.symm e) := by
    have := hl.label_eq (π.symm e)
    rw [π.apply_symm_apply] at this
    exact this.symm
  have H : HasDiscCellsAt (Universal.contraction L K d).discSystem X Y π.symm univ s := by
    refine .of_forall (.empty s) fun e => ?_
    obtain hY | ⟨-, h, hX⟩ := h
    · exact HasDiscCellsAt.cycle hY hb e
    · have hπ : π.symm = π := Equiv.ext fun e => π.symm_apply_eq.2 (h e).2.symm
      rw [hπ] at hb ⊢
      refine ⟨_, .inl rfl, ?_, .pair h hX hb e⟩
      rintro _ (rfl | rfl)
      exacts [⟨0, rfl⟩, ⟨1, (h e).2⟩]
  obtain ⟨W, rfl, hn⟩ := H.exists_discCells
  obtain ⟨W', h1, h2, h3⟩ := W.exists_list_eq (l := l) (by rwa [hn])
  exact ⟨W', h1, h2, h3.trans hn⟩

/-- **Discs generate the chains of open surfaces**, up to quasi-isomorphism. -/
theorem isQuasiFullyFaithful_discSystem [CharZero K] :
    IsQuasiFullyFaithful (Universal.contraction L K d).discSystem.functor :=
  isQuasiFullyFaithful_of_hasDiscCells hasDiscCells

end StatementNotions.OpenModuli
