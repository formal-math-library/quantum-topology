/-
Discs of closed paths with their values.
-/
import Canon.Lemmas.ChainFactorization.TheoryCalabiYau.ClosedJoin
import Canon.Lemmas.StatementNotions.OpenModuli.Discs.Proofs.Dissection
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.DiscContraction
import Canon.Lemmas.StatementNotions.OpenModuli.Universal.Joins

/-!
# Discs of closed paths

The disc of a closed path of branes is one disc whose open boundaries are all incoming.  A system of
discs sends it to a nonzero multiple of a multiplication closed by a pairing.  So it is a disc with
a cell if the closed multiplication is one.

## Main results

* `ChainFactorization.TheoryCalabiYau.isDiscs_closedDisc`: the order of the open boundaries.
* `StatementNotions.OpenModuli.Universal.DiscSystem.exists_functor_map_closedDisc`: the value.
* `StatementNotions.OpenModuli.DiscCells.exists_closedDisc`: the disc with its cell.
-/

universe u

noncomputable section

namespace ChainFactorization.TheoryCalabiYau

open CellList CellItem

variable {L : Type u}

/-- The intervals of a closed path. -/
theorem getElem_closedPath (P : List L) (hP : P ≠ []) (k : ℕ)
    (hk : k < (arcs P ++ [closing P hP]).length) (hk' : k < P.length) :
    (arcs P ++ [closing P hP])[k] =
      (P[k], P[(k + 1) % P.length]'(Nat.mod_lt _ (k.zero_le.trans_lt hk'))) := by
  rcases Nat.lt_or_ge k (arcs P).length with h | h
  · rw [List.getElem_append_left h]
    rw [length_arcs] at h
    simp [arcs, Nat.mod_eq_of_lt (show k + 1 < P.length by omega)]
  · rw [List.getElem_append_right h]
    rw [length_arcs] at h
    obtain rfl : k = P.length - 1 := by omega
    have h1 : P.length - 1 + 1 = P.length := by omega
    simp only [closing, List.getElem_singleton, List.getLast_eq_getElem, h1, Nat.mod_self,
      List.head_eq_getElem]

/-- The disc of a closed path, with the order of its intervals. -/
theorem isDiscs_closedDisc (P : List L) (hP : P ≠ [])
    {π : Equiv.Perm (Fin (openBoundary (arcs P ++ [closing P hP])).numOpen ⊕
      Fin (openBoundary ([] : List (L × L))).numOpen)}
    (h : ∀ k l, l.1 = (k.1 + 1) % P.length → π (.inl k) = .inl l) :
    (closedDisc P hP).IsDiscs π 0 := by
  have hpos := List.length_pos_iff.2 hP
  have hN : (arcs P ++ [closing P hP]).length = P.length := by
    rw [List.length_append, length_arcs, List.length_singleton]
    omega
  set w : List (ℕ × Option L) := (P.rotate 1).zipIdx.map fun p => (p.2, some p.1) with hw
  have hwl : w.length = P.length := by simp [hw]
  have hget : ∀ i (hi : i < w.length), w[i] = (i, some (P[(i + 1) % P.length]'
      (Nat.mod_lt _ hpos))) := fun i hi => by simp [hw, List.getElem_rotate]
  have hmem : ∀ x ∈ closedDisc P hP, x = disc w ∨ ∃ k, x = openIn k k.val := fun x hx => by
    rcases List.mem_cons.1 hx with rfl | hx
    · exact .inl rfl
    · obtain ⟨k, -, rfl⟩ := List.mem_map.1 hx
      exact .inr ⟨k, rfl⟩
  have hwm : disc w ∈ closedDisc P hP := List.mem_cons_self
  have hword : (closedDisc P hP).flatMap CellItem.word = w := by
    simp [closedDisc, List.flatMap_cons, List.flatMap_map, word, ← hw]
  have hslots : (closedDisc P hP).slots = List.range P.length := by
    rw [slots, hword]
    refine List.ext_getElem (by simp [hwl]) fun i h₁ h₂ => ?_
    rw [List.getElem_map, hget, List.getElem_range]
  have hn : (closedDisc P hP).slots.Nodup := hslots ▸ List.nodup_range
  have hin : ∀ o a, openIn o a ∈ closedDisc P hP → a = o.val := fun o a hx => by
    rcases hmem _ hx with h' | ⟨k, h'⟩ <;> cases h'
    rfl
  have hafter : ∀ i (hi : i < P.length), (closedDisc P hP).labelAfter i =
      some (P[(i + 1) % P.length]'(Nat.mod_lt _ hpos)) := fun i hi =>
    labelAfter_eq hn hwm (hget i (hwl ▸ hi) ▸ List.getElem_mem (hwl ▸ hi))
  have hnext : ∀ i, i < P.length → (closedDisc P hP).next i = (i + 1) % P.length := fun i hi => by
    have h1 := next_getElem hn hwm (i := i) (hwl ▸ hi)
    rw [hget, hget] at h1
    exact h1.trans (by rw [hwl])
  have hbefore : ∀ i (hi : i < P.length), (closedDisc P hP).labelBefore i = some P[i] :=
    fun i hi => by
    obtain ⟨j, hj, rfl⟩ : ∃ j < P.length, (j + 1) % P.length = i := by
      rcases Nat.eq_zero_or_pos i with rfl | h0
      · exact ⟨P.length - 1, by omega, by rw [Nat.sub_add_cancel hpos, Nat.mod_self]⟩
      · exact ⟨i - 1, by omega, by rw [Nat.sub_add_cancel h0, Nat.mod_eq_of_lt hi]⟩
    exact (congrArg _ (hnext j hj).symm).trans ((labelBefore_next j).trans (hafter j hj))
  refine ⟨isNodal_of_local rfl rfl hn ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_, fun a b hx => ?_, ?_, ?_⟩
  · have he : (closedDisc P hP).flatMap ends = List.range P.length := by
      rw [← hN]
      simp [closedDisc, List.flatMap_cons, List.flatMap_map, ends, ← List.map_eq_flatMap]
      exact congrArg List.range List.length_append
    rw [he, hslots]
  · simp [closedDisc, List.filterMap_cons, openInIndex, List.filterMap_map, Function.comp_def]
  · simp [closedDisc, List.filterMap_cons, openOutIndex, List.filterMap_map, Function.comp_def]
    rfl
  · intro u hu
    rcases hmem _ hu with h' | ⟨k, h'⟩ <;> cases h'
    exact List.length_pos_iff.1 (hwl ▸ hpos)
  · intro z hz
    rw [hword] at hz
    obtain ⟨p, -, rfl⟩ := List.mem_map.1 hz
    simp
  · intro a b hx
    rcases hmem _ hx with h' | ⟨k, h'⟩ <;> cases h'
  · intro o a hx
    obtain rfl := hin o a hx
    have ho : o.val < P.length := hN ▸ o.2
    have h1 := getElem_closedPath P hP o.val o.2 ho
    exact ⟨(hbefore _ ho).trans (congrArg (fun p : L × L => some p.1) h1).symm,
      (hafter _ ho).trans (congrArg (fun p : L × L => some p.2) h1).symm⟩
  · exact fun o => o.elim0
  · rcases hmem _ hx with h' | ⟨k, h'⟩ <;> cases h'
  · rintro (o | o) a b ha hb
    · obtain rfl := hin o a ha
      have ho : o.val < P.length := hN ▸ o.2
      rw [h o ⟨(o.val + 1) % P.length, (Nat.mod_lt _ hpos).trans_eq hN.symm⟩ rfl] at hb
      rw [hin _ b hb, hnext _ ho]
    · exact o.elim0
  · simp [closedDisc, freeLabel, List.filterMap_cons, List.filterMap_map, Function.comp_def]

end ChainFactorization.TheoryCalabiYau

namespace StatementNotions.OpenModuli

open CategoryTheory Simplicial ChainFactorization OrientedSimplicialSet SurfaceFamily Set
open TheoryCalabiYau (openObject)

variable {L K : Type u} [Field K] [CharZero K] {d : ℤ}

/-- The value of the disc of a closed path under a system of discs. -/
theorem Universal.DiscSystem.exists_functor_map_closedDisc {S : OrientedCategory L}
    (D : Universal.DiscSystem S K d) (P : List L) (h : 3 ≤ P.length) (hP : P ≠ []) :
    ∃ ε : K, ε ≠ 0 ∧ D.functor.map (ObjectProperty.homMk (chainClass K d
        (TheoryCalabiYau.closedDisc P hP)) :
          (openObject (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]) : Open K d L) ⟶
            openObject []) = ε • Universal.closedDisc D.disc P h hP := by
  let f : (openObject (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]) : Open K d L) ⟶
      openObject [] := ObjectProperty.homMk (chainClass K d (TheoryCalabiYau.closedDisc P hP))
  have hu : ∀ r : ℤˣ, ((r : ℤ) : K) ≠ 0 := fun r =>
    ((Int.castRingHom K).isUnit_map r.isUnit).ne_zero
  let r : ℤˣ := (d * ((P.length : ℤ) - 1)).negOnePow
  let s : ℤˣ := ((P.length - 1 : ℕ) : ℤ).negOnePow
  have h1 : TheoryCalabiYau.closedJoinHom P h = ((r : ℤ) : K) • f :=
    ObjectProperty.hom_ext _ (TheoryCalabiYau.closedJoinHom_hom P h)
  have h2 : D.functor.map (TheoryCalabiYau.closedJoinHom P h) =
      (((s : ℤ) * 1 : ℤ) : K) • Universal.closedDisc D.disc P h hP := by
    refine (D.functor_map_joinHom (.mult P h) (.pairing (P.head hP) (P.getLast hP)) []
      [(P.getLast hP, P.head hP)] rfl).trans (congrArg (_ • ·) ?_)
    have key : ∀ {A B C E : OrientedCategory.ChainCategory S K d} (f : A ⟶ B) (g : B ⟶ C)
        (h : C ⟶ E), f ≫ g ≫ h = 𝟙 A ≫ f ≫ g ≫ h ≫ 𝟙 E := fun f g h => by
      rw [Category.comp_id, Category.id_comp]
    exact key _ _ _
  have h3 : ((r : ℤ) : K) • D.functor.map f =
      (((s : ℤ) * 1 : ℤ) : K) • Universal.closedDisc D.disc P h hP :=
    (D.functor.map_smul _ f).symm.trans ((congrArg D.functor.map h1).symm.trans h2)
  refine ⟨((r : ℤ) : K)⁻¹ * ((s : ℤ) : K), mul_ne_zero (inv_ne_zero (hu r)) (hu s), ?_⟩
  rw [mul_one] at h3
  rw [mul_smul, ← h3]
  exact (inv_smul_smul₀ (hu r) _).symm

/-- **The disc of a closed path** with its value, if the value of the system is a cell. -/
theorem DiscCells.exists_closedDisc
    {D : Universal.DiscSystem (fillingFlags (orientationTheory L)) K d} (P : List L)
    (h : 3 ≤ P.length) (hP : P ≠ [])
    {X : SurfaceFamily (openBoundary (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]))
      (openBoundary []) 0} {o : (orientationTheory L).Or X}
    {c : (ofSSet (nerve (ULift.{u} X.Fillings))).Chains K 0} (hX : X.IsThick)
    [SimplyConnectedSpace X.carrier]
    (hn : ∀ k l, l.1 = (k.1 + 1) % P.length → X.next (.inl l) = .inl k)
    (hv : Universal.closedDisc D.disc P h hP = (X.allFillings o).chains
      (α := Universal.seqBoundary _) (β := Universal.seqBoundary _) K d c)
    (hc : ∀ dim (A : X.Fillings), HasSphericalLinks K dim → A.1 = X.leastArcs → IsCell dim ⟨A⟩ c) :
    ∃ W : DiscCells D (openObject (ChainFactorization.arcs P ++ [(P.getLast hP, P.head hP)]))
      (openObject []), W.free = 0 ∧
        ∀ k l, l.1 = (k.1 + 1) % P.length → W.surface.next (.inl l) = .inl k := by
  obtain ⟨ε, hε, hf⟩ := D.exists_functor_map_closedDisc P h hP
  refine ⟨{
    list := TheoryCalabiYau.closedDisc P hP
    surface := X
    free := 0
    orientation := o
    cell := ε • c
    isDiscs_list := TheoryCalabiYau.isDiscs_closedDisc P hP fun k l hkl =>
      X.next.symm_apply_eq.2 (hn k l hkl).symm
    isDiscs_surface := ?_
    isThick_surface := hX
    functor_map := ?_
    isCell_cell := fun dim A hdim hA => (hc dim A hdim hA).smul hε }, rfl, hn⟩
  · have hz (z : X.carrier) := PreconnectedSpace.connectedComponent_eq_univ z
    refine ⟨fun p => ?_, rfl, 0, Fin.elim0, fun k => k.elim0, fun p => ⟨fun h0 => ?_,
      fun ⟨k, _⟩ => k.elim0⟩, rfl⟩
    · rw [hz]
      exact (Homeomorph.Set.univ _).toHomotopyEquiv.simplyConnectedSpace
    · refine (eq_empty_iff_forall_notMem.1 h0 (.inl ⟨0, ?_⟩) ((mem_endsAt_iff
        ((ExtendedSimplex.chart 0).symm 0) (middlePoint 0)).2 (hz p ▸ mem_univ _))).elim
      exact List.length_pos_of_ne_nil (List.concat_ne_nil _ _)
  · exact hf.trans ((congrArg (ε • ·) hv).trans (map_smul _ ε c).symm)

end StatementNotions.OpenModuli
