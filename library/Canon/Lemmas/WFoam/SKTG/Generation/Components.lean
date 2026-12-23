import Canon.Lemmas.WFoam.SKTG.Generation.Connected

/-!
# All nets with one or two ends

A closed component or a part that is not connected to the tangle ends comes from a connected net
by an unzip of an edge between two new vertices.

## Main results

* `WFoamB.SKTG.Seeded.admits_of_wf`.
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {P : Skeleton → Prop}

namespace Net

variable {k n M : ℕ} {fs : List Bool} {L : List (End × End)}

/-- Two new vertices, numbered last, make a well formed net. -/
theorem WF.add_two (hU : WF ⟨k, fs, L, n⟩) (hM : fs.length = M) {E : List (End × End)} {m : ℕ}
    (h : (ports E).Perm ([End.leg M 0, End.leg M 1, End.leg M 2, End.leg (M + 1) 0,
      End.leg (M + 1) 1, End.leg (M + 1) 2] ++ ports L)) :
    WF ⟨k, fs ++ [true, false], E, m⟩ := by
  show (ports E).Perm (skelEnds k (fs ++ [true, false]).length 0)
  rw [List.length_append, hM]
  refine h.trans ((List.perm_append_comm.trans ?_).trans (skelEnds_add k M 2).symm)
  refine List.Perm.append (hM ▸ hU) (List.Perm.of_eq ?_)
  rw [shiftV, map_skelEndsOn]
  simp [skelEndsOn, List.range_succ, Nat.add_comm 1 M]

/-- Undoing an unzip between the two new vertices leaves the other ends as they are. -/
theorem map_shift₂_of_wf (hU : WF ⟨k, fs, L, n⟩) (hM : fs.length = M) {e : End}
    (he : e ∈ ports L) : shift₂ M (M + 1) e = e := by
  rcases hU.bound he with ⟨i, -, rfl⟩ | ⟨u, hu, l, rfl⟩
  · rfl
  · simp only at hu
    show End.leg (shiftDown [M, M + 1] u) l = _
    rw [shiftDown_pair, if_neg (by omega), if_neg (by omega)]
    rfl

/-- The unzip of the two new vertices. -/
theorem Admits.join (hP : Closed P) (hU : WF ⟨k, fs, L, n⟩) (hM : fs.length = M)
    {p₁ p₂ q₁ q₂ : End} {R : List (End × End)}
    (hL : (L.map edge).Perm (((p₁, q₂) :: (p₂, q₁) :: R).map edge))
    (h : Admits P ⟨k, fs ++ [true, false], (End.leg M 0, End.leg (M + 1) 0) ::
      (p₁, End.leg M 1) :: (p₂, End.leg M 2) :: (End.leg (M + 1) 1, q₁) ::
      (End.leg (M + 1) 2, q₂) :: R, n⟩) : Admits P ⟨k, fs, L, n⟩ := by
  have hv : (fs ++ [true, false]).getD M true = true := by simp [List.getD_eq_getElem?_getD, ← hM]
  have hw : (fs ++ [true, false]).getD (M + 1) true = false := by
    simp [List.getD_eq_getElem?_getD, ← hM]
  have h' : Admits P _ := ⟨(relisted_unzip h.1 hv hw).1, Holds.unzip hP h.1 hv hw h.2⟩
  have hd : drop₂ (fs ++ [true, false]) M (M + 1) = fs := by
    simp [drop₂, List.eraseIdx_append_of_length_le, ← hM]
  rw [hd] at h'
  refine Admits.congr hP (List.Perm.trans (List.Perm.of_eq ?_) hL.symm) h'
  refine congrArg _ ((List.map_congr_left fun p hp => ?_).trans (List.map_id' _))
  have hsub : ∀ z ∈ ports ((p₁, q₂) :: (p₂, q₁) :: R), z ∈ ports L := fun z hz =>
    (ports_perm_edge hL).symm.subset hz
  exact Prod.ext (map_shift₂_of_wf hU hM (hsub _ (mem_ports_fst hp)))
    (map_shift₂_of_wf hU hM (hsub _ (mem_ports_snd hp)))

/-- The unzip of the two new vertices that closes up an edge. -/
theorem Admits.joinLoop (hP : Closed P) (hU : WF ⟨k, fs, L, n + 1⟩) (hM : fs.length = M)
    {p q : End} {R : List (End × End)} (hL : (L.map edge).Perm (((p, q) :: R).map edge))
    (h : Admits P ⟨k, fs ++ [true, false], (End.leg M 0, End.leg (M + 1) 0) ::
      (End.leg (M + 1) 2, End.leg M 1) :: (p, End.leg M 2) :: (End.leg (M + 1) 1, q) :: R, n⟩) :
    Admits P ⟨k, fs, L, n + 1⟩ := by
  have hv : (fs ++ [true, false]).getD M true = true := by simp [List.getD_eq_getElem?_getD, ← hM]
  have hw : (fs ++ [true, false]).getD (M + 1) true = false := by
    simp [List.getD_eq_getElem?_getD, ← hM]
  have h' : Admits P _ :=
    ⟨(relisted_unzipLoop h.1 hv hw).1, Holds.unzipLoop hP h.1 hv hw h.2⟩
  have hd : drop₂ (fs ++ [true, false]) M (M + 1) = fs := by
    simp [drop₂, List.eraseIdx_append_of_length_le, ← hM]
  rw [hd] at h'
  refine Admits.congr hP (List.Perm.trans (List.Perm.of_eq ?_) hL.symm) h'
  refine congrArg _ ((List.map_congr_left fun e he => ?_).trans (List.map_id' _))
  have hsub : ∀ z ∈ ports ((p, q) :: R), z ∈ ports L := fun z hz =>
    (ports_perm_edge hL).symm.subset hz
  exact Prod.ext (map_shift₂_of_wf hU hM (hsub _ (mem_ports_fst he)))
    (map_shift₂_of_wf hU hM (hsub _ (mem_ports_snd he)))

/-- The number of ends that are not linked to the first tangle end. -/
noncomputable def unreached (U : Net) : ℕ := by
  classical exact ((ports U.pairs).toFinset.filter fun e => ¬Linked U.pairs (End.tangle 0) e).card

end Net

open Net

/-- Nets with one or two ends and without closed components. -/
theorem Seeded.admits_of_loops_zero (hP : Seeded P) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∀ (d : ℕ) {fs : List Bool} {L : List (End × End)}, Net.WF ⟨k, fs, L, 0⟩ →
      unreached ⟨k, fs, L, 0⟩ = d → Admits P ⟨k, fs, L, 0⟩ := by
  classical
  intro d
  induction d using Nat.strong_induction_on with
  | _ d ih =>
  intro fs L hU hd
  by_cases hc : Connected ⟨k, fs, L, 0⟩
  · exact hP.admits_of_connected hk _ fs L rfl hU hc
  obtain ⟨p₂, hp₂, hnl⟩ : ∃ p ∈ Net.ports L, ¬Net.Linked L (End.tangle 0) p := by
    simpa [Connected] using hc
  obtain ⟨q₂, h₁⟩ := exists_edge (hU.tangle_mem (i := 0) (show 0 < k by omega))
  obtain ⟨q₁, h₂⟩ := exists_edge hp₂
  have key := exists_rest (L := L) (E := [(End.tangle 0, q₂), (p₂, q₁)]) ?_ ?_
  · obtain ⟨R, hR⟩ := key
    set M := fs.length
    set E : List (End × End) := (End.leg M 0, End.leg (M + 1) 0) :: (End.tangle 0, End.leg M 1) ::
      (p₂, End.leg M 2) :: (End.leg (M + 1) 1, q₁) :: (End.leg (M + 1) 2, q₂) :: R
    have hperm : (Net.ports E).Perm ([End.leg M 0, End.leg M 1, End.leg M 2, End.leg (M + 1) 0,
        End.leg (M + 1) 1, End.leg (M + 1) 2] ++ Net.ports L) := by
      refine List.Perm.trans ?_ ((ports_perm_edge hR).symm.append_left _)
      rw [List.perm_iff_count]
      intro z
      simp only [E, List.cons_append, List.nil_append, ports_cons, List.count_cons]
      omega
    have hV : Net.WF ⟨k, fs ++ [true, false], E, 0⟩ := hU.add_two rfl hperm
    refine Admits.join hP.closed hU rfl hR (ih _ ?_ hV rfl)
    have hv : ∀ l, Net.Linked E (End.tangle 0) (End.leg M l) := fun l =>
      (linked_edge (b := End.leg M 1) (by simp [E, edge])).trans (linked_vertex M 1 l)
    have hw : ∀ l, Net.Linked E (End.tangle 0) (End.leg (M + 1) l) := fun l =>
      ((hv 0).trans (linked_edge (by simp [E, edge]))).trans (linked_vertex (M + 1) 0 l)
    have hq₂ : Net.Linked E (End.tangle 0) q₂ :=
      (hw 2).trans (linked_edge (by simp [E, edge]))
    have hp₂' : Net.Linked E (End.tangle 0) p₂ :=
      (hv 2).trans (linked_edge (by simp [E, edge, Sym2.eq_swap]))
    have hq₁ : Net.Linked E (End.tangle 0) q₁ :=
      (hw 1).trans (linked_edge (by simp [E, edge]))
    have hup : ∀ a b, Adjacent L a b → Net.Linked E a b := fun a b hab => by
      rcases hab with hab | ⟨v, l, l', rfl, rfl⟩
      · obtain ⟨p, hp, e⟩ := List.mem_map.1 (hR.mem_iff.1 hab)
        suffices Net.Linked E p.1 p.2 by
          rcases Sym2.eq_iff.1 (show s(p.1, p.2) = s(a, b) from e) with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
          exacts [this, this.symm]
        simp only [List.cons_append, List.nil_append, List.mem_cons] at hp
        rcases hp with rfl | rfl | hp
        · exact hq₂
        · exact hp₂'.symm.trans hq₁
        · refine linked_edge ?_
          simp only [E, List.map_cons, List.mem_cons]
          exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (List.mem_map_of_mem hp)))))
      · exact linked_vertex v l l'
    rw [← hd]
    unfold unreached
    refine Finset.card_lt_card (Finset.ssubset_iff_of_subset ?_ |>.2 ⟨p₂, ?_, ?_⟩)
    · intro e he
      simp only [Finset.mem_filter, List.mem_toFinset] at he ⊢
      obtain ⟨he, hne⟩ := he
      refine ⟨?_, fun h => hne (Relation.ReflTransGen.lift' id hup _ _ h)⟩
      have := hperm.subset he
      rcases List.mem_append.1 this with h | h
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
        rcases h with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [absurd (hv _) hne, absurd (hv _) hne, absurd (hv _) hne, absurd (hw _) hne,
          absurd (hw _) hne, absurd (hw _) hne]
      · exact h
    · simp only [Finset.mem_filter, List.mem_toFinset]
      exact ⟨hp₂, hnl⟩
    · simp only [Finset.mem_filter, not_and, not_not]
      exact fun _ => hp₂'
  · simp only [List.map_cons, List.map_nil, List.nodup_cons, List.mem_singleton, List.not_mem_nil,
      not_false_eq_true, List.nodup_nil, and_true, edge]
    intro h
    apply hnl
    rcases Sym2.eq_iff.1 h with ⟨h, -⟩ | ⟨-, h⟩
    · exact h ▸ Relation.ReflTransGen.refl
    · exact h ▸ linked_edge h₁
  · simp only [List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp, forall_eq, edge]
    exact ⟨h₁, h₂⟩

/-- **Nets with one or two ends.** -/
theorem Seeded.admits_of_wf (hP : Seeded P) {k : ℕ} (hk : k = 1 ∨ k = 2) :
    ∀ (n : ℕ) {fs : List Bool} {L : List (End × End)}, Net.WF ⟨k, fs, L, n⟩ →
      Admits P ⟨k, fs, L, n⟩
  | 0, _, _, hU => hP.admits_of_loops_zero hk _ hU rfl
  | n + 1, fs, L, hU => by
    obtain ⟨q, h⟩ := exists_edge (hU.tangle_mem (i := 0) (show 0 < k by omega))
    obtain ⟨R, hR⟩ := exists_rest (L := L) (E := [(End.tangle 0, q)])
      (List.nodup_singleton _) (by simpa [edge] using h)
    set M := fs.length
    have hperm : (Net.ports ((End.leg M 0, End.leg (M + 1) 0) ::
        (End.leg (M + 1) 2, End.leg M 1) :: (End.tangle 0, End.leg M 2) ::
        (End.leg (M + 1) 1, q) :: R)).Perm ([End.leg M 0, End.leg M 1, End.leg M 2,
        End.leg (M + 1) 0, End.leg (M + 1) 1, End.leg (M + 1) 2] ++ Net.ports L) := by
      refine List.Perm.trans ?_ ((ports_perm_edge hR).symm.append_left _)
      rw [List.perm_iff_count]
      intro z
      simp only [List.cons_append, List.nil_append, ports_cons, List.count_cons]
      omega
    exact Admits.joinLoop hP.closed hU rfl hR
      (admits_of_wf hP hk n (hU.add_two rfl hperm))

end SKTG

end WFoamB
