import Canon.Lemmas.WFoam.SKTG.Generation.Derivation

/-!
# The replacement of a vertex by a vertex of any family with any order of its legs

A decorated bubble has one vertex of a family and one free vertex. Inserted at the distinguished
leg of a vertex of the other family and unzipped with it, it replaces that vertex by the free
one, which is numbered last.

## Main definitions

* `WFoamB.SKTG.Net.Admits`: a well formed net that has the property.
* `WFoamB.SKTG.Bubble`: a decorated bubble has the property.
* `WFoamB.SKTG.Net.moveLast`: a vertex is replaced and numbered last.

## Main results

* `WFoamB.SKTG.Bubble.admits_moveLast`, `WFoamB.SKTG.Seeded.admits_moveLast`.
-/

namespace WFoamB

namespace SKTG

open Diagram

variable {P : Skeleton → Prop}

namespace Net

/-- A well formed net that has the property. -/
def Admits (P : Skeleton → Prop) (U : Net) : Prop :=
  U.WF ∧ U.Holds P

theorem Admits.congr (hP : Closed P) {k n : ℕ} {fs : List Bool} {L M : List (End × End)}
    (h : (L.map edge).Perm (M.map edge)) (hL : Admits P ⟨k, fs, L, n⟩) :
    Admits P ⟨k, fs, M, n⟩ :=
  ⟨hL.1.of_perm rfl rfl (ports_perm_edge h.symm), Holds.congr hP h hL.1 hL.2⟩

theorem edge_map (f : End → End) (p : End × End) :
    edge (Prod.map f f p) = (edge p).map f :=
  rfl

theorem edges_map (f : End → End) {L M : List (End × End)}
    (h : (L.map edge).Perm (M.map edge)) :
    ((L.map (Prod.map f f)).map edge).Perm ((M.map (Prod.map f f)).map edge) := by
  have := h.map (Sym2.map f)
  simp only [List.map_map] at this ⊢
  exact this

/-- An end of the pairs can be taken to be the second end of the first pair. -/
theorem exists_pair {L : List (End × End)} {e : End} (h : e ∈ ports L) :
    ∃ p rest, (L.map edge).Perm (((p, e) :: rest).map edge) := by
  obtain ⟨q, hq, he⟩ := List.mem_flatMap.1 h
  have hp := (List.perm_cons_erase hq).map edge
  simp only [List.mem_cons, List.not_mem_nil, or_false] at he
  rcases he with rfl | rfl
  · exact ⟨q.2, L.erase q, hp.trans (List.Perm.of_eq (by simp [edge, Sym2.eq_swap]))⟩
  · exact ⟨q.1, L.erase q, hp⟩

/-- Two ends that are not joined are the second ends of the first two pairs. -/
theorem exists_two {L : List (End × End)} {e₁ e₂ : End} (h₁ : e₁ ∈ ports L) (h₂ : e₂ ∈ ports L)
    (hne : e₁ ≠ e₂) (h : s(e₁, e₂) ∉ L.map edge) :
    ∃ p₁ p₂ rest, (L.map edge).Perm (((p₁, e₁) :: (p₂, e₂) :: rest).map edge) := by
  obtain ⟨p₁, r, hr⟩ := exists_pair h₁
  have hm := (ports_perm_edge hr).subset h₂
  rcases List.mem_cons.1 hm with rfl | hm
  · exact absurd (hr.mem_iff.2 (List.mem_cons.2 (Or.inl Sym2.eq_swap))) h
  rcases List.mem_cons.1 hm with e | hm
  · exact absurd e hne.symm
  obtain ⟨p₂, rest, hrest⟩ := exists_pair hm
  exact ⟨p₁, p₂, rest, hr.trans (hrest.cons _)⟩

/-- The renaming of the ends when the vertex `v` becomes the vertex `last`, with its legs
permuted, and the vertices after it move down. -/
def moveEnd (v last : ℕ) (π : Equiv.Perm Leg) : End → End
  | End.leg u l => if u = v then End.leg last (π l) else End.leg (shiftDown [v] u) l
  | e => e

/-- The vertex `v` is replaced by a vertex of the family `f` with its legs in another order,
numbered last. -/
def moveLast (U : Net) (v : ℕ) (π : Equiv.Perm Leg) (f : Bool) : Net :=
  ⟨U.ends, U.fams.eraseIdx v ++ [f],
    U.pairs.map (Prod.map (moveEnd v (U.fams.length - 1) π) (moveEnd v (U.fams.length - 1) π)),
    U.loops⟩

end Net

open Net

/-- The bubble whose vertex of the family `!t` has its distinguished leg at one tangle end and is
joined crosswise to the legs of a vertex of the family `f` in the order `π` has the property. -/
def Bubble (P : Skeleton → Prop) (t : Bool) (π : Equiv.Perm Leg) (f : Bool) : Prop :=
  ∃ (first : Bool) (i j : Fin 2), i ≠ j ∧
    let s : ℕ := if first then 0 else 1
    let m : ℕ := if first then 1 else 0
    Admits P ⟨2, if first then [!t, f] else [f, !t],
      [(End.tangle i, End.leg s 0), (End.tangle j, End.leg m (π 0)),
        (End.leg s 2, End.leg m (π 1)), (End.leg s 1, End.leg m (π 2))], 0⟩

/-- A decorated bubble replaces a vertex whose legs `1` and `2` are not joined. -/
theorem Bubble.admits_moveLast (hP : Closed P) {t f : Bool} {π : Equiv.Perm Leg}
    (hB : Bubble P t π f) {k n v : ℕ} {fs : List Bool} {L : List (End × End)}
    (hU : Admits P ⟨k, fs, L, n⟩) (hv : v < fs.length) (ht : fs.getD v true = t)
    (hl : s(End.leg v 1, End.leg v 2) ∉ L.map edge) :
    Admits P (moveLast ⟨k, fs, L, n⟩ v π f) := by
  obtain ⟨first, i, j, hij, hS⟩ := hB
  set N := fs.length with hN
  set s : ℕ := if first then 0 else 1 with hs
  set m : ℕ := if first then 1 else 0 with hm
  set gs : List Bool := if first then [!t, f] else [f, !t] with hgs
  have hgl : gs.length = 2 := by cases first <;> rfl
  have hv' : ∀ l, End.leg v l ∈ Net.ports L := fun l => hU.1.symm.subset (by
    simp only [skelEnds, List.mem_append, List.mem_flatMap, List.mem_range]
    exact Or.inl (Or.inr ⟨v, hv, by fin_cases l <;> simp⟩))
  obtain ⟨b, L₀, hL₀⟩ := exists_pair (hv' 0)
  have hnd : (Net.ports ((b, End.leg v 0) :: L₀)).Nodup :=
    (ports_perm_edge hL₀).nodup_iff.1 hU.1.nodup
  simp only [ports_cons, List.nodup_cons, List.mem_cons, not_or] at hnd
  obtain ⟨⟨hb0, -⟩, h0L, -⟩ := hnd
  set M : List (End × End) := [(End.leg (s + N) 2, End.leg (m + N) (π 1)),
    (End.leg (s + N) 1, End.leg (m + N) (π 2))]
  have hW : Admits P ⟨k, fs ++ gs, (End.leg v 0, End.leg (s + N) 0) ::
      (End.leg (m + N) (π 0), b) :: (L₀ ++ M), n⟩ := by
    have hij' : (i = 0 ∧ j = 1) ∨ (i = 1 ∧ j = 0) := by omega
    rcases hij' with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    · have hT := hU.congr hP (M := (End.leg v 0, b) :: L₀)
        (hL₀.trans (List.Perm.of_eq (by simp [edge, Sym2.eq_swap])))
      have hS' := hS.congr hP (M := (End.tangle 0, End.leg (s, (0 : Leg)).1 (s, (0 : Leg)).2) ::
          (End.leg (m, π 0).1 (m, π 0).2, End.tangle 1) ::
          [(End.leg s 2, End.leg m (π 1)), (End.leg s 1, End.leg m (π 2))])
        (List.Perm.of_eq (by simp [edge, Sym2.eq_swap]))
      exact Holds.insert hP hT.1 hS'.1 hT.2 hS'.2
    · have hT := hU.congr hP (M := (b, End.leg v 0) :: L₀) hL₀
      have hS' := hS.congr hP (M := (End.tangle 0, End.leg (m, π 0).1 (m, π 0).2) ::
          (End.leg (s, (0 : Leg)).1 (s, (0 : Leg)).2, End.tangle 1) ::
          [(End.leg s 2, End.leg m (π 1)), (End.leg s 1, End.leg m (π 2))])
        (((List.Perm.swap _ _ _).map edge).trans
          (List.Perm.of_eq (by simp [edge, Sym2.eq_swap, s, m])))
      refine Admits.congr hP ?_
        (⟨(Holds.insert hP hT.1 hS'.1 hT.2 hS'.2).1, (Holds.insert hP hT.1 hS'.1 hT.2 hS'.2).2⟩ :
          Admits P _)
      refine ((List.Perm.swap _ _ _).map edge).trans (List.Perm.of_eq ?_)
      simp [edge, M, shiftV_leg, Sym2.eq_swap, N]
  set R : List (End × End) := (End.leg (m + N) (π 0), b) :: L₀
  set ψ : End → End := fun e => if e = End.leg v 0 then End.leg (m + N) (π 0)
    else if e = End.leg v 1 then End.leg (m + N) (π 1)
    else if e = End.leg v 2 then End.leg (m + N) (π 2) else e with hψ
  have hR : ∀ l, l ≠ 0 → End.leg v l ∈ Net.ports R := fun l hl' => by
    have := (ports_perm_edge hL₀).subset (hv' l)
    simp only [ports_cons, List.mem_cons, leg_inj, hl', and_false, false_or] at this
    simp only [R, ports_cons, List.mem_cons]
    exact Or.inr this
  have hR12 : s(End.leg v 1, End.leg v 2) ∉ R.map edge := fun h => by
    rcases List.mem_cons.1 h with h | h
    · rcases Sym2.eq_iff.1 (h : s(End.leg v 1, End.leg v 2) = s(End.leg (m + N) (π 0), b)) with
        ⟨e, -⟩ | ⟨-, e⟩ <;> · have := (leg_inj.1 e).1; omega
    · exact hl (hL₀.mem_iff.2 (List.mem_cons_of_mem _ h))
  obtain ⟨p₁, p₂, rest, hp⟩ := exists_two (hR 1 (by decide)) (hR 2 (by decide))
    (fun e => absurd (leg_inj.1 e).2 (by decide)) hR12
  have hW' : Admits P ⟨k, fs ++ gs, (End.leg v 0, End.leg (s + N) 0) ::
      ((p₁, End.leg v 1) :: (p₂, End.leg v 2) :: rest ++ M), n⟩ :=
    hW.congr hP (by
      simp only [R, List.map_cons] at hp
      simp only [List.map_cons, List.map_append, List.cons_append]
      exact ((hp.append_right _)).cons _)
  have hsN : s + N < (fs ++ gs).length ∧ m + N < (fs ++ gs).length ∧ s ≠ m := by
    simp only [List.length_append, hgl, hs, hm]
    cases first <;> simp <;> omega
  have hgv : (fs ++ gs).getD v true = t := by rw [List.getD_append _ _ _ _ hv, ht]
  have hgw : (fs ++ gs).getD (s + N) true = !t := by
    rw [List.getD_append_right _ _ _ _ (by omega), show s + N - fs.length = s by omega]
    cases first <;> rfl
  have hres : Admits P ⟨k, drop₂ (fs ++ gs) v (s + N),
      ((p₁, End.leg (m + N) (π 1)) :: (p₂, End.leg (m + N) (π 2)) :: rest).map
        (Prod.map (shift₂ v (s + N)) (shift₂ v (s + N))), n⟩ := by
    cases t
    · have h := hW'.congr hP (M := (End.leg (s + N) 0, End.leg v 0) ::
          (End.leg (m + N) (π 2), End.leg (s + N) 1) :: (End.leg (m + N) (π 1), End.leg (s + N) 2)
          :: (End.leg v 1, p₁) :: (End.leg v 2, p₂) :: rest) (by
        rw [List.perm_iff_count]
        intro z
        simp only [M, List.map_cons, List.map_append, List.cons_append, List.map_nil, edge,
          List.count_cons, List.count_append, List.count_nil,
          Sym2.eq_swap (a := End.leg (s + N) 0), Sym2.eq_swap (a := End.leg v 1),
          Sym2.eq_swap (a := End.leg v 2), Sym2.eq_swap (a := End.leg (m + N) (π 1)),
          Sym2.eq_swap (a := End.leg (m + N) (π 2))]
        omega)
      have hr := Holds.unzip hP h.1 hgw hgv h.2
      have hwf := (relisted_unzip h.1 hgw hgv).1
      rw [show drop₂ (fs ++ gs) (s + N) v = drop₂ (fs ++ gs) v (s + N) by
          simp [drop₂, max_comm, min_comm],
        show shift₂ (s + N) v = shift₂ v (s + N) by
          funext e
          rcases e with x | ⟨x, l⟩ | x <;>
            simp [shift₂, End.map, shiftDown_pair, Nat.add_comm]] at hr hwf
      refine Admits.congr hP ?_ (⟨hwf, hr⟩ : Admits P _)
      refine edges_map _ (List.Perm.trans ?_ (List.Perm.swap _ _ _))
      exact List.Perm.of_eq (by simp [edge, Sym2.eq_swap])
    · have h := hW'.congr hP (M := (End.leg v 0, End.leg (s + N) 0) ::
          (p₁, End.leg v 1) :: (p₂, End.leg v 2) :: (End.leg (s + N) 1, End.leg (m + N) (π 2)) ::
          (End.leg (s + N) 2, End.leg (m + N) (π 1)) :: rest) (by
        rw [List.perm_iff_count]
        intro z
        simp only [M, List.map_cons, List.map_append, List.cons_append, List.map_nil, edge,
          List.count_cons, List.count_append, List.count_nil]
        omega)
      exact ⟨(relisted_unzip h.1 hgv hgw).1, Holds.unzip hP h.1 hgv hgw h.2⟩
  have hfs : drop₂ (fs ++ gs) v (s + N) = fs.eraseIdx v ++ [f] := by
    rw [drop₂, max_eq_right (by omega), min_eq_left (by omega),
      List.eraseIdx_append_of_length_le (by omega), show s + N - fs.length = s by omega,
      List.eraseIdx_append_of_lt_length hv]
    cases first <;> rfl
  rw [hfs] at hres
  refine hres.congr hP ?_
  have hmv : ∀ l, End.leg (m + N) l ≠ End.leg v 0 ∧ End.leg (m + N) l ≠ End.leg v 1 ∧
      End.leg (m + N) l ≠ End.leg v 2 := fun l =>
    ⟨fun e => by have := (leg_inj.1 e).1; omega, fun e => by have := (leg_inj.1 e).1; omega,
      fun e => by have := (leg_inj.1 e).1; omega⟩
  have hwf' : (Net.ports ((End.leg v 0, End.leg (s + N) 0) ::
      ((p₁, End.leg v 1) :: (p₂, End.leg v 2) :: rest ++ M))).Nodup := hW'.1.nodup
  have hfix : ∀ e ∈ p₁ :: p₂ :: Net.ports rest, ψ e = e := fun e he => by
    have hperm : (Net.ports ((End.leg v 0, End.leg (s + N) 0) ::
        ((p₁, End.leg v 1) :: (p₂, End.leg v 2) :: rest ++ M))).Perm
        ([End.leg v 0, End.leg v 1, End.leg v 2] ++
          ((p₁ :: p₂ :: Net.ports rest) ++ End.leg (s + N) 0 :: Net.ports M)) := by
      rw [List.perm_iff_count]
      intro z
      simp only [List.cons_append, ports_cons, ports_append, List.count_cons, List.count_append,
        List.nil_append]
      omega
    obtain ⟨-, -, hd⟩ := List.nodup_append.1 (hperm.nodup_iff.1 hwf')
    have key : ∀ l, e ≠ End.leg v l := fun l h =>
      hd _ (by fin_cases l <;> simp) e (List.mem_append_left _ he) h.symm
    simp [ψ, key]
  have hψL : ((R.map (Prod.map ψ ψ)).map edge).Perm
      (((p₁, End.leg (m + N) (π 1)) :: (p₂, End.leg (m + N) (π 2)) :: rest).map edge) := by
    refine (edges_map ψ hp).trans (List.Perm.of_eq (congrArg _ ?_))
    have e : rest.map (Prod.map ψ ψ) = rest := (List.map_congr_left fun q hq => Prod.ext
      (hfix _ (by simp [mem_ports_fst hq])) (hfix _ (by simp [mem_ports_snd hq]))).trans
      (List.map_id' _)
    simp [hfix p₁ (by simp), hfix p₂ (by simp), e, ψ, leg_inj]
  refine (edges_map _ hψL).symm.trans ?_
  refine List.Perm.trans ?_ (edges_map _ hL₀).symm
  have hre : ∀ e ∈ Net.ports L, shift₂ v (s + N) (ψ e) =
      moveEnd v (fs.length - 1) π e := fun e he => by
    rcases hU.1.bound he with ⟨x, -, rfl⟩ | ⟨u, hu, l, rfl⟩
    · have h0 : ∀ l, End.tangle x ≠ End.leg v l := fun l h => Sum.inl_ne_inr h
      simp only [ψ, h0, if_false]
      rfl
    · simp only at hu
      by_cases huv : u = v
      · subst huv
        have hlast : shiftDown [u, s + N] (m + N) = N - 1 := by
          rw [shiftDown_pair]
          cases first <;> simp [hs, hm] <;> split_ifs <;> omega
        rw [hN] at hlast
        fin_cases l <;> simp [ψ, leg_inj] <;>
          simp [shift₂, End.map, moveEnd, End.leg, hlast, hN] <;> rfl
      · simp only [ψ, leg_inj, huv, false_and, if_false]
        show End.leg (shiftDown [v, s + N] u) l = moveEnd v (fs.length - 1) π (End.leg u l)
        rw [show shiftDown [v, s + N] u = shiftDown [v] u by
          rw [shiftDown_pair, shiftDown_single]; split_ifs <;> omega]
        simp [moveEnd, End.leg, huv]
        rfl
  refine List.Perm.of_eq ?_
  simp only [R, List.map_cons, List.map_map]
  refine congrArg₂ List.cons ?_ (List.map_congr_left fun q hq => ?_)
  · show s(shift₂ v (s + N) (ψ (End.leg (m + N) (π 0))), shift₂ v (s + N) (ψ b)) =
      s(moveEnd v (fs.length - 1) π b, moveEnd v (fs.length - 1) π (End.leg v 0))
    rw [← hre _ (hv' 0), ← hre b ((ports_perm_edge hL₀).symm.subset (by simp)), Sym2.eq_swap]
    simp [ψ, hmv]
  · show s(shift₂ v (s + N) (ψ q.1), shift₂ v (s + N) (ψ q.2)) = _
    rw [hre q.1 ((ports_perm_edge hL₀).symm.subset (by simp [mem_ports_fst hq])),
      hre q.2 ((ports_perm_edge hL₀).symm.subset (by simp [mem_ports_snd hq]))]
    rfl

end SKTG

end WFoamB
