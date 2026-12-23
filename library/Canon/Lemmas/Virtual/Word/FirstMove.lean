/-
The first move of signed Gauss codes on virtual link diagrams.
-/
import Canon.Lemmas.Virtual.Word.Adjacent
import Canon.Lemmas.Virtual.Word.Erase

/-!
# First moves of codes and of virtual link diagrams

A crossing whose two passages follow each other in a signed Gauss code is a curl in a suitable
picture of the code, and there it can be erased.  In a closed braid such a curl lies on the first or
on the last strand, depending on the side on which the strand turns back.

## Main results

* `Virtual.exists_edge_eq_rot`: passages that follow each other are joined by a curl.
* `Virtual.exists_equivalent_of_isKink`: the first move of codes is one of diagrams.
-/

open Equiv Diagram Reidemeister

namespace Virtual

/-- If the two passages of a crossing follow each other in the Gauss code of a picture, then they
are joined by a curl. -/
theorem exists_edge_eq_rot {P : PD} {o : P.Orientation} {c : P.Crossing} {b : Bool}
    (h : (gaussOfPD P o).nxt (c, b) = (c, !b)) : ∃ d : P.Dart, d.1 = c ∧ P.edge d = P.rot d := by
  have key : ∀ (i j : ZMod 4) (w b : Bool), (decide (i = 1 ∨ i = 3) == w) = b →
      (decide (j = 1 ∨ j = 3) == w) = !b → j = i + 1 ∨ i = j + 1 := by decide
  rw [gaussOfPD_nxt] at h
  have hd := pdPassage_pdOutDart P o (c, b)
  generalize pdOutDart P o (c, b) = d at h hd
  obtain ⟨d', hd'⟩ : ∃ d', d' = P.edge d := ⟨_, rfl⟩
  rw [← hd'] at h
  obtain ⟨x, i⟩ := d
  obtain ⟨y, j⟩ := d'
  obtain ⟨rfl, hb⟩ := Prod.ext_iff.1 hd
  obtain ⟨hy, hb'⟩ := Prod.ext_iff.1 h
  obtain rfl : y = x := hy
  rcases key i j _ b ((P.isOver_eq y i).symm.trans hb) ((P.isOver_eq y j).symm.trans hb')
    with hj | hi
  · exact ⟨(y, i), rfl, hd'.symm.trans (Prod.ext rfl hj)⟩
  · exact ⟨(y, j), rfl, (congrArg P.edge hd').trans ((P.edge_edge _).trans (Prod.ext rfl hi))⟩

/-- A curl can be erased. -/
theorem exists_equivalent_of_nxt {C C₀ : Type*} [DecidableEq C] {X : OrientedDiagram}
    {G : GaussCode C} {e : C ≃ X.ClassicalCrossing} (he : Arrow.diagramCode X = G.map e) {x : C}
    {b : Bool} (h : (gaussOfPD X.code X.orientation).nxt ((e x).1, b) = ((e x).1, !b))
    {G₀ : GaussCode C₀} {f : C₀ → C} (hG : G₀.Embeds (G.kill x) f)
    (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b) :
    ∃ (Y : OrientedDiagram) (e₀ : C₀ ≃ Y.ClassicalCrossing),
      Arrow.diagramCode Y = G₀.map e₀ ∧ X.Equivalent Y := by
  obtain ⟨d, hd, hrot⟩ := exists_edge_eq_rot h
  obtain ⟨D, hD, -⟩ := X.code.isPlanar.exists_erases_curl hrot
  obtain ⟨Y, hY⟩ := X.exists_erases hD
  obtain ⟨e₀, h₀⟩ := exists_diagramCode_eq_map_of_erases he (List.nodup_singleton x)
    (by rw [List.map_singleton, ← hd]; exact hY) hG fun b => by rw [List.mem_singleton]; exact hf b
  exact ⟨Y, e₀, h₀, .symm _ _ (.rel _ _ (.inr (.inl (.inl
    ⟨d, hrot, by rw [hd]; exact (e x).2, hY⟩))))⟩

namespace NamedWord

/-- A permutation that fixes the last position is that of a word of virtual crossings that leave the
last strand alone. -/
theorem exists_fall_eq_of_last {n : ℕ} (π : Perm (Fin (n + 1))) (h : π (Fin.last n) = Fin.last n) :
    ∃ v : List ℕ, (∀ i ∈ v, i + 1 < n) ∧ ∀ q : Fin (n + 1), fall v q.val = (π q).val := by
  have hlt : ∀ q : Fin n, (π q.castSucc).val < n := fun q =>
    lt_of_le_of_ne (Nat.le_of_lt_succ (π q.castSucc).isLt) fun hq =>
      (Fin.castSucc_lt_last q).ne (π.injective ((Fin.ext hq).trans h.symm))
  obtain ⟨v, hv, hq⟩ := exists_fall_eq (Equiv.ofBijective (fun q : Fin n => ⟨_, hlt q⟩)
    (Finite.injective_iff_bijective.1 fun q q' h => Fin.castSucc_injective n
      (π.injective (Fin.ext (congrArg (fun k : Fin n => k.val) h)))))
  refine ⟨v, hv, Fin.lastCases ?_ fun q => hq q⟩
  rw [h]
  clear hq
  induction v with
  | nil => rfl
  | cons i v ih =>
    have hi := hv i List.mem_cons_self
    rw [fall_cons, Equiv.swap_apply_of_ne_of_ne (by rw [Fin.val_last]; omega)
      (by rw [Fin.val_last]; omega)]
    exact ih fun i hi => hv i (List.mem_cons_of_mem _ hi)

variable {C : Type*} {s : C → Bool}

/-- A row with one more letter. -/
theorem row_append_singleton (p : ℕ) (cs : List C) (x : C) :
    row p (cs ++ [x]) = row p cs ++ [(p + 2 * cs.length, some x)] := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih =>
    rw [List.cons_append, row, ih, row, List.cons_append, List.length_cons,
      show p + 2 + 2 * cs.length = p + 2 * (cs.length + 1) by ring]

/-- A row has as many letters as names. -/
theorem length_row (p : ℕ) (cs : List C) : (row p cs).length = cs.length := by
  induction cs generalizing p with
  | nil => rfl
  | cons c cs ih => exact congrArg (· + 1) (ih (p + 2))

variable [Finite C] {G : GaussCode C} {x : C}

/-- A code with a kink has a picture in which the kink is a curl: the strand turns back on the
left. -/
theorem exists_picture_kink_left (h : G.nxt (x, G.sgn x) = (x, !G.sgn x)) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e ∧
      (gaussOfPD X.code X.orientation).nxt ((e x).1, G.sgn x) = ((e x).1, !G.sgn x) := by
  have : Nonempty C := ⟨x⟩
  obtain ⟨n, L, hL, e, he, hidx, hzero⟩ := exists_realisation_of_block (G := G) (p := 2)
    (B := [(0, some x)]) (by simp) (by simp) (fun q hq => by interval_cases q <;> simp [first])
    (fun j hj c hc r => by
      rcases j with _ | j
      · simp [first]
      · exact absurd hj (by simp))
  have hcl : ∀ a ∈ L, 1 ≤ a.1 := hzero ⟨0, by simp, x, rfl, by simp [first], by simp [first, h]⟩
  have g := getElem_of_val_eq (lt_length (e x).1) (hidx 0 (by simp) x rfl) (by simp)
  refine ⟨_, e, he, nxt_closedCode_of_le G.loops g g (q := 0) (Or.inl rfl) (Or.inl rfl) le_rfl
    fun m hm h => ?_⟩
  have h0 : (e x).1.val = 0 := hidx 0 (by simp) x rfl
  rw [List.getElem_append_right (show 1 ≤ m by omega)]
  have := hcl _ (List.getElem_mem (l := L) (n := m - 1) (by simp at hm; omega))
  simp only [List.length_singleton]
  omega

/-- A code with a kink has a picture in which the kink is a curl: the strand turns back on the
right. -/
theorem exists_picture_kink_right (h : G.nxt (x, !G.sgn x) = (x, G.sgn x)) :
    ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing), Arrow.diagramCode X = G.map e ∧
      (gaussOfPD X.code X.orientation).nxt ((e x).1, !G.sgn x) = ((e x).1, G.sgn x) := by
  classical
  have := Fintype.ofFinite C
  have : Nonempty C := ⟨x⟩
  obtain ⟨cs, hnd, hcs⟩ : ∃ cs : List C, cs.Nodup ∧ ∀ c, c ∈ cs ↔ c ≠ x :=
    ⟨(Finset.univ.filter fun c => c ≠ x).toList, Finset.nodup_toList _, fun c => by simp⟩
  obtain ⟨u, hu⟩ : ∃ u, u = row 0 (cs ++ [x]) := ⟨_, rfl⟩
  have hu' : u = row 0 cs ++ [(2 * cs.length, some x)] := by
    rw [hu, row_append_singleton, Nat.zero_add]
  have hlen : u.length = cs.length + 1 := by
    rw [hu, length_row, List.length_append, List.length_singleton]
  have hmem : ∀ a ∈ u, a.1 + 1 < 2 * cs.length + 1 + 1 := fun a ha => by
    rw [hu] at ha
    have := (mem_row ha).2
    rw [List.length_append, List.length_singleton] at this
    omega
  have hx : u[cs.length]'(by omega) = (2 * cs.length, some x) := by
    simp only [hu']
    rw [List.getElem_append_right (length_row 0 cs).le]
    simp [length_row]
  have hdrop : ∀ (j : ℕ) (hj : j < u.length) (q : ℕ), q ≤ u[j].1 + 1 →
      first G.sgn (u.drop (j + 1)) q = .inr q := fun j hj q hq => by
    subst hu
    exact first_drop_row hj hq
  have hmeet : ∀ q < 2 * cs.length + 1 + 1, ∃ r, first G.sgn u q = .inl r := fun q hq => by
    rw [hu]
    exact exists_first_row (Nat.zero_le q) (by
      rw [List.length_append, List.length_singleton]
      omega)
  have hnd' : (u.filterMap Prod.snd).Nodup := by
    rw [hu, filterMap_row]
    exact hnd.append (List.nodup_singleton x) fun c h h' => (hcs c).1 h (List.mem_singleton.1 h')
  have hall : ∀ c, c ∈ u.filterMap Prod.snd := fun c => by
    rw [hu, filterMap_row, List.mem_append, hcs, List.mem_singleton]
    exact (em (c = x)).symm
  have hfit : ∀ (j : ℕ) (hj : j < u.length) (c : C), u[j].2 = some c → ∀ r,
      (first G.sgn (u.drop (j + 1)) (u[j].1 + 1) = .inl r → G.nxt (c, !G.sgn c) = r) ∧
        (first G.sgn (u.drop (j + 1)) u[j].1 = .inl r → G.nxt (c, G.sgn c) = r) :=
    fun j hj c _ r => by
      rw [hdrop j hj _ le_rfl, hdrop j hj _ (Nat.le_succ _)]
      exact ⟨fun h => absurd h Sum.inr_ne_inl, fun h => absurd h Sum.inr_ne_inl⟩
  obtain ⟨π, hπ, hinj⟩ := exists_closing_perm hmem hnd' hall hmeet hfit
  have hlast : π (Fin.last (2 * cs.length + 1)) = Fin.last (2 * cs.length + 1) := by
    refine hinj _ _ (((hπ cs.length (by omega) x (by rw [hx]) _).1 ?_).trans ?_)
    · rw [hdrop _ _ _ le_rfl, hx]
      rfl
    · rw [h, hu', first_append, first_of_le (p := 2 * cs.length) (fun a ha => by
        have := (mem_row ha).2
        omega) (by rw [Fin.val_last]; omega), Sum.elim_inr, Fin.val_last, first,
        if_neg (by omega), if_pos rfl]
  obtain ⟨v, hv, hfall⟩ := exists_fall_eq_of_last π hlast
  obtain ⟨hL, e, he, hidx⟩ := exists_realisation_of_fall hmem hnd' hall hmeet hfit hπ
    (fun i hi => (hv i hi).trans (Nat.lt_succ_self _)) hfall
  have hxe : (e x).1.val = cs.length := hidx cs.length (by omega) x (by rw [hx])
  have g := (getElem_of_val_eq (lt_length (e x).1) hxe (by omega)).trans hx
  have key := nxt_closedCode_of_le (hL := hL) G.loops g g (q := 2 * cs.length + 1) (Or.inr rfl)
    (Or.inr rfl) le_rfl fun k hk hk' => ?_
  · rw [if_neg (by omega), if_neg (by omega)] at key
    exact ⟨_, e, he, key⟩
  · by_cases hku : k < u.length
    · rw [List.getElem_append_left hku]
      simp only [hu'] at hku ⊢
      have hk1 : k < (row 0 cs).length := by
        rw [length_row]
        omega
      rw [List.getElem_append_left hk1]
      have := (mem_row (List.getElem_mem hk1)).2
      omega
    · rw [List.getElem_append_right (not_lt.1 hku), List.getElem_map]
      have := hv _ (List.getElem_mem (l := v) (n := k - u.length) (by
        rw [List.length_append, List.length_map] at hk
        omega))
      simp only
      omega

end NamedWord

/-- **The first move.**  A crossing whose passages follow each other can be removed from a code: the
codes before and after are codes of diagrams of one virtual link. -/
theorem exists_equivalent_of_isKink {C C₀ : Type*} [Finite C] [DecidableEq C] {G : GaussCode C}
    {x : C} (hx : G.IsKink x) {G₀ : GaussCode C₀} {f : C₀ → C} (h : G₀.Embeds (G.kill x) f)
    (hf : ∀ b, b = x ↔ ∀ c, f c ≠ b) :
    ∃ (X Y : OrientedDiagram) (e : C ≃ X.ClassicalCrossing) (e₀ : C₀ ≃ Y.ClassicalCrossing),
      Arrow.diagramCode X = G.map e ∧ Arrow.diagramCode Y = G₀.map e₀ ∧ X.Equivalent Y := by
  obtain ⟨b, hb⟩ : ∃ b, G.nxt (x, b) = (x, !b) := hx.elim (fun h => ⟨true, h⟩) fun h => ⟨false, h⟩
  obtain ⟨X, e, he, hX⟩ : ∃ (X : OrientedDiagram) (e : C ≃ X.ClassicalCrossing),
      Arrow.diagramCode X = G.map e ∧
        (gaussOfPD X.code X.orientation).nxt ((e x).1, b) = ((e x).1, !b) := by
    by_cases hs : b = G.sgn x
    · subst hs
      exact NamedWord.exists_picture_kink_left hb
    · obtain rfl := Bool.eq_not.2 hs
      rw [Bool.not_not] at hb ⊢
      exact NamedWord.exists_picture_kink_right hb
  obtain ⟨Y, e₀, h₀, hXY⟩ := exists_equivalent_of_nxt he hX h hf
  exact ⟨X, Y, e, e₀, he, h₀, hXY⟩

end Virtual
