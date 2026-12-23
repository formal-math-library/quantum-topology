/-
The sides of the rim of a cell along a path of edges.
-/
import Canon.Lemmas.ShortProofs.TuraevViro.DiscMoves.Criterion
import Canon.Lemmas.ShortProofs.TuraevViro.Reposition.DiscPath

/-!
# The run of sides along a path

A disc whose rim does not turn back is immersed in a complex, and an arc of the circle between
two points of its coordinates is carried into a simple path of edges, the ends to the ends.  Then
the arc is a run of sides and the run is carried onto the path, vertex by vertex.

## Main results

* `DiscMoves.exists_rotation_split`: a cycle read from one of its members to another.
* `DiscMoves.eq_ofFn_of_pairs`: a walk along a path which does not turn back is the path.
* `DiscMoves.exists_run`: the run of sides.
-/

open Set Function Metric AbstractSimplicialComplex Jordan

noncomputable section

namespace ShortProofs.TuraevViroExtended.DiscMoves

section Lists

variable {U : Type*} {i j : U} {w : List U}

/-- A cycle read from one of its members to another. -/
theorem exists_rotation_split (hi : i ∈ w) (hj : j ∈ w) (hij : i ≠ j) :
    ∃ u v, w ~r i :: u ++ j :: v := by
  obtain ⟨l₁, l₂, rfl⟩ := List.append_of_mem hi
  have hj' : j ∈ l₂ ++ l₁ := by
    simp only [List.mem_append, List.mem_cons] at hj ⊢
    rcases hj with h | h | h
    exacts [Or.inr h, absurd h.symm hij, Or.inl h]
  obtain ⟨u, v, huv⟩ := List.append_of_mem hj'
  refine ⟨u, v, ?_⟩
  rw [List.cons_append, ← huv]
  exact List.isRotated_append

/-- Rotated cycles have the same sides. -/
theorem mem_sides_iff_of_isRotated {w' : List U} (h : w ~r w') {p : U × U} :
    p ∈ sides w' ↔ p ∈ sides w := by
  obtain ⟨n, rfl⟩ := h
  rw [List.rotate_eq_drop_append_take_mod]
  exact (mem_sides_append_comm _ _).trans (by rw [List.take_append_drop])

/-- The pairs of a list of two and more members. -/
theorem mem_pairs_of_getElem {l : List U} {k : ℕ} (hk : k + 1 < l.length) :
    (l[k], l[k + 1]) ∈ pairs l := by
  induction l generalizing k with
  | nil => simp at hk
  | cons a l ih =>
    cases l with
    | nil => simp at hk
    | cons b l =>
      rw [pairs_cons_cons, List.mem_cons]
      cases k with
      | zero => exact Or.inl rfl
      | succ k => exact Or.inr (ih (by simpa using hk))

/-- **A walk along a path which does not turn back is the path.** -/
theorem eq_ofFn_of_pairs {m : ℕ} {v : Fin (m + 1) → U} (hv : Injective v) {l : List U}
    (hl : l ≠ []) (h0 : l.head hl = v 0) (h1 : l.getLast hl = v (Fin.last m))
    (hstep : ∀ p ∈ pairs l, ∃ a : Fin m,
      p = (v a.castSucc, v a.succ) ∨ p = (v a.succ, v a.castSucc))
    (hback : ∀ (k : ℕ) (h : k + 2 < l.length), l[k] ≠ l[k + 2]) :
    l = List.ofFn v := by
  have key : ∀ k (hk : k < l.length), ∃ hm : k < m + 1, l[k] = v ⟨k, hm⟩ := by
    intro k
    induction k using Nat.strong_induction_on with
    | _ k ih =>
      intro hk
      match k, hk with
      | 0, hk => exact ⟨Nat.succ_pos m, by rw [List.getElem_zero, h0]; rfl⟩
      | k + 1, hk =>
        obtain ⟨hm, hval⟩ := ih k (Nat.lt_succ_self k) (by omega)
        obtain ⟨a, ha⟩ := hstep _ (mem_pairs_of_getElem hk)
        simp only [Prod.mk.injEq, hval] at ha
        rcases ha with ⟨e₁, e₂⟩ | ⟨e₁, e₂⟩
        · have := congrArg Fin.val (hv e₁)
          simp only [Fin.val_castSucc] at this
          exact ⟨by omega, e₂.trans (congrArg v (Fin.ext (by simp [this])))⟩
        · exfalso
          have hka := congrArg Fin.val (hv e₁)
          simp only [Fin.val_succ] at hka
          match k, hk, hm, hval, hka with
          | k + 1, hk, hm, hval, hka =>
            obtain ⟨hm', hval'⟩ := ih k (by omega) (by omega)
            exact hback k hk (hval'.trans ((congrArg v (Fin.ext (by simp; omega))).trans e₂.symm))
  obtain ⟨hm, hlast⟩ := key (l.length - 1) (by
    have := List.length_pos_iff.2 hl
    omega)
  rw [← List.getLast_eq_getElem hl, h1] at hlast
  have hlen := congrArg Fin.val (hv hlast)
  simp only [Fin.val_last] at hlen
  have := List.length_pos_iff.2 hl
  refine List.ext_getElem (by simp; omega) fun k h h' => ?_
  rw [List.getElem_ofFn]
  exact (key k h).2

end Lists

variable {U : Type*} [Fintype U] [DecidableEq U] {X : Type*} [TopologicalSpace X] {n m : ℕ}
  {L : AbstractSimplicialComplex (Fin n)} {h : L.stdRealization ≃ₜ X} {w : List U}
  {D : Finset (Finset U)} {π : U → Fin n} {q : (U → ℝ) → ℂ} {χ : ℂ → X} {v : Fin (m + 1) → Fin n}

/-- A point of the circle over a vertex is a vertex of the rim. -/
theorem IsCoordinates.exists_vertex (hq : IsCoordinates q w D) (hπ : IsImmersed π w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    {z : ℂ} (hz : z ∈ sphere (0 : ℂ) 1) {x : Fin n}
    (hzx : ∃ hy : Pi.single x (1 : ℝ) ∈ L.stdRealization, χ z = h ⟨_, hy⟩) :
    ∃ i ∈ w, π i = x ∧ z = q (Pi.single i 1) := by
  obtain ⟨y, hy, rfl⟩ := hq.bijOn.surjOn (sphere_subset_closedBall hz)
  obtain ⟨_, e⟩ := hχ y hy
  obtain ⟨_, e'⟩ := hzx
  have hyx : affineImage π y = Pi.single x 1 :=
    congrArg Subtype.val (h.injective (e.symm.trans e'))
  obtain ⟨p, hp, hyp⟩ := mem_iUnion₂.1 ((hq.mem_sphere y hy).1 hz)
  have hne := hπ.side_ne p hp
  obtain ⟨hp1, hp2⟩ := mem_of_mem_sides hp
  rcases eq_or_ne (π p.1) x with hx | hx
  · refine ⟨p.1, hp1, hx, congrArg q ?_⟩
    refine eq_of_affineImage_eq π (injOn_pair hne) hyp (single_mem_closedFace (by simp)) ?_
    rw [hyx, affineImage_single, hx]
  · refine ⟨p.2, hp2, ?_, congrArg q ?_⟩
    · by_contra hx2
      have h0 : affineImage π y x = 0 :=
        (affineImage_mem_closedFace π hyp).2 x (by simp [hx.symm, Ne.symm hx2])
      simp [hyx] at h0
    · have hx2 : π p.2 = x := by
        by_contra hx2
        have h0 : affineImage π y x = 0 :=
          (affineImage_mem_closedFace π hyp).2 x (by simp [hx.symm, Ne.symm hx2])
        simp [hyx] at h0
      refine eq_of_affineImage_eq π (injOn_pair hne) hyp (single_mem_closedFace (by simp)) ?_
      rw [hyx, affineImage_single, hx2]

/-- A side of the rim carried into the path is carried onto an edge of it. -/
theorem IsCoordinates.exists_step (hd : Disc w D) (hπ : IsImmersed π w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hm : 0 < m) (hv : Injective v) {p : U × U} (hp : p ∈ sides w)
    (hmap : ∀ y ∈ (closedFace {p.1, p.2} : Set (U → ℝ)), ∃ t ∈ Icc (0 : ℝ) 1,
      ∃ hy : pathPoint v t ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩) :
    ∃ a : Fin m, (π p.1, π p.2) = (v a.castSucc, v a.succ) ∨
      (π p.1, π p.2) = (v a.succ, v a.castSucc) := by
  have hne := hπ.side_ne p hp
  have hne' : p.1 ≠ p.2 := fun e => hne (congrArg π e)
  set y : U → ℝ := Pi.single p.1 (1 / 2) + Pi.single p.2 (1 / 2)
  have hy : y ∈ (closedFace {p.1, p.2} : Set (U → ℝ)) := by
    refine ⟨⟨fun i => ?_, ?_⟩, fun i hi => ?_⟩
    · simp only [y, Pi.add_apply, Pi.single_apply]
      split_ifs <;> norm_num
    · simp [y, Finset.sum_add_distrib]
      norm_num
    · simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hi
      simp [y, hi.1, hi.2]
  obtain ⟨_, e⟩ := hχ y (hd.rimBody_subset (mem_iUnion₂.2 ⟨p, hp, hy⟩))
  obtain ⟨t, ht, _, e'⟩ := hmap y hy
  have heq : affineImage π y = pathPoint v t :=
    congrArg Subtype.val (h.injective (e.symm.trans e'))
  obtain ⟨a, ha⟩ := mem_iUnion.1 ((pathPoint_image hm hv).subset (mem_image_of_mem _ ht))
  rw [← heq] at ha
  have hin : ∀ x, x = π p.1 ∨ x = π p.2 → x = v a.castSucc ∨ x = v a.succ := fun x hx => by
    by_contra hcon
    push Not at hcon
    have h0 := ha.2 x (by simp [hcon.1, hcon.2])
    simp only [y, affineImage_add, affineImage_single, Pi.add_apply, Pi.single_apply] at h0
    rcases hx with rfl | rfl <;> simp [hne, hne.symm] at h0
  refine ⟨a, ?_⟩
  simp only [Prod.mk.injEq]
  rcases hin _ (Or.inl rfl) with h1 | h1 <;> rcases hin _ (Or.inr rfl) with h2 | h2
  exacts [absurd (h1.trans h2.symm) hne, Or.inl ⟨h1, h2⟩, Or.inr ⟨h1, h2⟩,
    absurd (h1.trans h2.symm) hne]

/-- A run carried into the path from its start to its end is carried onto it. -/
theorem IsCoordinates.map_run_eq (hd : Disc w D) (hπ : IsImmersed π w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) (hm : 0 < m)
    (hv : Injective v) {i j : U} {u : List U} (hs : ∀ p ∈ pairs (i :: u ++ [j]), p ∈ sides w)
    (hi : π i = v 0) (hj : π j = v (Fin.last m))
    (hmap : ∀ z ∈ q '' pathBody (i :: u ++ [j]), ∃ t ∈ Icc (0 : ℝ) 1,
      ∃ hy : pathPoint v t ∈ L.stdRealization, χ z = h ⟨_, hy⟩) :
    (i :: u ++ [j]).map π = List.ofFn v := by
  refine eq_ofFn_of_pairs hv (by simp) (by simp [hi]) (by simp [hj]) (fun p hp => ?_)
    fun k hk => ?_
  · obtain ⟨k, hk, rfl⟩ : ∃ k, ∃ hk : k + 1 < ((i :: u ++ [j]).map π).length,
        p = (((i :: u ++ [j]).map π)[k], ((i :: u ++ [j]).map π)[k + 1]) := by
      rw [show (i :: u ++ [j]).map π = π i :: (u ++ [j]).map π by simp, mem_pairs_cons_iff] at hp
      obtain ⟨⟨k, hk⟩, rfl⟩ := hp
      exact ⟨k, by simpa using hk, by simp⟩
    simp only [List.getElem_map]
    have hk' : k + 1 < (i :: u ++ [j]).length := by simpa using hk
    exact IsCoordinates.exists_step hd hπ hχ hm hv (hs _ (mem_pairs_of_getElem hk')) fun y hy =>
      hmap _ (mem_image_of_mem q (mem_iUnion₂.2 ⟨_, mem_pairs_of_getElem hk', hy⟩))
  · simp only [List.getElem_map]
    exact hturn _ _ _ (hs _ (mem_pairs_of_getElem (k := k) (by simp at hk ⊢; omega)))
      (hs _ (mem_pairs_of_getElem (k := k + 1) (by simpa using hk)))

/-- **The run of sides along a path.**  An arc of the circle between two points over the ends of a
path, carried into the path, is a run of sides carried onto the path, read from one end or from
the other. -/
theorem IsCoordinates.exists_run (hq : IsCoordinates q w D) (hd : Disc w D)
    (hπ : IsImmersed π w D)
    (hχ : ∀ y ∈ discBody D, ∃ hy : affineImage π y ∈ L.stdRealization, χ (q y) = h ⟨_, hy⟩)
    (hturn : ∀ a b c, (a, b) ∈ sides w → (b, c) ∈ sides w → π a ≠ π c) (hm : 0 < m)
    (hv : Injective v) {c₀ c₁ : ℂ} {A : Set ℂ} (hA : IsArc A c₀ c₁)
    (hAs : A ⊆ sphere (0 : ℂ) 1)
    (h₀ : ∃ hy : Pi.single (v 0) (1 : ℝ) ∈ L.stdRealization, χ c₀ = h ⟨_, hy⟩)
    (h₁ : ∃ hy : Pi.single (v (Fin.last m)) (1 : ℝ) ∈ L.stdRealization, χ c₁ = h ⟨_, hy⟩)
    (hmap : ∀ z ∈ A, ∃ t ∈ Icc (0 : ℝ) 1,
      ∃ hy : pathPoint v t ∈ L.stdRealization, χ z = h ⟨_, hy⟩) :
    ∃ i j u u', w ~r i :: u ++ j :: u' ∧
      (((i :: u ++ [j]).map π = List.ofFn v ∧ c₀ = q (Pi.single i 1) ∧ c₁ = q (Pi.single j 1)) ∨
        ((i :: u ++ [j]).map π = (List.ofFn v).reverse ∧
          c₀ = q (Pi.single j 1) ∧ c₁ = q (Pi.single i 1))) := by
  obtain ⟨i, hi, hπi, rfl⟩ := hq.exists_vertex hπ hχ (hAs hA.left_mem) h₀
  obtain ⟨j, hj, hπj, rfl⟩ := hq.exists_vertex hπ hχ (hAs hA.right_mem) h₁
  have hij : i ≠ j := fun e => by
    have := hv (hπi.symm.trans ((congrArg π e).trans hπj))
    simp [Fin.ext_iff] at this
    omega
  obtain ⟨u, u', hrot⟩ := exists_rotation_split hi hj hij
  have hn : (i :: u ++ j :: u').Nodup := hrot.perm.nodup_iff.1 hd.nodup
  have hsides : ∀ p, p ∈ sides (i :: u ++ j :: u') ↔ p ∈ sides w := fun p =>
    mem_sides_iff_of_isRotated hrot
  have hglue := sides_glue i j u' u
  rcases hq.eq_run_or_eq_run hd hn hsides hA hAs with rfl | rfl
  · refine ⟨i, j, u, u', hrot, Or.inl ⟨IsCoordinates.map_run_eq hd hπ hχ hturn hm hv
      (fun p hp => (hsides p).1 (by rw [hglue]; exact List.mem_append_left _ hp)) hπi hπj hmap,
      rfl, rfl⟩⟩
  · refine ⟨j, i, u', u, hrot.trans List.isRotated_append, Or.inr ⟨?_, rfl, rfl⟩⟩
    rw [show (List.ofFn v).reverse = List.ofFn (v ∘ Fin.rev) from
      List.ext_getElem (by simp) fun k h₁ h₂ => by
        rw [List.getElem_reverse, List.getElem_ofFn, List.getElem_ofFn]
        exact congrArg v (Fin.ext (by simp [Fin.rev]))]
    refine IsCoordinates.map_run_eq hd hπ hχ hturn hm (hv.comp Fin.rev_injective)
      (fun p hp => (hsides p).1 (by rw [hglue]; exact List.mem_append_right _ hp))
      (by simpa using hπj) (by simpa using hπi) fun z hz => ?_
    obtain ⟨t, ht, hy, e⟩ := hmap z hz
    obtain ⟨t', ht', e'⟩ : pathPoint v t ∈ pathPoint (v ∘ Fin.rev) '' Icc (0 : ℝ) 1 := by
      rw [pathPoint_image hm (hv.comp Fin.rev_injective), mem_iUnion]
      obtain ⟨a, ha⟩ := mem_iUnion.1 ((pathPoint_image hm hv).subset (mem_image_of_mem _ ht))
      refine ⟨a.rev, closedFace_subset ?_ ha⟩
      simp [Fin.rev_castSucc, Fin.rev_succ, Finset.pair_comm]
    exact ⟨t', ht', e'.symm ▸ hy, e.trans (congrArg h (Subtype.ext e'.symm))⟩

end ShortProofs.TuraevViroExtended.DiscMoves
