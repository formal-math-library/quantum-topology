/-
Ladders of arcs between two retracted darts.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Retract
import Canon.Lemmas.LowDimensionalTopology.Tower.SimplicialPattern.Arcs
import Canon.Lemmas.LowDimensionalTopology.Tower.WalkPattern

/-!
# Ladders

When the first points of one dart are joined on the surface, in opposite order, to the last points
of another one that ends at its tail, the two retracted stretches are near.  So retracted darts of
one edge are near, and the three retracted darts of a triangle close up.

## Main definitions

* `PatternedComplex.Pattern.IsLadder`.

## Main results

* `PatternedComplex.Pattern.IsLadder.near`, `PatternedComplex.Pattern.IsInside.near_triangle`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} {P : C.Pattern}

/-- The first `k` points of `d` are joined to the last `k` of `e`, which ends at the tail of
`d`. -/
structure IsLadder (P : C.Pattern) (s : Point P.count → Bool) (d e : Fin C.size) (k : ℕ) : Prop
    where
  le : k ≤ P.count d
  le' : k ≤ P.count e
  head_eq : C.vertexOf (C.flip e) = C.vertexOf d
  cell : C.vertexOf e ∈ C.cellVertices d
  step : ∀ i (hi : i < P.count d) (hj : P.count e - 1 - i < P.count e), i < k →
    P.SurfaceStep ⟨d, ⟨i, hi⟩⟩ ⟨e, ⟨P.count e - 1 - i, hj⟩⟩ ∧
      s ⟨e, ⟨P.count e - 1 - i, hj⟩⟩ = !s ⟨d, ⟨i, hi⟩⟩

variable {s : Point P.count → Bool} {In : P.SplitNode → Prop}

/-- A node after a place has the vertex of the tail. -/
theorem nodeVertex_segTail (x : Place P.count) :
    P.nodeVertex (segTail s x) = C.vertexOf x.1 := by
  unfold segTail
  split_ifs <;> rfl

/-- A node before a place has the vertex of one of the ends. -/
theorem nodeVertex_segHead (x : Place P.count) :
    P.nodeVertex (segHead s x) = C.vertexOf x.1 ∨
      P.nodeVertex (segHead s x) = C.vertexOf (C.flip x.1) := by
  unfold segHead
  split_ifs
  exacts [Or.inl rfl, Or.inr rfl]

namespace IsLadder

variable {d e : Fin C.size} {k : ℕ}

/-- A shorter ladder. -/
theorem mono (h : IsLadder P s d e k) {k' : ℕ} (hk : k' ≤ k) : IsLadder P s d e k' :=
  ⟨hk.trans h.le, hk.trans h.le', h.head_eq, h.cell,
    fun i hi hj hik => h.step i hi hj (by omega)⟩

/-- The vertices beside a ladder are in one cell. -/
theorem mem_cell (h : IsLadder P s d e k) {i j : ℕ} (hi : i < P.count d + 1)
    (hj : j < P.count e + 1) :
    P.nodeVertex (segTail s ⟨d, ⟨i, hi⟩⟩) ∈ C.cellVertices d ∧
      P.nodeVertex (segHead s ⟨d, ⟨i, hi⟩⟩) ∈ C.cellVertices d ∧
      P.nodeVertex (segTail s ⟨e, ⟨j, hj⟩⟩) ∈ C.cellVertices d ∧
      P.nodeVertex (segHead s ⟨e, ⟨j, hj⟩⟩) ∈ C.cellVertices d := by
  have h₀ := nodeVertex_seg_mem (P := P) s ⟨d, ⟨i, hi⟩⟩
  refine ⟨h₀.1, h₀.2, by rw [nodeVertex_segTail]; exact h.cell, ?_⟩
  rcases nodeVertex_segHead (s := s) (⟨e, ⟨j, hj⟩⟩ : Place P.count) with e' | e' <;> rw [e']
  · exact h.cell
  · show C.vertexOf (C.flip e) ∈ _
    rw [h.head_eq]
    exact vertexOf_mem_cellVertices (Setoid.refl' _ _)

/-- The two nodes after the last rung are next to each other. -/
theorem rung (h : IsLadder P s d e k) :
    P.SplitStep s (segTail s ⟨d, ⟨k, Nat.lt_succ_of_le h.le⟩⟩)
        (segHead s ⟨e, ⟨P.count e - k, by omega⟩⟩) ∨
      segTail s (⟨d, ⟨k, Nat.lt_succ_of_le h.le⟩⟩ : Place P.count) =
        segHead s ⟨e, ⟨P.count e - k, by omega⟩⟩ := by
  rcases k with _ | k
  · right
    simp only [Nat.sub_zero]
    rw [segTail_zero, segHead_count, h.head_eq]
  · left
    have hd : k < P.count d := h.le
    have hj : P.count e - 1 - k < P.count e := by have := h.le'; omega
    obtain ⟨h₁, h₂⟩ := h.step k hd hj (Nat.lt_succ_self k)
    have e₁ : P.count e - (k + 1) = P.count e - 1 - k := by omega
    simp only [e₁]
    rw [segTail_succ hd, segHead_lt hj, h₂, Bool.not_not]
    exact Or.inl ⟨_, _, _, h₁, rfl, rfl⟩

end IsLadder

/-- The arcs round a corner of a triangle make a ladder. -/
theorem isLadder_corner {cut : Fin C.size → ℕ} (h3 : ∀ d, C.next (C.next (C.next d)) = d)
    (hcut : ∀ d, P.count d = cut d + cut (C.next d)) (harc : P.arc = triangleArc h3 hcut)
    (hs : P.IsCoorientation s) (x : Fin C.size) :
    IsLadder P s x (C.next (C.next x)) (cut x) := by
  have hx := hcut (C.next (C.next x))
  rw [h3] at hx
  refine ⟨by have := hcut x; omega, by omega, ?_, ?_, fun i hi hj hik => ?_⟩
  · rw [← vertexOf_next, h3]
  · exact vertexOf_mem_cellVertices (cellSetoid_of_sameRegion ⟨2, rfl⟩)
  · obtain ⟨e₁, e₂⟩ := triangleArc_of_lt h3 hcut (p := ⟨x, ⟨i, hi⟩⟩) hik
    have e : P.arc ⟨x, ⟨i, hi⟩⟩ = ⟨C.next (C.next x), ⟨_, hj⟩⟩ := by
      rw [harc]
      exact Point.ext_val e₁ e₂
    exact ⟨Or.inl e.symm, e ▸ hs.arc _⟩

section

variable {V : Type*} {F : V → V → V → Prop} {L A K : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V}
  (hIn : P.IsInside s In) (hπ : IsWalkMap C.CellFill F L A f π)
  (hrev : ∀ a b, π b a = (π a b).reverse) (hF : ∀ a b c, F a b c → F c b a)
  (hsq : ∀ p q b, P.SurfaceStep p q →
    IsNear F f π K ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
      ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex))
include hIn hπ hrev hF hsq

omit hrev hF in
/-- **The two sides of a ladder are near.** -/
theorem IsLadder.near {d e : Fin C.size} : ∀ {k : ℕ}, IsLadder P s d e k → k ≤ P.count d →
    IsNear F f π (k * (K + 6 * A))
      ((along P s In d k).map P.nodeVertex ++
        [retract P s In (segHead s ⟨e, ⟨P.count e - k, by omega⟩⟩)])
      ((ahead P s In e (P.count e - k)).map P.nodeVertex).reverse
  | 0, h, _ => by
    simp only [Nat.sub_zero, Nat.zero_mul]
    rw [ahead_count, segHead_count, h.head_eq]
    exact IsNear.join (F := F) hπ (l := [retract P s In (.inr (C.vertexOf d))]) rfl rfl rfl
  | k + 1, h, _ => by
    have hd : k < P.count d := h.le
    have hk' : k + 1 ≤ P.count e := h.le'
    obtain ⟨j, hj, hjk, hjs⟩ : ∃ j, ∃ hj : j < P.count e,
        P.count e - k = j + 1 ∧ P.count e - (k + 1) = j :=
      ⟨P.count e - 1 - k, by omega, by omega, by omega⟩
    have hjeq : P.count e - 1 - k = j := by omega
    obtain ⟨hstep, hsign⟩ := h.step k hd (by omega) (Nat.lt_succ_self k)
    simp only [hjeq] at hstep hsign
    set p : Point P.count := ⟨d, ⟨k, hd⟩⟩ with hp
    set q : Point P.count := ⟨e, ⟨j, hj⟩⟩ with hq
    have ih := IsLadder.near (h.mono (Nat.le_succ k)) hd.le
    have hrung := (h.mono (Nat.le_succ k)).rung
    simp only [hjk] at ih hrung
    simp only [hjs]
    set T := segTail s (⟨d, ⟨k, Nat.lt_succ_of_lt hd⟩⟩ : Place P.count) with hT
    set H := segHead s (⟨e, ⟨j + 1, Nat.succ_lt_succ hj⟩⟩ : Place P.count) with hH
    have hcell := h.mem_cell (Nat.lt_succ_of_lt hd) (Nat.succ_lt_succ hj)
    have hlp : segHead s (⟨d, ⟨k, Nat.lt_succ_of_lt hd⟩⟩ : Place P.count) = .inl (p, !s p) :=
      segHead_lt hd
    have huq : segTail s (⟨e, ⟨j + 1, Nat.succ_lt_succ hj⟩⟩ : Place P.count) = .inl (q, s q) :=
      segTail_succ hj
    have hlq : segHead s (⟨e, ⟨j, Nat.lt_succ_of_lt hj⟩⟩ : Place P.count) = .inl (q, !!s p) := by
      rw [segHead_lt hj, hsign]
    set P₀ := (along P s In d k).map P.nodeVertex with hP₀
    have hP₀₀ : P₀.head? = some (retract P s In (.inr (C.vertexOf d))) := rfl
    have hP₀₁ : P₀.getLast? = some (retract P s In T) := by
      rw [hP₀, List.getLast?_map, hIn.getLast?_along d hd.le]
      rfl
    set cq := (jump P s In q (!s p)).map P.nodeVertex with hcq
    obtain ⟨t, ht⟩ := exists_eq_cons (show cq.head? = some (retract P s In (.inl (q, s q))) by
      rw [hcq, List.head?_map, (hIn.jump_spec _ _).1, hsign]
      rfl)
    obtain ⟨z, hz⟩ : ∃ z, cq.getLast? = some z := ⟨_, List.getLast?_eq_some_getLast (by simp [ht])⟩
    -- the square
    have e₁ := (IsNear.refl (F := F) (f := f) (π := π) hP₀₀ hP₀₁).append hπ
      (hsq p q (!s p) hstep)
    -- the cell beside it
    have hreg := hIn.near_region (F := F) hπ (d := d)
      (l := [T, .inl (p, !s p), .inl (q, s q)]) (l' := [T, H, .inl (q, s q)]) rfl rfl rfl rfl
      (List.isChain_cons_cons.2 ⟨Or.inl (Or.inr ⟨_, Or.inl ⟨rfl, hlp.symm⟩⟩),
        List.isChain_pair.2 (Or.inl (Or.inl ⟨p, q, !s p, hstep, rfl, by rw [hsign]⟩))⟩)
      (List.isChain_cons_cons.2 ⟨hrung,
        List.isChain_pair.2 (Or.inl (Or.inr ⟨_, Or.inr ⟨rfl, huq.symm⟩⟩))⟩)
      (fun x hx => by
        simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
          or_false] at hx
        rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
        exacts [hcell.1, hlp ▸ hcell.2.1, huq ▸ hcell.2.2.1, hcell.1, hcell.2.2.2,
          huq ▸ hcell.2.2.1])
    simp only [List.map_cons, List.map_nil] at hreg
    set a := retract P s In T
    set u := retract P s In (Sum.inl (p, !s p))
    set v := retract P s In (Sum.inl (q, s q))
    set w := retract P s In H
    have j₁ := IsNear.join (F := F) hπ hP₀₁ (l' := [a, u, v]) rfl hP₀₀
    have j₂ := IsNear.join (F := F) hπ hP₀₁ (l' := [a, w, v]) rfl hP₀₀
    have e₂ := (j₁.symm.trans
      ((IsNear.refl (F := F) (f := f) (π := π) hP₀₀ hP₀₁).append hπ hreg)).trans j₂
    simp only [List.tail_cons] at e₂
    have e₃ : IsNear F f π (k * (K + 6 * A)) (P₀ ++ [w, v])
        (((ahead P s In e (j + 1)).map P.nodeVertex).reverse ++ [v]) := by
      have := ih.append hπ (IsNear.refl (F := F) (f := f) (π := π) (l := [v]) rfl rfl)
      simpa using this
    have e₄ : IsNear F f π 0 (P₀ ++ ([u] ++ cq)) ((P₀ ++ [u, v]) ++ cq) := by
      have := (IsNear.join (F := F) hπ (l := P₀ ++ [u, v]) (a := v) (by simp)
        (l' := cq) (by rw [ht]; rfl) (by rw [List.head?_append, hP₀₀]; rfl)).symm
      simpa [ht] using this
    obtain ⟨y, hy⟩ : ∃ y, ((ahead P s In e (j + 1)).map P.nodeVertex).getLast? = some y :=
      ⟨_, by rw [List.getLast?_map, getLast?_ahead]; rfl⟩
    obtain ⟨y', hy'⟩ : ∃ y', ((ahead P s In e (j + 1)).map P.nodeVertex).head? = some y' :=
      ⟨_, by rw [List.head?_map, hIn.head?_ahead e (Nat.succ_le_of_lt hj)]; rfl⟩
    have e₅ : IsNear F f π 0
        ((((ahead P s In e (j + 1)).map P.nodeVertex).reverse ++ [v]) ++ cq)
        (((ahead P s In e (j + 1)).map P.nodeVertex).reverse ++ cq) := by
      have := (IsNear.refl (F := F) (f := f) (π := π)
        (l := ((ahead P s In e (j + 1)).map P.nodeVertex).reverse)
        (by rw [List.head?_reverse, hy]) (by rw [List.getLast?_reverse, hy'])).append hπ
        (IsNear.join (F := F) hπ (l := [v]) rfl (l' := cq) (by rw [ht]; rfl) rfl)
      simpa [ht, List.append_assoc] using this
    have hlast : cq.head? = some v := by rw [ht]; rfl
    have e₆ := ((e₂.trans e₃).append hπ (IsNear.refl (F := F) (f := f) (π := π) hlast hz))
    have hgoal := ((e₁.trans e₄).trans e₆).trans e₅
    have hcross : ((ahead P s In e j).map P.nodeVertex).reverse =
        ((ahead P s In e (j + 1)).map P.nodeVertex).reverse ++ cq := by
      rw [ahead_eq hj, hcq, List.map_append, List.reverse_append,
        show jump P s In q (!s p) = (jump P s In q (!s q)).reverse by
          rw [← jump_not, Bool.not_not, hsign], List.map_reverse]
    rw [along_succ hd, List.map_append, hcross, hlq, List.append_assoc]
    refine hgoal.mono ?_
    simp only [List.length_cons, List.length_nil, Nat.succ_mul]
    omega

omit hrev hF in
/-- **The retracted darts of one edge are near.** -/
theorem IsLadder.near_reverse {d e : Fin C.size} (h : IsLadder P s d e (P.count d))
    (hcount : P.count e = P.count d) (hv : C.vertexOf e = C.vertexOf (C.flip d)) :
    IsNear F f π (P.count d * (K + 6 * A) + 5 * A)
      ((along P s In d (P.count d) ++ [base P s In (.inr (C.vertexOf (C.flip d)))]).map
        P.nodeVertex)
      ((along P s In e (P.count e) ++ [base P s In (.inr (C.vertexOf (C.flip e)))]).map
        P.nodeVertex).reverse := by
  have h₁ := h.near hIn hπ hsq le_rfl
  have hrung := h.rung
  simp only [hcount, Nat.sub_self] at h₁ hrung
  set n := P.count d
  set T := segTail s (⟨d, ⟨n, Nat.lt_succ_self _⟩⟩ : Place P.count)
  set H := segHead s (⟨e, ⟨0, Nat.succ_pos _⟩⟩ : Place P.count)
  set c : P.SplitNode := .inr (C.vertexOf (C.flip d))
  have hcell := h.mem_cell (i := n) (j := 0) (Nat.lt_succ_self _) (Nat.succ_pos _)
  have hc : P.nodeVertex c ∈ C.cellVertices d :=
    vertexOf_flip_mem_cellVertices (Setoid.refl' _ _)
  have hreg := hIn.near_region (F := F) hπ (d := d) (l := [T, c]) (l' := [T, H, c]) rfl rfl rfl rfl
    (List.isChain_pair.2 (Or.inl (Or.inr ⟨_, Or.inl ⟨rfl, (segHead_count d).symm⟩⟩)))
    (List.isChain_cons_cons.2 ⟨hrung, List.isChain_pair.2 (Or.inl (Or.inr ⟨_, Or.inr ⟨rfl, by
      show Sum.inr (C.vertexOf (C.flip d)) = _
      rw [← hv]; exact (segTail_zero e).symm⟩⟩))⟩)
    (fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl
      exacts [hcell.1, hc, hcell.1, hcell.2.2.2, hc])
  simp only [List.map_cons, List.map_nil] at hreg
  set P₀ := (along P s In d n).map P.nodeVertex with hP₀
  have hP₀₀ : P₀.head? = some (retract P s In (.inr (C.vertexOf d))) := rfl
  have hP₀₁ : P₀.getLast? = some (retract P s In T) := by
    rw [hP₀, List.getLast?_map, hIn.getLast?_along d le_rfl]
    rfl
  have e₁ := ((IsNear.join (F := F) hπ hP₀₁
    (l' := [retract P s In T, retract P s In c]) rfl hP₀₀).symm.trans
    ((IsNear.refl (F := F) (f := f) (π := π) hP₀₀ hP₀₁).append hπ hreg)).trans
    (IsNear.join (F := F) hπ hP₀₁ (l' := [retract P s In T, retract P s In H,
      retract P s In c]) rfl hP₀₀)
  have e₂ := h₁.append hπ
    (IsNear.refl (F := F) (f := f) (π := π) (l := [retract P s In c]) rfl rfl)
  have hwhole : (along P s In e (P.count e) ++
      [base P s In (.inr (C.vertexOf (C.flip e)))]).map P.nodeVertex =
        retract P s In c :: (ahead P s In e 0).map P.nodeVertex := by
    rw [← along_append_ahead e 0, List.map_append]
    simp only [along, List.take_zero, List.flatten_nil, List.map_cons, List.map_nil, hv]
    rfl
  simp only [List.tail_cons] at e₁
  rw [hwhole, List.reverse_cons, List.map_append]
  have := e₁.trans (show IsNear F f π _ (P₀ ++ [retract P s In H, retract P s In c]) _ by
    simpa using e₂)
  refine this.mono ?_
  simp only [List.length_cons, List.length_nil, n]
  omega

/-- **A triangle of retracted darts closes up.** -/
theorem IsInside.near_triangle {cut : Fin C.size → ℕ}
    (h3 : ∀ d, C.next (C.next (C.next d)) = d)
    (hcut : ∀ d, P.count d = cut d + cut (C.next d)) (harc : P.arc = triangleArc h3 hcut)
    (hs : P.IsCoorientation s) (d : Fin C.size) :
    IsNear F f π ((P.count d + P.count (C.next d) + P.count (C.next (C.next d))) * (K + 6 * A) +
        24 * A + 4 * ((Fintype.card (Point P.count) + 2) * P.count (C.next d) + 2) * A)
      ((along P s In d (P.count d) ++ [base P s In (.inr (C.vertexOf (C.flip d)))]).map
          P.nodeVertex ++
        (along P s In (C.next d) (P.count (C.next d)) ++
          [base P s In (.inr (C.vertexOf (C.flip (C.next d))))]).map P.nodeVertex)
      ((along P s In (C.next (C.next d)) (P.count (C.next (C.next d))) ++
          [base P s In (.inr (C.vertexOf (C.flip (C.next (C.next d)))))]).map
            P.nodeVertex).reverse := by
  have hcorner := isLadder_corner h3 hcut harc hs
  set d₁ := C.next d with hd₁
  set d₂ := C.next d₁ with hd₂
  have hn₀ : C.next d₂ = d := h3 d
  have h₀ : IsLadder P s d d₂ (cut d) := hcorner d
  have h₁ : IsLadder P s d₁ d (cut d₁) := by
    have := hcorner d₁
    rwa [← hd₂, hn₀] at this
  have h₂ : IsLadder P s d₂ d₁ (cut d₂) := by
    have := hcorner d₂
    rwa [hn₀, ← hd₁] at this
  have c₀ : P.count d₂ - cut d = cut d₂ := by have := hcut d₂; rw [hn₀] at this; omega
  have c₁ : P.count d - cut d₁ = cut d := by have := hcut d; rw [← hd₁] at this; omega
  have c₂ : P.count d₁ - cut d₂ = cut d₁ := by have := hcut d₁; rw [← hd₂] at this; omega
  have n₀ := h₀.near hIn hπ hsq h₀.le
  have n₁ := h₁.near hIn hπ hsq h₁.le
  have n₂ := h₂.near hIn hπ hsq h₂.le
  have r₀ := h₀.rung
  have r₁ := h₁.rung
  have r₂ := h₂.rung
  simp only [c₀] at n₀ r₀
  simp only [c₁] at n₁ r₁
  simp only [c₂] at n₂ r₂
  set T₀ := segTail s (⟨d, ⟨cut d, Nat.lt_succ_of_le h₀.le⟩⟩ : Place P.count)
  set T₁ := segTail s (⟨d₁, ⟨cut d₁, Nat.lt_succ_of_le h₁.le⟩⟩ : Place P.count)
  set T₂ := segTail s (⟨d₂, ⟨cut d₂, Nat.lt_succ_of_le h₂.le⟩⟩ : Place P.count)
  set H₀ := segHead s (⟨d, ⟨cut d, Nat.lt_succ_of_le h₀.le⟩⟩ : Place P.count)
  set H₁ := segHead s (⟨d₁, ⟨cut d₁, Nat.lt_succ_of_le h₁.le⟩⟩ : Place P.count)
  set H₂ := segHead s (⟨d₂, ⟨cut d₂, Nat.lt_succ_of_le h₂.le⟩⟩ : Place P.count)
  set A₀ := (along P s In d (cut d)).map P.nodeVertex with hA₀
  set A₁ := (along P s In d₁ (cut d₁)).map P.nodeVertex with hA₁
  set A₂ := (along P s In d₂ (cut d₂)).map P.nodeVertex with hA₂
  set Z₀ := (ahead P s In d (cut d)).map P.nodeVertex with hZ₀
  set Z₁ := (ahead P s In d₁ (cut d₁)).map P.nodeVertex with hZ₁
  set Z₂ := (ahead P s In d₂ (cut d₂)).map P.nodeVertex with hZ₂
  set ρ := retract P s In
  have a₀ : A₀.getLast? = some (ρ T₀) := by
    rw [hA₀, List.getLast?_map, hIn.getLast?_along d h₀.le]; rfl
  have a₁ : A₁.getLast? = some (ρ T₁) := by
    rw [hA₁, List.getLast?_map, hIn.getLast?_along d₁ h₁.le]; rfl
  have z₂ : Z₂.head? = some (ρ H₂) := by
    rw [hZ₂, List.head?_map, hIn.head?_ahead d₂ h₂.le]; rfl
  obtain ⟨x₀, a₀'⟩ : ∃ x, A₀.head? = some x := ⟨_, rfl⟩
  obtain ⟨x₁, a₁'⟩ : ∃ x, A₁.head? = some x := ⟨_, rfl⟩
  obtain ⟨x₂, z₂'⟩ : ∃ x, Z₂.getLast? = some x :=
    ⟨_, by rw [hZ₂, List.getLast?_map, getLast?_ahead]; rfl⟩
  obtain ⟨y₁, z₁'⟩ : ∃ x, Z₁.getLast? = some x :=
    ⟨_, by rw [hZ₁, List.getLast?_map, getLast?_ahead]; rfl⟩
  have rfl' := fun {l : List C.Vertex} {a b : C.Vertex} (ha : l.head? = some a)
    (hb : l.getLast? = some b) => IsNear.refl (F := F) (f := f) (π := π) ha hb
  -- the stretches ahead are the ladders backwards
  have m₀ : IsNear F f π (cut d₁ * (K + 6 * A)) Z₀ (ρ H₀ :: A₁.reverse) := by
    have := n₁.symm.reverse hπ hrev hF
    simpa using this
  have m₁ : IsNear F f π (cut d₂ * (K + 6 * A)) Z₁ (ρ H₁ :: A₂.reverse) := by
    have := n₂.symm.reverse hπ hrev hF
    simpa using this
  -- the middle is one cell
  have hmem : ∀ x ∈ [H₂, T₀, H₀, T₁, H₁, T₂], P.nodeVertex x ∈ C.cellVertices d := by
    have hcd : ∀ {y}, C.SameRegion d y →
        C.cellVertices y ⊆ C.cellVertices d := fun {y} hy v hv => by
      obtain ⟨z, hz, rfl⟩ := hv
      exact vertexOf_mem_cellVertices (Setoid.trans' _ (cellSetoid_of_sameRegion hy) hz)
    have s₁ : C.SameRegion d d₁ := ⟨1, rfl⟩
    have s₂ : C.SameRegion d d₂ := ⟨2, rfl⟩
    intro x hx
    simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
    rcases hx with rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hcd s₂ (nodeVertex_seg_mem (P := P) s ⟨d₂, _⟩).2,
      (nodeVertex_seg_mem (P := P) s ⟨d, _⟩).1, (nodeVertex_seg_mem (P := P) s ⟨d, _⟩).2,
      hcd s₁ (nodeVertex_seg_mem (P := P) s ⟨d₁, _⟩).1,
      hcd s₁ (nodeVertex_seg_mem (P := P) s ⟨d₁, _⟩).2,
      hcd s₂ (nodeVertex_seg_mem (P := P) s ⟨d₂, _⟩).1]
  have seg : ∀ {x : Fin C.size} {i : ℕ} (hi : i < P.count x + 1),
      P.SplitStep s (segTail s ⟨x, ⟨i, hi⟩⟩) (segHead s ⟨x, ⟨i, hi⟩⟩) :=
    fun hi => Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩
  have back : ∀ {u v : P.SplitNode}, P.SplitStep s u v ∨ u = v → P.SplitStep s v u ∨ v = u :=
    fun e => e.imp (fun e => e.symm) Eq.symm
  have hmid := hIn.near_region (F := F) hπ (d := d) (l := [H₂, T₀, H₀, T₁, H₁, T₂])
    (l' := [H₂, T₂]) rfl rfl rfl rfl
    (List.isChain_cons_cons.2 ⟨back r₀, List.isChain_cons_cons.2 ⟨Or.inl (seg _),
      List.isChain_cons_cons.2 ⟨back r₁, List.isChain_cons_cons.2 ⟨Or.inl (seg _),
        List.isChain_pair.2 (back r₂)⟩⟩⟩⟩)
    (List.isChain_pair.2 (Or.inl (seg _).symm)) (fun x hx => by
      rcases List.mem_append.1 hx with hx | hx
      · exact hmem x hx
      · simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
        rcases hx with rfl | rfl <;> exact hmem _ (by simp))
  -- a rung there and back
  have htwo := hIn.near_region (F := F) hπ (d := d) (l := [T₀]) (l' := [T₀, H₂, T₀]) rfl rfl rfl rfl
    (List.isChain_singleton _) (List.isChain_cons_cons.2 ⟨r₀, List.isChain_pair.2 (back r₀)⟩)
    (fun x hx => by
      simp only [List.cons_append, List.nil_append, List.mem_cons, List.not_mem_nil,
        or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl <;> exact hmem _ (by simp))
  simp only [List.map_cons, List.map_nil] at hmid htwo
  have m₂ : IsNear F f π (4 * A + cut d * (K + 6 * A)) A₀ (Z₂.reverse ++ [ρ T₀]) := by
    have e₁ : IsNear F f π 0 A₀ (A₀ ++ [ρ T₀]) := by
      simpa using (IsNear.join (F := F) hπ a₀ (l' := [ρ T₀]) rfl a₀').symm
    have e₂ := (rfl' a₀' a₀).append hπ htwo
    have e₃ := IsNear.join (F := F) hπ a₀ (l' := [ρ T₀, ρ H₂, ρ T₀]) rfl a₀'
    have e₄ := n₀.append hπ (rfl' (l := [ρ T₀]) rfl rfl)
    simp only [List.tail_cons] at e₃
    refine (((e₁.trans e₂).trans e₃).trans (show IsNear F f π _ (A₀ ++ [ρ H₂, ρ T₀]) _ by
      simpa using e₄)).mono ?_
    simp only [List.length_cons, List.length_nil]
    omega
  -- the walk to and fro in the middle
  have hedges : A₁.reverse.IsChain fun x y => C.CellFill x x y := by
    have hall := hIn.isChain_along d₁
    rw [← along_append_ahead d₁ (cut d₁), List.map_append] at hall
    exact List.isChain_reverse.2 ((List.isChain_append.1 hall).1.imp
      fun x y e => isFaceRel_cellFill.rot ((IsWalkMap.track_step isFaceRel_cellFill e).2))
  have hfro := IsNear.backtrack (F := F) hπ isFaceRel_cellFill hedges (a := ρ T₁)
    (by rw [List.head?_reverse, a₁])
  rw [List.reverse_reverse, List.length_reverse] at hfro
  -- put together
  have e₁ := (m₂.append hπ (((m₀.append hπ (rfl' a₁' a₁))).append hπ m₁))
  have hl : (ρ H₀ :: A₁.reverse ++ A₁) = [ρ H₀] ++ (A₁.reverse ++ A₁) := by simp
  have e₂ := (rfl' (l := Z₂.reverse ++ [ρ T₀]) (b := ρ T₀)
    (by rw [List.head?_append, List.head?_reverse, z₂']; rfl) (by simp)).append hπ
      (((rfl' (l := [ρ H₀]) rfl rfl).append hπ hfro).append hπ (rfl' (l := ρ H₁ :: A₂.reverse)
        rfl (by rw [List.getLast?_cons, List.getLast?_reverse])))
  have hmidA : IsNear F f π (8 * A)
      (Z₂.reverse ++ [ρ T₀, ρ H₀, ρ T₁, ρ H₁, ρ T₂]) (Z₂.reverse ++ [ρ T₂]) := by
    have hz : Z₂.reverse.getLast? = some (ρ H₂) := by rw [List.getLast?_reverse, z₂]
    have hz' : Z₂.reverse.head? = some x₂ := by rw [List.head?_reverse, z₂']
    have j₁ := IsNear.join (F := F) hπ hz (l' := [ρ H₂, ρ T₀, ρ H₀, ρ T₁, ρ H₁, ρ T₂]) rfl hz'
    have j₂ := IsNear.join (F := F) hπ hz (l' := [ρ H₂, ρ T₂]) rfl hz'
    have := (j₁.symm.trans ((rfl' hz' hz).append hπ hmid)).trans j₂
    simp only [List.tail_cons, List.length_cons, List.length_nil] at this
    exact this.mono (by omega)
  obtain ⟨t, ht⟩ := exists_eq_cons (show A₂.reverse.head? = some (ρ T₂) by
    rw [List.head?_reverse, hA₂, List.getLast?_map, hIn.getLast?_along d₂ h₂.le]; rfl)
  obtain ⟨y₂, hy₂⟩ : ∃ y, A₂.reverse.getLast? = some y :=
    ⟨_, List.getLast?_eq_some_getLast (by simp [ht])⟩
  have e₃ := hmidA.append hπ (rfl' (l := A₂.reverse) (by rw [ht]; rfl) hy₂)
  have j₃ := IsNear.join (F := F) hπ
    (l := Z₂.reverse ++ [ρ T₀, ρ H₀, ρ T₁, ρ H₁, ρ T₂]) (a := ρ T₂) (by simp)
    (l' := A₂.reverse) (by rw [ht]; rfl) (by rw [List.head?_append, List.head?_reverse, z₂']; rfl)
  have j₄ := (rfl' (l := Z₂.reverse) (by rw [List.head?_reverse, z₂'])
    (by rw [List.getLast?_reverse, z₂])).append hπ
      (IsNear.join (F := F) hπ (l := [ρ T₂]) rfl (l' := A₂.reverse) (by rw [ht]; rfl) rfl)
  have e₄ : IsNear F f π (8 * A)
      ((Z₂.reverse ++ [ρ T₀]) ++ ([ρ H₀] ++ [ρ T₁] ++ (ρ H₁ :: A₂.reverse)))
      (Z₂.reverse ++ A₂.reverse) := by
    rw [ht] at j₃ j₄ e₃ ⊢
    simp only [List.tail_cons] at j₃ j₄
    have := ((show IsNear F f π 0 _ _ from j₃.symm).trans e₃).trans
      (show IsNear F f π _ ((Z₂.reverse ++ [ρ T₂]) ++ ρ T₂ :: t) _ by simpa using j₄)
    simpa using this
  rw [← hl] at e₂
  have hfinal := (e₁.trans e₂).trans e₄
  rw [← along_append_ahead d (cut d), ← along_append_ahead d₁ (cut d₁),
    ← along_append_ahead d₂ (cut d₂), List.map_append, List.map_append, List.map_append,
    List.reverse_append, ← hA₀, ← hA₁, ← hA₂, ← hZ₀, ← hZ₁, ← hZ₂, List.append_assoc]
  simp only [List.append_assoc] at hfinal ⊢
  refine hfinal.mono ?_
  have hlen : A₁.length ≤ (Fintype.card (Point P.count) + 2) * P.count d₁ + 1 := by
    simpa [hA₁] using (hIn.length_along d₁ (cut d₁)).1
  have := Nat.mul_le_mul_right A hlen
  have l₀ := Nat.mul_le_mul_right (K + 6 * A) (show cut d + cut d₁ + cut d₂ ≤
    P.count d + P.count d₁ + P.count d₂ by have := hcut d; have := hcut d₁; omega)
  simp only [Nat.add_mul, Nat.mul_assoc] at this l₀ ⊢
  omega

end

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
