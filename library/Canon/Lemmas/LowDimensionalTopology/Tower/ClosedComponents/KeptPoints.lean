/-
Kept points and the stretches of dropped points between them.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.RetractedMap

/-!
# Kept points

A kept point has a retracted path from the tail of its dart.  Steps of the surface between kept
points are unchanged by the retraction up to few moves, and a stretch of dropped points is
retracted to a path of the split graph.

## Main definitions

* `PatternedComplex.Pattern.tailPath`.

## Main results

* `PatternedComplex.Pattern.IsInside.near_kept`, `PatternedComplex.Pattern.IsInside.exists_gap`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (In : P.SplitNode → Prop)

/-- The retracted path from the tail of the dart of a point to its vertex. -/
noncomputable def tailPath (p : Point P.count) : List C.Vertex :=
  (along P s In p.1 p.2.1).map P.nodeVertex ++ [pointVertex p]

variable {P s In}

/-- A kept point has both sides outside. -/
theorem not_in_of_kept {p : Point P.count} (hp : ¬ P.IsDropped In p) (b : Bool) :
    ¬ In (.inl (p, b)) :=
  fun e => hp ⟨b, e⟩

/-- The crossing at a kept point stands still. -/
theorem jump_of_kept {p : Point P.count} (hp : ¬ P.IsDropped In p) (b : Bool) :
    jump P s In p b = [.inl (p, b), .inl (p, !b)] := by
  rw [jump_of_iff (iff_of_false (not_in_of_kept hp _) (not_in_of_kept hp _)),
    base_of_not (not_in_of_kept hp _), base_of_not (not_in_of_kept hp _)]

section

variable (hIn : P.IsInside s In)
include hIn

/-- The nodes before and after a kept point are at its vertex. -/
theorem IsInside.retract_before {d : Fin C.size} {i : ℕ} (hi : i < P.count d)
    (hp : ¬ P.IsDropped In ⟨d, ⟨i, hi⟩⟩) :
    retract P s In (segTail s ⟨d, ⟨i, Nat.lt_succ_of_lt hi⟩⟩) = C.vertexOf d := by
  have hout : ¬ In (segTail s ⟨d, ⟨i, Nat.lt_succ_of_lt hi⟩⟩) := fun e =>
    not_in_of_kept hp (!s ⟨d, ⟨i, hi⟩⟩) (by
      have := (hIn.step_iff _ _ (Or.inr ⟨⟨d, ⟨i, Nat.lt_succ_of_lt hi⟩⟩, Or.inl ⟨rfl, rfl⟩⟩)).1 e
      rwa [segHead_lt hi] at this)
  rw [retract, base_of_not hout, nodeVertex_segTail]

omit hIn in
/-- The last node of the path of a point. -/
theorem ends_tailPath (p : Point P.count) :
    (tailPath P s In p).head? = some (retract P s In (.inr (C.vertexOf p.1))) ∧
      (tailPath P s In p).getLast? = some (pointVertex p) :=
  ⟨rfl, List.getLast?_concat⟩

/-- The path of a kept point is short and goes along edges. -/
theorem IsInside.isChain_tailPath {p : Point P.count} (hp : ¬ P.IsDropped In p) :
    ((tailPath P s In p).IsChain fun x y => C.CellFill x x y) ∧
      (tailPath P s In p).length ≤ (Fintype.card (Point P.count) + 2) ^ 2 + 2 := by
  obtain ⟨d, ⟨i, hi⟩⟩ := p
  constructor
  · have hall := hIn.isChain_along d
    rw [← along_append_ahead d i, List.map_append] at hall
    refine (List.isChain_append.1 hall).1.append (List.isChain_singleton _) fun x hx y hy => ?_
    rw [List.getLast?_map, hIn.getLast?_along d (k := i) hi.le] at hx
    simp only [Option.map_some, Option.mem_def, Option.some.injEq] at hx
    simp only [List.head?_cons, Option.mem_def, Option.some.injEq] at hy
    have := hIn.retract_before hi hp
    rw [retract] at this
    rw [← hx, ← hy, this]
    exact cellFill_self _
  · have := (hIn.length_along d i).1
    have := count_le_card (P := P) d
    simp only [tailPath, List.length_append, List.length_map, List.length_singleton]
    nlinarith

variable {V : Type*} {F : V → V → V → Prop} {L A K : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V}

omit hIn in
/-- The path of a kept point and the path through it. -/
theorem near_along_succ (hπ : IsWalkMap C.CellFill F L A f π) {d : Fin C.size} {i : ℕ}
    (hi : i < P.count d) (hp : ¬ P.IsDropped In ⟨d, ⟨i, hi⟩⟩) :
    IsNear F f π 0 ((along P s In d (i + 1)).map P.nodeVertex)
      (tailPath P s In ⟨d, ⟨i, hi⟩⟩) := by
  obtain ⟨h₀, h₁⟩ := ends_tailPath (P := P) (s := s) (In := In) (⟨d, ⟨i, hi⟩⟩ : Point P.count)
  have := IsNear.join (F := F) hπ h₁ (l' := [pointVertex (⟨d, ⟨i, hi⟩⟩ : Point P.count)]) rfl h₀
  rw [List.tail_cons, List.append_nil] at this
  rw [along_succ hi, jump_of_kept hp, List.map_append]
  simpa [tailPath, nodeVertex, List.append_assoc] using this

variable (hπ : IsWalkMap C.CellFill F L A f π)
  (hrev : ∀ a b, π b a = (π a b).reverse) (hF : ∀ a b c, F a b c → F c b a)
  (hsq : ∀ p q b, P.SurfaceStep p q →
    IsNear F f π K ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
      ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex))
  (hs : P.IsCoorientation s) (hC : C.IsTriangular)
include hπ hrev hF hsq hs hC

/-- **A rung between kept points.** -/
theorem IsInside.near_kept_ladder {d e : Fin C.size} {i j : ℕ} (hi : i < P.count d)
    (hj : j < P.count e) (hij : P.count e - 1 - i = j) (hlad : IsLadder P s d e (i + 1))
    (hp : ¬ P.IsDropped In ⟨d, ⟨i, hi⟩⟩) :
    IsNear F f π
      ((2 * C.size + 2) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) +
        4 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A + 9 * A)
      ((tailPath P s In ⟨d, ⟨i, hi⟩⟩).reverse ++
        (edgePath P s In (C.vertexOf d) (C.vertexOf e) ++ tailPath P s In ⟨e, ⟨j, hj⟩⟩))
      [C.vertexOf d, C.vertexOf e] := by
  set a := C.vertexOf d with ha
  set c := C.vertexOf e with hc
  set p : Point P.count := ⟨d, ⟨i, hi⟩⟩
  set q : Point P.count := ⟨e, ⟨j, hj⟩⟩
  obtain ⟨hstep, -⟩ := hlad.step i hi (by omega) (Nat.lt_succ_self i)
  simp only [hij] at hstep
  have hq : ¬ P.IsDropped In q := fun e' => hp ((hIn.surface hstep true).2.2 e')
  have hk := hlad.mono (Nat.le_succ i)
  have n₁ := hk.near hIn hπ hsq hk.le
  have hrung := hk.rung
  have ej : P.count e - i = j + 1 := by
    have := hlad.le'
    omega
  simp only [ej] at n₁ hrung
  set H := segHead s (⟨e, ⟨j + 1, Nat.succ_lt_succ hj⟩⟩ : Place P.count) with hH
  set T := segTail s (⟨d, ⟨i, Nat.lt_succ_of_lt hi⟩⟩ : Place P.count) with hT
  have hTa : retract P s In T = a := hIn.retract_before hi hp
  have hTc : retract P s In (segTail s ⟨e, ⟨j, Nat.lt_succ_of_lt hj⟩⟩) = c :=
    hIn.retract_before hj hq
  -- the node after the point of `e` is outside
  have hHout : ¬ In H := fun eH => not_in_of_kept hq (s q) (by
    have := (hIn.step_iff _ _ (Or.inr ⟨⟨e, ⟨j + 1, Nat.succ_lt_succ hj⟩⟩,
      Or.inl ⟨rfl, rfl⟩⟩)).2 eH
    rwa [segTail_succ hj] at this)
  have hHcell : retract P s In H ∈ C.cellVertices d := by
    rw [retract, base_of_not hHout]
    exact (hlad.mem_cell (Nat.lt_succ_of_lt hi) (Nat.succ_lt_succ hj)).2.2.2
  set z := retract P s In H
  set X := (along P s In d i).map P.nodeVertex with hX
  set Y := (along P s In e j).map P.nodeVertex with hY
  set Z := (ahead P s In e (j + 1)).map P.nodeVertex with hZ
  have hX₁ : X.getLast? = some a := by
    rw [hX, List.getLast?_map, hIn.getLast?_along d hi.le, ← hTa]
    rfl
  have hY₁ : Y.getLast? = some c := by
    rw [hY, List.getLast?_map, hIn.getLast?_along e hj.le, ← hTc]
    rfl
  obtain ⟨x₀, hX₀⟩ : ∃ x, X.head? = some x := ⟨_, rfl⟩
  obtain ⟨y₀, hY₀⟩ : ∃ y, Y.head? = some y := ⟨_, rfl⟩
  -- the chosen path of the edge is the dart backwards
  have hedge := (hIn.near_edgePath hπ hrev hF hsq hs hC (d := e) (a := c) (b := a) rfl
    hlad.head_eq).reverse hπ hrev hF
  rw [← edgePath_swap] at hedge
  have hrim : rimPath P s In e = Y ++ ([c, c] ++ Z) := by
    rw [rimPath, ← along_append_ahead e j, ahead_eq hj, jump_of_kept hq, List.map_append,
      List.map_append]
    rfl
  rw [hrim] at hedge
  have e₁ : IsNear F f π (i * (K + 6 * A)) (Z.reverse ++ ([c, c] ++ Y.reverse))
      (X ++ [z] ++ ([c, c] ++ Y.reverse)) :=
    n₁.symm.append hπ (IsNear.refl (l := [c, c] ++ Y.reverse) rfl
      (b := y₀) (by rw [List.getLast?_append, List.getLast?_reverse, hY₀]; rfl))
  simp only [List.reverse_append, List.reverse_cons, List.nil_append, List.append_assoc,
    List.cons_append] at hedge e₁
  have hedge' := hedge.trans e₁
  have hP : (tailPath P s In p).head? = some x₀ ∧ (tailPath P s In p).getLast? = some a :=
    ⟨by simp only [tailPath, List.head?_append]; rw [← hX, hX₀]; rfl, List.getLast?_concat⟩
  have hQ : (tailPath P s In q).head? = some y₀ ∧ (tailPath P s In q).getLast? = some c :=
    ⟨by simp only [tailPath, List.head?_append]; rw [← hY, hY₀]; rfl, List.getLast?_concat⟩
  have m₁ := (IsNear.refl (F := F) (f := f) (π := π) (l := (tailPath P s In p).reverse)
    (a := a) (b := x₀) (by rw [List.head?_reverse, hP.2]) (by rw [List.getLast?_reverse, hP.1])
    ).append hπ (hedge'.append hπ (IsNear.refl (F := F) (f := f) (π := π) hQ.1 hQ.2))
  -- to and fro
  have hX' : X.reverse.IsChain fun x y => C.CellFill x x y := by
    have hall := hIn.isChain_along d
    rw [← along_append_ahead d i, List.map_append] at hall
    exact List.isChain_reverse.2 ((List.isChain_append.1 hall).1.imp
      fun x y e => isFaceRel_cellFill.rot (IsWalkMap.track_step isFaceRel_cellFill e).2)
  have hY' : Y.reverse.IsChain fun x y => C.CellFill x x y := by
    have hall := hIn.isChain_along e
    rw [← along_append_ahead e j, List.map_append] at hall
    exact List.isChain_reverse.2 ((List.isChain_append.1 hall).1.imp
      fun x y e => isFaceRel_cellFill.rot (IsWalkMap.track_step isFaceRel_cellFill e).2)
  have bX := IsNear.backtrack (F := F) hπ isFaceRel_cellFill hX' (a := a)
    (by rw [List.head?_reverse, hX₁])
  have bY := IsNear.backtrack (F := F) hπ isFaceRel_cellFill hY' (a := c)
    (by rw [List.head?_reverse, hY₁])
  rw [List.reverse_reverse, List.length_reverse] at bX bY
  have m₂ := (((IsNear.refl (F := F) (f := f) (π := π) (l := [a]) rfl rfl).append hπ bX).append hπ
    (IsNear.refl (F := F) (f := f) (π := π) (l := [z, c, c]) rfl rfl)).append hπ
      (bY.append hπ (IsNear.refl (F := F) (f := f) (π := π) (l := [c]) rfl rfl))
  have m₃ := IsNear.of_filled (F := F) hπ (cellFill_of_mem (C := C) d)
    (l := [a, a, z, c, c, c, c]) (l' := [a, c]) (a := a) (b := c)
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl | rfl | rfl | rfl | rfl | rfl
      exacts [vertexOf_mem_cellVertices (Setoid.refl' _ _),
        vertexOf_mem_cellVertices (Setoid.refl' _ _), hHcell, hlad.cell, hlad.cell, hlad.cell,
        hlad.cell])
    (fun x hx => by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hx
      rcases hx with rfl | rfl
      exacts [vertexOf_mem_cellVertices (Setoid.refl' _ _), hlad.cell]) rfl rfl rfl rfl
  have e₂ : (tailPath P s In p).reverse ++
      ((X ++ z :: c :: c :: Y.reverse) ++ tailPath P s In q) =
        [a] ++ (X.reverse ++ X) ++ [z, c, c] ++ ((Y.reverse ++ Y) ++ [c]) := by
    simp [tailPath, hX, hY, p, q, a, c, pointVertex, List.append_assoc]
  rw [e₂] at m₁
  refine ((m₁.trans m₂).trans m₃).mono ?_
  have hlX := (hIn.length_along d i).1
  have hlY := (hIn.length_along e j).1
  have hd := count_le_card (P := P) d
  have he := count_le_card (P := P) e
  set N := Fintype.card (Point P.count)
  have kX : X.length ≤ (N + 2) ^ 2 + 2 := by
    simp only [hX, List.length_map]
    nlinarith
  have kY : Y.length ≤ (N + 2) ^ 2 + 2 := by
    simp only [hY, List.length_map]
    nlinarith
  have k₁ := Nat.mul_le_mul_right A kX
  have k₂ := Nat.mul_le_mul_right A kY
  have k₃ := Nat.mul_le_mul_right (K + 6 * A) (hi.le.trans hd)
  simp only [List.length_cons, List.length_nil]
  rw [show 2 * C.size + 2 = (2 * C.size + 1) + 1 from rfl, Nat.add_mul (2 * C.size + 1) 1,
    Nat.one_mul, Nat.mul_assoc 4, Nat.mul_assoc 2, Nat.mul_assoc 2]
  omega

/-- **A step along the surface between kept points is unchanged.** -/
theorem IsInside.near_kept (hne : ∀ p, (P.arc p).1 ≠ p.1) {p q : Point P.count}
    (hp : ¬ P.IsDropped In p) (h : P.SurfaceStep p q) :
    IsNear F f π
      ((2 * C.size + 2) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) +
        4 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A + 9 * A)
      ((tailPath P s In p).reverse ++
        (edgePath P s In (pointVertex p) (pointVertex q) ++ tailPath P s In q))
      [pointVertex p, pointVertex q] := by
  have hq : ¬ P.IsDropped In q := fun e => hp ((hIn.surface h true).2.2 e)
  obtain ⟨d, ⟨i, hi⟩⟩ := p
  rcases h with rfl | rfl | rfl
  · obtain ⟨cut, hcut, harc⟩ := exists_eq_triangleArc hC.next_next_next hC.next_ne
      ⟨P.arc_arc, P.sameRegion_arc, P.between_arc, hne⟩
    have key : ∀ {d : Fin C.size} {i : ℕ} (hi : i < P.count d), i < cut d →
        ¬ P.IsDropped In ⟨d, ⟨i, hi⟩⟩ → IsNear F f π
          ((2 * C.size + 2) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) +
            4 * ((Fintype.card (Point P.count) + 2) ^ 2 + 2) * A + 9 * A)
          ((tailPath P s In ⟨d, ⟨i, hi⟩⟩).reverse ++
            (edgePath P s In (C.vertexOf d) (pointVertex (P.arc ⟨d, ⟨i, hi⟩⟩)) ++
              tailPath P s In (P.arc ⟨d, ⟨i, hi⟩⟩)))
          [C.vertexOf d, pointVertex (P.arc ⟨d, ⟨i, hi⟩⟩)] := by
      intro d i hi hlt hp
      obtain ⟨e₁, e₂⟩ := triangleArc_of_lt hC.next_next_next hcut (p := ⟨d, ⟨i, hi⟩⟩) hlt
      have hlad := (isLadder_corner hC.next_next_next hcut harc hs d).mono (k' := i + 1) hlt
      have hj : P.count (C.next (C.next d)) - 1 - i < P.count (C.next (C.next d)) := by
        have := hlad.le'
        omega
      have e : P.arc ⟨d, ⟨i, hi⟩⟩ = ⟨C.next (C.next d), ⟨_, hj⟩⟩ := by
        rw [harc]
        exact Point.ext_val e₁ e₂
      rw [e]
      exact hIn.near_kept_ladder hπ hrev hF hsq hs hC hi hj rfl hlad hp
    rcases lt_or_ge i (cut d) with hlt | hge
    · exact key hi hlt hp
    · obtain ⟨e₁, e₂⟩ := triangleArc_of_le hC.next_next_next hcut (p := ⟨d, ⟨i, hi⟩⟩) hge
      rw [← harc] at e₁ e₂
      obtain ⟨d', ⟨i', hi'⟩, e⟩ : ∃ d', ∃ j : Fin (P.count d'), P.arc ⟨d, ⟨i, hi⟩⟩ = ⟨d', j⟩ :=
        ⟨_, _, rfl⟩
      rw [e] at e₁ e₂ hq
      subst e₁
      have hlt : i' < cut (C.next d) := by
        have := hcut d
        simp only at e₂
        omega
      have hback : P.arc ⟨C.next d, ⟨i', hi'⟩⟩ = ⟨d, ⟨i, hi⟩⟩ := by rw [← e, P.arc_arc]
      have := key hi' hlt hq
      rw [hback] at this
      have hr := this.reverse hπ hrev hF
      rw [List.reverse_append, List.reverse_append, List.reverse_reverse, ← edgePath_swap,
        List.append_assoc] at hr
      rw [e]
      exact hr
  · have hj : P.count (C.flip d) - 1 - i < P.count (C.flip d) := by
      rw [P.count_flip]
      omega
    have e : P.flipPoint ⟨d, ⟨i, hi⟩⟩ = ⟨C.flip d, ⟨_, hj⟩⟩ :=
      Point.ext_val (P.fst_flipPoint _) (by simp only [P.val_flipPoint, P.count_flip])
    rw [e]
    exact hIn.near_kept_ladder hπ hrev hF hsq hs hC hi hj rfl ((isLadder_flip hs d).mono hi) hp
  · by_cases hk : C.kind d = .glued
    · have hj : P.count (C.glue d) - 1 - i < P.count (C.glue d) := by
        rw [P.count_glue]
        omega
      have e : P.gluePoint ⟨d, ⟨i, hi⟩⟩ = ⟨C.glue d, ⟨_, hj⟩⟩ :=
        Point.ext_val (P.fst_gluePoint _) (by
          simp only [P.val_gluePoint (p := ⟨d, ⟨i, hi⟩⟩) hk, P.count_glue])
      rw [e]
      exact hIn.near_kept_ladder hπ hrev hF hsq hs hC hi hj rfl
        ((isLadder_glue hs hk).mono hi) hp
    · rw [P.gluePoint_eq_self (p := ⟨d, ⟨i, hi⟩⟩) hk]
      set p : Point P.count := ⟨d, ⟨i, hi⟩⟩
      obtain ⟨h₀, h₁⟩ := ends_tailPath (P := P) (s := s) (In := In) p
      have ha : edgePath P s In (pointVertex p) (pointVertex p) =
          [retract P s In (.inr (pointVertex p))] := by rw [edgePath, if_pos rfl]
      rw [ha]
      have hj := (IsNear.refl (F := F) (f := f) (π := π) (l := (tailPath P s In p).reverse)
        (by rw [List.head?_reverse, h₁]) (by rw [List.getLast?_reverse, h₀])).append hπ
        (IsNear.join (F := F) hπ (l := [retract P s In (.inr (pointVertex p))]) rfl
          (l' := tailPath P s In p) h₀ rfl)
      obtain ⟨t, ht⟩ := exists_eq_cons h₀
      have hj' : IsNear F f π 0 ((tailPath P s In p).reverse ++
          ([retract P s In (.inr (pointVertex p))] ++ tailPath P s In p))
          ((tailPath P s In p).reverse ++ tailPath P s In p) := by
        rw [ht] at hj ⊢
        exact hj
      obtain ⟨hchain, hlen⟩ := hIn.isChain_tailPath hp
      have hb := IsNear.backtrack (F := F) hπ isFaceRel_cellFill (l := (tailPath P s In p).reverse)
        (a := pointVertex p) (List.isChain_reverse.2 (hchain.imp fun x y e =>
          isFaceRel_cellFill.rot (IsWalkMap.track_step isFaceRel_cellFill e).2))
        (by rw [List.head?_reverse, h₁])
      rw [List.reverse_reverse, List.length_reverse] at hb
      have hdup := (IsNear.join (F := F) hπ (l := [pointVertex p]) rfl (l' := [pointVertex p])
        rfl rfl)
      refine ((hj'.trans hb).trans hdup.symm).mono ?_
      have := Nat.mul_le_mul_right A hlen
      rw [Nat.mul_assoc 2, Nat.mul_assoc 4]
      omega

omit hπ hrev hF hsq hs hC in
/-- **A stretch of dropped points.** -/
theorem IsInside.exists_gap {d : Fin C.size} {a : ℕ} :
    ∀ {b : ℕ}, a ≤ b → b ≤ P.count d →
      (∀ i (hi : i < P.count d), a ≤ i → i < b → P.IsDropped In ⟨d, ⟨i, hi⟩⟩) →
      ∃ G, along P s In d b = along P s In d a ++ G ∧
        ∀ z, (along P s In d a).getLast? = some z →
          (z :: G).IsChain fun x y => P.SplitStep s x y ∨ x = y := by
  intro b hab
  induction b, hab using Nat.le_induction with
  | base => exact fun _ _ => ⟨[], by simp, fun z _ => List.isChain_singleton _⟩
  | succ b hab ih =>
    intro hb hdrop
    obtain ⟨G, hG, hchain⟩ := ih (Nat.le_of_succ_le hb)
      fun i hi h₁ h₂ => hdrop i hi h₁ (by omega)
    refine ⟨G ++ jump P s In ⟨d, ⟨b, hb⟩⟩ (!s ⟨d, ⟨b, hb⟩⟩), by
      rw [along_succ hb, hG, List.append_assoc], fun z hz => ?_⟩
    obtain ⟨j₀, -, j₂, -, -⟩ := hIn.jump_spec (⟨d, ⟨b, hb⟩⟩ : Point P.count) (!s ⟨d, ⟨b, hb⟩⟩)
    refine List.IsChain.append (hchain z hz) (j₂ (hdrop b hb hab (Nat.lt_succ_self b)))
      fun x hx y hy => ?_
    have hlast : (z :: G).getLast? = (along P s In d b).getLast? := by
      rw [hG, List.getLast?_append, hz, List.getLast?_cons]
      cases G.getLast? <;> rfl
    rw [hlast, hIn.getLast?_along d (Nat.le_of_succ_le hb), Option.mem_def,
      Option.some.injEq] at hx
    rw [j₀, Option.mem_def, Option.some.injEq] at hy
    subst hx hy
    rw [← segHead_lt hb]
    exact hIn.base_step (Or.inr ⟨_, Or.inl ⟨rfl, rfl⟩⟩)

end

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
