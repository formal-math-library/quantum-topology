/-
One retracted path for every edge of a complex of triangles.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ClosedComponents.Ladder
import Mathlib.Data.Sym.Sym2

/-!
# Retracted edges

Of the darts of an edge one is chosen; its retracted path, read from either end, is the path of
the edge.  It is near the retracted path of each dart of the edge, backwards it is the path of
the edge backwards, and round every face of the complex the paths close up.

## Main definitions

* `PatternedComplex.Pattern.rimPath`, `PatternedComplex.Pattern.edgePath`.

## Main results

* `PatternedComplex.Pattern.IsInside.near_face`.
-/

namespace NormalSurfaces.Knottedness.PatternedComplex.Pattern

open LowDimensionalTopology.Tower StateCircles

variable {C : PatternedComplex} (P : C.Pattern) (s : Point P.count → Bool)
  (In : P.SplitNode → Prop)

/-- The vertices of a retracted dart. -/
noncomputable def rimPath (d : Fin C.size) : List C.Vertex :=
  (along P s In d (P.count d) ++ [base P s In (.inr (C.vertexOf (C.flip d)))]).map P.nodeVertex

/-- A chosen dart with given ends, in either order. -/
noncomputable def endsDart (z : Sym2 C.Vertex) : Option (Fin C.size) :=
  open Classical in
  if h : ∃ d, s(C.vertexOf d, C.vertexOf (C.flip d)) = z then some h.choose else none

open Classical in
/-- The retracted path of an edge. -/
noncomputable def edgePath (a b : C.Vertex) : List C.Vertex :=
  if a = b then [retract P s In (.inr a)]
  else (endsDart s(a, b)).elim [retract P s In (.inr a), retract P s In (.inr b)]
    fun d => if C.vertexOf d = a then rimPath P s In d else (rimPath P s In d).reverse

variable {P s In}

/-- The retracted dart starts at the tail. -/
theorem head?_rimPath (d : Fin C.size) :
    (rimPath P s In d).head? = some (retract P s In (.inr (C.vertexOf d))) :=
  rfl

/-- The retracted dart ends at the head. -/
theorem getLast?_rimPath (d : Fin C.size) :
    (rimPath P s In d).getLast? = some (retract P s In (.inr (C.vertexOf (C.flip d)))) := by
  rw [rimPath, List.getLast?_map, List.getLast?_concat]
  rfl

/-- A chosen dart has the ends. -/
theorem endsDart_spec {z : Sym2 C.Vertex} {d : Fin C.size} (h : endsDart z = some d) :
    s(C.vertexOf d, C.vertexOf (C.flip d)) = z := by
  unfold endsDart at h
  split_ifs at h with hex
  exact Option.some.inj h ▸ hex.choose_spec

/-- The path of an edge backwards. -/
theorem edgePath_swap (a b : C.Vertex) : edgePath P s In b a = (edgePath P s In a b).reverse := by
  classical
  by_cases h : a = b
  · subst h
    simp [edgePath]
  rw [edgePath, edgePath, if_neg h, if_neg (Ne.symm h), Sym2.eq_swap]
  rcases hd : endsDart s(a, b) with _ | d
  · rfl
  simp only [Option.elim_some]
  rcases Sym2.eq_iff.1 (endsDart_spec hd) with ⟨h₁, -⟩ | ⟨h₁, -⟩
  · rw [if_pos h₁, if_neg (h₁ ▸ h)]
  · rw [if_pos h₁, if_neg (h₁ ▸ Ne.symm h), List.reverse_reverse]

/-- The ends of the path of an edge. -/
theorem ends_edgePath (a b : C.Vertex) :
    (edgePath P s In a b).head? = some (retract P s In (.inr a)) ∧
      (edgePath P s In a b).getLast? = some (retract P s In (.inr b)) := by
  classical
  by_cases h : a = b
  · subst h
    simp [edgePath]
  rw [edgePath, if_neg h]
  rcases hd : endsDart s(a, b) with _ | d
  · exact ⟨rfl, rfl⟩
  simp only [Option.elim_some]
  rcases Sym2.eq_iff.1 (endsDart_spec hd) with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · rw [if_pos h₁, head?_rimPath, getLast?_rimPath, h₁, h₂]
    exact ⟨rfl, rfl⟩
  · rw [if_neg (h₁ ▸ Ne.symm h), List.head?_reverse, List.getLast?_reverse, head?_rimPath,
      getLast?_rimPath, h₁, h₂]
    exact ⟨rfl, rfl⟩

/-- An edge of a complex of triangles has a dart. -/
theorem edgePath_eq (hC : C.IsTriangular) {a b : C.Vertex} (hab : C.CellFill a a b)
    (hne : a ≠ b) :
    ∃ d, (C.vertexOf d = a ∧ C.vertexOf (C.flip d) = b ∧
        edgePath P s In a b = rimPath P s In d) ∨
      (C.vertexOf d = b ∧ C.vertexOf (C.flip d) = a ∧
        edgePath P s In a b = (rimPath P s In d).reverse) := by
  classical
  obtain ⟨d₀, h₀, h₀'⟩ := hC.exists_dart a b hab hne
  have hex : ∃ d, s(C.vertexOf d, C.vertexOf (C.flip d)) = s(a, b) :=
    ⟨d₀, by rw [h₀, h₀']⟩
  have hd : endsDart s(a, b) = some hex.choose := dif_pos hex
  refine ⟨hex.choose, ?_⟩
  rw [edgePath, if_neg hne, hd]
  simp only [Option.elim_some]
  rcases Sym2.eq_iff.1 hex.choose_spec with ⟨h₁, h₂⟩ | ⟨h₁, h₂⟩
  · exact Or.inl ⟨h₁, h₂, if_pos h₁⟩
  · exact Or.inr ⟨h₁, h₂, if_neg fun e => hne (e.symm.trans h₁)⟩

/-- An edge has no more points than the surface. -/
theorem count_le_card (d : Fin C.size) : P.count d ≤ Fintype.card (Point P.count) := by
  simpa using Fintype.card_le_of_injective (fun i : Fin (P.count d) => (⟨d, i⟩ : Point P.count))
    fun i j h => eq_of_heq (Sigma.mk.inj h).2

/-- The path of an edge is short and goes along edges. -/
theorem IsInside.edgePath_isTrack (hIn : P.IsInside s In) (hC : C.IsTriangular)
    {a b : C.Vertex} (hab : C.CellFill a a b) :
    ((edgePath P s In a b).IsChain fun x y => C.CellFill x x y) ∧
      (edgePath P s In a b).length ≤ (Fintype.card (Point P.count) + 2) ^ 2 + 2 := by
  classical
  by_cases h : a = b
  · subst h
    simp [edgePath]
  have hrim : ∀ d, ((rimPath P s In d).IsChain fun x y => C.CellFill x x y) ∧
      (rimPath P s In d).length ≤ (Fintype.card (Point P.count) + 2) ^ 2 + 2 := fun d => by
    refine ⟨hIn.isChain_along d, ?_⟩
    have := (hIn.length_along d (P.count d)).1
    have := count_le_card (P := P) d
    simp only [rimPath, List.length_map, List.length_append, List.length_singleton]
    nlinarith
  obtain ⟨d, ⟨-, -, e⟩ | ⟨-, -, e⟩⟩ := edgePath_eq (P := P) (s := s) (In := In) hC hab h
  · rw [e]
    exact hrim d
  · rw [e, List.length_reverse]
    exact ⟨List.isChain_reverse.2 ((hrim d).1.imp fun x y e =>
      isFaceRel_cellFill.rot (IsWalkMap.track_step isFaceRel_cellFill e).2), (hrim d).2⟩

/-- The two darts of an edge in a cell make a ladder. -/
theorem isLadder_flip (hs : P.IsCoorientation s) (d : Fin C.size) :
    IsLadder P s d (C.flip d) (P.count d) := by
  refine ⟨le_rfl, (P.count_flip d).ge, by rw [C.flip_flip],
    vertexOf_flip_mem_cellVertices (Setoid.refl' _ _), fun i hi hj _ => ?_⟩
  have e : P.flipPoint ⟨d, ⟨i, hi⟩⟩ = ⟨C.flip d, ⟨P.count (C.flip d) - 1 - i, hj⟩⟩ :=
    Point.ext_val (P.fst_flipPoint _) (by simp only [P.val_flipPoint, P.count_flip])
  exact ⟨Or.inr (Or.inl e.symm), e ▸ hs.flip _⟩

/-- Two glued darts make a ladder. -/
theorem isLadder_glue (hs : P.IsCoorientation s) {d : Fin C.size} (hd : C.kind d = .glued) :
    IsLadder P s d (C.glue d) (P.count d) := by
  refine ⟨le_rfl, (P.count_glue d).ge, ?_, ?_, fun i hi hj _ => ?_⟩
  · have := vertexOf_glue (C := C) (d := C.glue d) ((C.kind_glue d).trans hd)
    rw [C.glue_glue] at this
    exact this.symm
  · rw [vertexOf_glue hd]
    exact vertexOf_flip_mem_cellVertices (Setoid.refl' _ _)
  · have e : P.gluePoint ⟨d, ⟨i, hi⟩⟩ = ⟨C.glue d, ⟨P.count (C.glue d) - 1 - i, hj⟩⟩ :=
      Point.ext_val (P.fst_gluePoint _) (by
        simp only [P.val_gluePoint (p := ⟨d, ⟨i, hi⟩⟩) hd, P.count_glue])
    exact ⟨Or.inr (Or.inr e.symm), e ▸ hs.glue _ hd⟩

section

variable {V : Type*} {F : V → V → V → Prop} {L A K : ℕ} {f : C.Vertex → V}
  {π : C.Vertex → C.Vertex → List V}
  (hIn : P.IsInside s In) (hπ : IsWalkMap C.CellFill F L A f π)
  (hrev : ∀ a b, π b a = (π a b).reverse) (hF : ∀ a b c, F a b c → F c b a)
  (hsq : ∀ p q b, P.SurfaceStep p q →
    IsNear F f π K ((jump P s In p b).map P.nodeVertex ++ [retract P s In (.inl (q, !b))])
      ([retract P s In (.inl (p, b))] ++ (jump P s In q b).map P.nodeVertex))
  (hs : P.IsCoorientation s)
include hIn hπ hrev hF hsq hs

omit hrev hF in
/-- A dart of a cell backwards. -/
theorem IsInside.near_flip (d : Fin C.size) :
    IsNear F f π (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) (rimPath P s In d)
      (rimPath P s In (C.flip d)).reverse :=
  ((isLadder_flip hs d).near_reverse hIn hπ hsq (P.count_flip d) rfl).mono
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ (count_le_card d)) _)

/-- Two darts of one edge have near paths. -/
theorem IsInside.near_linked {d e : Fin C.size}
    (h : Relation.EqvGen (fun x y => C.kind x = .glued ∧ y = C.flip (C.glue x)) d e) :
    IsNear F f π (C.size * (2 * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A)))
      (rimPath P s In d) (rimPath P s In e) := by
  set E := Fintype.card (Point P.count) * (K + 6 * A) + 5 * A
  let R : Fin C.size → Fin C.size → Prop := fun x y =>
    (C.kind x = .glued ∧ y = C.flip (C.glue x)) ∨ (C.kind y = .glued ∧ x = C.flip (C.glue y))
  have hone : ∀ {x}, C.kind x = .glued →
      IsNear F f π (2 * E) (rimPath P s In x) (rimPath P s In (C.flip (C.glue x))) := by
    intro x hx
    have h₁ := ((isLadder_glue hs hx).near_reverse hIn hπ hsq (P.count_glue x)
      (vertexOf_glue hx)).mono (m := E)
      (Nat.add_le_add_right (Nat.mul_le_mul_right _ (count_le_card x)) _)
    have h₂ := (hIn.near_flip hπ hsq hs (C.glue x)).reverse hπ hrev hF
    rw [List.reverse_reverse] at h₂
    exact (h₁.trans h₂).mono (by omega)
  have hstep : ∀ x y, R x y → IsNear F f π (2 * E) (rimPath P s In x) (rimPath P s In y) := by
    rintro x y (⟨hx, rfl⟩ | ⟨hy, rfl⟩)
    · exact hone hx
    · exact (hone hy).symm
  have h' : Relation.EqvGen R d e := Relation.EqvGen.mono (fun _ _ e => Or.inl e) _ _ h
  obtain ⟨l, h₀, h₁, h₂, h₃⟩ := exists_chain_length_le_card (fun _ _ e => Or.symm e) h'
  rw [Fintype.card_fin] at h₃
  have key : ∀ (l : List (Fin C.size)) (x : Fin C.size), l.head? = some x → l.IsChain R →
      ∀ y ∈ l, IsNear F f π (l.length * (2 * E)) (rimPath P s In x) (rimPath P s In y) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      intro x hx hl y hy
      obtain rfl : a = x := by simpa using hx
      rcases List.mem_cons.1 hy with rfl | hy
      · exact (IsNear.refl (head?_rimPath _) (getLast?_rimPath _)).mono (Nat.zero_le _)
      cases l with
      | nil => simp at hy
      | cons a' l =>
        obtain ⟨e₁, e₂⟩ := List.isChain_cons_cons.1 hl
        exact ((hstep _ _ e₁).trans (ih a' rfl e₂ y hy)).mono
          (by simp only [List.length_cons]; simp only [Nat.succ_mul]; omega)
  exact (key l d h₀ h₂ e (List.mem_of_getLast? h₁)).mono (Nat.mul_le_mul_right _ h₃)

/-- **The path of an edge is near every dart of it.** -/
theorem IsInside.near_edgePath (hC : C.IsTriangular) {d : Fin C.size} {a b : C.Vertex}
    (ha : C.vertexOf d = a) (hb : C.vertexOf (C.flip d) = b) :
    IsNear F f π ((2 * C.size + 1) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A))
      (edgePath P s In a b) (rimPath P s In d) := by
  subst ha hb
  have hab : C.CellFill (C.vertexOf d) (C.vertexOf d) (C.vertexOf (C.flip d)) := by
    have := vertexOf_mem_cellVertices (C := C) (Setoid.refl' C.cellSetoid d)
    exact ⟨d, this, this, vertexOf_flip_mem_cellVertices (Setoid.refl' _ _)⟩
  obtain ⟨d₀, ⟨h₁, h₂, e⟩ | ⟨h₁, h₂, e⟩⟩ :=
    edgePath_eq (P := P) (s := s) (In := In) hC hab (hC.loopless d)
  · rw [e]
    exact (hIn.near_linked hπ hrev hF hsq hs (hC.linked d₀ d h₁ h₂)).mono
      (by rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm C.size 2]; omega)
  · rw [e]
    have h₃ := (hIn.near_linked hπ hrev hF hsq hs (hC.linked d₀ (C.flip d) h₁
      (by rw [C.flip_flip]; exact h₂))).reverse hπ hrev hF
    exact (h₃.trans (hIn.near_flip hπ hsq hs d).symm).mono
      (by rw [Nat.add_mul, ← Nat.mul_assoc, Nat.mul_comm C.size 2, Nat.one_mul])

/-- **The paths of edges close up round the faces.** -/
theorem IsInside.near_face (hC : C.IsTriangular) (hne : ∀ p, (P.arc p).1 ≠ p.1) {N : ℕ}
    (hN : Fintype.card (Point P.count) + 2 ≤ N) {a b c : C.Vertex} (habc : C.CellFill a b c) :
    IsNear F f π ((2 * C.size + 3) * (3 * N * (K + 6 * A) + 24 * A) +
        (4 * (N * N) + 8) * A)
      (edgePath P s In a b ++ edgePath P s In b c) (edgePath P s In a c) := by
  have hG := isFaceRel_cellFill (C := C)
  have hab := hG.dup habc
  have hbc := hG.dup (hG.rot (hG.swap habc))
  obtain ⟨ab₀, ab₁⟩ := ends_edgePath (P := P) (s := s) (In := In) a b
  obtain ⟨bc₀, bc₁⟩ := ends_edgePath (P := P) (s := s) (In := In) b c
  by_cases h₁ : a = b
  · subst h₁
    rw [show edgePath P s In a a = [retract P s In (.inr a)] by rw [edgePath, if_pos rfl]]
    obtain ⟨t, ht⟩ := exists_eq_cons bc₀
    have := IsNear.join (F := F) hπ (l := [retract P s In (.inr a)]) rfl
      (l' := edgePath P s In a c) bc₀ rfl
    rw [ht] at this ⊢
    exact this.mono (Nat.zero_le _)
  by_cases h₂ : b = c
  · subst h₂
    rw [show edgePath P s In b b = [retract P s In (.inr b)] by rw [edgePath, if_pos rfl]]
    have := IsNear.join (F := F) hπ ab₁ (l' := [retract P s In (.inr b)]) rfl ab₀
    rw [List.tail_cons, List.append_nil] at this
    exact this.mono (Nat.zero_le _)
  by_cases h₃ : a = c
  · subst h₃
    rw [show edgePath P s In a a = [retract P s In (.inr a)] by rw [edgePath, if_pos rfl],
      edgePath_swap a b]
    obtain ⟨hchain, hlen⟩ := hIn.edgePath_isTrack hC hab
    refine (IsNear.backtrack (F := F) hπ hG hchain ab₀).mono ?_
    have hN' : (Fintype.card (Point P.count) + 2) ^ 2 ≤ N * N := by nlinarith
    calc 2 * (edgePath P s In a b).length * A ≤ (4 * (N * N) + 8) * A :=
          Nat.mul_le_mul_right A (by omega)
      _ ≤ _ := Nat.le_add_left _ _
  obtain ⟨cut, hcut, harc⟩ := exists_eq_triangleArc hC.next_next_next hC.next_ne
    ⟨P.arc_arc, P.sameRegion_arc, P.between_arc, hne⟩
  set E := (2 * C.size + 1) * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) with hE
  set T := 3 * N * (K + 6 * A) + 24 * A + (4 * (N * N) + 8) * A with hT
  have htri : ∀ d, IsNear F f π (3 * E + T)
      (edgePath P s In (C.vertexOf d) (C.vertexOf (C.next d)) ++
        edgePath P s In (C.vertexOf (C.next d)) (C.vertexOf (C.next (C.next d))))
      (edgePath P s In (C.vertexOf d) (C.vertexOf (C.next (C.next d)))) := by
    intro d
    have e₀ := hIn.near_edgePath hπ hrev hF hsq hs hC (d := d) rfl (vertexOf_next d).symm
    have e₁ := hIn.near_edgePath hπ hrev hF hsq hs hC (d := C.next d) rfl
      (vertexOf_next _).symm
    have e₂ := (hIn.near_edgePath hπ hrev hF hsq hs hC (d := C.next (C.next d)) rfl
      (show C.vertexOf (C.flip (C.next (C.next d))) = C.vertexOf d by
        rw [← vertexOf_next, hC.next_next_next])).reverse hπ hrev hF
    rw [← edgePath_swap] at e₂
    have htri := hIn.near_triangle hπ hrev hF hsq hC.next_next_next hcut harc hs d
    refine (((e₀.append hπ e₁).trans htri).trans e₂.symm).mono ?_
    have hc := count_le_card (P := P) d
    have hc₁ := count_le_card (P := P) (C.next d)
    have hc₂ := count_le_card (P := P) (C.next (C.next d))
    have k₁ := Nat.mul_le_mul_right (K + 6 * A)
      (show P.count d + P.count (C.next d) + P.count (C.next (C.next d)) ≤ 3 * N by omega)
    have k₂ := Nat.mul_le_mul_right A (show 4 * ((Fintype.card (Point P.count) + 2) *
      P.count (C.next d) + 2) ≤ 4 * (N * N) + 8 by
        have := Nat.mul_le_mul hN (hc₁.trans (by omega : _ ≤ N))
        omega)
    simp only [E, T]
    omega
  have hbound : 3 * E + T ≤ (2 * C.size + 3) * (3 * N * (K + 6 * A) + 24 * A) +
      (4 * (N * N) + 8) * A := by
    have k₁ : 3 * (Fintype.card (Point P.count) * (K + 6 * A) + 5 * A) ≤
        3 * N * (K + 6 * A) + 24 * A := by
      have := Nat.mul_le_mul_right (K + 6 * A)
        (show 3 * Fintype.card (Point P.count) ≤ 3 * N by omega)
      rw [Nat.mul_assoc] at this
      omega
    have k₂ := Nat.mul_le_mul_left (2 * C.size + 1) k₁
    have : 3 * E ≤ (2 * C.size + 1) * (3 * N * (K + 6 * A) + 24 * A) :=
      le_trans (by rw [hE, Nat.mul_left_comm]) k₂
    rw [show 2 * C.size + 3 = (2 * C.size + 1) + 2 from rfl, Nat.add_mul (2 * C.size + 1) 2]
    omega
  obtain ⟨d, hb, ⟨ha, hc⟩ | ⟨hc, ha⟩⟩ := hC.exists_region a b c habc h₁ h₂ h₃
  · subst ha hb hc
    exact (htri d).mono hbound
  · subst ha hb hc
    have := (htri d).reverse hπ hrev hF
    rw [List.reverse_append, ← edgePath_swap, ← edgePath_swap, ← edgePath_swap] at this
    exact this.mono hbound

end

end NormalSurfaces.Knottedness.PatternedComplex.Pattern
