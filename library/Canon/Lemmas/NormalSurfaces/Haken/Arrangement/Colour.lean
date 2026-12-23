/-
Colours of the cells between the sheets from parities on the patches.
-/
import Canon.Lemmas.NormalSurfaces.Cocycle.Cover
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Cells
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Lines

/-!
# Colours from even parities

A parity on the patches that is even round every crossing curve gives a parity to every edge of a
tetrahedron, the sum along its points, and these form an edge cocycle.  When edge cocycles modulo
two are exact, a potential at the vertices, continued along the stacks, colours the cells so that
crossing a region changes the colour by the parity of the region.

## Main definitions

* `NormalSurfaces.Haken.Naming.IsEvenParity`: a parity on patches, even at twins.
* `NormalSurfaces.Haken.Naming.columnParity`, `Naming.edgeSum`: the parity in a column, its sum
  along the points.

## Main results

* `NormalSurfaces.Haken.Naming.isEvenAtCurves_columnParity`: a column is even at its curves.
* `NormalSurfaces.Haken.Naming.exists_cellColour`: the colour of the cells.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x : τ × Fin 10 → ℕ}

/-- A column is that in the one or that in the other face at its edge. -/
theorem Column.eq_or_eq_side {C C' : Column τ} (h : C'.edge = C.edge) :
    C' = C ∨ C' = C.side := by
  by_cases hf : C'.face = C.face
  · exact Or.inl (Column.ext h hf)
  · exact Or.inr (Column.ext h (eq_fourthCorner _ _ _ _ C.face_ne_fst C.face_ne_snd C.edge.2 hf
      (h ▸ C'.face_ne_fst) (h ▸ C'.face_ne_snd)))

/-- The strips between two numbers depend only on these strips. -/
theorem stripsBetween_congr {W W' : ℕ → ℕ → ZMod 2} {T T' g a b : ℕ} (ha : a ≤ T) (hb : b ≤ T)
    (ha' : a ≤ T') (hb' : b ≤ T')
    (h : ∀ c, ¬ (c < a ↔ c < b) → stripParity W g c = stripParity W' g c) :
    stripsBetween W T g a b = stripsBetween W' T' g a b := by
  have key : ∀ (W : ℕ → ℕ → ZMod 2) (T : ℕ), a ≤ T → b ≤ T → stripsBetween W T g a b =
      ∑ c ∈ Finset.range (max a b), if (c < a ↔ c < b) then 0 else stripParity W g c :=
    fun W T ha hb => (Finset.sum_subset (Finset.range_mono (max_le ha hb)) fun c _ hc => by
      rw [Finset.mem_range, not_lt] at hc
      exact if_pos (by omega)).symm
  rw [key W T ha hb, key W' T' ha' hb']
  refine Finset.sum_congr rfl fun c _ => ?_
  by_cases hc : c < a ↔ c < b
  · rw [if_pos hc, if_pos hc]
  · rw [if_neg hc, if_neg hc, h c hc]

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- A parity that is constant on patches and even at the two traces of a curve. -/
structure IsEvenParity (U : CellFlag x × ℕ → ZMod 2) : Prop where
  /-- A patch has one parity. -/
  patch : ∀ p q, N.patchSetoid p q → U p = U q
  /-- Round a curve the parities are even. -/
  twin : ∀ φ h, N.IsTrace φ h → U (φ, h) + U (φ, h + 1) + U (N.twin (φ, h)) +
    U ((N.twin (φ, h)).1, (N.twin (φ, h)).2 + 1) = 0

/-- The parity of the region `h` on the sheet `k` of a column. -/
def columnParity (U : CellFlag x × ℕ → ZMod 2) (C : Column τ) (k h : ℕ) : ZMod 2 :=
  if hk : k < edgeCount x C.edge then U (N.columnRegion C k hk h) else 0

variable {U : CellFlag x × ℕ → ZMod 2} (C : Column τ)

/-- The names of a column read from the other end. -/
theorem columnNames_reverse (s : Fin 3) {i : ℕ} (hi : i < edgeCount x C.edge) :
    N.columnNames C.reverse s i = reverseStack (N.columnNames C s) (edgeCount x C.edge) i :=
  edgeStack_reverse _ C.edge C.face C.face_ne_fst C.face_ne_snd hi

/-- The count of a gap read from the other end. -/
theorem count_columnNames_reverse (s : Fin 3) {i : ℕ} (hi : i ≤ edgeCount x C.edge) :
    Nat.count (fun j => N.columnNames C.reverse s j = true) i +
      Nat.count (fun j => N.columnNames C s j = true) (edgeCount x C.edge - i) =
      N.columnTotal C := by
  rw [count_congr fun j hj => N.columnNames_reverse C s (lt_of_lt_of_le hj hi),
    count_reverseStack hi, N.count_columnNames]

/-- No count of a gap exceeds the total. -/
theorem count_columnNames_le (s : Fin 3) {i : ℕ} (hi : i ≤ edgeCount x C.edge) :
    Nat.count (fun j => N.columnNames C s j = true) i ≤ N.columnTotal C :=
  N.count_columnNames C s ▸ Nat.count_monotone _ hi

/-- The parity read from the other end. -/
theorem columnParity_reverse (U : CellFlag x × ℕ → ZMod 2) {k h : ℕ}
    (hk : k < edgeCount x C.edge) (hh : h ≤ 2 * N.columnTotal C) :
    N.columnParity U C.reverse (oppositeIndex (edgeCount x C.edge) k)
      (2 * N.columnTotal C - h) = N.columnParity U C k h := by
  have hk' : oppositeIndex (edgeCount x C.edge) k < edgeCount x C.reverse.edge :=
    (edgeCount_reverse x C.edge).symm ▸ (oppositeIndex_lt hk).1
  rw [columnParity, dif_pos hk', columnParity, dif_pos hk, N.columnRegion_reverse C hk hk' hh]

/-- **A column is even at its curves.** -/
theorem isEvenAtCurves_columnParity (hU : N.IsEvenParity U) :
    IsEvenAtCurves (N.columnParity U C) (N.columnNames C) (edgeCount x C.edge) := by
  -- the curve lies above a sheet counted from the first end
  have key : ∀ (C : Column τ) (s t : Fin 3) (k c : ℕ),
      k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 → k + 1 < edgeCount x C.edge →
      Crosses (N.columnNames C s) (N.columnNames C t) (k + 1) c →
        N.columnParity U C k (2 * c) + N.columnParity U C k (2 * c + 1) +
          N.columnParity U C (k + 1) (2 * c + 1) + N.columnParity U C (k + 1) (2 * c + 2) = 0 := by
    intro C s t k c hα hk hc
    let φ : CellFlag x :=
      ⟨C.edge.1.1, C.face, C.edge.1.2.1, C.edge.1.2.2, k, C.face_ne_fst, C.face_ne_snd,
        C.edge.2, hα⟩
    have htr : N.IsTrace φ (2 * c) :=
      (N.isTrace_iff φ (2 * c)).2 ⟨s, t, crosses_iff_two_mul_lt.1 hc⟩
    have hcT : c < N.columnTotal C := by
      have hs := N.count_columnNames_le C s hk.le
      have ht := N.count_columnNames_le C t hk.le
      unfold Crosses at hc
      omega
    have hk₀ : k < edgeCount x C.edge := by omega
    have e₀ : ∀ h, N.columnParity U C k h = U (φ, h) := fun h => by
      rw [columnParity, dif_pos hk₀]
      exact congrArg U (Prod.ext (flagAt_of_lt C.edge C.face _ _ k hk₀ hα) (if_pos hα))
    have e₁ : ∀ h, N.columnParity U C (k + 1) h = U (upperFlag φ hk,
        if k + 1 < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then h
        else 2 * N.columnTotal C - h) := fun h => by
      rw [columnParity, dif_pos hk]
      rfl
    have h0 := hU.twin φ (2 * c) htr
    rw [N.twin_even htr] at h0
    rw [e₀, e₀, e₁, e₁]
    refine Eq.trans ?_ h0
    show _ = _ + _ + U (upperFlag φ hk,
        if k + 1 < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then 2 * c + 1
        else 2 * (N.columnTotal C - c - 1)) +
      U (upperFlag φ hk, (if k + 1 < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 then 2 * c + 1
        else 2 * (N.columnTotal C - c - 1)) + 1)
    by_cases h : k + 1 < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
    · simp only [if_pos h]
    · simp only [if_neg h]
      rw [show 2 * (N.columnTotal C - c - 1) + 1 = 2 * N.columnTotal C - (2 * c + 1) by omega,
        show 2 * (N.columnTotal C - c - 1) = 2 * N.columnTotal C - (2 * c + 2) by omega]
      abel
  intro s t k c hk hc
  by_cases hα : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1
  · exact key C s t k c hα hk hc
  have hn : edgeCount x C.reverse.edge = edgeCount x C.edge := edgeCount_reverse x C.edge
  have hsum := edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd
  have hbs := N.count_columnNames_le C s hk.le
  have hbt := N.count_columnNames_le C t hk.le
  have hcs := N.count_columnNames_reverse C s (i := edgeCount x C.edge - (k + 1)) (Nat.sub_le _ _)
  have hct := N.count_columnNames_reverse C t (i := edgeCount x C.edge - (k + 1)) (Nat.sub_le _ _)
  rw [show edgeCount x C.edge - (edgeCount x C.edge - (k + 1)) = k + 1 by omega] at hcs hct
  unfold Crosses at hc
  have hcT : c < N.columnTotal C := by omega
  set n := edgeCount x C.edge with hn'
  set T := N.columnTotal C with hT
  have h := key C.reverse s t (n - 2 - k) (T - 1 - c)
    (show n - 2 - k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.2 by omega) (by omega) (by
      rw [Crosses, show n - 2 - k + 1 = n - (k + 1) by omega]
      omega)
  have e₁ : oppositeIndex n (k + 1) = n - 2 - k := by unfold oppositeIndex; omega
  have e₂ : oppositeIndex n k = n - 2 - k + 1 := by unfold oppositeIndex; omega
  have r₁ := N.columnParity_reverse C U (k := k + 1) (h := 2 * c + 2) hk (by omega)
  have r₂ := N.columnParity_reverse C U (k := k + 1) (h := 2 * c + 1) hk (by omega)
  have r₃ := N.columnParity_reverse C U (k := k) (h := 2 * c + 1) (by omega) (by omega)
  have r₄ := N.columnParity_reverse C U (k := k) (h := 2 * c) (by omega) (by omega)
  rw [← hn', ← hT, e₁] at r₁ r₂
  rw [← hn', ← hT, e₂] at r₃ r₄
  rw [show 2 * T - (2 * c + 2) = 2 * (T - 1 - c) by omega] at r₁
  rw [show 2 * T - (2 * c + 1) = 2 * (T - 1 - c) + 1 by omega] at r₂ r₃
  rw [show 2 * T - 2 * c = 2 * (T - 1 - c) + 2 by omega] at r₄
  rw [r₁, r₂, r₃, r₄] at h
  rw [← h]
  abel

/-- The sum of the parities of the points of a column. -/
def edgeSum (U : CellFlag x × ℕ → ZMod 2) (C : Column τ) : ZMod 2 :=
  pathParity (N.columnParity U C) (N.columnNames C 2) (edgeCount x C.edge)

/-- The sum of the parities of the arcs at the corner of a column. -/
def cornerSum (U : CellFlag x × ℕ → ZMod 2) (C : Column τ) : ZMod 2 :=
  pathParity (N.columnParity U C) (N.columnNames C 1)
    (arcSum x (C.edge.1.1, C.face) C.edge.1.2.1)

/-- The parity of a region is the same in the other face at the edge. -/
theorem columnParity_side (hU : N.IsEvenParity U) {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hs : N.ColumnSurrounds C 0 2 k h) :
    N.columnParity U C.side k h = N.columnParity U C k h := by
  rw [columnParity, dif_pos (show k < edgeCount x C.side.edge from hk), columnParity, dif_pos hk]
  exact (hU.patch _ _ (N.columnRegion_side hk hs)).symm

/-- The parity of a region is the same in the tetrahedron on the other side. -/
theorem columnParity_sheet (hU : N.IsEvenParity U) {k h : ℕ} (hk : k < edgeCount x C.edge)
    (hs : N.ColumnSurrounds C 1 2 k h) :
    N.columnParity U (C.sheet g) k h = N.columnParity U C k h := by
  have hk' : k < edgeCount x (C.sheet g).edge := (edgeCount_sheet hx C).symm ▸ hk
  rw [columnParity, dif_pos hk', columnParity, dif_pos hk]
  exact (hU.patch _ _ (N.columnRegion_sheet hk hk' hs)).symm

/-- The parity of a region is the same at the other end of an arc. -/
theorem columnParity_otherEnd (hU : N.IsEvenParity U) {k h : ℕ}
    (hk : k < arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) (hs : N.ColumnSurrounds C 0 1 k h) :
    N.columnParity U C.otherEnd k h = N.columnParity U C k h := by
  have hk' : k < edgeCount x C.edge := by
    rw [edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd]
    omega
  rw [columnParity, dif_pos (lt_edgeCount_otherEnd hk), columnParity, dif_pos hk']
  exact (hU.patch _ _ (N.columnRegion_otherEnd hk hk' hs)).symm

/-- The sum along the points is the same in the other face at the edge. -/
theorem pathParity_side (hU : N.IsEvenParity U) {i : ℕ} (hi : i ≤ edgeCount x C.edge) :
    pathParity (N.columnParity U C.side) (N.columnNames C.side 2) i =
      pathParity (N.columnParity U C) (N.columnNames C 2) i := by
  rw [(N.columnNames_side C).2]
  refine Finset.sum_congr rfl fun k hk => N.columnParity_side C hU ?_ ?_
  · exact lt_of_lt_of_le (Finset.mem_range.1 hk) hi
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- The sum along the points is the same in the tetrahedron on the other side. -/
theorem pathParity_sheet (hU : N.IsEvenParity U) {i : ℕ} (hi : i ≤ edgeCount x C.edge) :
    pathParity (N.columnParity U (C.sheet g)) (N.columnNames (C.sheet g) 2) i =
      pathParity (N.columnParity U C) (N.columnNames C 2) i := by
  rw [(N.columnNames_sheet C).2]
  refine Finset.sum_congr rfl fun k hk => N.columnParity_sheet C hU ?_ ?_
  · exact lt_of_lt_of_le (Finset.mem_range.1 hk) hi
  · exact ⟨min_le_right _ _, le_max_right _ _⟩

/-- The sum along the arcs is the same at the other end of the arcs. -/
theorem pathParity_otherEnd (hU : N.IsEvenParity U) {i : ℕ}
    (hi : i ≤ arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) :
    pathParity (N.columnParity U C.otherEnd) (N.columnNames C.otherEnd 1) i =
      pathParity (N.columnParity U C) (N.columnNames C 1) i := by
  refine Finset.sum_congr rfl fun k hk => ?_
  have hk' := lt_of_lt_of_le (Finset.mem_range.1 hk) hi
  rw [stackHeight_congr (u := N.columnNames C.otherEnd 1) (v := N.columnNames C 1) fun j hj =>
    (N.columnNames_otherEnd C (lt_of_le_of_lt hj hk')).2]
  exact N.columnParity_otherEnd C hU hk' ⟨min_le_right _ _, le_max_right _ _⟩

/-- The sum along a stack is read from both ends. -/
theorem pathParity_reverse (U : CellFlag x × ℕ → ZMod 2) (s : Fin 3) {i : ℕ}
    (hi : i ≤ edgeCount x C.edge) :
    pathParity (N.columnParity U C.reverse) (N.columnNames C.reverse s) i +
        pathParity (N.columnParity U C) (N.columnNames C s) (edgeCount x C.edge - i) =
      pathParity (N.columnParity U C) (N.columnNames C s) (edgeCount x C.edge) := by
  set n := edgeCount x C.edge with hn
  have hterm : ∀ k, k < n → N.columnParity U C.reverse k
      (stackHeight (N.columnNames C.reverse s) k) =
      N.columnParity U C (n - 1 - k) (stackHeight (N.columnNames C s) (n - 1 - k)) := by
    intro k hk
    rw [stackHeight_congr (u := N.columnNames C.reverse s)
      (v := reverseStack (N.columnNames C s) n) fun j hj =>
        N.columnNames_reverse C s (lt_of_le_of_lt hj hk)]
    have hrev := stackHeight_reverseStack (u := N.columnNames C s) hk
    rw [N.count_columnNames] at hrev
    have hb := N.stackHeight_le C s (k := n - 1 - k) (by omega)
    have h := N.columnParity_reverse C U (k := n - 1 - k) (by omega) hb
    rw [← hn, show oppositeIndex n (n - 1 - k) = k by unfold oppositeIndex; omega] at h
    rw [← h]
    congr 1
    omega
  induction i with
  | zero => simp [pathParity]
  | succ i ih =>
    rw [pathParity, Finset.sum_range_succ, ← pathParity, hterm i (by omega)]
    rw [← ih (by omega), show n - i = n - (i + 1) + 1 by omega]
    rw [show n - 1 - i = n - (i + 1) by omega]
    conv_rhs =>
      arg 2
      rw [pathParity, Finset.sum_range_succ, ← pathParity]
    abel

/-- An edge has one sum from both ends. -/
theorem edgeSum_reverse : N.edgeSum U C.reverse = N.edgeSum U C := by
  have h := N.pathParity_reverse C U 2 (le_refl (edgeCount x C.edge))
  rw [Nat.sub_self] at h
  unfold edgeSum
  rw [← h, show edgeCount x C.reverse.edge = edgeCount x C.edge from edgeCount_reverse x C.edge]
  simp [pathParity]

/-- An edge has one sum in both of its faces. -/
theorem edgeSum_congr (hU : N.IsEvenParity U) {C C' : Column τ} (h : C'.edge = C.edge) :
    N.edgeSum U C' = N.edgeSum U C := by
  rcases Column.eq_or_eq_side h with rfl | rfl
  · rfl
  · exact N.pathParity_side C hU le_rfl

/-- An edge has the arcs at its two corners. -/
theorem edgeSum_eq (hU : N.IsEvenParity U) :
    N.edgeSum U C = N.cornerSum U C + N.cornerSum U C.reverse := by
  have hn := edgeCount_eq x C.edge C.face_ne_fst C.face_ne_snd
  have h := pathParity_add (N.isEvenAtCurves_columnParity C hU) (N.count_columnNames C) 2 1
    (le_refl (edgeCount x C.edge))
  have hz : stripsBetween (N.columnParity U C) (N.columnTotal C) (edgeCount x C.edge)
      (Nat.count (fun i => N.columnNames C 2 i = true) (edgeCount x C.edge))
      (Nat.count (fun i => N.columnNames C 1 i = true) (edgeCount x C.edge)) = 0 := by
    simp [stripsBetween, N.count_columnNames]
  rw [hz] at h
  have h₂ := N.pathParity_reverse C U 1 (i := arcSum x (C.edge.1.1, C.face) C.edge.1.2.2)
    (by omega)
  rw [show edgeCount x C.edge - arcSum x (C.edge.1.1, C.face) C.edge.1.2.2 =
    arcSum x (C.edge.1.1, C.face) C.edge.1.2.1 by omega] at h₂
  unfold edgeSum cornerSum
  rw [CharTwo.add_eq_zero.1 h, ← h₂, add_comm]
  rfl

/-- A corner has one sum at both of its edges. -/
theorem cornerSum_otherEnd (hU : N.IsEvenParity U) :
    N.cornerSum U C.otherEnd = N.cornerSum U C :=
  N.pathParity_otherEnd C hU le_rfl

/-- **The parities on the edges form a cocycle.** -/
theorem exists_isEdgeCocycle (hU : N.IsEvenParity U) :
    ∃ c : τ → Fin 4 → Fin 4 → ZMod 2, IsEdgeCocycle g c ∧
      ∀ C : Column τ, c C.edge.1.1 C.edge.1.2.1 C.edge.1.2.2 = N.edgeSum U C := by
  let col : ∀ (t : τ) (i j : Fin 4), i ≠ j → Column τ := fun t i j h =>
    ⟨⟨(t, i, j), h⟩, thirdCorner i j, (thirdCorner_ne i j).1, (thirdCorner_ne i j).2⟩
  let c : τ → Fin 4 → Fin 4 → ZMod 2 := fun t i j =>
    if h : i = j then 0 else N.edgeSum U (col t i j h)
  have hc : ∀ C : Column τ, c C.edge.1.1 C.edge.1.2.1 C.edge.1.2.2 = N.edgeSum U C := fun C => by
    simp only [c]
    rw [dif_neg C.edge.2]
    exact N.edgeSum_congr hU rfl
  refine ⟨c, ⟨?_, ?_⟩, hc⟩
  · intro t i j l
    have hsymm : ∀ i j, c t i j = c t j i := fun i j => by
      by_cases h : i = j
      · rw [h]
      · simp only [c]
        rw [dif_neg h, dif_neg (Ne.symm h), ← N.edgeSum_reverse (col t i j h)]
        exact N.edgeSum_congr hU rfl
    by_cases hij : i = j
    · subst hij
      simp [c]
    by_cases hjl : j = l
    · subst hjl
      simp [c]
    by_cases hil : i = l
    · subst hil
      rw [hsymm j i, CharTwo.add_self_eq_zero]
      simp [c]
    obtain ⟨d, hdi, hdj, hdl⟩ := (by decide : ∀ i j l : Fin 4, ∃ d, d ≠ i ∧ d ≠ j ∧ d ≠ l) i j l
    let Cij : Column τ := ⟨⟨(t, i, j), hij⟩, d, hdi, hdj⟩
    let Cjl : Column τ := ⟨⟨(t, j, l), hjl⟩, d, hdj, hdl⟩
    let Cil : Column τ := ⟨⟨(t, i, l), hil⟩, d, hdi, hdl⟩
    have o₁ : Cij.otherEnd = Cil := by
      refine Column.ext (Subtype.ext ?_) rfl
      exact congrArg (fun e => (t, i, e))
        (eq_fourthCorner d i j l hdi hdj hij hdl.symm (Ne.symm hil) (Ne.symm hjl)).symm
    have o₂ : Cij.reverse.otherEnd = Cjl := by
      refine Column.ext (Subtype.ext ?_) rfl
      exact congrArg (fun e => (t, j, e))
        (eq_fourthCorner d j i l hdj hdi (Ne.symm hij) hdl.symm (Ne.symm hjl) (Ne.symm hil)).symm
    have o₃ : Cil.reverse.otherEnd = Cjl.reverse := by
      refine Column.ext (Subtype.ext ?_) rfl
      exact congrArg (fun e => (t, l, e))
        (eq_fourthCorner d l i j hdl hdi (Ne.symm hil) hdj.symm hjl (Ne.symm hij)).symm
    have e₁ := N.cornerSum_otherEnd Cij hU
    have e₂ := N.cornerSum_otherEnd Cij.reverse hU
    have e₃ := N.cornerSum_otherEnd Cil.reverse hU
    rw [o₁] at e₁
    rw [o₂] at e₂
    rw [o₃] at e₃
    rw [hc Cij, hc Cjl, hc Cil, N.edgeSum_eq Cij hU, N.edgeSum_eq Cjl hU, N.edgeSum_eq Cil hU,
      e₁, e₂, e₃]
    generalize N.cornerSum U Cij = p
    generalize N.cornerSum U Cij.reverse = q
    generalize N.cornerSum U Cil.reverse = r
    exact (by decide : ∀ p q r : ZMod 2, p + q + (q + r) = p + r) p q r
  · intro f i j hi hj
    by_cases hij : i = j
    · subst hij
      simp [c]
    let C : Column τ := ⟨⟨(f.1, i, j), hij⟩, f.2, Ne.symm hi, Ne.symm hj⟩
    refine (hc (C.sheet g)).trans (Eq.trans ?_ (hc C).symm)
    unfold edgeSum
    rw [edgeCount_sheet hx C]
    exact N.pathParity_sheet C hU le_rfl

variable {N} in
/-- Strips between the count of a name and a number between two counts cross two names. -/
theorem GapSurrounds.exists_crosses {C : Column τ} {a b : Fin 3} {i v : ℕ}
    (h : N.GapSurrounds C a b i v)
    (s : Fin 3) {c : ℕ}
    (hc : ¬ (c < Nat.count (fun j => N.columnNames C s j = true) i ↔ c < v)) :
    ∃ t, (t = a ∨ t = b) ∧ Crosses (N.columnNames C s) (N.columnNames C t) i c := by
  obtain ⟨-, h₁, h₂⟩ := h
  by_cases ha : c < Nat.count (fun j => N.columnNames C s j = true) i ↔
      c < Nat.count (fun j => N.columnNames C a j = true) i
  · exact ⟨b, Or.inr rfl, fun hb => by omega⟩
  · exact ⟨a, Or.inl rfl, ha⟩

/-- The two regions of a strip below its gap lie between the names that cross there. -/
theorem columnSurrounds_of_crosses {a b : Fin 3} {k c : ℕ}
    (h : Crosses (N.columnNames C a) (N.columnNames C b) (k + 1) c) :
    N.ColumnSurrounds C a b k (2 * c) ∧ N.ColumnSurrounds C a b k (2 * c + 1) := by
  rw [crosses_iff_two_mul_lt] at h
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩ <;> omega

/-- No curve crosses below the first sheet. -/
theorem crosses_pos {a b : Fin 3} {i c : ℕ}
    (h : Crosses (N.columnNames C a) (N.columnNames C b) i c) : ∃ k, i = k + 1 :=
  Nat.exists_eq_succ_of_ne_zero fun hi => not_crosses_of_count_eq (by simp [hi]) c h

/-- The colour of a node from values `u` at the vertices. -/
def nodeColour (U : CellFlag x × ℕ → ZMod 2) (u : τ → Fin 4 → ZMod 2)
    (p : Column τ × ℕ × ℕ) : ZMod 2 :=
  u p.1.edge.1.1 p.1.edge.1.2.1 +
    gapParity (N.columnParity U p.1) (N.columnTotal p.1) (N.columnNames p.1 2) p.2.1 p.2.2

/-- The colour of a cell is the same in the other face at the edge. -/
theorem gapParity_side (hU : N.IsEvenParity U) {i v : ℕ} (hg : N.GapSurrounds C 0 2 i v) :
    gapParity (N.columnParity U C.side) (N.columnTotal C.side) (N.columnNames C.side 2) i v =
      gapParity (N.columnParity U C) (N.columnTotal C) (N.columnNames C 2) i v := by
  rw [gapParity, gapParity, N.pathParity_side C hU hg.1, N.columnTotal_side,
    (N.columnNames_side C).2]
  refine congrArg (_ + ·) ?_
  have hv : v ≤ N.columnTotal C := hg.2.2.trans
    (max_le (N.count_columnNames_le C 0 hg.1) (N.count_columnNames_le C 2 hg.1))
  refine stripsBetween_congr (N.count_columnNames_le C 2 hg.1) hv
    (N.count_columnNames_le C 2 hg.1) hv fun c hc => ?_
  obtain ⟨t, ht, hcr⟩ := hg.exists_crosses 2 hc
  have hcr' : Crosses (N.columnNames C 0) (N.columnNames C 2) i c := by
    rcases ht with rfl | rfl
    · exact fun h => hcr h.symm
    · exact absurd Iff.rfl hcr
  obtain ⟨k, rfl⟩ := N.crosses_pos C hcr'
  have hk : k < edgeCount x C.edge := hg.1
  obtain ⟨s₁, s₂⟩ := N.columnSurrounds_of_crosses C hcr'
  rw [stripParity, stripParity, Nat.add_sub_cancel, N.columnParity_side C hU hk s₁,
    N.columnParity_side C hU hk s₂]

/-- The colour of a cell is the same in the tetrahedron on the other side. -/
theorem gapParity_sheet (hU : N.IsEvenParity U) {i v : ℕ} (hg : N.GapSurrounds C 1 2 i v) :
    gapParity (N.columnParity U (C.sheet g)) (N.columnTotal (C.sheet g))
        (N.columnNames (C.sheet g) 2) i v =
      gapParity (N.columnParity U C) (N.columnTotal C) (N.columnNames C 2) i v := by
  rw [gapParity, gapParity, N.pathParity_sheet C hU hg.1, N.columnTotal_sheet,
    (N.columnNames_sheet C).2]
  refine congrArg (_ + ·) ?_
  have hv : v ≤ N.columnTotal C := hg.2.2.trans
    (max_le (N.count_columnNames_le C 1 hg.1) (N.count_columnNames_le C 2 hg.1))
  refine stripsBetween_congr (N.count_columnNames_le C 2 hg.1) hv
    (N.count_columnNames_le C 2 hg.1) hv fun c hc => ?_
  obtain ⟨t, ht, hcr⟩ := hg.exists_crosses 2 hc
  have hcr' : Crosses (N.columnNames C 1) (N.columnNames C 2) i c := by
    rcases ht with rfl | rfl
    · exact fun h => hcr h.symm
    · exact absurd Iff.rfl hcr
  obtain ⟨k, rfl⟩ := N.crosses_pos C hcr'
  have hk : k < edgeCount x C.edge := hg.1
  obtain ⟨s₁, s₂⟩ := N.columnSurrounds_of_crosses C hcr'
  rw [stripParity, stripParity, Nat.add_sub_cancel, N.columnParity_sheet C hU hk s₁,
    N.columnParity_sheet C hU hk s₂]

/-- The colour of a cell is the same at the other end of the arcs. -/
theorem gapParity_otherEnd (hU : N.IsEvenParity U) {i v : ℕ}
    (hi : i ≤ arcSum x (C.edge.1.1, C.face) C.edge.1.2.1) (hg : N.GapSurrounds C 0 1 i v) :
    gapParity (N.columnParity U C.otherEnd) (N.columnTotal C.otherEnd)
        (N.columnNames C.otherEnd 2) i v =
      gapParity (N.columnParity U C) (N.columnTotal C) (N.columnNames C 2) i v := by
  have hi' : i ≤ edgeCount x C.otherEnd.edge := by
    rw [edgeCount_eq x C.otherEnd.edge C.otherEnd.face_ne_fst C.otherEnd.face_ne_snd]
    exact hi.trans (Nat.le_add_right _ _)
  have hcount : ∀ s : Fin 3, s = 0 ∨ s = 1 →
      Nat.count (fun j => N.columnNames C.otherEnd s j = true) i =
        Nat.count (fun j => N.columnNames C s j = true) i := fun s hs => count_congr fun j hj => by
    have h := N.columnNames_otherEnd C (lt_of_lt_of_le hj hi)
    rcases hs with rfl | rfl
    exacts [h.1, h.2]
  rw [gapParity_eq (N.isEvenAtCurves_columnParity _ hU) (N.count_columnNames _) 2 1 hi' v,
    gapParity_eq (N.isEvenAtCurves_columnParity _ hU) (N.count_columnNames _) 2 1 hg.1 v,
    gapParity, gapParity, N.pathParity_otherEnd C hU hi, hcount 1 (Or.inr rfl)]
  refine congrArg (_ + ·) ?_
  have hv : v ≤ N.columnTotal C := hg.2.2.trans
    (max_le (N.count_columnNames_le C 0 hg.1) (N.count_columnNames_le C 1 hg.1))
  have hv' : v ≤ N.columnTotal C.otherEnd := hg.2.2.trans
    (max_le (hcount 0 (Or.inl rfl) ▸ N.count_columnNames_le C.otherEnd 0 hi')
      (hcount 1 (Or.inr rfl) ▸ N.count_columnNames_le C.otherEnd 1 hi'))
  refine stripsBetween_congr (hcount 1 (Or.inr rfl) ▸ N.count_columnNames_le C.otherEnd 1 hi')
    hv' (N.count_columnNames_le C 1 hg.1) hv fun c hc => ?_
  obtain ⟨t, ht, hcr⟩ := hg.exists_crosses 1 hc
  have hcr' : Crosses (N.columnNames C 0) (N.columnNames C 1) i c := by
    rcases ht with rfl | rfl
    · exact fun h => hcr h.symm
    · exact absurd Iff.rfl hcr
  obtain ⟨k, rfl⟩ := N.crosses_pos C hcr'
  obtain ⟨s₁, s₂⟩ := N.columnSurrounds_of_crosses C hcr'
  rw [stripParity, stripParity, Nat.add_sub_cancel, N.columnParity_otherEnd C hU hi s₁,
    N.columnParity_otherEnd C hU hi s₂]

/-- **The colour read from the other end differs by the parity of the edge.** -/
theorem gapParity_reverse (hU : N.IsEvenParity U) {a b : Fin 3} {i v : ℕ}
    (hg : N.GapSurrounds C a b i v) :
    gapParity (N.columnParity U C.reverse) (N.columnTotal C.reverse) (N.columnNames C.reverse 2)
        (edgeCount x C.edge - i) (N.columnTotal C - v) =
      gapParity (N.columnParity U C) (N.columnTotal C) (N.columnNames C 2) i v +
        N.edgeSum U C := by
  set n := edgeCount x C.edge with hn
  set T := N.columnTotal C with hT
  have hi := hg.1
  have hp := N.pathParity_reverse C U 2 (i := n - i) (Nat.sub_le _ _)
  rw [← hn, show n - (n - i) = i by omega] at hp
  have hcount := N.count_columnNames_reverse C 2 (i := n - i) (Nat.sub_le _ _)
  rw [← hn, ← hT, show n - (n - i) = i by omega] at hcount
  have hv : v ≤ T := hg.2.2.trans
    (max_le (N.count_columnNames_le C a hi) (N.count_columnNames_le C b hi))
  set q := Nat.count (fun j => N.columnNames C 2 j = true) i with hq
  rw [gapParity, gapParity, N.columnTotal_reverse, ← hT, ← hq,
    show Nat.count (fun j => N.columnNames C.reverse 2 j = true) (n - i) = T - q by omega]
  have hs : stripsBetween (N.columnParity U C.reverse) T (n - i) (T - q) (T - v) =
      stripsBetween (N.columnParity U C) T i q v := by
    unfold stripsBetween
    conv_rhs => rw [← Finset.sum_range_reflect]
    refine Finset.sum_congr rfl fun c hc => ?_
    rw [Finset.mem_range] at hc
    by_cases hcc : T - 1 - c < q ↔ T - 1 - c < v
    · rw [if_pos hcc, if_pos (by omega)]
    rw [if_neg hcc, if_neg (by omega)]
    obtain ⟨t, -, hcr⟩ := hg.exists_crosses 2 hcc
    obtain ⟨k, rfl⟩ := N.crosses_pos C hcr
    have hk : k + 1 < n := by
      refine lt_of_le_of_ne hi fun h => ?_
      refine not_crosses_of_count_eq (u := N.columnNames C 2) (v := N.columnNames C t) ?_ _ hcr
      rw [h, hn, N.count_columnNames, N.count_columnNames]
    have he := N.isEvenAtCurves_columnParity C hU 2 t k (T - 1 - c) hk hcr
    have r₁ := N.columnParity_reverse C U (k := k + 1) (h := 2 * (T - 1 - c) + 2) hk (by omega)
    have r₂ := N.columnParity_reverse C U (k := k + 1) (h := 2 * (T - 1 - c) + 1) hk (by omega)
    rw [← hn, ← hT, show oppositeIndex n (k + 1) = n - (k + 1) - 1 by unfold oppositeIndex; omega]
      at r₁ r₂
    rw [show 2 * T - (2 * (T - 1 - c) + 2) = 2 * c by omega] at r₁
    rw [show 2 * T - (2 * (T - 1 - c) + 1) = 2 * c + 1 by omega] at r₂
    rw [stripParity, stripParity, Nat.add_sub_cancel, r₁, r₂]
    rw [add_assoc] at he
    rw [CharTwo.add_eq_zero.1 he, add_comm]
  rw [hs, edgeSum, ← hn, ← hp]
  generalize pathParity (N.columnParity U C) (N.columnNames C 2) i = p
  generalize pathParity (N.columnParity U C.reverse) (N.columnNames C.reverse 2) (n - i) = r
  generalize stripsBetween (N.columnParity U C) T i q v = s
  exact (by decide : ∀ p r s : ZMod 2, r + s = p + s + (r + p)) p r s

/-- **An even parity on the patches is the change of a colour of the cells**, when the edge
cocycles are exact. -/
theorem exists_cellColour (hexact : ∀ c : τ → Fin 4 → Fin 4 → ZMod 2,
    IsEdgeCocycle g c → IsExactCocycle g c) (hU : N.IsEvenParity U) :
    ∃ col : Quotient N.cellSetoid → ZMod 2, ∀ φ h, N.IsRegion φ h →
      col (Quotient.mk _ (sideNode (φ, h) true)) +
        col (Quotient.mk _ (sideNode (φ, h) false)) = U (φ, h) := by
  obtain ⟨c, hc, hcC⟩ := N.exists_isEdgeCocycle hU
  obtain ⟨u, hu, hcu⟩ := hexact c hc
  refine ⟨Quotient.lift (N.nodeColour U u) fun p q hpq => ?_, fun φ h hr => ?_⟩
  · induction hpq with
    | refl p => rfl
    | symm p q _ ih => exact ih.symm
    | trans p q r _ _ ih ih' => exact ih.trans ih'
    | rel p q hpq =>
      obtain ⟨C, i, v⟩ := p
      rcases hpq with ⟨⟨a, b, hg⟩, rfl⟩ | ⟨hg, rfl⟩ | ⟨hg, rfl⟩ | ⟨hi, hg, rfl⟩
      · have he := (hcC C).symm.trans (hcu _ _ _)
        dsimp only [nodeColour]
        rw [N.gapParity_reverse C hU hg, he]
        show _ = u C.edge.1.1 C.edge.1.2.2 + _
        generalize u C.edge.1.1 C.edge.1.2.1 = p
        generalize u C.edge.1.1 C.edge.1.2.2 = q
        generalize gapParity (N.columnParity U C) (N.columnTotal C) (N.columnNames C 2) i v = s
        exact (by decide : ∀ p q s : ZMod 2, p + s = q + (s + (q - p))) p q s
      · dsimp only [nodeColour]
        rw [N.gapParity_side C hU hg]
        rfl
      · dsimp only [nodeColour]
        rw [N.gapParity_sheet C hU hg]
        exact congrArg (· + _)
          (hu (C.edge.1.1, C.face) C.edge.1.2.1 (Ne.symm C.face_ne_fst)).symm
      · dsimp only [nodeColour]
        rw [N.gapParity_otherEnd C hU hi hg]
        rfl
  · simp only [Quotient.lift_mk, nodeColour, sideNode, if_true, if_false, Bool.false_eq_true]
    obtain ⟨⟨a, ha⟩, b, hb⟩ := hr
    have hk := φ.index_lt_edgeCount
    rw [gapParity_succ (N.isEvenAtCurves_columnParity _ hU) (N.count_columnNames _)
      (show φ.index < edgeCount x (flagColumn φ).edge from hk)
      (show h ≤ 2 * N.columnTotal (flagColumn φ) from
        hb.trans (N.stackHeight_le (flagColumn φ) b hk)) ⟨a, ha⟩ ⟨b, hb⟩ 2]
    rw [show N.columnParity U (flagColumn φ) φ.index h = U (φ, h) by
      rw [columnParity, dif_pos (show φ.index < edgeCount x (flagColumn φ).edge from hk),
        N.columnRegion_flagColumn]]
    generalize u (flagColumn φ).edge.1.1 (flagColumn φ).edge.1.2.1 = p
    generalize gapParity (N.columnParity U (flagColumn φ)) (N.columnTotal (flagColumn φ))
      (N.columnNames (flagColumn φ) 2) φ.index (h / 2) = q
    exact (by decide : ∀ p q w : ZMod 2, p + (q + w) + (p + q) = w) p q _

end Naming

end NormalSurfaces.Haken
