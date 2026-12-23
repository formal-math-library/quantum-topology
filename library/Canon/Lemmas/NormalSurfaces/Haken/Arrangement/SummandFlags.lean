/-
The flags of a summand and the odd regions of a naming.
-/
import Canon.Lemmas.NormalSurfaces.Haken.Arrangement.Patches

/-!
# The flags of the first summand

When the named pieces at every corner are as many as the arcs of `y`, an odd region `h` of a flag
lies on the sheet numbered `h / 2` of `y`, so it belongs to one flag of `y`.  The three steps of
regions go to the three changes of flags of `y`.  The regions of one flag of `y` follow each
other through the crossing curves between them.

## Main definitions

* `NormalSurfaces.Haken.Naming.summandFlag`: the flag of `y` of an odd region.
* `NormalSurfaces.Haken.Naming.upperRegion`: straight ahead above an even trace.
* `NormalSurfaces.Haken.Naming.edgeRegion`: a region read from one end of its edge.

## Main results

* `NormalSurfaces.Haken.Naming.summandFlag_endFlip`, `summandFlag_sideFlip`,
  `summandFlag_sheetFlip`: the three steps.
* `NormalSurfaces.Haken.Naming.exists_summandFlag_piece`, `exists_summandFlag_arc`: every flag
  of `y` has regions at its piece and at its arc.
* `NormalSurfaces.Haken.Naming.eq_of_summandFlag_eq`: what is unchanged straight ahead depends
  only on the flag of `y`.
-/

open NormalSurface TetrahedralGluing

namespace NormalSurfaces.Haken

variable {τ : Type} {x y : τ × Fin 10 → ℕ}

/-- In a stack some named sheet is preceded by exactly `i` named ones, for `i` below the total. -/
theorem exists_count_eq {u : ℕ → Bool} {n i : ℕ}
    (h : i < Nat.count (fun j => u j = true) n) :
    ∃ k < n, u k = true ∧ Nat.count (fun j => u j = true) k = i := by
  induction n with
  | zero => simp at h
  | succ n ih =>
    rcases lt_or_ge i (Nat.count (fun j => u j = true) n) with h' | h'
    · obtain ⟨k, hk, hk'⟩ := ih h'
      exact ⟨k, by omega, hk'⟩
    · rw [Nat.count_succ] at h
      split at h
      · exact ⟨n, by omega, ‹_›, by omega⟩
      · omega

namespace Naming

variable {g : TetrahedralGluing τ}
  {hx : ∀ f b, arcSum x f b = arcSum x (g.partner f) (g.vertexMap f b)} (N : Naming g hx)

/-- The named pieces at every corner are as many as the arcs of `y`. -/
def IsSummand (y : τ × Fin 10 → ℕ) : Prop :=
  ∀ t (a b e : Fin 4) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e),
    Nat.count (fun i => cornerStack N.piece t hab hae hbe i = true) (arcSum x (t, a) b) =
      arcSum y (t, a) b

variable {N} (hy : N.IsSummand y)
include hy

/-- The named points on an edge are as many as those of `y`. -/
theorem IsSummand.count_names (s : Fin 3) (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) :
    Nat.count (fun i => edgeStack (N.names s) o c hca hcb i = true) (edgeCount x o) =
      edgeCount y o := by
  have h : Nat.count (fun i => edgeStack N.piece o c hca hcb i = true) (edgeCount x o) =
      edgeCount y o := by
    rw [count_edgeStack, hy, hy, ← edgeCount_eq y o hca hcb]
  fin_cases s
  · exact h
  · exact (N.count_edgeStack_piece o c hca hcb).symm.trans h
  · exact (N.balance_edge o c hca hcb).symm.trans
      ((N.count_edgeStack_piece o c hca hcb).symm.trans h)

/-- The total at the edge of a flag is that of `y`. -/
theorem IsSummand.total_eq (φ : CellFlag x) : N.total φ = edgeCount y φ.edge :=
  hy.count_names 2 φ.edge φ.face φ.face_ne_corner φ.face_ne_far

/-- An odd region is on a sheet of `y`. -/
theorem IsSummand.half_lt {φ : CellFlag x} {h : ℕ} (hr : N.IsRegion φ h) (ho : Odd h) :
    h / 2 < edgeCount y φ.edge := by
  have := hr.le_total N
  rw [hy.total_eq] at this
  obtain ⟨i, rfl⟩ := ho
  omega

omit hy

/-- The flag of `y` of an odd region. -/
def summandFlag (φ : CellFlag x) (h : ℕ) (hh : h / 2 < edgeCount y φ.edge) : CellFlag y :=
  flagAt y φ.edge φ.face φ.face_ne_corner φ.face_ne_far (h / 2) hh

include hy

/-- Between the piece and the arc the sheet of `y` cuts off the corner of the flag. -/
theorem IsSummand.half_lt_arcSum {φ : CellFlag x} {h : ℕ}
    (hs : Surrounds φ N.piece N.arc h) (ho : Odd h) :
    h / 2 < arcSum y (φ.tetrahedron, φ.face) φ.corner := by
  have hlt := φ.index_lt
  have key : ∀ m : CellFlag x → Bool,
      Nat.count (fun i => cornerStack m φ.tetrahedron φ.face_ne_corner φ.face_ne_far
        φ.corner_ne_far i = true) (arcSum x (φ.tetrahedron, φ.face) φ.corner) =
          arcSum y (φ.tetrahedron, φ.face) φ.corner →
        flagHeight m φ ≤ 2 * arcSum y (φ.tetrahedron, φ.face) φ.corner := by
    intro m hm
    have hcongr : ∀ k ≤ arcSum x (φ.tetrahedron, φ.face) φ.corner,
        Nat.count (fun i => edgeStack m φ.edge φ.face φ.face_ne_corner φ.face_ne_far i = true) k ≤
          arcSum y (φ.tetrahedron, φ.face) φ.corner := fun k hk => by
      rw [count_congr fun i hi => edgeStack_eq_cornerStack m φ.edge φ.face φ.face_ne_corner
        φ.face_ne_far (show i < arcSum x (φ.edge.1.1, φ.face) φ.edge.1.2.1 from hi.trans_le hk),
        ← hm]
      exact Nat.count_monotone _ hk
    have h₁ := hcongr φ.index hlt.le
    have h₂ := hcongr (φ.index + 1) hlt
    unfold flagHeight stackHeight
    omega
  have h₁ := key N.piece (hy ..)
  have h₂ := key N.arc ((N.balance_corner ..).symm.trans (hy ..))
  obtain ⟨i, rfl⟩ := ho
  unfold Surrounds at hs
  omega

/-- The change of the end goes to the change of the end. -/
theorem summandFlag_endFlip {φ : CellFlag x} {h : ℕ}
    (hs : Surrounds φ N.piece N.arc h) (ho : Odd h)
    (h₁ : h / 2 < edgeCount y φ.edge) (h₂ : h / 2 < edgeCount y φ.endFlip.edge) :
    summandFlag φ.endFlip h h₂ = (summandFlag φ h h₁).endFlip := by
  have hlt := hy.half_lt_arcSum hs ho
  exact (flagAt_of_lt φ.endFlip.edge φ.endFlip.face _ _ _ h₂ hlt).trans
    (congrArg CellFlag.endFlip (flagAt_of_lt φ.edge φ.face _ _ _ h₁ hlt).symm)

omit hy in
/-- Flags at equal places. -/
theorem flagAt_congr {o o' : OrientedEdge τ} {c c' : Fin 4} {i i' : ℕ} {hca : c ≠ o.1.2.1}
    {hcb : c ≠ o.1.2.2} {hi : i < edgeCount y o} {hca' : c' ≠ o'.1.2.1} {hcb' : c' ≠ o'.1.2.2}
    {hi' : i' < edgeCount y o'} (ho : o = o') (hc : c = c') (h : i = i') :
    flagAt y o c hca hcb i hi = flagAt y o' c' hca' hcb' i' hi' := by
  subst ho hc h
  rfl

/-- The change of the face goes to the change of the face. -/
theorem summandFlag_sideFlip {φ : CellFlag x} {h : ℕ} (ho : Odd h)
    (h₁ : h / 2 < edgeCount y φ.edge)
    (h₂ : sideHeight φ (N.total φ) h / 2 < edgeCount y φ.sideFlip.edge) :
    summandFlag φ.sideFlip (sideHeight φ (N.total φ) h) h₂ = (summandFlag φ h h₁).sideFlip := by
  have hside : (summandFlag φ h h₁).sideFlip = flagAt y φ.edge
      (fourthCorner φ.face φ.corner φ.far)
      (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.1
      (fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far).2.2 (h / 2) h₁ :=
    sideFlip_flagAt φ.edge φ.face φ.face_ne_corner φ.face_ne_far (h / 2) h₁
  refine Eq.trans ?_ hside.symm
  have hdne := fourthCorner_ne _ _ _ φ.face_ne_corner φ.face_ne_far φ.corner_ne_far
  by_cases hlt : φ.index < arcSum x (φ.tetrahedron, fourthCorner φ.face φ.corner φ.far) φ.corner
  · have e : φ.sideFlip = ⟨φ.tetrahedron, fourthCorner φ.face φ.corner φ.far, φ.corner, φ.far,
        φ.index, hdne.2.1, hdne.2.2, φ.corner_ne_far, hlt⟩ :=
      flagAt_of_lt φ.edge _ _ _ φ.index φ.index_lt_edgeCount hlt
    have hv : sideHeight φ (N.total φ) h / 2 = h / 2 := by
      rw [sideHeight, if_pos (congrArg CellFlag.corner e)]
    exact flagAt_congr ((congrArg CellFlag.edge e).trans rfl) ((congrArg CellFlag.face e).trans rfl)
      hv
  · obtain ⟨h', e⟩ := flagAt_of_not_lt φ.edge (fourthCorner φ.face φ.corner φ.far) hdne.2.1
      hdne.2.2 φ.index φ.index_lt_edgeCount hlt
    have hv : sideHeight φ (N.total φ) h / 2 = oppositeIndex (edgeCount y φ.edge) (h / 2) := by
      have hc : φ.sideFlip.corner = φ.far := congrArg CellFlag.corner e
      rw [sideHeight, if_neg (hc ▸ φ.corner_ne_far.symm), hy.total_eq]
      obtain ⟨i, rfl⟩ := ho
      unfold oppositeIndex
      omega
    refine Eq.trans ?_ (flagAt_reverse φ.edge (fourthCorner φ.face φ.corner φ.far) hdne.2.1
      hdne.2.2 (h / 2) h₁)
    exact flagAt_congr ((congrArg CellFlag.edge e).trans rfl) ((congrArg CellFlag.face e).trans rfl)
      hv

omit hy in
/-- The change of the tetrahedron goes to the change of the tetrahedron. -/
theorem summandFlag_sheetFlip
    (hy' : ∀ f b, arcSum y f b = arcSum y (g.partner f) (g.vertexMap f b))
    {φ : CellFlag x} {h : ℕ}
    (h₁ : h / 2 < edgeCount y φ.edge) (h₂ : h / 2 < edgeCount y (g.sheetFlip hx φ).edge) :
    summandFlag (g.sheetFlip hx φ) h h₂ = g.sheetFlip hy' (summandFlag φ h h₁) := by
  have hw : edgeCount y (g.sheetFlip hx φ).edge = edgeCount y φ.edge :=
    g.edgeCount_eq_of_edgeClass_eq hy' (g.edgeClass_sheetFlip hx φ)
  have hα : arcSum y ((g.sheetFlip hx φ).tetrahedron, (g.sheetFlip hx φ).face)
      (g.sheetFlip hx φ).edge.1.2.1 = arcSum y (φ.tetrahedron, φ.face) φ.corner :=
    (hy' (φ.tetrahedron, φ.face) φ.corner).symm
  unfold summandFlag
  by_cases hlt : h / 2 < arcSum y (φ.tetrahedron, φ.face) φ.corner
  · exact (flagAt_of_lt (g.sheetFlip hx φ).edge _ _ _ _ h₂ (hα.symm ▸ hlt)).trans
      (congrArg (g.sheetFlip hy') (flagAt_of_lt φ.edge φ.face _ _ _ h₁ hlt).symm)
  · obtain ⟨_, e₁⟩ := flagAt_of_not_lt φ.edge φ.face φ.face_ne_corner φ.face_ne_far _ h₁ hlt
    obtain ⟨_, e₂⟩ := flagAt_of_not_lt (g.sheetFlip hx φ).edge (g.sheetFlip hx φ).face
      (g.sheetFlip hx φ).face_ne_corner (g.sheetFlip hx φ).face_ne_far _ h₂ (hα.symm ▸ hlt)
    refine e₂.trans (Eq.trans ?_ (congrArg (g.sheetFlip hy') e₁.symm))
    refine CellFlag.ext rfl rfl rfl rfl ?_
    exact congrArg (fun w => oppositeIndex w (h / 2)) hw

omit hy in
/-- A flag of `y` has an odd region at the height of a name that is balanced at the corners. -/
theorem exists_summandFlag_of_balance {s : Fin 3}
    (hm : ∀ t (a b e : Fin 4) (hab : a ≠ b) (hae : a ≠ e) (hbe : b ≠ e),
      Nat.count (fun i => cornerStack (N.names s) t hab hae hbe i = true) (arcSum x (t, a) b) =
        arcSum y (t, a) b)
    (ψ : CellFlag y) :
    ∃ (φ : CellFlag x) (hh : flagHeight (N.names s) φ / 2 < edgeCount y φ.edge),
      Odd (flagHeight (N.names s) φ) ∧ summandFlag φ (flagHeight (N.names s) φ) hh = ψ := by
  have hi := ψ.index_lt
  rw [← hm ψ.tetrahedron ψ.face ψ.corner ψ.far ψ.face_ne_corner ψ.face_ne_far
    ψ.corner_ne_far] at hi
  obtain ⟨k, hk, hkm, hkc⟩ := exists_count_eq hi
  let φ : CellFlag x := ⟨ψ.tetrahedron, ψ.face, ψ.corner, ψ.far, k, ψ.face_ne_corner,
    ψ.face_ne_far, ψ.corner_ne_far, hk⟩
  have hflag : flagHeight (N.names s) φ = 2 * ψ.index + 1 := by
    have h : ∀ i ≤ k, edgeStack (N.names s) φ.edge φ.face φ.face_ne_corner φ.face_ne_far i =
        cornerStack (N.names s) ψ.tetrahedron ψ.face_ne_corner ψ.face_ne_far
          ψ.corner_ne_far i := fun i hik =>
      edgeStack_eq_cornerStack _ φ.edge φ.face φ.face_ne_corner φ.face_ne_far
        (lt_of_le_of_lt hik hk)
    show stackHeight _ k = _
    rw [stackHeight_congr h, stackHeight, Nat.count_succ, hkc, if_pos hkm]
    omega
  have hh : flagHeight (N.names s) φ / 2 = ψ.index := by omega
  refine ⟨φ, hh.trans_lt ψ.index_lt_edgeCount, ⟨ψ.index, hflag⟩, ?_⟩
  unfold summandFlag
  simp only [hh]
  exact ψ.flagAt_edge

/-- Every flag of `y` has a region at its piece. -/
theorem exists_summandFlag_piece (ψ : CellFlag y) :
    ∃ (φ : CellFlag x) (hh : flagHeight N.piece φ / 2 < edgeCount y φ.edge),
      Odd (flagHeight N.piece φ) ∧ summandFlag φ (flagHeight N.piece φ) hh = ψ :=
  exists_summandFlag_of_balance (s := 0) hy ψ

/-- Every flag of `y` has a region at its arc. -/
theorem exists_summandFlag_arc (ψ : CellFlag y) :
    ∃ (φ : CellFlag x) (hh : flagHeight N.arc φ / 2 < edgeCount y φ.edge),
      Odd (flagHeight N.arc φ) ∧ summandFlag φ (flagHeight N.arc φ) hh = ψ :=
  exists_summandFlag_of_balance (s := 1)
    (fun t a b e hab hae hbe =>
      (N.balance_corner t a b e hab hae hbe).symm.trans (hy t a b e hab hae hbe)) ψ

omit hy

variable (N)

/-- The region of the same summand straight ahead above an even trace. -/
def upperRegion (φ : CellFlag x) (c : ℕ) (h : φ.index + 1 < edgeCount x φ.edge) :
    CellFlag x × ℕ :=
  (upperFlag φ h, if φ.index + 1 < arcSum x (φ.tetrahedron, φ.face) φ.corner then 2 * c + 1
    else 2 * (N.total φ - c - 1) + 1)

variable {N}

/-- The region at the place `k` of an edge whose height is `h` seen from its first end; `T` is
the total of the edge. -/
def edgeRegion (x : τ × Fin 10 → ℕ) (o : OrientedEdge τ) (c : Fin 4) (hca : c ≠ o.1.2.1)
    (hcb : c ≠ o.1.2.2) (T k h : ℕ) (hk : k < edgeCount x o) : CellFlag x × ℕ :=
  (flagAt x o c hca hcb k hk, if k < arcSum x (o.1.1, c) o.1.2.1 then h else 2 * T - h)

/-- A region of a flag, read from an end of its edge. -/
theorem isRegion_edgeRegion {o : OrientedEdge τ} {c : Fin 4} {hca : c ≠ o.1.2.1}
    {hcb : c ≠ o.1.2.2} {k h : ℕ} {hk : k < edgeCount x o}
    (hh : h ≤ 2 * Nat.count (fun i => edgeStack N.point o c hca hcb i = true) (edgeCount x o))
    (hr : N.IsRegion (edgeRegion x o c hca hcb
        (Nat.count (fun i => edgeStack N.point o c hca hcb i = true) (edgeCount x o)) k h hk).1
      (edgeRegion x o c hca hcb
        (Nat.count (fun i => edgeStack N.point o c hca hcb i = true) (edgeCount x o)) k h hk).2) :
    (∃ s, stackHeight (edgeStack (N.names s) o c hca hcb) k ≤ h) ∧
      ∃ s, h ≤ stackHeight (edgeStack (N.names s) o c hca hcb) k := by
  simp only [edgeRegion, IsRegion] at hr
  by_cases hlt : k < arcSum x (o.1.1, c) o.1.2.1
  · rw [flagAt_of_lt o c hca hcb k hk hlt, if_pos hlt] at hr
    exact hr
  · obtain ⟨h', e⟩ := flagAt_of_not_lt o c hca hcb k hk hlt
    rw [e, if_neg hlt] at hr
    have key : ∀ s, flagHeight (N.names s) (x := x) ⟨o.1.1, c, o.1.2.2, o.1.2.1,
        oppositeIndex (edgeCount x o) k, hcb, hca, o.2.symm, h'⟩ +
        stackHeight (edgeStack (N.names s) o c hca hcb) k =
          2 * Nat.count (fun i => edgeStack N.point o c hca hcb i = true) (edgeCount x o) :=
      fun s => by
        have hop := oppositeIndex_lt hk
        have hrev := stackHeight_reverseStack (u := edgeStack (N.names s) o c hca hcb) hop.1
        rw [← stackHeight_congr (u := edgeStack (N.names s) o.reverse c hcb hca)
          fun i hi => edgeStack_reverse _ o c hca hcb (lt_of_le_of_lt hi hop.1),
          show edgeCount x o - 1 - oppositeIndex (edgeCount x o) k = k by
            unfold oppositeIndex; omega] at hrev
        refine hrev.trans (congrArg (2 * ·) ?_)
        fin_cases s
        · exact (N.count_edgeStack_piece o c hca hcb).trans (N.balance_edge o c hca hcb)
        · exact N.balance_edge o c hca hcb
        · rfl
    obtain ⟨⟨s, hs⟩, t, ht⟩ := hr
    have hks := key s
    have hkt := key t
    exact ⟨⟨t, by omega⟩, s, by omega⟩

include hy

omit hy in
/-- A region over a flag of `y`, read from the ends of that flag. -/
theorem eq_edgeRegion_of_summandFlag {φ : CellFlag x} {h : ℕ} (ho : Odd h)
    (hh : h / 2 < edgeCount y φ.edge) {ψ : CellFlag y} (e : summandFlag φ h hh = ψ) :
    ∃ (k : ℕ) (hk : k < edgeCount x ψ.edge),
      (φ, h) = edgeRegion x ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (edgeCount y ψ.edge) k
        (2 * ψ.index + 1) hk := by
  subst e
  by_cases hlt : h / 2 < arcSum y (φ.tetrahedron, φ.face) φ.corner
  · have e : summandFlag φ h hh = _ := flagAt_of_lt φ.edge φ.face _ _ _ hh hlt
    rw [e]
    refine ⟨φ.index, φ.index_lt_edgeCount, Prod.ext φ.flagAt_edge.symm ?_⟩
    show h = if φ.index < arcSum x (φ.tetrahedron, φ.face) φ.corner then _ else _
    rw [if_pos φ.index_lt]
    obtain ⟨i, rfl⟩ := ho
    show 2 * i + 1 = 2 * ((2 * i + 1) / 2) + 1
    omega
  · obtain ⟨_, e⟩ := flagAt_of_not_lt φ.edge φ.face φ.face_ne_corner φ.face_ne_far _ hh hlt
    rw [show summandFlag φ h hh = _ from e]
    have hop := oppositeIndex_lt φ.index_lt_edgeCount
    refine ⟨oppositeIndex (edgeCount x φ.edge) φ.index,
      lt_of_lt_of_eq hop.1 (edgeCount_reverse x φ.edge).symm, Prod.ext ?_ ?_⟩
    · exact ((flagAt_reverse φ.edge φ.face φ.face_ne_corner φ.face_ne_far φ.index
        φ.index_lt_edgeCount).trans φ.flagAt_edge).symm
    · have hneg : ¬ oppositeIndex (edgeCount x φ.edge) φ.index <
          arcSum x (φ.tetrahedron, φ.face) φ.far := by
        have h' := φ.index_lt
        rw [show edgeCount x φ.edge = arcSum x (φ.tetrahedron, φ.face) φ.corner +
          arcSum x (φ.tetrahedron, φ.face) φ.far from
            edgeCount_eq x φ.edge φ.face_ne_corner φ.face_ne_far]
        unfold oppositeIndex
        omega
      show h = if _ < arcSum x (φ.tetrahedron, φ.face) φ.far then _ else _
      rw [if_neg hneg]
      show h = 2 * edgeCount y φ.edge.reverse -
        (2 * oppositeIndex (edgeCount y φ.edge) (h / 2) + 1)
      rw [edgeCount_reverse]
      obtain ⟨i, rfl⟩ := ho
      unfold oppositeIndex
      omega

omit hy in
/-- Heights on one stack grow with the place. -/
theorem stackHeight_mono (u : ℕ → Bool) {a b : ℕ} (hab : a ≤ b) :
    stackHeight u a ≤ stackHeight u b :=
  Nat.add_le_add (Nat.count_monotone _ hab) (Nat.count_monotone _ (Nat.add_le_add_right hab 1))

/-- Straight ahead between neighbouring places of one sheet of `y`. -/
theorem edgeRegion_succ {α : Type*} (Q : CellFlag x → ℕ → α)
    (hQ : ∀ φ c (ht : N.IsTrace φ (2 * c)), Q φ (2 * c + 1) =
      Q (N.upperRegion φ c (N.index_add_one_lt ht)).1
        (N.upperRegion φ c (N.index_add_one_lt ht)).2)
    {o : OrientedEdge τ} {c : Fin 4} {hca : c ≠ o.1.2.1} {hcb : c ≠ o.1.2.2} {i b : ℕ}
    (hi : i < edgeCount y o) (hb : b < edgeCount x o) (hb' : b + 1 < edgeCount x o)
    {s t : Fin 3}
    (hs : Nat.count (fun j => edgeStack (N.names s) o c hca hcb j = true) (b + 1) ≤ i)
    (ht : i < Nat.count (fun j => edgeStack (N.names t) o c hca hcb j = true) (b + 1)) :
    Q (edgeRegion x o c hca hcb (edgeCount y o) b (2 * i + 1) hb).1
        (edgeRegion x o c hca hcb (edgeCount y o) b (2 * i + 1) hb).2 =
      Q (edgeRegion x o c hca hcb (edgeCount y o) (b + 1) (2 * i + 1) hb').1
        (edgeRegion x o c hca hcb (edgeCount y o) (b + 1) (2 * i + 1) hb').2 := by
  by_cases hlt : b < arcSum x (o.1.1, c) o.1.2.1
  · let φb : CellFlag x := ⟨o.1.1, c, o.1.2.1, o.1.2.2, b, hca, hcb, o.2, hlt⟩
    have htr : N.IsTrace φb (2 * i) :=
      ⟨⟨s, not_lt.1 fun hv => absurd ((two_mul_lt_stackHeight_iff).1 hv) (not_lt.2 hs)⟩, t,
        (two_mul_lt_stackHeight_iff).2 ht⟩
    have htot : N.total φb = edgeCount y o := hy.total_eq φb
    have e : Q φb (2 * i + 1) = Q (flagAt x o c hca hcb (b + 1) hb')
        (if b + 1 < arcSum x (o.1.1, c) o.1.2.1 then 2 * i + 1
          else 2 * (N.total φb - i - 1) + 1) := hQ φb i htr
    unfold edgeRegion
    rw [show flagAt x o c hca hcb b hb = φb from flagAt_of_lt o c hca hcb b hb hlt, if_pos hlt]
    refine e.trans (congrArg (Q _) ?_)
    rw [htot]
    split_ifs
    · rfl
    · omega
  · have hlt' : ¬ b + 1 < arcSum x (o.1.1, c) o.1.2.1 := by omega
    obtain ⟨h', eb⟩ := flagAt_of_not_lt o c hca hcb (b + 1) hb' hlt'
    let φb : CellFlag x := ⟨o.1.1, c, o.1.2.2, o.1.2.1, oppositeIndex (edgeCount x o) (b + 1),
      hcb, hca, o.2.symm, h'⟩
    have hop := oppositeIndex_lt hb
    have hw : φb.index + 1 = oppositeIndex (edgeCount x o) b := by
      show oppositeIndex _ _ + 1 = _
      unfold oppositeIndex
      omega
    have hcount : ∀ u, Nat.count (fun j => edgeStack (N.names u) o.reverse c hcb hca j = true)
        (φb.index + 1) +
          Nat.count (fun j => edgeStack (N.names u) o c hca hcb j = true) (b + 1) =
          edgeCount y o := fun u => by
      have hrev := count_reverseStack (u := edgeStack (N.names u) o c hca hcb)
        (n := edgeCount x o) hop.1.le
      rw [show edgeCount x o - oppositeIndex (edgeCount x o) b = b + 1 by
        unfold oppositeIndex; omega, hy.count_names u o c hca hcb] at hrev
      rw [hw, count_congr fun j hj => edgeStack_reverse (N.names u) o c hca hcb
        (hj.trans hop.1)]
      exact hrev
    have hcs := hcount s
    have hct := hcount t
    have htr : N.IsTrace φb (2 * (edgeCount y o - 1 - i)) := by
      refine ⟨⟨t, not_lt.1 fun hv => ?_⟩, s, two_mul_lt_stackHeight_iff.2 ?_⟩
      · have h : edgeCount y o - 1 - i <
            Nat.count (fun j => edgeStack (N.names t) o.reverse c hcb hca j = true)
              (φb.index + 1) := two_mul_lt_stackHeight_iff.1 hv
        omega
      · show edgeCount y o - 1 - i <
          Nat.count (fun j => edgeStack (N.names s) o.reverse c hcb hca j = true) (φb.index + 1)
        omega
    have hα : φb.index + 1 < arcSum x (φb.tetrahedron, φb.face) φb.corner := by
      rw [hw]
      show oppositeIndex (edgeCount x o) b < arcSum x (o.1.1, c) o.1.2.2
      rw [edgeCount_eq x o hca hcb] at hb ⊢
      unfold oppositeIndex
      omega
    have htot : N.total φb = edgeCount y o := (hy.total_eq φb).trans (edgeCount_reverse y o)
    have hflag : upperFlag φb (N.index_add_one_lt htr) = flagAt x o c hca hcb b hb :=
      (flagAt_congr (y := x) (hca := hcb) (hcb := hca)
        (hi := hw ▸ lt_of_lt_of_eq hop.1 (edgeCount_reverse x o).symm)
        (hca' := hcb) (hcb' := hca) (hi' := lt_of_lt_of_eq hop.1 (edgeCount_reverse x o).symm)
        (o := o.reverse) (o' := o.reverse) (c := c) (c' := c) rfl rfl hw).trans
        (flagAt_reverse o c hca hcb b hb)
    have e := hQ φb _ htr
    unfold upperRegion at e
    rw [hflag, if_pos hα] at e
    unfold edgeRegion
    rw [eb, if_neg hlt, if_neg hlt',
      show 2 * edgeCount y o - (2 * i + 1) = 2 * (edgeCount y o - 1 - i) + 1 by omega]
    exact e.symm

/-- **What is unchanged straight ahead depends only on the flag of `y`.** -/
theorem eq_of_summandFlag_eq {α : Type*} (Q : CellFlag x → ℕ → α)
    (hQ : ∀ φ c (ht : N.IsTrace φ (2 * c)), Q φ (2 * c + 1) =
      Q (N.upperRegion φ c (N.index_add_one_lt ht)).1
        (N.upperRegion φ c (N.index_add_one_lt ht)).2)
    {φ φ' : CellFlag x} {h h' : ℕ} (hr : N.IsRegion φ h) (hr' : N.IsRegion φ' h') (ho : Odd h)
    (ho' : Odd h') (e : summandFlag φ h (hy.half_lt hr ho) =
      summandFlag φ' h' (hy.half_lt hr' ho')) :
    Q φ h = Q φ' h' := by
  obtain ⟨k, hk, ek⟩ := eq_edgeRegion_of_summandFlag ho (hy.half_lt hr ho) e
  obtain ⟨k', hk', ek'⟩ := eq_edgeRegion_of_summandFlag ho' (hy.half_lt hr' ho') rfl
  generalize summandFlag φ' h' (hy.half_lt hr' ho') = ψ at k hk ek k' hk' ek'
  have hi : ψ.index < edgeCount y ψ.edge := ψ.index_lt_edgeCount
  have hT : edgeCount y ψ.edge =
      Nat.count (fun j => edgeStack N.point ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far j = true)
        (edgeCount x ψ.edge) :=
    (hy.count_names 2 ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far).symm
  have hreg : ∀ m (hm : m < edgeCount x ψ.edge) φ₀ h₀, N.IsRegion φ₀ h₀ →
      (φ₀, h₀) = edgeRegion x ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (edgeCount y ψ.edge) m
        (2 * ψ.index + 1) hm →
      (∃ s, stackHeight (edgeStack (N.names s) ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far) m ≤
          2 * ψ.index + 1) ∧
        ∃ s, 2 * ψ.index + 1 ≤
          stackHeight (edgeStack (N.names s) ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far) m := by
    intro m hm φ₀ h₀ hr₀ e₀
    refine isRegion_edgeRegion (hk := hm) (by omega) ?_
    rw [← hT, ← e₀]
    exact hr₀
  have main : ∀ a b (ha : a < edgeCount x ψ.edge) (hb : b < edgeCount x ψ.edge), a ≤ b →
      (∃ s, 2 * ψ.index + 1 ≤
        stackHeight (edgeStack (N.names s) ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far) a) →
      (∃ s, stackHeight (edgeStack (N.names s) ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far) b ≤
        2 * ψ.index + 1) →
      Q (edgeRegion x ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (edgeCount y ψ.edge) a
            (2 * ψ.index + 1) ha).1
          (edgeRegion x ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (edgeCount y ψ.edge) a
            (2 * ψ.index + 1) ha).2 =
        Q (edgeRegion x ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (edgeCount y ψ.edge) b
            (2 * ψ.index + 1) hb).1
          (edgeRegion x ψ.edge ψ.face ψ.face_ne_corner ψ.face_ne_far (edgeCount y ψ.edge) b
            (2 * ψ.index + 1) hb).2 := by
    intro a b ha hb hab
    induction b, hab using Nat.le_induction with
    | base => exact fun _ _ => rfl
    | succ b hab ih =>
      rintro ⟨t, ht⟩ ⟨s, hs⟩
      have hb' : b < edgeCount x ψ.edge := by omega
      refine (ih hb' ⟨t, ht⟩ ⟨s, (stackHeight_mono _ b.le_succ).trans hs⟩).trans
        (edgeRegion_succ hy Q hQ hi hb' hb (s := s) (t := t) ?_ ?_)
      · have hm := Nat.count_monotone (fun j => edgeStack (N.names s) ψ.edge ψ.face
          ψ.face_ne_corner ψ.face_ne_far j = true) (b + 1).le_succ
        unfold stackHeight at hs
        simp only [Nat.succ_eq_add_one] at hm
        omega
      · have hm := Nat.count_monotone (fun j => edgeStack (N.names t) ψ.edge ψ.face
          ψ.face_ne_corner ψ.face_ne_far j = true) b.le_succ
        replace ht := ht.trans (stackHeight_mono _ hab)
        unfold stackHeight at ht
        simp only [Nat.succ_eq_add_one] at hm
        omega
  obtain ⟨r₁, r₂⟩ := hreg k hk φ h hr ek
  obtain ⟨r₁', r₂'⟩ := hreg k' hk' φ' h' hr' ek'
  rw [show φ = _ from congrArg Prod.fst ek, show h = _ from congrArg Prod.snd ek,
    show φ' = _ from congrArg Prod.fst ek', show h' = _ from congrArg Prod.snd ek']
  rcases le_total k k' with hkk | hkk
  · exact main k k' hk hk' hkk r₂ r₁'
  · exact (main k' k hk' hk hkk r₂' r₁).symm

end Naming

end NormalSurfaces.Haken
