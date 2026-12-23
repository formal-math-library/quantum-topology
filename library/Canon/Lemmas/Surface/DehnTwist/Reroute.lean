/-
Re-routing a normal curve along the sides of the triangles around a closed curve which runs
around a fan of corners.
-/
import Canon.Lemmas.Surface.DehnTwist.CutSide
import Canon.Lemmas.Surface.DehnTwist.RouteSide
import Canon.Lemmas.Surface.NormalCurve.ClosedRun

/-!
# Re-routing a cut curve around a fan

Let `T` be a triangulation of a closed surface `S` by closed triangles and `lam` its restriction
to the complement `U` of the vertices.  Let `β` be a closed curve of `U` which runs *around a
fan* (`Surface.IdealTriangulation.IsFanStructure`): it is cut into `m₀ + 1` pieces in pairwise
different faces, the first `m₀` of which cut off one corner each, all at the same vertex `v`,
while the last one crosses the face `h = fβ m₀` from the side `e = aβ m₀` to the side `e + 1`
and cuts off the corner between them; the third side `e + 2` of `h` starts and ends at `v`.

Let `γ` be a cut closed curve of `U` without returns, no piece of which runs in `h` between the
sides `e + 2` and `e + 1`.  Then `γ` is freely homotopic in `S` to a closed curve `Λ`, cut into
pieces at the same times and in the same faces as `γ`, which meets `β` only when `γ` crosses
`h` between the sides `e + 2` and `e` (a *passage*), and then exactly once, at the point where
`β` crosses the side `e` of `h`, running along this side.  The curve `Λ` is obtained by
re-routing the pieces of `γ` in the faces of the fan along the sides: every junction point on
a side which `β` crosses is moved to the end of that side away from `v`, except at a passage,
where it is moved to the point of `β` on the side `e` of `h`.

## Main definitions

* `Surface.IdealTriangulation.IsFanStructure`: the closed curve `β` runs around a fan.
* `Surface.junctionPoint`: the junction point of the re-routed curve on a side.
* `Surface.fanStart`, `Surface.fanMid`, `Surface.fanStop`: the three points of the route of a
  piece of the re-routed curve in a face of the fan.

## Main statements

* `Surface.IdealTriangulation.IsFanStructure.isSideFlip_junctionPoint`: the junction points on
  two glued sides correspond.
* `Surface.IsSmoothClosedTriangulation.fan_off`: the route of a piece in a face of the fan
  meets `β` only at a passage.
* `Surface.IsSmoothClosedTriangulation.exists_reroute`: the re-routed curve.
-/

open scoped Manifold ContDiff
open Set Filter Topology

noncomputable section

namespace Surface

/-! ### Curves around a fan -/

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The closed curve `β` of the surface, cut into `m₀ + 1` pieces in each period, runs *around
a fan*: its pieces `i < m₀` cut off one corner each of pairwise different faces, entering
through the side `aβ i` and leaving through the side `aβ i + 2` which ends where the side
`aβ i` starts, and its last piece crosses one more face from the side `aβ m₀` to the side
`aβ m₀ + 1`, cutting off the corner between these two sides.  So `β` runs once around a
vertex at which the side `aβ m₀ + 2` of the last face starts and ends. -/
structure IsFanStructure (lam : IdealTriangulation S F E) (β : ℝ → S) (m₀ : ℕ) (tβ : ℤ → ℝ)
    (fβ : ℤ → F) (aβ bβ : ℤ → Fin 3) (yβ : ℤ → ℝ → Fin 3 → ℝ) : Prop where
  cut : lam.IsCutStructure β (m₀ + 1) tβ fβ aβ bβ yβ
  pos : 0 < m₀
  exit : ∀ i : ℕ, i < m₀ → bβ i = aβ i + 2
  last : bβ m₀ = aβ m₀ + 1
  inj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i'

namespace IsFanStructure

variable {lam : IdealTriangulation S F E} {β : ℝ → S} {m₀ : ℕ} {tβ : ℤ → ℝ} {fβ : ℤ → F}
  {aβ bβ : ℤ → Fin 3} {yβ : ℤ → ℝ → Fin 3 → ℝ}

/-- A piece of a fan structure ends on another side than the one it starts from. -/
theorem ne (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ} (hi : i ≤ m₀) :
    bβ i ≠ aβ i := by
  rcases Nat.lt_or_ge i m₀ with h | h
  · rw [hF.exit i h]
    generalize aβ i = k
    revert k
    decide
  · obtain rfl : i = m₀ := le_antisymm hi h
    rw [hF.last]
    generalize aβ (i : ℤ) = k
    revert k
    decide

/-- The data of a piece of a fan structure are those of the piece with the same face among
the first `m₀ + 1` pieces. -/
theorem norm (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) (j : ℤ) {i : ℕ} (hi : i ≤ m₀)
    (h : fβ j = fβ i) : aβ j = aβ i ∧ bβ j = bβ i ∧ yβ j (tβ j) = yβ i (tβ i) ∧
      yβ j (tβ (j + 1)) = yβ i (tβ ((i : ℤ) + 1)) := by
  obtain ⟨i', hi', e1, e2, e3, e4, e5⟩ := hF.cut.exists_lt_eq j
  obtain rfl : i' = i := hF.inj i' i (by omega) hi (e1.symm.trans h)
  exact ⟨e2, e3, e4, e5⟩

/-- The piece before the piece `i ≤ m₀` of a fan structure, among the first `m₀ + 1`
pieces. -/
theorem exists_pred (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ} (hi : i ≤ m₀) :
    ∃ i' : ℕ, i' ≤ m₀ ∧ fβ ((i : ℤ) - 1) = fβ i' ∧ bβ ((i : ℤ) - 1) = bβ i' ∧
      (i = m₀ ↔ i' + 1 = m₀) := by
  rcases Nat.eq_zero_or_pos i with rfl | h
  · have e : ((0 : ℕ) : ℤ) - 1 + ((m₀ + 1 : ℕ) : ℤ) = (m₀ : ℤ) := by push_cast; ring
    have h1 := hF.cut.f_add (((0 : ℕ) : ℤ) - 1)
    have h2 := hF.cut.b_add (((0 : ℕ) : ℤ) - 1)
    rw [e] at h1 h2
    have := hF.pos
    exact ⟨m₀, le_rfl, h1.symm, h2.symm, by omega⟩
  · have e : ((i : ℤ) - 1) = ((i - 1 : ℕ) : ℤ) := by omega
    rw [e]
    exact ⟨i - 1, by omega, rfl, rfl, by omega⟩

/-- The piece after the piece `i ≤ m₀` of a fan structure, among the first `m₀ + 1` pieces. -/
theorem exists_succ (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ} (hi : i ≤ m₀) :
    ∃ i' : ℕ, i' ≤ m₀ ∧ fβ ((i : ℤ) + 1) = fβ i' ∧ aβ ((i : ℤ) + 1) = aβ i' ∧
      (i + 1 = m₀ ↔ i' = m₀) := by
  rcases Nat.lt_or_ge i m₀ with h | h
  · exact ⟨i + 1, h, by push_cast; rfl, by push_cast; rfl, by omega⟩
  · obtain rfl : i = m₀ := le_antisymm hi h
    have e : ((0 : ℕ) : ℤ) + ((i + 1 : ℕ) : ℤ) = (i : ℤ) + 1 := by push_cast; ring
    have h1 := hF.cut.f_add ((0 : ℕ) : ℤ)
    have h2 := hF.cut.a_add ((0 : ℕ) : ℤ)
    rw [e] at h1 h2
    have := hF.pos
    exact ⟨0, Nat.zero_le _, h1, h2, by omega⟩

/-- The side glued to the side through which a piece of a fan structure enters its face is the
side through which the piece before it leaves its face. -/
theorem partner_entry (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) (j : ℤ) {g : F}
    {k : Fin 3} (hne : (g, k) ≠ (fβ j, aβ j)) (hs : lam.side g k = lam.side (fβ j) (aβ j)) :
    (g, k) = (fβ (j - 1), bβ (j - 1)) := by
  have h1 := hF.cut.side_eq (j - 1)
  have h2 := hF.cut.side_ne (j - 1)
  rw [sub_add_cancel] at h1 h2
  rcases lam.sideLeTwo (g, k) (fβ j, aβ j) (fβ (j - 1), bβ (j - 1)) hs h1.symm with h | h | h
  · exact absurd h hne
  · exact absurd h.symm h2
  · exact h

/-- The side glued to the side through which a piece of a fan structure leaves its face is the
side through which the piece after it enters its face. -/
theorem partner_exit (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) (j : ℤ) {g : F}
    {k : Fin 3} (hne : (g, k) ≠ (fβ j, bβ j)) (hs : lam.side g k = lam.side (fβ j) (bβ j)) :
    (g, k) = (fβ (j + 1), aβ (j + 1)) := by
  have h1 := hF.cut.side_eq j
  have h2 := hF.cut.side_ne j
  rcases lam.sideLeTwo (g, k) (fβ j, bβ j) (fβ (j + 1), aβ (j + 1)) hs h1 with h | h | h
  · exact absurd h hne
  · exact absurd h h2
  · exact h

end IsFanStructure

end IdealTriangulation

/-! ### The junction points of the re-routed curve -/

section Junction

variable {F : Type*} (m₀ : ℕ) (fβ : ℤ → F) (aβ bβ : ℤ → Fin 3) (Bh Bg : Fin 3 → ℝ)

open Classical in
/-- The index `i ≤ m₀` of a face `fβ i` of a fan. -/
def fanIndex (g : F) : ℕ :=
  if h : ∃ i : ℕ, i ≤ m₀ ∧ g = fβ i then h.choose else 0

open Classical in
/-- The junction point of a re-routed curve on the side `k` of the face `g`, where the curve
itself crosses this side at the point `p`.  On the side through which a piece of the fan
enters its face it is the corner at which this side ends, on the side through which a piece of
the fan leaves its face it is the corner at which this side starts (these are the ends of the
two sides away from the vertex of the fan), and on every other side it is the point `p`.  The
exception is the junction of a passage, flagged by `pass`: on the side through which the last
piece of the fan enters its face it is the point `Bh` where the fan crosses this side, and on
the glued side the corresponding point `Bg`. -/
def junctionPoint (g : F) (k : Fin 3) (p : Fin 3 → ℝ) (pass : Prop) : Fin 3 → ℝ :=
  if ∃ i : ℕ, i ≤ m₀ ∧ g = fβ i then
    if k = aβ (fanIndex m₀ fβ g) then
      if fanIndex m₀ fβ g = m₀ ∧ pass then Bh else Pi.single (k + 1) 1
    else if k = bβ (fanIndex m₀ fβ g) then
      if fanIndex m₀ fβ g + 1 = m₀ ∧ pass then Bg else Pi.single k 1
    else p
  else p

variable {m₀ fβ aβ bβ Bh Bg}

/-- The index of the face `fβ i` of the fan is `i`. -/
theorem fanIndex_eq (hinj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i') {i : ℕ}
    (hi : i ≤ m₀) : fanIndex m₀ fβ (fβ i) = i := by
  have h : ∃ i' : ℕ, i' ≤ m₀ ∧ fβ i = fβ i' := ⟨i, hi, rfl⟩
  rw [fanIndex, dif_pos h]
  exact (hinj _ _ hi h.choose_spec.1 h.choose_spec.2).symm

/-- The junction point on the side through which the piece `i` of the curve around the fan
enters its face. -/
theorem junctionPoint_entry (hinj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i')
    {i : ℕ} (hi : i ≤ m₀) (p : Fin 3 → ℝ) (pass : Prop) :
    junctionPoint m₀ fβ aβ bβ Bh Bg (fβ i) (aβ i) p pass =
      open Classical in if i = m₀ ∧ pass then Bh else Pi.single (aβ i + 1) 1 := by
  rw [junctionPoint, if_pos ⟨i, hi, rfl⟩, fanIndex_eq hinj hi, if_pos rfl]

/-- The junction point on the side through which the piece `i` of the curve around the fan
leaves its face. -/
theorem junctionPoint_exit (hinj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i')
    {i : ℕ} (hi : i ≤ m₀) (hne : bβ i ≠ aβ i) (p : Fin 3 → ℝ) (pass : Prop) :
    junctionPoint m₀ fβ aβ bβ Bh Bg (fβ i) (bβ i) p pass =
      open Classical in if i + 1 = m₀ ∧ pass then Bg else Pi.single (bβ i) 1 := by
  rw [junctionPoint, if_pos ⟨i, hi, rfl⟩, fanIndex_eq hinj hi, if_neg hne, if_pos rfl]

/-- The junction point on the side of a face of the fan which the curve around the fan does
not cross is the given point. -/
theorem junctionPoint_third (hinj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i')
    {i : ℕ} (hi : i ≤ m₀) {k : Fin 3} (h1 : k ≠ aβ i) (h2 : k ≠ bβ i) (p : Fin 3 → ℝ)
    (pass : Prop) : junctionPoint m₀ fβ aβ bβ Bh Bg (fβ i) k p pass = p := by
  rw [junctionPoint, if_pos ⟨i, hi, rfl⟩, fanIndex_eq hinj hi, if_neg h1, if_neg h2]

/-- The junction point on a side of a face outside the fan is the given point. -/
theorem junctionPoint_of_not {g : F} (hg : ¬ ∃ i : ℕ, i ≤ m₀ ∧ g = fβ i) (k : Fin 3)
    (p : Fin 3 → ℝ) (pass : Prop) : junctionPoint m₀ fβ aβ bβ Bh Bg g k p pass = p :=
  if_neg hg

/-- The junction points are points of the closed triangle. -/
theorem junctionPoint_mem (hBh : Bh ∈ stdSimplex ℝ (Fin 3)) (hBg : Bg ∈ stdSimplex ℝ (Fin 3))
    (g : F) (k : Fin 3) {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (pass : Prop) :
    junctionPoint m₀ fβ aβ bβ Bh Bg g k p pass ∈ stdSimplex ℝ (Fin 3) := by
  unfold junctionPoint
  split_ifs
  exacts [hBh, single_mem_stdSimplex ℝ _, hBg, single_mem_stdSimplex ℝ _, hp, hp]

end Junction

/-- The side `k` of the face `g` is a side through which a piece of the fan enters or leaves
its face. -/
def IsFanSide {F : Type*} (m₀ : ℕ) (fβ : ℤ → F) (aβ bβ : ℤ → Fin 3) (g : F) (k : Fin 3) :
    Prop :=
  ∃ i : ℕ, i ≤ m₀ ∧ g = fβ i ∧ (k = aβ i ∨ k = bβ i)

/-- The junction point on a side which the curve around the fan does not cross is the given
point. -/
theorem junctionPoint_of_not_isFanSide {F : Type*} {m₀ : ℕ} {fβ : ℤ → F} {aβ bβ : ℤ → Fin 3}
    {Bh Bg : Fin 3 → ℝ} (hinj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i') {g : F}
    {k : Fin 3} (h : ¬ IsFanSide m₀ fβ aβ bβ g k) (p : Fin 3 → ℝ) (pass : Prop) :
    junctionPoint m₀ fβ aβ bβ Bh Bg g k p pass = p := by
  by_cases hg : ∃ i : ℕ, i ≤ m₀ ∧ g = fβ i
  · obtain ⟨i, hi, rfl⟩ := hg
    exact junctionPoint_third hinj hi (fun e => h ⟨i, hi, rfl, Or.inl e⟩)
      (fun e => h ⟨i, hi, rfl, Or.inr e⟩) p pass
  · exact junctionPoint_of_not hg k p pass

namespace IdealTriangulation.IsFanStructure

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {β : ℝ → S} {m₀ : ℕ} {tβ : ℤ → ℝ} {fβ : ℤ → F} {aβ bβ : ℤ → Fin 3}
  {yβ : ℤ → ℝ → Fin 3 → ℝ}

/-- The side glued to a side of the fan is a side of the fan. -/
theorem isFanSide_of_glued (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {g g' : F}
    {k k' : Fin 3} (hne : (g, k) ≠ (g', k')) (hs : lam.side g k = lam.side g' k')
    (h' : IsFanSide m₀ fβ aβ bβ g' k') : IsFanSide m₀ fβ aβ bβ g k := by
  obtain ⟨i', hi', rfl, rfl | rfl⟩ := h'
  · have h1 := hF.partner_entry i' hne hs
    obtain ⟨i, hi, e1, e2, -⟩ := hF.exists_pred hi'
    rw [e1, e2] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨i, hi, rfl, Or.inr rfl⟩
  · have h1 := hF.partner_exit i' hne hs
    obtain ⟨i, hi, e1, e2, -⟩ := hF.exists_succ hi'
    rw [e1, e2] at h1
    obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
    exact ⟨i, hi, rfl, Or.inl rfl⟩

/-- **The junction points correspond under the gluings.**  If the points `p` and `p'` of two
glued sides correspond, so do the junction points of the re-routed curve on these sides. -/
theorem isSideFlip_junctionPoint (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {g g' : F}
    {k k' : Fin 3} (hne : (g, k) ≠ (g', k')) (hs : lam.side g k = lam.side g' k')
    {p p' : Fin 3 → ℝ} (hp : IsSideFlip k k' p p') (pass : Prop) :
    IsSideFlip k k'
      (junctionPoint m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) g k p pass)
      (junctionPoint m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) g' k' p' pass) := by
  classical
  by_cases hsp : IsFanSide m₀ fβ aβ bβ g k
  · obtain ⟨i, hi, rfl, rfl | rfl⟩ := hsp
    · -- the side through which the piece `i` enters its face
      have h1 := hF.partner_entry i (Ne.symm hne) hs.symm
      obtain ⟨i', hi', e1, e2, e3⟩ := hF.exists_pred hi
      rw [e1, e2] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [junctionPoint_entry hF.inj hi, junctionPoint_exit hF.inj hi' (hF.ne hi')]
      by_cases hc : i = m₀ ∧ pass
      · rw [if_pos hc, if_pos ⟨e3.1 hc.1, hc.2⟩]
        obtain ⟨rfl, -⟩ := hc
        have h2 := (hF.cut.isSideFlip_succ ((i : ℤ) - 1)).symm
        rw [sub_add_cancel] at h2
        have h3 : (i' : ℤ) = (i : ℤ) - 1 := by
          have := e3.1 rfl
          omega
        rw [h3]
        exact h2
      · rw [if_neg hc, if_neg fun h => hc ⟨e3.2 h.1, h.2⟩]
        exact isSideFlip_single_succ _ _
    · -- the side through which the piece `i` leaves its face
      have h1 := hF.partner_exit i (Ne.symm hne) hs.symm
      obtain ⟨i', hi', e1, e2, e3⟩ := hF.exists_succ hi
      rw [e1, e2] at h1
      obtain ⟨rfl, rfl⟩ := Prod.mk.inj h1
      rw [junctionPoint_exit hF.inj hi (hF.ne hi), junctionPoint_entry hF.inj hi']
      by_cases hc : i + 1 = m₀ ∧ pass
      · rw [if_pos hc, if_pos ⟨e3.1 hc.1, hc.2⟩]
        obtain ⟨hc1, -⟩ := hc
        have hi'm : i' = m₀ := e3.1 hc1
        subst hi'm
        have h2 := hF.cut.isSideFlip_succ ((i' : ℤ) - 1)
        rw [sub_add_cancel] at h2
        have h3 : (i : ℤ) = (i' : ℤ) - 1 := by omega
        rw [h3]
        exact h2
      · rw [if_neg hc, if_neg fun h => hc ⟨e3.2 h.1, h.2⟩]
        exact isSideFlip_single _ _
  · have hsp' : ¬ IsFanSide m₀ fβ aβ bβ g' k' := fun h =>
      hsp (hF.isFanSide_of_glued hne hs h)
    rw [junctionPoint_of_not_isFanSide hF.inj hsp, junctionPoint_of_not_isFanSide hF.inj hsp']
    exact hp

end IdealTriangulation.IsFanStructure

/-! ### Segments of the sides and the curve around the fan -/

namespace IsSmoothClosedTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V F E} {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U F E} {β : ℝ → U} {m₀ : ℕ} {tβ : ℤ → ℝ} {fβ : ℤ → F}
  {aβ bβ : ℤ → Fin 3} {yβ : ℤ → ℝ → Fin 3 → ℝ}

/-- A point of a side of a face of the fan over a point of the curve `β` around the fan is the
start or the end of the path of the piece of `β` in that face. -/
theorem fan_end_of_faceMap_eq (hST : IsSmoothClosedTriangulation o T lam)
    (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ} (hi : i ≤ m₀) {k : Fin 3}
    {x : stdSimplex ℝ (Fin 3)} (hx : (x : Fin 3 → ℝ) (k + 2) = 0) {s : ℝ}
    (h : T.faceMap (fβ i) x = (β s : S)) :
    (k = aβ i ∧ (x : Fin 3 → ℝ) = yβ i (tβ i)) ∨
      (k = bβ i ∧ (x : Fin 3 → ℝ) = yβ i (tβ ((i : ℤ) + 1))) := by
  obtain ⟨i', hg, hcase⟩ := hST.exists_end_of_faceMap_eq hF.cut hx h
  obtain ⟨e1, e2, e3, e4⟩ := hF.norm i' hi hg.symm
  rw [e1, e2, e3, e4] at hcase
  exact hcase

/-- A point of a closed triangle over a point of a curve of the punctured surface is not a
corner. -/
theorem ne_one_of_faceMap_eq (hST : IsSmoothClosedTriangulation o T lam) {g : F}
    {x : stdSimplex ℝ (Fin 3)} {p : U} (h : T.faceMap g x = (p : S)) (j : Fin 3) :
    (x : Fin 3 → ℝ) j ≠ 1 := by
  intro e
  have h1 : T.faceMap g x ∈ V := (T.faceMap_mem_iff g x).2 ⟨j, e⟩
  have h2 : (p : S) ∈ (U : Set S) := p.2
  rw [hST.coe_eq] at h2
  exact h2 (h ▸ h1)

/-- **A segment of a side towards a corner, and the curve around the fan.**  Let `X` be a
point of the side `k` of a face of the fan and `j` a corner of this side.  If a point of the
segment from `X` to the corner `j` lies over the curve `β` around the fan, then `β` crosses the
side `k` of this face, `X` is not the corner `j`, and if `X` is the point where `β` enters or
leaves the face, then the point of the segment is `X`. -/
theorem fan_segment (hST : IsSmoothClosedTriangulation o T lam)
    (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ} (hi : i ≤ m₀) {k j : Fin 3}
    (hj : j ≠ k + 2) {X : Fin 3 → ℝ} (hXk : X (k + 2) = 0) {c : ℝ}
    (hmem : (1 - c) • X + c • Pi.single j (1 : ℝ) ∈ stdSimplex ℝ (Fin 3))
    (h : T.faceMap (fβ i) ⟨(1 - c) • X + c • Pi.single j (1 : ℝ), hmem⟩ ∈
      range fun s => (β s : S)) :
    (k = aβ i ∨ k = bβ i) ∧ X ≠ Pi.single j 1 ∧
      (X = yβ i (tβ i) ∨ X = yβ i (tβ ((i : ℤ) + 1)) → c = 0) := by
  obtain ⟨s, hs⟩ := h
  have hpt : ((1 - c) • X + c • Pi.single j (1 : ℝ) : Fin 3 → ℝ) (k + 2) = 0 := by
    simp [hXk, Pi.single_eq_of_ne (Ne.symm hj)]
  have h1 := hST.fan_end_of_faceMap_eq hF hi (x := ⟨_, hmem⟩) hpt hs.symm
  have hne := hST.ne_one_of_faceMap_eq hs.symm
  refine ⟨h1.imp And.left And.left, ?_, ?_⟩
  · rintro rfl
    exact hne j (by simp)
  · intro hX
    have heq : (1 - c) • X + c • Pi.single j (1 : ℝ) = X := by
      rcases h1 with ⟨ka, e1⟩ | ⟨kb, e1⟩ <;> rcases hX with e2 | e2
      · exact e1.trans e2.symm
      · exfalso
        have h3 : X (aβ i + 2) = 0 := ka ▸ hXk
        have h4 : yβ i (tβ ((i : ℤ) + 1)) (bβ i + 2) = 0 := hF.cut.stop i
        have h5 := (hF.cut.lift i (tβ ((i : ℤ) + 1))
          ⟨(hF.cut.strictMono (lt_add_one _)).le, le_rfl⟩).1
        rw [← e2] at h4 h5
        exact hF.ne hi (side_unique h5 h4 h3)
      · exfalso
        have h3 : X (bβ i + 2) = 0 := kb ▸ hXk
        have h4 : yβ i (tβ i) (aβ i + 2) = 0 := hF.cut.start i
        have h5 := (hF.cut.lift i (tβ i)
          ⟨le_rfl, (hF.cut.strictMono (lt_add_one _)).le⟩).1
        rw [← e2] at h4 h5
        exact hF.ne hi (side_unique h5 h3 h4)
      · exact e1.trans e2.symm
    have h6 := congrFun heq j
    have h7 : X j ≠ 1 := by
      have := hne j
      rw [show ((⟨(1 - c) • X + c • Pi.single j (1 : ℝ), hmem⟩ : stdSimplex ℝ (Fin 3)) :
        Fin 3 → ℝ) = X from heq] at this
      exact this
    simp only [Pi.add_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul, mul_one] at h6
    have h8 : c * (1 - X j) = 0 := by linarith
    rcases mul_eq_zero.1 h8 with h9 | h9
    · exact h9
    · exact absurd (by linarith) h7

/-- **A route along two sides, and the curve around the fan.**  Let a route in a face of the
fan run from a point `P` of the side `k₁` to a corner `j` of this side and on to a point `Q` of
a side `k₂` with the same corner.  Suppose that each of the two ends either lies on a side
which the curve `β` around the fan does not cross, or is the corner `j`, or is the point where
`β` enters or leaves the face, in which case a condition `π₁`, resp. `π₂`, holds.  Then the
route meets `β` at most at its two ends, and only under the conditions `π₁`, resp. `π₂`. -/
theorem fan_route (hST : IsSmoothClosedTriangulation o T lam)
    (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ} (hi : i ≤ m₀) {P Q : Fin 3 → ℝ}
    {j k₁ k₂ : Fin 3} (hj₁ : j ≠ k₁ + 2) (hP₁ : P (k₁ + 2) = 0) {π₁ : Prop}
    (hP : (k₁ ≠ aβ i ∧ k₁ ≠ bβ i) ∨ P = Pi.single j 1 ∨
      (π₁ ∧ (P = yβ i (tβ i) ∨ P = yβ i (tβ ((i : ℤ) + 1)))))
    (hj₂ : j ≠ k₂ + 2) (hQ₂ : Q (k₂ + 2) = 0) {π₂ : Prop}
    (hQ : (k₂ ≠ aβ i ∧ k₂ ≠ bβ i) ∨ Q = Pi.single j 1 ∨
      (π₂ ∧ (Q = yβ i (tβ i) ∨ Q = yβ i (tβ ((i : ℤ) + 1)))))
    {t₀ t₁ s : ℝ} (ht : t₀ < t₁)
    (hmem : route P (Pi.single j 1) Q t₀ t₁ s ∈ stdSimplex ℝ (Fin 3))
    (h : T.faceMap (fβ i) ⟨route P (Pi.single j 1) Q t₀ t₁ s, hmem⟩ ∈
      range fun s => (β s : S)) :
    (s = t₀ ∧ π₁) ∨ (s = t₁ ∧ π₂) := by
  have hpos : 0 < t₁ - t₀ := sub_pos.2 ht
  obtain ⟨s', hs'⟩ := h
  by_cases hle : (s - t₀) / (t₁ - t₀) ≤ 1 / 2
  · have hr : route P (Pi.single j 1) Q t₀ t₁ s =
        (1 - 2 * ((s - t₀) / (t₁ - t₀))) • P + (2 * ((s - t₀) / (t₁ - t₀))) • Pi.single j 1 :=
      if_pos hle
    have hmem' := hr ▸ hmem
    obtain ⟨h1, h2, h3⟩ := hST.fan_segment hF hi hj₁ hP₁ hmem'
      ⟨s', hs'.trans (congrArg _ (Subtype.ext hr))⟩
    rcases hP with hP | hP | ⟨hπ, hP⟩
    · rcases h1 with h1 | h1
      · exact absurd h1 hP.1
      · exact absurd h1 hP.2
    · exact absurd hP h2
    · refine Or.inl ⟨?_, hπ⟩
      have h4 : (s - t₀) / (t₁ - t₀) = 0 := by linarith [h3 hP]
      rcases div_eq_zero_iff.1 h4 with h5 | h5
      · linarith
      · exact absurd h5 hpos.ne'
  · have hr : route P (Pi.single j 1) Q t₀ t₁ s =
        (1 - (2 - 2 * ((s - t₀) / (t₁ - t₀)))) • Q +
          (2 - 2 * ((s - t₀) / (t₁ - t₀))) • Pi.single j 1 := by
      rw [route, if_neg hle, add_comm]
      congr 2
      ring
    have hmem' := hr ▸ hmem
    obtain ⟨h1, h2, h3⟩ := hST.fan_segment hF hi hj₂ hQ₂ hmem'
      ⟨s', hs'.trans (congrArg _ (Subtype.ext hr))⟩
    rcases hQ with hQ | hQ | ⟨hπ, hQ⟩
    · rcases h1 with h1 | h1
      · exact absurd h1 hQ.1
      · exact absurd h1 hQ.2
    · exact absurd hQ h2
    · refine Or.inr ⟨?_, hπ⟩
      have h4 : (s - t₀) / (t₁ - t₀) = 1 := by linarith [h3 hQ]
      have h5 := (div_eq_one_iff_eq hpos.ne').1 h4
      linarith

end IsSmoothClosedTriangulation

/-! ### The re-routed pieces -/

section Data

variable {F : Type*} (m₀ : ℕ) (fβ : ℤ → F) (aβ bβ : ℤ → Fin 3) (Bh Bg : Fin 3 → ℝ)
  (t : ℤ → ℝ) (f : ℤ → F) (a b : ℤ → Fin 3) (y : ℤ → ℝ → Fin 3 → ℝ)

/-- The junction between the pieces `κ - 1` and `κ` of a cut curve is a *passage*: the piece
`κ - 1` enters the last face of the fan through the side `aβ m₀ + 2`, away from the curve
around the fan, or the piece `κ` leaves the last face through that side. -/
def IsFanPassage (κ : ℤ) : Prop :=
  (f (κ - 1) = fβ m₀ ∧ a (κ - 1) = aβ m₀ + 2) ∨ (f κ = fβ m₀ ∧ b κ = aβ m₀ + 2)

/-- The piece `κ` of a cut curve lies in a face of the fan. -/
def IsFanPiece (κ : ℤ) : Prop :=
  ∃ i : ℕ, i ≤ m₀ ∧ f κ = fβ i

/-- The point at which the piece `κ` of the re-routed curve starts. -/
def fanStart (κ : ℤ) : Fin 3 → ℝ :=
  junctionPoint m₀ fβ aβ bβ Bh Bg (f κ) (a κ) (y κ (t κ)) (IsFanPassage m₀ fβ aβ f a b κ)

/-- The point at which the piece `κ` of the re-routed curve ends. -/
def fanStop (κ : ℤ) : Fin 3 → ℝ :=
  junctionPoint m₀ fβ aβ bβ Bh Bg (f κ) (b κ) (y κ (t (κ + 1)))
    (IsFanPassage m₀ fβ aβ f a b (κ + 1))

open Classical in
/-- The corner through which the piece `κ` of the re-routed curve runs, if it lies in a face
of the fan: in the faces before the last one, the corner at which the side starts through
which the curve around the fan leaves; in the last face, the corner at which the side starts
through which the curve around the fan enters if the piece starts or ends on the side away
from that curve, and the point at which the piece starts otherwise. -/
def fanMid (κ : ℤ) : Fin 3 → ℝ :=
  if f κ = fβ m₀ then
    if a κ = aβ m₀ + 2 ∨ b κ = aβ m₀ + 2 then Pi.single (aβ m₀) 1
    else fanStart m₀ fβ aβ bβ Bh Bg t f a b y κ
  else Pi.single (bβ (fanIndex m₀ fβ (f κ))) 1

variable {m₀ fβ aβ bβ Bh Bg t f a b y}

/-- Passages are periodic. -/
theorem isFanPassage_add {m : ℕ} (hf : ∀ κ, f (κ + m) = f κ) (ha : ∀ κ, a (κ + m) = a κ)
    (hb : ∀ κ, b (κ + m) = b κ) (κ : ℤ) :
    IsFanPassage m₀ fβ aβ f a b (κ + m) ↔ IsFanPassage m₀ fβ aβ f a b κ := by
  unfold IsFanPassage
  rw [show κ + (m : ℤ) - 1 = κ - 1 + m by ring, hf, hf, ha, hb]

/-- The pieces in the faces of the fan are periodic. -/
theorem isFanPiece_add {m : ℕ} (hf : ∀ κ, f (κ + m) = f κ) (κ : ℤ) :
    IsFanPiece m₀ fβ f (κ + m) ↔ IsFanPiece m₀ fβ f κ := by
  unfold IsFanPiece
  rw [hf]

/-- The starting points of the re-routed pieces are periodic. -/
theorem fanStart_add {m : ℕ} (hf : ∀ κ, f (κ + m) = f κ) (ha : ∀ κ, a (κ + m) = a κ)
    (hb : ∀ κ, b (κ + m) = b κ) (ht : ∀ κ, t (κ + m) = t κ + 1)
    (hy : ∀ κ s, y (κ + m) (s + 1) = y κ s) (κ : ℤ) :
    fanStart m₀ fβ aβ bβ Bh Bg t f a b y (κ + m) = fanStart m₀ fβ aβ bβ Bh Bg t f a b y κ := by
  unfold fanStart
  rw [hf, ha, ht, hy, propext (isFanPassage_add hf ha hb κ)]

/-- The end points of the re-routed pieces are periodic. -/
theorem fanStop_add {m : ℕ} (hf : ∀ κ, f (κ + m) = f κ) (ha : ∀ κ, a (κ + m) = a κ)
    (hb : ∀ κ, b (κ + m) = b κ) (ht : ∀ κ, t (κ + m) = t κ + 1)
    (hy : ∀ κ s, y (κ + m) (s + 1) = y κ s) (κ : ℤ) :
    fanStop m₀ fβ aβ bβ Bh Bg t f a b y (κ + m) = fanStop m₀ fβ aβ bβ Bh Bg t f a b y κ := by
  unfold fanStop
  have e : κ + (m : ℤ) + 1 = κ + 1 + m := by ring
  rw [hf, hb, e, ht, hy, propext (isFanPassage_add hf ha hb (κ + 1))]

/-- The corners of the re-routed pieces are periodic. -/
theorem fanMid_add {m : ℕ} (hf : ∀ κ, f (κ + m) = f κ) (ha : ∀ κ, a (κ + m) = a κ)
    (hb : ∀ κ, b (κ + m) = b κ) (ht : ∀ κ, t (κ + m) = t κ + 1)
    (hy : ∀ κ s, y (κ + m) (s + 1) = y κ s) (κ : ℤ) :
    fanMid m₀ fβ aβ bβ Bh Bg t f a b y (κ + m) = fanMid m₀ fβ aβ bβ Bh Bg t f a b y κ := by
  unfold fanMid
  rw [hf, ha, hb, fanStart_add hf ha hb ht hy]

/-- The junction after the piece `κ` is a passage if the piece `κ` is a forward passage or the
piece `κ + 1` is a backward passage. -/
theorem isFanPassage_succ (κ : ℤ) :
    IsFanPassage m₀ fβ aβ f a b (κ + 1) ↔ (f κ = fβ m₀ ∧ a κ = aβ m₀ + 2) ∨
      (f (κ + 1) = fβ m₀ ∧ b (κ + 1) = aβ m₀ + 2) := by
  rw [IsFanPassage, add_sub_cancel_right]

end Data

/-! ### Passages -/

namespace IdealTriangulation.IsFanStructure

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {β : ℝ → S} {m₀ : ℕ} {tβ : ℤ → ℝ} {fβ : ℤ → F} {aβ bβ : ℤ → Fin 3}
  {yβ : ℤ → ℝ → Fin 3 → ℝ} {γ : ℝ → S} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3}
  {y : ℤ → ℝ → Fin 3 → ℝ}

/-- The face before the last face of the fan is not the last face. -/
theorem f_pred_ne (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) :
    fβ ((m₀ : ℤ) - 1) ≠ fβ m₀ := by
  have hpos := hF.pos
  have e : ((m₀ : ℤ) - 1) = ((m₀ - 1 : ℕ) : ℤ) := by omega
  rw [e]
  intro h
  have := hF.inj (m₀ - 1) m₀ (by omega) le_rfl h
  omega

/-- A piece of a cut curve which leaves the last face of the fan through the side through
which the curve around the fan enters it is followed by a piece in the face before, which
starts on the side through which the curve around the fan leaves that face. -/
theorem succ_of_exit (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ)
    (hγ : lam.IsCutStructure γ m t f a b y) {κ : ℤ} (h1 : f κ = fβ m₀) (h2 : b κ = aβ m₀) :
    f (κ + 1) = fβ ((m₀ : ℤ) - 1) ∧ a (κ + 1) = bβ ((m₀ : ℤ) - 1) := by
  have hne := hγ.side_ne κ
  have hs := hγ.side_eq κ
  rw [h1, h2] at hne hs
  exact Prod.mk.inj (hF.partner_entry m₀ (Ne.symm hne) hs.symm)

/-- A piece of a cut curve which enters the last face of the fan through the side through
which the curve around the fan enters it follows a piece in the face before, which ends on the
side through which the curve around the fan leaves that face. -/
theorem pred_of_entry (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ)
    (hγ : lam.IsCutStructure γ m t f a b y) {κ : ℤ} (h1 : f (κ + 1) = fβ m₀)
    (h2 : a (κ + 1) = aβ m₀) :
    f κ = fβ ((m₀ : ℤ) - 1) ∧ b κ = bβ ((m₀ : ℤ) - 1) := by
  have hne := hγ.side_ne κ
  have hs := hγ.side_eq κ
  rw [h1, h2] at hne hs
  exact Prod.mk.inj (hF.partner_entry m₀ hne hs)

omit [TopologicalSpace S] in
/-- A forward passage leaves the last face of the fan through the side through which the
curve around the fan enters it. -/
theorem exit_of_forward (hab : ∀ κ, a κ ≠ b κ)
    (h0 : ∀ κ, f κ = fβ m₀ → ¬ (a κ = aβ m₀ + 2 ∧ b κ = aβ m₀ + 1) ∧
      ¬ (a κ = aβ m₀ + 1 ∧ b κ = aβ m₀ + 2)) {κ : ℤ} (h1 : f κ = fβ m₀)
    (h2 : a κ = aβ m₀ + 2) : b κ = aβ m₀ := by
  have h3 := hab κ
  have h4 := (h0 κ h1).1
  generalize aβ m₀ = e at h2 h4 ⊢
  generalize a κ = x at h2 h3 h4
  generalize b κ = z at h3 h4 ⊢
  revert e x z
  decide

omit [TopologicalSpace S] in
/-- A backward passage enters the last face of the fan through the side through which the
curve around the fan enters it. -/
theorem entry_of_backward (hab : ∀ κ, a κ ≠ b κ)
    (h0 : ∀ κ, f κ = fβ m₀ → ¬ (a κ = aβ m₀ + 2 ∧ b κ = aβ m₀ + 1) ∧
      ¬ (a κ = aβ m₀ + 1 ∧ b κ = aβ m₀ + 2)) {κ : ℤ} (h1 : f κ = fβ m₀)
    (h2 : b κ = aβ m₀ + 2) : a κ = aβ m₀ := by
  have h3 := hab κ
  have h4 := (h0 κ h1).2
  generalize aβ m₀ = e at h2 h4 ⊢
  generalize a κ = x at h3 h4 ⊢
  generalize b κ = z at h2 h3 h4
  revert e x z
  decide

/-- The start of a piece in the last face of the fan which does not leave through the side
away from the curve around the fan is not a passage. -/
theorem not_isFanPassage (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ)
    (hγ : lam.IsCutStructure γ m t f a b y) (hab : ∀ κ, a κ ≠ b κ)
    (h0 : ∀ κ, f κ = fβ m₀ → ¬ (a κ = aβ m₀ + 2 ∧ b κ = aβ m₀ + 1) ∧
      ¬ (a κ = aβ m₀ + 1 ∧ b κ = aβ m₀ + 2)) {κ : ℤ} (h1 : f κ = fβ m₀)
    (h2 : b κ ≠ aβ m₀ + 2) : ¬ IsFanPassage m₀ fβ aβ f a b κ := by
  rintro (⟨h3, h4⟩ | ⟨-, h4⟩)
  · have h5 := exit_of_forward hab h0 h3 h4
    have h6 := (hF.succ_of_exit hγ h3 h5).1
    rw [sub_add_cancel, h1] at h6
    exact hF.f_pred_ne h6.symm
  · exact h2 h4

/-- The end of a piece in the last face of the fan which leaves through the side through which
the curve around the fan enters, and does not start on the side away from that curve, is not a
passage. -/
theorem not_isFanPassage_succ (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ)
    (hγ : lam.IsCutStructure γ m t f a b y) {κ : ℤ} (h1 : f κ = fβ m₀)
    (h2 : a κ ≠ aβ m₀ + 2) (h3 : b κ = aβ m₀) : ¬ IsFanPassage m₀ fβ aβ f a b (κ + 1) := by
  rintro (⟨-, h4⟩ | ⟨h4, -⟩)
  · rw [add_sub_cancel_right] at h4
    exact h2 h4
  · have h6 := (hF.succ_of_exit hγ h1 h3).1
    exact hF.f_pred_ne (h6.symm.trans h4)

/-- **The junction points in the faces before the last one.**  In a face `fβ i`, `i < m₀`, of
the fan, the junction point on any side lies on a side `k` which contains the corner at which
the side `bβ i` starts; either the curve around the fan does not cross the side `k`, or the
junction point is that corner, or the junction is flagged and the junction point is the point
where the curve around the fan leaves the face. -/
theorem junctionPoint_corner (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {i : ℕ}
    (hi : i < m₀) (k' : Fin 3) {p : Fin 3 → ℝ} (hp : p (k' + 2) = 0) (flag : Prop) :
    ∃ k, bβ i ≠ k + 2 ∧
      junctionPoint m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) (fβ i) k' p flag
        (k + 2) = 0 ∧
      ((k ≠ aβ i ∧ k ≠ bβ i) ∨
        junctionPoint m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) (fβ i) k' p flag =
          Pi.single (bβ i) 1 ∨
        (flag ∧
          (junctionPoint m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) (fβ i) k' p flag =
              yβ i (tβ i) ∨
            junctionPoint m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) (fβ i) k' p flag =
              yβ i (tβ ((i : ℤ) + 1))))) := by
  classical
  have hb := hF.exit i hi
  have d1 : ∀ l : Fin 3, l + 2 ≠ l + 1 + 2 := by decide
  have d2 : ∀ l : Fin 3, l + 1 ≠ l := by decide
  have d3 : ∀ l : Fin 3, l + 1 ≠ l + 2 := by decide
  have d4 : ∀ l : Fin 3, l ≠ l + 2 := by decide
  have d5 : ∀ l : Fin 3, l + 1 + 2 = l := by decide
  by_cases h1 : k' = aβ i
  · subst h1
    rw [junctionPoint_entry hF.inj hi.le, if_neg fun h => absurd h.1 hi.ne]
    refine ⟨aβ i + 1, ?_, ?_, Or.inl ⟨d2 _, ?_⟩⟩
    · rw [hb]
      exact d1 _
    · rw [d5]
      exact Pi.single_eq_of_ne (d2 _).symm _
    · rw [hb]
      exact d3 _
  · by_cases h2 : k' = bβ i
    · subst h2
      rw [junctionPoint_exit hF.inj hi.le (hF.ne hi.le)]
      by_cases hc : i + 1 = m₀ ∧ flag
      · rw [if_pos hc]
        have e : yβ ((m₀ : ℤ) - 1) (tβ m₀) = yβ i (tβ ((i : ℤ) + 1)) := by
          have e1 : (m₀ : ℤ) = (i : ℤ) + 1 := by
            have := hc.1
            omega
          rw [e1, add_sub_cancel_right]
        refine ⟨bβ i, d4 _, ?_, Or.inr (Or.inr ⟨hc.2, Or.inr e⟩)⟩
        rw [e]
        exact hF.cut.stop i
      · rw [if_neg hc]
        exact ⟨bβ i, d4 _, Pi.single_eq_of_ne (d4 _).symm _, Or.inr (Or.inl rfl)⟩
    · rw [junctionPoint_third hF.inj hi.le h1 h2]
      refine ⟨k', ?_, hp, Or.inl ⟨h1, h2⟩⟩
      rw [hb]
      exact fun e => h1 (add_right_cancel e).symm

/-- The junction point of a flagged junction on the side through which the curve around the
fan leaves the face before the last one. -/
theorem junctionPoint_pred (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {Bh Bg : Fin 3 → ℝ}
    (p : Fin 3 → ℝ) {flag : Prop} (hflag : flag) :
    junctionPoint m₀ fβ aβ bβ Bh Bg (fβ ((m₀ : ℤ) - 1)) (bβ ((m₀ : ℤ) - 1)) p flag = Bg := by
  classical
  have hpos := hF.pos
  have e : ((m₀ : ℤ) - 1) = ((m₀ - 1 : ℕ) : ℤ) := by omega
  rw [e, junctionPoint_exit hF.inj (by omega) (hF.ne (by omega)),
    if_pos ⟨by omega, hflag⟩]

/-- The junction point of a flagged junction on the side through which the curve around the
fan enters the last face. -/
theorem junctionPoint_last (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {Bh Bg : Fin 3 → ℝ}
    (p : Fin 3 → ℝ) {flag : Prop} (hflag : flag) :
    junctionPoint m₀ fβ aβ bβ Bh Bg (fβ m₀) (aβ m₀) p flag = Bh := by
  classical
  rw [junctionPoint_entry hF.inj le_rfl, if_pos ⟨rfl, hflag⟩]

/-- In the face before the last one, the re-routed piece runs through the corner at which the
side starts through which the curve around the fan leaves. -/
theorem fanMid_pred (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) {Bh Bg : Fin 3 → ℝ} {κ : ℤ}
    (h : f κ = fβ ((m₀ : ℤ) - 1)) :
    fanMid m₀ fβ aβ bβ Bh Bg t f a b y κ = Pi.single (bβ ((m₀ : ℤ) - 1)) 1 := by
  classical
  have hpos := hF.pos
  have e : ((m₀ : ℤ) - 1) = ((m₀ - 1 : ℕ) : ℤ) := by omega
  rw [fanMid, if_neg (by rw [h]; exact hF.f_pred_ne), h, e, fanIndex_eq hF.inj (by omega)]

omit [TopologicalSpace S] in
/-- In the last face, a passage runs through the corner at which the side starts through which
the curve around the fan enters. -/
theorem fanMid_of_passage {Bh Bg : Fin 3 → ℝ} {κ : ℤ} (h1 : f κ = fβ m₀)
    (h2 : a κ = aβ m₀ + 2 ∨ b κ = aβ m₀ + 2) :
    fanMid m₀ fβ aβ bβ Bh Bg t f a b y κ = Pi.single (aβ m₀) 1 := by
  classical
  rw [fanMid, if_pos h1, if_pos h2]

end IdealTriangulation.IsFanStructure

/-! ### The re-routed curve -/

namespace IsSmoothClosedTriangulation

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S}
  {T : PuncturedIdealTriangulation S V F E} {U : TopologicalSpace.Opens S}
  {lam : IdealTriangulation U F E} {β : ℝ → U} {m₀ : ℕ} {tβ : ℤ → ℝ} {fβ : ℤ → F}
  {aβ bβ : ℤ → Fin 3} {yβ : ℤ → ℝ → Fin 3 → ℝ} {γ : ℝ → U} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F}
  {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}

open IdealTriangulation.IsFanStructure in
/-- **A re-routed piece in a face of the fan meets the curve around the fan only at
passages.**  The route of a piece of the re-routed curve in a face of the fan meets the curve
`β` around the fan at most at its two ends, and only if these are passages. -/
theorem fan_off (hST : IsSmoothClosedTriangulation o T lam)
    (hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ) (hγ : lam.IsCutStructure γ m t f a b y)
    (hab : ∀ κ, a κ ≠ b κ)
    (h0 : ∀ κ, f κ = fβ m₀ → ¬ (a κ = aβ m₀ + 2 ∧ b κ = aβ m₀ + 1) ∧
      ¬ (a κ = aβ m₀ + 1 ∧ b κ = aβ m₀ + 2)) {κ : ℤ} {i : ℕ} (hi : i ≤ m₀)
    (hκ : f κ = fβ i) {s : ℝ}
    (hmem : route (fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ)
      (fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ)
      (fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ) (t κ)
      (t (κ + 1)) s ∈ stdSimplex ℝ (Fin 3))
    (h : T.faceMap (f κ) ⟨_, hmem⟩ ∈ range fun s => (β s : S)) :
    (s = t κ ∧ IsFanPassage m₀ fβ aβ f a b κ) ∨
      (s = t (κ + 1) ∧ IsFanPassage m₀ fβ aβ f a b (κ + 1)) := by
  classical
  have htt := hγ.strictMono (lt_add_one κ)
  have key : ∀ {P Q : Fin 3 → ℝ} {j k₁ k₂ : Fin 3},
      fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ = P →
      fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ = Pi.single j 1 →
      fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ = Q →
      j ≠ k₁ + 2 → P (k₁ + 2) = 0 →
      ((k₁ ≠ aβ i ∧ k₁ ≠ bβ i) ∨ P = Pi.single j 1 ∨
        (IsFanPassage m₀ fβ aβ f a b κ ∧ (P = yβ i (tβ i) ∨ P = yβ i (tβ ((i : ℤ) + 1))))) →
      j ≠ k₂ + 2 → Q (k₂ + 2) = 0 →
      ((k₂ ≠ aβ i ∧ k₂ ≠ bβ i) ∨ Q = Pi.single j 1 ∨
        (IsFanPassage m₀ fβ aβ f a b (κ + 1) ∧
          (Q = yβ i (tβ i) ∨ Q = yβ i (tβ ((i : ℤ) + 1))))) →
      (s = t κ ∧ IsFanPassage m₀ fβ aβ f a b κ) ∨
        (s = t (κ + 1) ∧ IsFanPassage m₀ fβ aβ f a b (κ + 1)) := by
    intro P Q j k₁ k₂ eP eM eQ hj₁ hP₁ hP hj₂ hQ₂ hQ
    have hr : route (fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ)
        (fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ)
        (fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ) (t κ)
        (t (κ + 1)) s = route P (Pi.single j 1) Q (t κ) (t (κ + 1)) s := by
      rw [eP, eM, eQ]
    obtain ⟨s', hs'⟩ := h
    refine hST.fan_route hF hi hj₁ hP₁ hP hj₂ hQ₂ hQ htt (hr ▸ hmem) ⟨s', hs'.trans ?_⟩
    rw [hκ]
    exact congrArg _ (Subtype.ext hr)
  have d1 : ∀ l : Fin 3, l ≠ l + 2 + 2 := by decide
  have d2 : ∀ l : Fin 3, l + 2 ≠ l := by decide
  have d3 : ∀ l : Fin 3, l + 2 ≠ l + 1 := by decide
  have d4 : ∀ l : Fin 3, l ≠ l + 2 := by decide
  have d5 : ∀ l x : Fin 3, x ≠ l → x ≠ l + 2 → x = l + 1 := by decide
  rcases Nat.lt_or_ge i m₀ with hi' | hi'
  · -- a face before the last one
    have hne : f κ ≠ fβ m₀ := by
      rw [hκ]
      exact fun h => hi'.ne (hF.inj i m₀ hi le_rfl h)
    have eM : fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
        Pi.single (bβ i) 1 := by
      rw [fanMid, if_neg hne, hκ, fanIndex_eq hF.inj hi]
    obtain ⟨k₁, hj₁, hP₁, hP⟩ := hF.junctionPoint_corner hi' (a κ) (hγ.start κ)
      (IsFanPassage m₀ fβ aβ f a b κ)
    obtain ⟨k₂, hj₂, hQ₂, hQ⟩ := hF.junctionPoint_corner hi' (b κ) (hγ.stop κ)
      (IsFanPassage m₀ fβ aβ f a b (κ + 1))
    exact key (by rw [fanStart, hκ]) eM (by rw [fanStop, hκ]) hj₁ hP₁ hP hj₂ hQ₂ hQ
  · -- the last face
    obtain rfl : m₀ = i := le_antisymm hi' hi
    have hl := hF.last
    by_cases hfw : a κ = aβ m₀ + 2
    · -- a forward passage
      have hbe := exit_of_forward hab h0 hκ hfw
      have eM : fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
          Pi.single (aβ m₀) 1 := by
        rw [fanMid, if_pos hκ, if_pos (Or.inl hfw)]
      have eP : fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
          y κ (t κ) := by
        rw [fanStart, hκ, hfw]
        exact junctionPoint_third hF.inj le_rfl (d2 _) (by rw [hl]; exact d3 _) _ _
      have hpass : IsFanPassage m₀ fβ aβ f a b (κ + 1) :=
        Or.inl ⟨by rw [add_sub_cancel_right]; exact hκ, by rw [add_sub_cancel_right]; exact hfw⟩
      have eQ : fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
          yβ m₀ (tβ m₀) := by
        rw [fanStop, hκ, hbe, junctionPoint_entry hF.inj le_rfl, if_pos ⟨rfl, hpass⟩]
      refine key eP eM eQ (k₁ := aβ m₀ + 2) (k₂ := aβ m₀) (d1 _) ?_
        (Or.inl ⟨d2 _, by rw [hl]; exact d3 _⟩) (d4 _) (hF.cut.start m₀)
        (Or.inr (Or.inr ⟨hpass, Or.inl rfl⟩))
      have := hγ.start κ
      rw [hfw] at this
      exact this
    · by_cases hbw : b κ = aβ m₀ + 2
      · -- a backward passage
        have hae := entry_of_backward hab h0 hκ hbw
        have eM : fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
            Pi.single (aβ m₀) 1 := by
          rw [fanMid, if_pos hκ, if_pos (Or.inr hbw)]
        have hpass : IsFanPassage m₀ fβ aβ f a b κ := Or.inr ⟨hκ, hbw⟩
        have eP : fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
            yβ m₀ (tβ m₀) := by
          rw [fanStart, hκ, hae, junctionPoint_entry hF.inj le_rfl, if_pos ⟨rfl, hpass⟩]
        have eQ : fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
            y κ (t (κ + 1)) := by
          rw [fanStop, hκ, hbw]
          exact junctionPoint_third hF.inj le_rfl (d2 _) (by rw [hl]; exact d3 _) _ _
        refine key eP eM eQ (k₁ := aβ m₀) (k₂ := aβ m₀ + 2) (d4 _) (hF.cut.start m₀)
          (Or.inr (Or.inr ⟨hpass, Or.inl rfl⟩)) (d1 _) ?_
          (Or.inl ⟨d2 _, by rw [hl]; exact d3 _⟩)
        have := hγ.stop κ
        rw [hbw] at this
        exact this
      · -- a piece around the corner cut off by the curve around the fan
        have hmm : ¬ (m₀ + 1 = m₀ ∧ IsFanPassage m₀ fβ aβ f a b κ) := fun h => by omega
        have hmm' : ¬ (m₀ + 1 = m₀ ∧ IsFanPassage m₀ fβ aβ f a b (κ + 1)) := fun h => by omega
        have eP : fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
            Pi.single (aβ m₀ + 1) 1 := by
          by_cases hae : a κ = aβ m₀
          · rw [fanStart, hκ, hae, junctionPoint_entry hF.inj le_rfl,
              if_neg fun h => hF.not_isFanPassage hγ hab h0 hκ hbw h.2]
          · have hae' : a κ = bβ m₀ := by
              rw [hl]
              exact d5 _ _ hae hfw
            rw [fanStart, hκ, hae', junctionPoint_exit hF.inj le_rfl (hF.ne le_rfl),
              if_neg hmm, hl]
        have eQ : fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
            Pi.single (aβ m₀ + 1) 1 := by
          by_cases hbe : b κ = aβ m₀
          · rw [fanStop, hκ, hbe, junctionPoint_entry hF.inj le_rfl,
              if_neg fun h => hF.not_isFanPassage_succ hγ hκ hfw hbe h.2]
          · have hbe' : b κ = bβ m₀ := by
              rw [hl]
              exact d5 _ _ hbe hbw
            rw [fanStop, hκ, hbe', junctionPoint_exit hF.inj le_rfl (hF.ne le_rfl),
              if_neg hmm', hl]
        have eM : fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y κ =
            Pi.single (aβ m₀ + 1) 1 := by
          rw [fanMid, if_pos hκ, if_neg (not_or.2 ⟨hfw, hbw⟩), eP]
        have d6 : ∀ l : Fin 3, l + 1 ≠ l + 2 := by decide
        exact key eP eM eQ (k₁ := aβ m₀) (k₂ := aβ m₀) (d6 _)
          (Pi.single_eq_of_ne (d6 _).symm _) (Or.inr (Or.inl rfl)) (d6 _)
          (Pi.single_eq_of_ne (d6 _).symm _) (Or.inr (Or.inl rfl))

end IsSmoothClosedTriangulation

section Reroute

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*}
  {o : Manifold.Orientation (𝓡∂ 2) S} {V : Set S} {T : PuncturedIdealTriangulation S V F E}
  {U : TopologicalSpace.Opens S} {lam : IdealTriangulation U F E}

open IdealTriangulation.IsFanStructure in
/-- **Re-routing a cut curve around a fan.**  Let the closed curve `β` of the punctured surface
run around a fan, with its last piece in the face `fβ m₀` from the side `aβ m₀` to the side
`aβ m₀ + 1`, and let `γ` be a cut closed curve without returns, no piece of which runs in the
face `fβ m₀` between the sides `aβ m₀ + 2` and `aβ m₀ + 1`.  Then `γ` is freely homotopic, in
the closed surface, to a closed curve `Λ` which is cut into pieces `z κ` in the closed triangles
at the times and in the faces of `γ`, such that

* the junction points of consecutive pieces correspond under the gluings of the sides;
* `Λ` meets `β` only at the junctions next to a piece of `γ` which crosses the face `fβ m₀`
  from the side `aβ m₀ + 2` to the side `aβ m₀` (a forward passage) or back (a backward
  passage);
* at the junction after a forward passage, `Λ` crosses `β` at the point where `β` crosses the
  side `aβ m₀` of the face `fβ m₀`: just before it runs along the part of this side before
  that point, just after along the part behind it; at the junction before a backward passage
  it does so in the opposite direction. -/
theorem IsSmoothClosedTriangulation.exists_reroute
    (hST : IsSmoothClosedTriangulation o T lam) {β : ℝ → U} {m₀ : ℕ} (hm₀ : 0 < m₀)
    {tβ : ℤ → ℝ} {fβ : ℤ → F} {aβ bβ : ℤ → Fin 3} {yβ : ℤ → ℝ → Fin 3 → ℝ}
    (hβ : lam.IsCutStructure β (m₀ + 1) tβ fβ aβ bβ yβ)
    (hβb : ∀ i : ℕ, i < m₀ → bβ i = aβ i + 2) (hβm : bβ m₀ = aβ m₀ + 1)
    (hβinj : ∀ i i' : ℕ, i ≤ m₀ → i' ≤ m₀ → fβ i = fβ i' → i = i')
    {γ : ℝ → U} {m : ℕ} {t : ℤ → ℝ} {f : ℤ → F} {a b : ℤ → Fin 3} {y : ℤ → ℝ → Fin 3 → ℝ}
    (hγ : lam.IsCutStructure γ m t f a b y) (hab : ∀ κ, a κ ≠ b κ)
    (h0 : ∀ κ, f κ = fβ m₀ → ¬ (a κ = aβ m₀ + 2 ∧ b κ = aβ m₀ + 1) ∧
      ¬ (a κ = aβ m₀ + 1 ∧ b κ = aβ m₀ + 2)) (x₀ : S) :
    ∃ (Λ : ℝ → S) (z : ℤ → ℝ → Fin 3 → ℝ),
      T.IsPiecewiseLift Λ m t f z ∧
      LoopHomotopic (fun s => (γ s : S)) Λ ∧
      (∀ κ, IsSideFlip (b κ) (a (κ + 1)) (z κ (t (κ + 1))) (z (κ + 1) (t (κ + 1)))) ∧
      (∀ κ, ∀ s ∈ Icc (t κ) (t (κ + 1)), (Λ s ∈ range fun s => (β s : S)) →
        (s = t κ ∧ ((f (κ - 1) = fβ m₀ ∧ a (κ - 1) = aβ m₀ + 2) ∨
          (f κ = fβ m₀ ∧ b κ = aβ m₀ + 2))) ∨
        (s = t (κ + 1) ∧ ((f κ = fβ m₀ ∧ a κ = aβ m₀ + 2) ∨
          (f (κ + 1) = fβ m₀ ∧ b (κ + 1) = aβ m₀ + 2)))) ∧
      (∀ κ, f κ = fβ m₀ → a κ = aβ m₀ + 2 →
        z κ (t (κ + 1)) = yβ m₀ (tβ m₀) ∧ z (κ + 1) (t (κ + 1)) = yβ (m₀ - 1) (tβ m₀) ∧
        ∀ X : Set S,
          ((∀ᶠ u in 𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[<] (t (κ + 1)), Λ s ∈ X) ∧
          ((∀ᶠ u in 𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[>] (t (κ + 1)), Λ s ∈ X)) ∧
      (∀ κ, f (κ + 1) = fβ m₀ → b (κ + 1) = aβ m₀ + 2 →
        z κ (t (κ + 1)) = yβ (m₀ - 1) (tβ m₀) ∧ z (κ + 1) (t (κ + 1)) = yβ m₀ (tβ m₀) ∧
        ∀ X : Set S,
          ((∀ᶠ u in 𝓝[>] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[<] (t (κ + 1)), Λ s ∈ X) ∧
          ((∀ᶠ u in 𝓝[<] (yβ m₀ (tβ m₀) (aβ m₀ + 1)),
              T.faceMapD x₀ (fβ m₀) (sideAt (aβ m₀) u) ∈ X) →
            ∀ᶠ s in 𝓝[>] (t (κ + 1)), Λ s ∈ X)) := by
  classical
  have hF : lam.IsFanStructure β m₀ tβ fβ aβ bβ yβ := ⟨hβ, hm₀, hβb, hβm, hβinj⟩
  have hm1 : ((m₀ : ℤ) - 1) = ((m₀ - 1 : ℕ) : ℤ) := by omega
  have htt : ∀ κ, t κ < t (κ + 1) := fun κ => hγ.strictMono (lt_add_one κ)
  -- the two points of the passage junctions
  have hBh := (hβ.lift m₀ (tβ m₀) ⟨le_rfl, (hβ.strictMono (lt_add_one _)).le⟩).1
  have hBg := (hβ.lift ((m₀ : ℤ) - 1) (tβ m₀)
    ⟨(hβ.strictMono (sub_one_lt _)).le, by rw [sub_add_cancel]⟩).1
  have hBh0 : yβ m₀ (tβ m₀) (aβ m₀ + 2) = 0 := hβ.start m₀
  have hu : yβ m₀ (tβ m₀) = sideAt (aβ m₀) (yβ m₀ (tβ m₀) (aβ m₀ + 1)) := eq_sideAt hBh hBh0
  have hu₄ : yβ m₀ (tβ m₀) (aβ m₀ + 1) ∈ Ioo (0 : ℝ) 1 := by
    have h1 := idealTriangle_sum hBh (aβ m₀)
    have h2 := hBh.2 (aβ m₀)
    have h3 := hBh.2 (aβ m₀ + 1)
    have h4 := hBh.1.1 (aβ m₀ + 1)
    have h5 := hBh.1.1 (aβ m₀)
    rw [hBh0] at h1
    refine ⟨lt_of_le_of_ne h4 fun h => h2 (by linarith), lt_of_le_of_ne (by linarith) h3⟩
  have hBgflip : IsSideFlip (bβ ((m₀ : ℤ) - 1)) (aβ m₀) (yβ ((m₀ : ℤ) - 1) (tβ m₀))
      (sideAt (aβ m₀) (yβ m₀ (tβ m₀) (aβ m₀ + 1))) := by
    have := hβ.isSideFlip_succ ((m₀ : ℤ) - 1)
    rw [sub_add_cancel] at this
    rw [← hu]
    exact this
  -- the data of the re-routed curve
  obtain ⟨P, hP⟩ : ∃ P, P =
      fanStart m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y := ⟨_, rfl⟩
  obtain ⟨Mp, hMp⟩ : ∃ Mp, Mp =
      fanMid m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y := ⟨_, rfl⟩
  obtain ⟨Q, hQ⟩ : ∃ Q, Q =
      fanStop m₀ fβ aβ bβ (yβ m₀ (tβ m₀)) (yβ (m₀ - 1) (tβ m₀)) t f a b y := ⟨_, rfl⟩
  have hym : ∀ κ s, s ∈ Icc (t κ) (t (κ + 1)) → y κ s ∈ stdSimplex ℝ (Fin 3) :=
    fun κ s hs => (hγ.lift κ s hs).1.1
  have hPy : ∀ κ, ¬ IsFanPiece m₀ fβ f κ → P κ = y κ (t κ) := fun κ h => by
    rw [hP]
    exact junctionPoint_of_not (fun ⟨i, hi, e⟩ => h ⟨i, hi, e⟩) _ _ _
  have hQy : ∀ κ, ¬ IsFanPiece m₀ fβ f κ → Q κ = y κ (t (κ + 1)) := fun κ h => by
    rw [hQ]
    exact junctionPoint_of_not (fun ⟨i, hi, e⟩ => h ⟨i, hi, e⟩) _ _ _
  have hPm : ∀ κ, P κ ∈ stdSimplex ℝ (Fin 3) := fun κ => by
    rw [hP]
    exact junctionPoint_mem hBh.1 hBg.1 _ _ (hym κ (t κ) ⟨le_rfl, (htt κ).le⟩) _
  have hQm : ∀ κ, Q κ ∈ stdSimplex ℝ (Fin 3) := fun κ => by
    rw [hQ]
    exact junctionPoint_mem hBh.1 hBg.1 _ _ (hym κ (t (κ + 1)) ⟨(htt κ).le, le_rfl⟩) _
  have hMm : ∀ κ, Mp κ ∈ stdSimplex ℝ (Fin 3) := by
    intro κ
    rw [hMp]
    unfold fanMid
    split_ifs
    exacts [single_mem_stdSimplex ℝ _, hP ▸ hPm κ, single_mem_stdSimplex ℝ _]
  have hPQ : ∀ κ, IsSideFlip (b κ) (a (κ + 1)) (Q κ) (P (κ + 1)) := fun κ => by
    rw [hP, hQ]
    exact hF.isSideFlip_junctionPoint (hγ.side_ne κ) (hγ.side_eq κ) (hγ.isSideFlip_succ κ) _
  have hlift := hγ.isPiecewiseLift (T := T) (ι := Subtype.val) hST.faceMap_eq
  obtain ⟨Λ, hΛ, hhom⟩ := hlift.exists_reroute hγ.strictMono (a := a) (b := b) hγ.side_ne
    (fun κ => hST.side_eq ▸ hγ.side_eq κ) hγ.isSideFlip_succ
    (sp := IsFanPiece m₀ fβ f) (P := P) (Mp := Mp) (Q := Q)
    (isFanPiece_add hγ.f_add)
    (by rw [hP]; exact fanStart_add hγ.f_add hγ.a_add hγ.b_add hγ.t_add hγ.y_add)
    (by rw [hMp]; exact fanMid_add hγ.f_add hγ.a_add hγ.b_add hγ.t_add hγ.y_add)
    (by rw [hQ]; exact fanStop_add hγ.f_add hγ.a_add hγ.b_add hγ.t_add hγ.y_add) hPy hQy
    (fun κ _ => hPm κ) (fun κ _ => hMm κ) (fun κ _ => hQm κ) hPQ
  have hzr : ∀ κ, rerouteLift (IsFanPiece m₀ fβ f) P Mp Q t y κ (t (κ + 1)) = Q κ :=
    rerouteLift_right hγ.strictMono hQy
  have hzl : ∀ κ, rerouteLift (IsFanPiece m₀ fβ f) P Mp Q t y κ (t κ) = P κ :=
    rerouteLift_left hPy
  have hfan : ∀ κ, IsFanPiece m₀ fβ f κ → ∀ s,
      rerouteLift (IsFanPiece m₀ fβ f) P Mp Q t y κ s =
        route (P κ) (Mp κ) (Q κ) (t κ) (t (κ + 1)) s := fun κ h s => if_pos h
  have hΛD : ∀ κ, ∀ s ∈ Icc (t κ) (t (κ + 1)),
      Λ s = T.faceMapD x₀ (f κ) (rerouteLift (IsFanPiece m₀ fβ f) P Mp Q t y κ s) := by
    intro κ s hs
    obtain ⟨hmem, hl⟩ := hΛ.lift κ s hs
    rw [← hl, T.faceMapD_eq x₀ _ hmem]
  refine ⟨Λ, _, hΛ, hhom, fun κ => ?_, fun κ s hs hmemβ => ?_, fun κ h1 h2 => ?_,
    fun κ h1 h2 => ?_⟩
  · -- the junction points correspond
    rw [hzr, hzl]
    exact hPQ κ
  · -- the re-routed curve meets `β` only at passages
    obtain ⟨hmem, hl⟩ := hΛ.lift κ s hs
    obtain ⟨s', hs'⟩ := hmemβ
    have key : (s = t κ ∧ IsFanPassage m₀ fβ aβ f a b κ) ∨
        (s = t (κ + 1) ∧ IsFanPassage m₀ fβ aβ f a b (κ + 1)) := by
      by_cases hsp : IsFanPiece m₀ fβ f κ
      · obtain ⟨i, hi, hκ⟩ := hsp
        have hz := hfan κ ⟨i, hi, hκ⟩ s
        subst hP hMp hQ
        exact hST.fan_off hF hγ hab h0 hi hκ (hz ▸ hmem)
          ⟨s', hs'.trans (hl.symm.trans (congrArg _ (Subtype.ext hz)))⟩
      · exfalso
        obtain ⟨i', -, hg, -⟩ := hST.exists_lift_of_faceMap_eq hβ (hl.trans hs'.symm)
        obtain ⟨i, hi, e1, -⟩ := hβ.exists_lt_eq i'
        exact hsp ⟨i, by omega, hg.trans e1⟩
    exact key.imp (fun h => h) fun h => ⟨h.1, (isFanPassage_succ κ).1 h.2⟩
  · -- a forward passage
    have hbe := exit_of_forward hab h0 h1 h2
    have hpass : IsFanPassage m₀ fβ aβ f a b (κ + 1) :=
      (isFanPassage_succ κ).2 (Or.inl ⟨h1, h2⟩)
    obtain ⟨e1, e2⟩ := hF.succ_of_exit hγ h1 hbe
    have hQκ : Q κ = yβ m₀ (tβ m₀) := by
      rw [hQ, fanStop, h1, hbe]
      exact hF.junctionPoint_last _ hpass
    have hPκ : P (κ + 1) = yβ (m₀ - 1) (tβ m₀) := by
      rw [hP, fanStart, e1, e2]
      exact hF.junctionPoint_pred _ hpass
    have hMκ : Mp κ = Pi.single (aβ m₀) 1 := by
      rw [hMp]
      exact fanMid_of_passage h1 (Or.inl h2)
    have hMκ1 : Mp (κ + 1) = Pi.single (a (κ + 1)) 1 := by
      rw [hMp, e2]
      exact hF.fanMid_pred e1
    refine ⟨by rw [hzr, hQκ], by rw [hzl, hPκ], fun X => ⟨fun hX => ?_, fun hX => ?_⟩⟩
    · have ev := T.eventually_route_right_of_lt x₀ (fβ m₀) (aβ m₀) hu₄ (P κ) (htt κ) hX
      filter_upwards [ev, Ioo_mem_nhdsLT (htt κ)] with s hs1 hs2
      rw [hΛD κ s ⟨hs2.1.le, hs2.2.le⟩, hfan κ ⟨m₀, le_rfl, h1⟩, hMκ, hQκ, hu, h1]
      exact hs1
    · have hne : (f (κ + 1), a (κ + 1)) ≠ (fβ m₀, aβ m₀) := fun h =>
        hγ.side_ne κ (by rw [h1, hbe]; exact h.symm)
      have hside : T.side (f (κ + 1)) (a (κ + 1)) = T.side (fβ m₀) (aβ m₀) := by
        have := hγ.side_eq κ
        rw [h1, hbe, hST.side_eq] at this
        exact this.symm
      have hflip : IsSideFlip (a (κ + 1)) (aβ m₀) (yβ ((m₀ : ℤ) - 1) (tβ m₀))
          (sideAt (aβ m₀) (yβ m₀ (tβ m₀) (aβ m₀ + 1))) := by
        rw [e2]
        exact hBgflip
      have ev := T.eventually_route_left_of_gt x₀ hne hside hu₄ hflip hBg.1 (Q (κ + 1))
        (htt (κ + 1)) hX
      filter_upwards [ev, Ioo_mem_nhdsGT (htt (κ + 1))] with s hs1 hs2
      rw [hΛD (κ + 1) s ⟨hs2.1.le, hs2.2.le⟩,
        hfan (κ + 1) ⟨m₀ - 1, Nat.sub_le _ _, by rw [e1, hm1]⟩, hPκ, hMκ1]
      exact hs1
  · -- a backward passage
    have hae := entry_of_backward hab h0 h1 h2
    have hpass : IsFanPassage m₀ fβ aβ f a b (κ + 1) :=
      (isFanPassage_succ κ).2 (Or.inr ⟨h1, h2⟩)
    obtain ⟨e1, e2⟩ := hF.pred_of_entry hγ h1 hae
    have hQκ : Q κ = yβ (m₀ - 1) (tβ m₀) := by
      rw [hQ, fanStop, e1, e2]
      exact hF.junctionPoint_pred _ hpass
    have hPκ : P (κ + 1) = yβ m₀ (tβ m₀) := by
      rw [hP, fanStart, h1, hae]
      exact hF.junctionPoint_last _ hpass
    have hMκ : Mp κ = Pi.single (b κ) 1 := by
      rw [hMp, e2]
      exact hF.fanMid_pred e1
    have hMκ1 : Mp (κ + 1) = Pi.single (aβ m₀) 1 := by
      rw [hMp]
      exact fanMid_of_passage h1 (Or.inr h2)
    refine ⟨by rw [hzr, hQκ], by rw [hzl, hPκ], fun X => ⟨fun hX => ?_, fun hX => ?_⟩⟩
    · have hne : (f κ, b κ) ≠ (fβ m₀, aβ m₀) := by
        have := hγ.side_ne κ
        rwa [h1, hae] at this
      have hside : T.side (f κ) (b κ) = T.side (fβ m₀) (aβ m₀) := by
        have := hγ.side_eq κ
        rw [h1, hae, hST.side_eq] at this
        exact this
      have hflip : IsSideFlip (b κ) (aβ m₀) (yβ ((m₀ : ℤ) - 1) (tβ m₀))
          (sideAt (aβ m₀) (yβ m₀ (tβ m₀) (aβ m₀ + 1))) := by
        rw [e2]
        exact hBgflip
      have ev := T.eventually_route_right_of_gt x₀ hne hside hu₄ hflip hBg.1 (P κ) (htt κ) hX
      filter_upwards [ev, Ioo_mem_nhdsLT (htt κ)] with s hs1 hs2
      rw [hΛD κ s ⟨hs2.1.le, hs2.2.le⟩,
        hfan κ ⟨m₀ - 1, Nat.sub_le _ _, by rw [e1, hm1]⟩, hMκ, hQκ]
      exact hs1
    · have ev := T.eventually_route_left_of_lt x₀ (fβ m₀) (aβ m₀) hu₄ (Q (κ + 1))
        (htt (κ + 1)) hX
      filter_upwards [ev, Ioo_mem_nhdsGT (htt (κ + 1))] with s hs1 hs2
      rw [hΛD (κ + 1) s ⟨hs2.1.le, hs2.2.le⟩, hfan (κ + 1) ⟨m₀, le_rfl, h1⟩, hPκ, hMκ1, hu,
        h1]
      exact hs1

end Reroute

end Surface
