import Canon.Models.KinkedUnknot

noncomputable section

namespace KinkedUnknotModel

open Set Real Khovanov

/-- The planar shadow `u ↦ (sin 2πu cos 2πu, sin 2πu)` of the kinked unknot; the height factor
plays no part in it.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
def kinkPt (u : ℝ) : ℝ × ℝ := (sin (2 * π * u) * cos (2 * π * u), sin (2 * π * u))

/-- Continuity of the planar shadow.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem continuous_kinkPt :
    Continuous kinkPt := by
  change Continuous fun x : ℝ => (sin (2 * π * x) * cos (2 * π * x), sin (2 * π * x))
  fun_prop

/-- Shifting the parameter by an integer leaves the planar shadow unchanged.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkPt_add_int (x : ℝ) (m : ℤ) :
    kinkPt (x + m) = kinkPt x := by
  have e : 2 * π * (x + m) = 2 * π * x + m * (2 * π) := by ring
  simp only [kinkPt, e, sin_add_int_mul_two_pi, cos_add_int_mul_two_pi]

/-- If two parameters have the same shadow, then either they differ by an integer or both sit at
the crossing, where the sine vanishes.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkPt_eq_or {x y : ℝ} (hxy : kinkPt x = kinkPt y) :
    (∃ m : ℤ, y = x + m) ∨
      (sin (2 * π * x) = 0 ∧ sin (2 * π * y) = 0) := by
  rcases eq_or_ne (kinkFun 1 x) (kinkFun 1 y) with same | diff
  · left
    exact ((kinkDiagram 1 one_ne_zero).eq (0 : Fin 1) (0 : Fin 1) x y same).2
  · right
    obtain ⟨zx, zy, -⟩ := kinkFun_double (c := 1) hxy diff
    exact ⟨zx, zy⟩

/-- Parameters at the crossing are spaced by half turns: none lies strictly between `q` and
`q + 1/2` when `q` is one of them.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem not_sin_eq_zero_between {q x : ℝ}
    (zq : sin (2 * π * q) = 0) (zx : sin (2 * π * x) = 0)
    (hqx : q < x) (hxq : x < q + 1 / 2) :
    False := by
  have low := mul_pos pi_pos (sub_pos.2 hqx)
  have high := mul_pos pi_pos (sub_pos.2 hxq)
  have pos : 0 < sin (2 * π * x - 2 * π * q) :=
    sin_pos_of_pos_of_lt_pi (by nlinarith) (by nlinarith)
  rw [sin_sub, zx, zq] at pos
  simp at pos

/-- The shadow is at the origin exactly for the parameters at the crossing.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem kinkPt_eq_zero_iff (x : ℝ) : kinkPt x = (0, 0) ↔ sin (2 * π * x) = 0 :=
  ⟨fun h => congrArg Prod.snd h, fun h =>
    Prod.ext (show sin (2 * π * x) * cos (2 * π * x) = 0 by rw [h, zero_mul]) h⟩

/-- Suppose the shadow stays in the interior of `D` on `(s, e)` and is outside that interior at
`e`. Then the forward leg from `s` first exits at the shadow of `e`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem legExit_eq_right {c : ℝ} {hc : c ≠ 0}
    {D : Set (ℝ × ℝ)} {j : Fin (kinkDiagram c hc).n} {s e : ℝ} {z : ℝ × ℝ}
    (hse : s < e) (inside : ∀ u ∈ Ioo s e, kinkPt u ∈ interior D)
    (outside : kinkPt e ∉ interior D)
    (leg : (kinkDiagram c hc).LegExit D j s 1 z) :
    z = kinkPt e := by
  obtain ⟨δ, hδ, hz, hzD, hall⟩ := leg
  have val : ∀ r : ℝ, s + ((1 : SignType) : ℝ) * r = s + r := fun r => by
    rw [SignType.coe_one, one_mul]
  have hz' : kinkPt (s + δ) = z := by
    rw [← val δ]
    exact hz
  have upper : δ ≤ e - s := by
    refine not_lt.1 fun hlt => ?_
    have he : kinkPt (s + ((1 : SignType) : ℝ) * (e - s)) ∈ interior D :=
      hall (e - s) ⟨by linarith, hlt⟩
    rw [val, add_sub_cancel] at he
    exact outside he
  have lower : e - s ≤ δ := by
    refine not_lt.1 fun hlt => ?_
    have hmem := inside (s + δ) ⟨by linarith, by linarith⟩
    rw [hz'] at hmem
    exact hzD hmem
  rw [← hz', le_antisymm upper lower, add_sub_cancel]

/-- Suppose the shadow stays in the interior of `D` on `(e, s)` and is outside that interior at
`e`. Then the backward leg from `s` first exits at the shadow of `e`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem legExit_eq_left {c : ℝ} {hc : c ≠ 0}
    {D : Set (ℝ × ℝ)} {j : Fin (kinkDiagram c hc).n} {s e : ℝ} {z : ℝ × ℝ}
    (hes : e < s) (inside : ∀ u ∈ Ioo e s, kinkPt u ∈ interior D)
    (outside : kinkPt e ∉ interior D)
    (leg : (kinkDiagram c hc).LegExit D j s (-1) z) :
    z = kinkPt e := by
  obtain ⟨δ, hδ, hz, hzD, hall⟩ := leg
  have val : ∀ r : ℝ, s + ((-1 : SignType) : ℝ) * r = s - r := fun r => by
    rw [SignType.coe_neg_one, neg_one_mul, ← sub_eq_add_neg]
  have hz' : kinkPt (s - δ) = z := by
    rw [← val δ]
    exact hz
  have upper : δ ≤ s - e := by
    refine not_lt.1 fun hlt => ?_
    have he : kinkPt (s + ((-1 : SignType) : ℝ) * (s - e)) ∈ interior D :=
      hall (s - e) ⟨by linarith, hlt⟩
    rw [val, sub_sub_cancel] at he
    exact outside he
  have lower : s - e ≤ δ := by
    refine not_lt.1 fun hlt => ?_
    have hmem := inside (s - δ) ⟨by linarith, by linarith⟩
    rw [hz'] at hmem
    exact hzD hmem
  rw [← hz', le_antisymm upper lower, sub_sub_cancel]

/-- How the endpoints of the two arcs in a smoothing disc are arranged on the parameter line. If
the over parameter is `q` and the under parameter is `q + 1/2`, then
`q - 1/2 < l₁ < q < r₁ ≤ l₂ < q + 1/2 < r₂ ≤ l₁ + 1`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem arcs_order {q l₁ r₁ l₂ r₂ : ℝ}
    (zq : sin (2 * π * q) = 0)
    (over : q ∈ Ioo l₁ r₁) (under : q + 1 / 2 ∈ Ioo l₂ r₂)
    (inj₁ : InjOn kinkPt (Icc l₁ r₁)) (inj₂ : InjOn kinkPt (Icc l₂ r₂))
    (cross : ∀ x ∈ Icc l₁ r₁, ∀ y ∈ Icc l₂ r₂,
      kinkPt x = kinkPt y → sin (2 * π * x) = 0) :
    q - 1 / 2 < l₁ ∧ r₁ < q + 1 / 2 ∧ q < l₂ ∧
      r₂ < q + 1 ∧ r₁ ≤ l₂ ∧ r₂ ≤ l₁ + 1 := by
  obtain ⟨hl₁, hr₁⟩ := over
  obtain ⟨hl₂, hr₂⟩ := under
  have next : sin (2 * π * (q + 1 / 2)) = 0 := by
    have e : 2 * π * (q + 1 / 2) = 2 * π * q + π := by ring
    rw [e, sin_add_pi, zq, neg_zero]
  have prev : sin (2 * π * (q - 1 / 2)) = 0 := by
    have e : 2 * π * (q - 1 / 2) = 2 * π * q - π := by ring
    rw [e, sin_sub_pi, zq, neg_zero]
  -- every parameter at the crossing has the same shadow as `q`
  have same : ∀ x : ℝ, sin (2 * π * x) = 0 → kinkPt x = kinkPt q := fun x hx =>
    ((kinkPt_eq_zero_iff x).2 hx).trans ((kinkPt_eq_zero_iff q).2 zq).symm
  have turn : ∀ x : ℝ, kinkPt (x + 1) = kinkPt x := fun x => by
    simpa only [Int.cast_one] using kinkPt_add_int x 1
  have w₁ : q - 1 / 2 < l₁ := by
    refine not_le.1 fun h => ?_
    have bad : q = q - 1 / 2 :=
      inj₁ ⟨hl₁.le, hr₁.le⟩ ⟨by linarith, by linarith⟩ (same _ prev).symm
    linarith
  have w₂ : r₁ < q + 1 / 2 := by
    refine not_le.1 fun h => ?_
    have bad : q = q + 1 / 2 :=
      inj₁ ⟨hl₁.le, hr₁.le⟩ ⟨by linarith, by linarith⟩ (same _ next).symm
    linarith
  have w₃ : q < l₂ := by
    refine not_le.1 fun h => ?_
    have bad : q = q + 1 / 2 :=
      inj₂ ⟨by linarith, by linarith⟩ ⟨hl₂.le, hr₂.le⟩ (same _ next).symm
    linarith
  have w₄ : r₂ < q + 1 := by
    refine not_le.1 fun h => ?_
    have bad : q + 1 = q + 1 / 2 :=
      inj₂ ⟨by linarith, by linarith⟩ ⟨hl₂.le, hr₂.le⟩ ((turn q).trans (same _ next).symm)
    linarith
  -- an overlap of the arcs would contain a crossing parameter strictly between two neighbours
  have w₅ : r₁ ≤ l₂ := by
    refine not_lt.1 fun h => ?_
    obtain ⟨u, hu1, hu2⟩ := exists_between h
    have hu := cross u ⟨by linarith, by linarith⟩ u ⟨by linarith, by linarith⟩ rfl
    exact not_sin_eq_zero_between zq hu (by linarith) (by linarith)
  have w₆ : r₂ ≤ l₁ + 1 := by
    refine not_lt.1 fun h => ?_
    have h' : l₁ < r₂ - 1 := by linarith
    obtain ⟨u, hu1, hu2⟩ := exists_between h'
    have hu := cross u ⟨by linarith, by linarith⟩ (u + 1) ⟨by linarith, by linarith⟩
      (turn u).symm
    exact not_sin_eq_zero_between prev hu (by linarith) (by linarith)
  exact ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩

/-- The first outer arc, with parameters in `[r₁, l₂]`, touches the two arcs of the disc only at
its own endpoints.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem outer_one_end {q l₁ r₁ l₂ r₂ x : ℝ}
    (zq : sin (2 * π * q) = 0)
    (order : q - 1 / 2 < l₁ ∧ r₁ < q + 1 / 2 ∧ q < l₂ ∧
      r₂ < q + 1 ∧ r₁ ≤ l₂ ∧ r₂ ≤ l₁ + 1)
    (over : q ∈ Ioo l₁ r₁) (under : q + 1 / 2 ∈ Ioo l₂ r₂)
    (hx : x ∈ Icc r₁ l₂)
    (touch : ∃ y ∈ Icc l₁ r₁ ∪ Icc l₂ r₂, kinkPt y = kinkPt x) :
    x = r₁ ∨ x = l₂ := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := order
  obtain ⟨y, hy, he⟩ := touch
  rcases kinkPt_eq_or he with ⟨m, hm⟩ | ⟨-, h0⟩
  · -- the integer shift is strictly between `-1` and `1`
    have lo : (-1 : ℝ) < m := by
      rcases hy with hy | hy
      · linarith [hy.2, hx.1]
      · linarith [hy.2, hx.1, over.2]
    have hi : (m : ℝ) < 1 := by
      rcases hy with hy | hy
      · linarith [hy.1, hx.2, under.1]
      · linarith [hy.1, hx.2]
    have m0 : m = 0 := by
      have l : -1 < m := by exact_mod_cast lo
      have r : m < 1 := by exact_mod_cast hi
      omega
    rw [m0, Int.cast_zero, add_zero] at hm
    rcases hy with hy | hy
    · exact Or.inl (le_antisymm (by linarith [hy.2]) hx.1)
    · exact Or.inr (le_antisymm hx.2 (by linarith [hy.1]))
  · exfalso
    exact not_sin_eq_zero_between zq h0 (by linarith [hx.1, over.2])
      (by linarith [hx.2, under.1])

/-- The second outer arc, with parameters in `[r₂, l₁ + 1]`, touches the two arcs of the disc only
at its own endpoints.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem outer_two_end {q l₁ r₁ l₂ r₂ x : ℝ}
    (zq : sin (2 * π * q) = 0)
    (order : q - 1 / 2 < l₁ ∧ r₁ < q + 1 / 2 ∧ q < l₂ ∧
      r₂ < q + 1 ∧ r₁ ≤ l₂ ∧ r₂ ≤ l₁ + 1)
    (over : q ∈ Ioo l₁ r₁) (under : q + 1 / 2 ∈ Ioo l₂ r₂)
    (hx : x ∈ Icc r₂ (l₁ + 1))
    (touch : ∃ y ∈ Icc l₁ r₁ ∪ Icc l₂ r₂, kinkPt y = kinkPt x) :
    x = r₂ ∨ x = l₁ + 1 := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := order
  obtain ⟨y, hy, he⟩ := touch
  rcases kinkPt_eq_or he with ⟨m, hm⟩ | ⟨-, h0⟩
  · rcases hy with hy | hy
    · -- here the shift is at least one full turn
      have lo : (0 : ℝ) < m := by linarith [hy.2, hx.1, under.2]
      have m1 : 1 ≤ m := by
        have l : 0 < m := by exact_mod_cast lo
        omega
      have m1' : (1 : ℝ) ≤ m := by exact_mod_cast m1
      exact Or.inr (le_antisymm hx.2 (by linarith [hy.1]))
    · -- here the shift cannot be positive
      have hi : (m : ℝ) < 1 := by linarith [hy.1, hx.2, over.1]
      have m0 : m ≤ 0 := by
        have r : m < 1 := by exact_mod_cast hi
        omega
      have m0' : (m : ℝ) ≤ 0 := by exact_mod_cast m0
      exact Or.inl (le_antisymm (by linarith [hy.2]) hx.1)
  · exfalso
    have next : sin (2 * π * (q + 1 / 2)) = 0 := by
      have e : 2 * π * (q + 1 / 2) = 2 * π * q + π := by ring
      rw [e, sin_add_pi, zq, neg_zero]
    exact not_sin_eq_zero_between next h0 (by linarith [hx.1, under.2])
      (by linarith [hx.2, over.1])

/-- The first and second outer arcs have no common point.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem outer_disjoint {q l₁ r₁ l₂ r₂ x y : ℝ}
    (zq : sin (2 * π * q) = 0)
    (order : q - 1 / 2 < l₁ ∧ r₁ < q + 1 / 2 ∧ q < l₂ ∧
      r₂ < q + 1 ∧ r₁ ≤ l₂ ∧ r₂ ≤ l₁ + 1)
    (over : q ∈ Ioo l₁ r₁) (under : q + 1 / 2 ∈ Ioo l₂ r₂)
    (hx : x ∈ Icc r₁ l₂) (hy : y ∈ Icc r₂ (l₁ + 1))
    (hyx : kinkPt y = kinkPt x) :
    False := by
  obtain ⟨w₁, w₂, w₃, w₄, w₅, w₆⟩ := order
  rcases kinkPt_eq_or hyx with ⟨m, hm⟩ | ⟨-, h0⟩
  · -- no integer lies strictly between `-1` and `0`
    have lo : (-1 : ℝ) < m := by linarith [hy.2, hx.1, over.1, over.2]
    have hi : (m : ℝ) < 0 := by linarith [hy.1, hx.2, under.1, under.2]
    have l : -1 < m := by exact_mod_cast lo
    have r : m < 0 := by exact_mod_cast hi
    omega
  · have after : q < x := by linarith [hx.1, over.2]
    have before : x < q + 1 / 2 := by linarith [hx.2, under.1]
    exact not_sin_eq_zero_between zq h0 after before

/-- If pairwise disjoint open sets cover `T` and each cuts `T` in a connected set, then `T` has as
many components as there are open sets.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem ncomp_eq_of_open_cover {Y κ : Type*}
    [TopologicalSpace Y] [Finite κ] {T : Set Y} (W : κ → Set Y)
    (hW : ∀ j, IsOpen (W j))
    (hsep : Pairwise (Function.onFun Disjoint W))
    (hT : T ⊆ ⋃ j, W j)
    (hcon : ∀ j, IsConnected (T ∩ W j)) : CurveDiagram.ncomp T = Nat.card κ := by
  have opn : ∀ j, IsOpen ((Subtype.val : T → Y) ⁻¹' W j) := fun j =>
    (hW j).preimage continuous_subtype_val
  have cls : ∀ j, IsClosed ((Subtype.val : T → Y) ⁻¹' W j) := by
    intro j
    refine isOpen_compl_iff.1 (isOpen_iff_forall_mem_open.2 fun z hz => ?_)
    simp only [mem_compl_iff, mem_preimage] at hz
    obtain ⟨i, hi⟩ := mem_iUnion.1 (hT z.2)
    have hij : i ≠ j := by
      rintro rfl
      exact hz hi
    refine ⟨(Subtype.val : T → Y) ⁻¹' W i, fun x hx => ?_, opn i, hi⟩
    simp only [mem_compl_iff, mem_preimage] at hx ⊢
    exact (hsep hij).notMem_of_mem_left hx
  -- the component of a point is the trace of the open set containing it
  have comp_eq (z : T) (j : κ) (hz : (z : Y) ∈ W j) :
      connectedComponent z = (Subtype.val : T → Y) ⁻¹' W j := by
    have hz' : z ∈ (Subtype.val : T → Y) ⁻¹' W j := hz
    have pre : IsPreconnected ((Subtype.val : T → Y) ⁻¹' W j) := by
      have img : IsPreconnected
          ((Subtype.val : T → Y) '' ((Subtype.val : T → Y) ⁻¹' W j)) := by
        rw [Subtype.image_preimage_coe]
        exact (hcon j).isPreconnected
      rwa [Topology.IsInducing.subtypeVal.isPreconnected_image] at img
    exact Subset.antisymm (IsClopen.connectedComponent_subset ⟨cls j, opn j⟩ hz')
      (pre.subset_connectedComponent hz')
  have ex : ∀ j, ∃ z : T, (z : Y) ∈ W j := by
    intro j
    obtain ⟨x, hxT, hxW⟩ := (hcon j).nonempty
    exact ⟨⟨x, hxT⟩, hxW⟩
  choose rep hrep using ex
  have bij : Function.Bijective
      (fun j => ConnectedComponents.mk (rep j) : κ → ConnectedComponents T) := by
    constructor
    · intro j i hji
      have hc : connectedComponent (rep j) = connectedComponent (rep i) :=
        ConnectedComponents.coe_eq_coe.1 hji
      have hm : rep i ∈ (Subtype.val : T → Y) ⁻¹' W j := by
        rw [← comp_eq _ j (hrep j), hc]
        exact mem_connectedComponent
      have hm' : (rep i : Y) ∈ W j := hm
      by_contra hne
      exact (hsep hne).notMem_of_mem_left hm' (hrep i)
    · intro w
      obtain ⟨z, rfl⟩ := ConnectedComponents.surjective_coe w
      obtain ⟨j, hj⟩ := mem_iUnion.1 (hT z.2)
      exact ⟨j, ConnectedComponents.coe_eq_coe.2
        ((comp_eq _ j (hrep j)).trans (comp_eq z j hj).symm)⟩
  exact (Nat.card_eq_of_bijective _ bij).symm

/-- The union of two disjoint closed connected subsets of the plane has exactly two components.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem ncomp_union_eq_two {P Q : Set (ℝ × ℝ)}
    (clP : IsClosed P) (clQ : IsClosed Q) (apart : Disjoint P Q)
    (conP : IsConnected P) (conQ : IsConnected Q) :
    CurveDiagram.ncomp (P ∪ Q) = 2 := by
  obtain ⟨G, H, opG, opH, subG, subH, sepGH⟩ := normal_separation clP clQ apart
  have cutG : (P ∪ Q) ∩ G = P := by
    ext w
    constructor
    · rintro ⟨hw | hw, hwG⟩
      · exact hw
      · exact (Set.disjoint_left.1 sepGH hwG (subH hw)).elim
    · exact fun hw => ⟨Or.inl hw, subG hw⟩
  have cutH : (P ∪ Q) ∩ H = Q := by
    ext w
    constructor
    · rintro ⟨hw | hw, hwH⟩
      · exact (Set.disjoint_left.1 sepGH (subG hw) hwH).elim
      · exact hw
    · exact fun hw => ⟨Or.inr hw, subH hw⟩
  have count : CurveDiagram.ncomp (P ∪ Q) = Nat.card Bool := by
    refine ncomp_eq_of_open_cover (fun first : Bool => cond first G H) ?_ ?_ ?_ ?_
    · intro first
      cases first
      · exact opH
      · exact opG
    · intro first other hne
      cases first <;> cases other
      · exact (hne rfl).elim
      · exact sepGH.symm
      · exact sepGH
      · exact (hne rfl).elim
    · rintro w (hw | hw)
      · exact mem_iUnion.2 ⟨true, subG hw⟩
      · exact mem_iUnion.2 ⟨false, subH hw⟩
    · intro first
      cases first
      · change IsConnected ((P ∪ Q) ∩ H)
        rw [cutH]
        exact conQ
      · change IsConnected ((P ∪ Q) ∩ G)
        rw [cutG]
        exact conP
  rw [count, Nat.card_eq_fintype_card, Fintype.card_bool]

/-- The component count of a connected set is one.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem ncomp_eq_one_of_isConnected {T : Set (ℝ × ℝ)}
    (conT : IsConnected T) :
    CurveDiagram.ncomp T = 1 := by
  have count : CurveDiagram.ncomp T = Nat.card Unit := by
    refine ncomp_eq_of_open_cover (fun _ : Unit => (univ : Set (ℝ × ℝ))) ?_ ?_ ?_ ?_
    · intro _
      exact isOpen_univ
    · intro i j hne
      exact (hne (Subsingleton.elim i j)).elim
    · intro w _
      exact mem_iUnion.2 ⟨(), mem_univ w⟩
    · intro _
      change IsConnected (T ∩ univ)
      rw [inter_univ]
      exact conT
  rw [count]
  exact Nat.card_unique

/-- A point belongs to the picture of the kink exactly when it is `kinkPt u` for some `u`.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem mem_kinkDiagram_image {a : ℝ} {ha : a ≠ 0} {w : ℝ × ℝ} :
    w ∈ (kinkDiagram a ha).image ↔ ∃ u, kinkPt u = w := by
  constructor
  · intro hw
    obtain ⟨_, u, hu⟩ := mem_iUnion.1 hw
    exact ⟨u, hu⟩
  · rintro ⟨u, hu⟩
    exact mem_iUnion.2 ⟨(0 : Fin 1), u, hu⟩

/-- Component count for ANY smoothing of the kink at its crossing, whatever the admissible disc
`D`, provided the picture is unchanged off `D`. Put
`d = (±1 for the smoothing side) · (the sign -sign a of the crossing)`; this is the direction of
the under leg that gets joined to the forward over leg. For `d = 1` the two forward legs are joined
and the result is `1` circle; for `d = -1` the forward over leg is joined to the backward under
leg and the result is `2` circles.
See more: T. Ohtsuki (ed.), Problems on invariants of knots and 3-manifolds, §1.1, pdf p. 8.
-/
theorem ncomp_of_isSmoothingAt {a : ℝ} {ha : a ≠ 0} {side : Bool}
    {D T : Set (ℝ × ℝ)}
    (smooth : (kinkDiagram a ha).IsSmoothingAt (0, 0) side D T)
    (off : T \ interior D = (kinkDiagram a ha).image \ interior D) :
    CurveDiagram.ncomp T =
      if (if side then (1 : SignType) else -1) * -SignType.sign a = 1 then 1 else 2 := by
  obtain ⟨-, -, -, -, -, i, po, j, pu, branches, xo, xu, arc, legs, arcsep, newD,
    l₁, r₁, l₂, r₂, inO, inU, seen, inj₁, inj₂, int₁, int₂, common, ends⟩ := smooth
  change (kinkDiagram a ha).image ∩ D = kinkPt '' Icc l₁ r₁ ∪ kinkPt '' Icc l₂ r₂ at seen
  change InjOn kinkPt (Icc l₁ r₁) at inj₁
  change InjOn kinkPt (Icc l₂ r₂) at inj₂
  change ∀ x ∈ Ioo l₁ r₁, kinkPt x ∈ interior D at int₁
  change ∀ x ∈ Ioo l₂ r₂, kinkPt x ∈ interior D at int₂
  change kinkPt '' Icc l₁ r₁ ∩ kinkPt '' Icc l₂ r₂ = {((0 : ℝ), (0 : ℝ))} at common
  change (kinkDiagram a ha).image ∩ frontier D =
    {kinkPt l₁, kinkPt r₁, kinkPt l₂, kinkPt r₂} at ends
  obtain ⟨zo, zu, opp, -, -⟩ := kinkDiagram_crossing_branches branches
  have sgn := kinkDiagram_crossingSign branches
  -- The under parameter is half a turn after the over one, up to `m` whole turns.
  obtain ⟨m, shift⟩ : ∃ m : ℤ, pu = po + 1 / 2 + m := by
    have half : 2 * π * (po + 1 / 2) = 2 * π * po + π := by ring
    refine exists_int_of_sin_cos ?_ ?_
    · rw [half, sin_add_pi, zo, zu, neg_zero]
    · rw [half, cos_add_pi, opp]
  -- Move the under arc back by those `m` turns: it becomes `[u, v]`.
  obtain ⟨u, rfl⟩ : ∃ u : ℝ, l₂ = u + m := ⟨l₂ - m, by ring⟩
  obtain ⟨v, rfl⟩ : ∃ v : ℝ, r₂ = v + m := ⟨r₂ - m, by ring⟩
  have back : ∀ (x : ℝ) (n : ℤ), kinkPt (x - n) = kinkPt x := fun x n => by
    have h := kinkPt_add_int (x - n) n
    rw [sub_add_cancel] at h
    exact h.symm
  have turnU : kinkPt (u + m) = kinkPt u := kinkPt_add_int u m
  have turnV : kinkPt (v + m) = kinkPt v := kinkPt_add_int v m
  have turnL : kinkPt (l₁ + 1) = kinkPt l₁ := by
    have h := kinkPt_add_int l₁ 1
    rwa [Int.cast_one] at h
  have moved : kinkPt '' Icc (u + (m : ℝ)) (v + (m : ℝ)) = kinkPt '' Icc u v := by
    ext w
    constructor
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x - m, ⟨by linarith [hx.1], by linarith [hx.2]⟩, back x m⟩
    · rintro ⟨x, hx, rfl⟩
      exact ⟨x + m, ⟨by linarith [hx.1], by linarith [hx.2]⟩, kinkPt_add_int x m⟩
  rw [moved, ← Set.image_union] at seen
  rw [moved] at common
  rw [turnU, turnV] at ends
  have inU' : po + 1 / 2 ∈ Ioo u v := ⟨by linarith [inU.1], by linarith [inU.2]⟩
  have inj₂' : InjOn kinkPt (Icc u v) := fun x hx x' hx' hxx => by
    have h := inj₂
      (show x + (m : ℝ) ∈ Icc (u + (m : ℝ)) (v + (m : ℝ)) from
        ⟨by linarith [hx.1], by linarith [hx.2]⟩)
      (show x' + (m : ℝ) ∈ Icc (u + (m : ℝ)) (v + (m : ℝ)) from
        ⟨by linarith [hx'.1], by linarith [hx'.2]⟩)
      (((kinkPt_add_int x m).trans hxx).trans (kinkPt_add_int x' m).symm)
    linarith
  have int₂' : ∀ x ∈ Ioo u v, kinkPt x ∈ interior D := fun x hx => by
    rw [← kinkPt_add_int x m]
    exact int₂ _ ⟨by linarith [hx.1], by linarith [hx.2]⟩
  have cross : ∀ x ∈ Icc l₁ r₁, ∀ x' ∈ Icc u v, kinkPt x = kinkPt x' →
      sin (2 * π * x) = 0 := by
    intro x hx x' hx' hxx
    have both : kinkPt x ∈ kinkPt '' Icc l₁ r₁ ∩ kinkPt '' Icc u v :=
      ⟨⟨x, hx, rfl⟩, ⟨x', hx', hxx.symm⟩⟩
    rw [common] at both
    exact (kinkPt_eq_zero_iff x).1 (mem_singleton_iff.1 both)
  have order := arcs_order zo inO inU' inj₁ inj₂' cross
  have gap₁ : r₁ ≤ u := order.2.2.2.2.1
  have gap₂ : v ≤ l₁ + 1 := order.2.2.2.2.2
  have covered : ∀ x, kinkPt x ∈ D →
      ∃ x' ∈ Icc l₁ r₁ ∪ Icc u v, kinkPt x' = kinkPt x := by
    intro x hx
    have both : kinkPt x ∈ (kinkDiagram a ha).image ∩ D :=
      And.intro (mem_kinkDiagram_image.2 ⟨x, rfl⟩) hx
    rw [seen] at both
    obtain ⟨x', hx', he⟩ := both
    exact ⟨x', hx', he⟩
  -- The four ends of the arcs lie on the rim of the disc.
  have onRim : ∀ w ∈ ({kinkPt l₁, kinkPt r₁, kinkPt u, kinkPt v} : Set (ℝ × ℝ)),
      w ∉ interior D := fun w hw => by
    rw [← ends] at hw
    exact hw.2.2
  have rimL : kinkPt l₁ ∉ interior D := onRim _ (by simp)
  have rimR : kinkPt r₁ ∉ interior D := onRim _ (by simp)
  have rimU : kinkPt u ∉ interior D := onRim _ (by simp)
  have rimV : kinkPt v ∉ interior D := onRim _ (by simp)
  have rimU' : kinkPt (u + m) ∉ interior D := by rw [turnU]; exact rimU
  have rimV' : kinkPt (v + m) ∉ interior D := by rw [turnV]; exact rimV
  -- Where the legs leave the disc.
  have legF := legs 1 (by simp)
  have legB := legs (-1) (by simp)
  have exitF : xo 1 = kinkPt r₁ := legExit_eq_right inO.2
    (fun x hx => int₁ x ⟨by linarith [inO.1, hx.1], hx.2⟩) rimR legF.1
  have exitB : xo (-1) = kinkPt l₁ := legExit_eq_left inO.1
    (fun x hx => int₁ x ⟨hx.1, by linarith [hx.2, inO.2]⟩) rimL legB.1
  have underF : ∀ w : ℝ × ℝ,
      (kinkDiagram a ha).LegExit D j pu 1 w → w = kinkPt v := fun w hw =>
    (legExit_eq_right inU.2
      (fun x hx => int₂ x ⟨by linarith [inU.1, hx.1], hx.2⟩) rimV' hw).trans turnV
  have underB : ∀ w : ℝ × ℝ,
      (kinkDiagram a ha).LegExit D j pu (-1) w → w = kinkPt u := fun w hw =>
    (legExit_eq_left inU.1
      (fun x hx => int₂ x ⟨hx.1, by linarith [hx.2, inU.2]⟩) rimU' hw).trans turnU
  have farF := legF.2.1
  have farB := legB.2.1
  rw [sgn, mul_one] at farF
  rw [sgn] at farB
  -- The two arcs of the kink outside the disc.
  set X₁ := kinkPt '' Icc r₁ u
  set X₂ := kinkPt '' Icc v (l₁ + 1)
  have touch₁ : ∀ w ∈ X₁, w ∈ D → w = kinkPt r₁ ∨ w = kinkPt u := by
    rintro _ ⟨x, hx, rfl⟩ hD
    rcases outer_one_end zo order inO inU' hx (covered x hD) with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h])
  have touch₂ : ∀ w ∈ X₂, w ∈ D → w = kinkPt v ∨ w = kinkPt l₁ := by
    rintro _ ⟨x, hx, rfl⟩ hD
    rcases outer_two_end zo order inO inU' hx (covered x hD) with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [h, turnL])
  have outside : (kinkDiagram a ha).image \ interior D = X₁ ∪ X₂ := by
    ext w
    constructor
    · rintro ⟨hw, hwD⟩
      obtain ⟨x, rfl⟩ := mem_kinkDiagram_image.1 hw
      -- choose the representative of the parameter in one fixed turn
      obtain ⟨x', lo, hi, same⟩ :
          ∃ x' : ℝ, l₁ < x' ∧ x' ≤ l₁ + 1 ∧ kinkPt x' = kinkPt x := by
        refine ⟨x - ((⌈x - l₁⌉ - 1 : ℤ) : ℝ), ?_, ?_, back x _⟩
        · push_cast
          linarith [Int.ceil_lt_add_one (x - l₁)]
        · push_cast
          linarith [Int.le_ceil (x - l₁)]
      have notIn : kinkPt x' ∉ interior D := by rw [same]; exact hwD
      rcases lt_or_ge x' r₁ with h3 | h3
      · exact (notIn (int₁ x' ⟨lo, h3⟩)).elim
      rcases le_or_gt x' u with h4 | h4
      · exact Or.inl ⟨x', ⟨h3, h4⟩, same⟩
      rcases lt_or_ge x' v with h5 | h5
      · exact (notIn (int₂' x' ⟨h4, h5⟩)).elim
      · exact Or.inr ⟨x', ⟨h5, hi⟩, same⟩
    · rintro (h | h)
      · refine ⟨?_, fun hwD => ?_⟩
        · obtain ⟨x, -, hx⟩ := h
          exact mem_kinkDiagram_image.2 ⟨x, hx⟩
        · rcases touch₁ w h (interior_subset hwD) with e | e
          · rw [e] at hwD
            exact rimR hwD
          · rw [e] at hwD
            exact rimU hwD
      · refine ⟨?_, fun hwD => ?_⟩
        · obtain ⟨x, -, hx⟩ := h
          exact mem_kinkDiagram_image.2 ⟨x, hx⟩
        · rcases touch₂ w h (interior_subset hwD) with e | e
          · rw [e] at hwD
            exact rimV hwD
          · rw [e] at hwD
            exact rimL hwD
  have fresh : ∀ w, w ∈ range (arc 1) ∪ range (arc (-1)) → w ∈ T ∩ D := fun w h => by
    rw [newD]
    exact h
  have pieces : T = X₁ ∪ X₂ ∪ (range (arc 1) ∪ range (arc (-1))) := by
    ext w
    constructor
    · intro hwT
      by_cases hwD : w ∈ interior D
      · have both : w ∈ T ∩ D := ⟨hwT, interior_subset hwD⟩
        rw [newD] at both
        exact Or.inr both
      · have both : w ∈ T \ interior D := ⟨hwT, hwD⟩
        rw [off, outside] at both
        exact Or.inl both
    · rintro (h | h)
      · have both : w ∈ T \ interior D := by
          rw [off, outside]
          exact h
        exact both.1
      · exact (fresh w h).1
  -- Group each outer arc with the new path starting at one of its ends.
  have grouped : T = (X₁ ∪ range (arc 1)) ∪ (X₂ ∪ range (arc (-1))) := by
    rw [pieces]
    ext w
    simp only [mem_union]
    tauto
  have startF : kinkPt r₁ ∈ range (arc 1) := ⟨0, (arc 1).source.trans exitF⟩
  have startB : kinkPt l₁ ∈ range (arc (-1)) := ⟨0, (arc (-1)).source.trans exitB⟩
  have memR : kinkPt r₁ ∈ X₁ := ⟨r₁, ⟨le_rfl, gap₁⟩, rfl⟩
  have memL : kinkPt l₁ ∈ X₂ := ⟨l₁ + 1, ⟨gap₂, le_rfl⟩, turnL⟩
  have memV : kinkPt v ∈ X₂ := ⟨v, ⟨le_rfl, gap₂⟩, rfl⟩
  have conX₁ : IsConnected X₁ :=
    (isConnected_Icc gap₁).image _ continuous_kinkPt.continuousOn
  have conX₂ : IsConnected X₂ :=
    (isConnected_Icc gap₂).image _ continuous_kinkPt.continuousOn
  have con₁ : IsConnected (X₁ ∪ range (arc 1)) :=
    IsConnected.union ⟨_, memR, startF⟩ conX₁ (isConnected_range (arc 1).continuous)
  have con₂ : IsConnected (X₂ ∪ range (arc (-1))) :=
    IsConnected.union ⟨_, memL, startB⟩ conX₂ (isConnected_range (arc (-1)).continuous)
  have dir : (if side then (1 : SignType) else -1) * -SignType.sign a = 1 ∨
      (if side then (1 : SignType) else -1) * -SignType.sign a = -1 := by
    rcases lt_or_gt_of_ne ha with below | above
    · rw [sign_neg below]
      cases side <;> decide
    · rw [sign_pos above]
      cases side <;> decide
  rcases dir with dir | dir
  · -- The path from `r₁` ends on the other outer arc, so everything hangs together.
    rw [if_pos dir, grouped]
    rw [dir] at farF
    have stopF : kinkPt v ∈ range (arc 1) := ⟨1, (arc 1).target.trans (underF _ farF)⟩
    exact ncomp_eq_one_of_isConnected
      (IsConnected.union ⟨_, Or.inr stopF, Or.inl memV⟩ con₁ con₂)
  · -- Each path returns to the outer arc it started from, which leaves two separate circles.
    rw [if_neg (by rw [dir]; decide), grouped]
    rw [dir] at farF
    rw [dir] at farB
    have lastB : xu (-1) = kinkPt v := underF _ (by simpa using farB)
    have stopF : kinkPt u ∈ range (arc 1) := ⟨1, (arc 1).target.trans (underB _ farF)⟩
    have stopB : kinkPt v ∈ range (arc (-1)) := ⟨1, (arc (-1)).target.trans lastB⟩
    have clX₁ : IsClosed X₁ :=
      (isCompact_Icc.image continuous_kinkPt).isClosed
    have clX₂ : IsClosed X₂ :=
      (isCompact_Icc.image continuous_kinkPt).isClosed
    refine ncomp_union_eq_two
      (clX₁.union (isCompact_range (arc 1).continuous).isClosed)
      (clX₂.union (isCompact_range (arc (-1)).continuous).isClosed) ?_ con₁ con₂
    rw [Set.disjoint_left]
    rintro w (h1 | h1) (h2 | h2)
    · obtain ⟨x, hx, rfl⟩ := h1
      obtain ⟨x', hx', same⟩ := h2
      exact outer_disjoint zo order inO inU' hx hx' same
    · rcases touch₁ w h1 (fresh w (Or.inr h2)).2 with e | e
      · rw [e] at h2
        exact Set.disjoint_left.1 arcsep startF h2
      · rw [e] at h2
        exact Set.disjoint_left.1 arcsep stopF h2
    · rcases touch₂ w h2 (fresh w (Or.inl h1)).2 with e | e
      · rw [e] at h1
        exact Set.disjoint_left.1 arcsep h1 stopB
      · rw [e] at h1
        exact Set.disjoint_left.1 arcsep h1 startB
    · exact Set.disjoint_left.1 arcsep h1 h2

end KinkedUnknotModel
