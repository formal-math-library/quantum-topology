import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Smoothing.VertexCap

/-!
# The chambers of a level of the height round the vertices

Of the weights of a point, listed as `a₁ ≥ a₂ ≥ a₃ ≥ …`, the height is `a₁ + a₂ - 2 a₃`. Where the
weight at a vertex `v` leads, a point at height `c`, `0 < c < 1`, is fixed by the end on the link
of `v` of the segment from `v` through it. The ends so obtained are the points of the link outside
one open cell round each neighbour, and the chambers of two neighbours meet over the boundaries of
the cells that they cut out of each other's links.

## Main definitions

* `Canon.CraneYetter.cell`: the cell of a neighbour in the link of a vertex;
* `Canon.CraneYetter.chamber`: the points at height `c` where the weight at a vertex leads;
* `Canon.CraneYetter.chamberHomeo`: the link without the open cells is the chamber.

## Main results

* `Canon.CraneYetter.linkPoint_mem_cell_iff`, `linkPoint_comp_swap`: two chambers meet over the
  boundaries of cells, with the two ends exchanged by the transposition of the vertices.
-/

open Set Function

noncomputable section

namespace Canon.CraneYetter

open PLSmoothing

variable {V : Type*} [Fintype V] [DecidableEq V]

/-- The largest weight off `w`, and `0` if there is none. -/
def rest (w : V) (y : V → ℝ) : ℝ :=
  Finset.univ.sup' (Finset.univ_nonempty_iff.2 ⟨w⟩) fun u ↦ if u = w then 0 else y u

theorem rest_nonneg (w : V) (y : V → ℝ) : 0 ≤ rest w y :=
  (if_pos rfl).ge.trans
    (Finset.le_sup' (fun u ↦ if u = w then 0 else y u) (Finset.mem_univ w))

theorem le_rest {u w : V} (h : u ≠ w) (y : V → ℝ) : y u ≤ rest w y :=
  (if_neg h).ge.trans
    (Finset.le_sup' (fun u ↦ if u = w then 0 else y u) (Finset.mem_univ u))

theorem rest_le_iff {w : V} {y : V → ℝ} {a : ℝ} (ha : 0 ≤ a) :
    rest w y ≤ a ↔ ∀ u, u ≠ w → y u ≤ a := by
  refine ⟨fun h u hu ↦ (le_rest hu y).trans h, fun h ↦ Finset.sup'_le _ _ fun u _ ↦ ?_⟩
  split_ifs with hu
  exacts [ha, h u hu]

theorem continuous_rest (w : V) : Continuous (rest w) :=
  Continuous.finset_sup'_apply _ fun u _ ↦ by split_ifs <;> fun_prop

theorem rest_smul (w : V) {r : ℝ} (hr : 0 ≤ r) (y : V → ℝ) :
    rest w (r • y) = r * rest w y := by
  rw [rest, rest, Finset.mul₀_sup' hr]
  exact Finset.sup'_congr _ rfl fun u _ ↦ by split_ifs <;> simp

/-- The lead of the weights: the largest of `y w - 2 rest w y`. For non-negative weights
`b₁ ≥ b₂ ≥ …` it is `b₁ - 2 b₂`. -/
def spread [Nonempty V] (y : V → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun w ↦ y w - 2 * rest w y

variable [Nonempty V]

theorem continuous_spread : Continuous (spread (V := V)) :=
  Continuous.finset_sup'_apply _ fun w _ ↦
    (continuous_apply w).sub (continuous_const.mul (continuous_rest w))

theorem spread_eq_of_forall_le {w : V} {y : V → ℝ} (h0 : 0 ≤ y w) (hw : ∀ u, y u ≤ y w) :
    spread y = y w - 2 * rest w y := by
  refine le_antisymm (Finset.sup'_le _ _ fun u _ ↦ ?_)
    (Finset.le_sup' (fun w ↦ y w - 2 * rest w y) (Finset.mem_univ w))
  rcases eq_or_ne u w with rfl | hu
  · exact le_rfl
  · have h1 : rest w y ≤ y w := (rest_le_iff h0).2 fun x _ ↦ hw x
    have h2 := le_rest hu.symm y
    have h3 := hw u
    linarith

theorem spread_smul {r : ℝ} (hr : 0 ≤ r) (y : V → ℝ) : spread (r • y) = r * spread y := by
  rw [spread, spread, Finset.mul₀_sup' hr]
  refine Finset.sup'_congr _ rfl fun w _ ↦ ?_
  rw [rest_smul w hr, Pi.smul_apply, smul_eq_mul]
  ring

omit [Nonempty V] [Fintype V] in
/-- The weights away from `v`, as the multiple of the end on the link. -/
theorem update_eq_smul_linkPoint {v : V} {x : V → ℝ} (h : x v ≠ 1) :
    update x v 0 = (1 - x v) • linkPoint v x := by
  ext u
  rcases eq_or_ne u v with rfl | hu
  · simp [linkPoint]
  · rw [update_of_ne hu, Pi.smul_apply, smul_eq_mul, linkPoint, if_neg hu,
      mul_div_cancel₀ _ (sub_ne_zero.2 h.symm)]

variable (c : ℝ)

/-- The cell of a neighbour in the link of a vertex, at the height `c`. -/
def cell (w : V) : Set (V → ℝ) := {y | c + 2 * rest w y ≤ (2 - c) * y w}

/-- The points outside the open cells. -/
def offCells : Set (V → ℝ) := {y | ∀ w, (2 - c) * y w ≤ c + 2 * rest w y}

variable (K : AbstractSimplicialComplex V)

/-- The points at height `c` where the weight at `v` leads. -/
def chamber (v : V) : Set (V → ℝ) :=
  {x ∈ geometricRealization K | (∀ u, x u ≤ x v) ∧ x v + spread (update x v 0) = c}

/-- The point of the chamber of `v` over an end on its link. -/
def chamberPoint (v : V) (y : V → ℝ) : V → ℝ :=
  ((1 - c) / (1 - spread y)) • y + Pi.single v (1 - (1 - c) / (1 - spread y))

variable {c K}

omit [Nonempty V] in
/-- A point of a cell has its largest weight there. -/
theorem lt_of_mem_cell (h0 : 0 < c) {w u : V} {y : V → ℝ} (hy : ∀ x, 0 ≤ y x)
    (hw : y ∈ cell c w) (hu : u ≠ w) : y u < y w := by
  have h1 := le_rest hu y
  have h3 : c + 2 * rest w y ≤ (2 - c) * y w := hw
  nlinarith [rest_nonneg w y, mul_nonneg h0.le (hy w)]

omit [Nonempty V] in
/-- The cells of two neighbours are disjoint. -/
theorem notMem_cell (h0 : 0 < c) {w u : V} {y : V → ℝ} (hy : ∀ x, 0 ≤ y x)
    (hw : y ∈ cell c w) (hu : u ≠ w) : y ∉ cell c u := fun h ↦
  (lt_of_mem_cell h0 hy hw hu).not_gt (lt_of_mem_cell h0 hy h hu.symm)

variable (h0 : 0 < c) (h1 : c < 1)
include h0 h1

/-- Off the open cells the spread of an end on the link is less than `c`. -/
theorem spread_le_of_mem_offCells {v : V} {y : V → ℝ} (hy : y ∈ vertexLink K v)
    (ho : y ∈ offCells c) {w : V} (hw : ∀ u, y u ≤ y w) :
    spread y < 1 ∧ (1 - c) * y w ≤ c - spread y := by
  have hn := nonneg_of_mem hy.1
  have hpos : 0 < y w := by
    by_contra! h
    have := sum_eq_one_of_mem hy.1
    rw [Finset.sum_eq_zero fun u _ ↦ le_antisymm ((hw u).trans h) (hn u)] at this
    exact zero_ne_one this
  have hle : y w ≤ 1 := sum_eq_one_of_mem hy.1 ▸
    Finset.single_le_sum (fun u _ ↦ hn u) (Finset.mem_univ w)
  rw [spread_eq_of_forall_le (hn w) hw]
  have h := ho w
  exact ⟨by nlinarith [rest_nonneg w y], by linarith⟩

theorem chamberPoint_mem {v : V} {y : V → ℝ} (hy : y ∈ vertexLink K v) (ho : y ∈ offCells c) :
    chamberPoint c v y ∈ chamber c K v ∧ linkPoint v (chamberPoint c v y) = y := by
  obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ y Finset.univ_nonempty
  obtain ⟨hs, htop⟩ := spread_le_of_mem_offCells h0 h1 hy ho fun u ↦ hw u (Finset.mem_univ u)
  set r := (1 - c) / (1 - spread y) with hr
  have hs' : 0 < 1 - spread y := sub_pos.2 hs
  have hr0 : 0 < r := div_pos (sub_pos.2 h1) hs'
  have hrw : r * y w ≤ 1 - r := by
    rw [hr, div_mul_eq_mul_div, one_sub_div hs'.ne', div_le_div_iff_of_pos_right hs']
    linarith
  have hw0 := nonneg_of_mem hy.1 w
  have hr1 : r ≤ 1 := by nlinarith
  refine ⟨⟨segment_mem hy hr0.le hr1, fun u ↦ ?_, ?_⟩, linkPoint_segment hy hr0.ne'⟩
  · rcases eq_or_ne u v with rfl | hu
    · exact le_rfl
    · have := mul_le_mul_of_nonneg_left (hw u (Finset.mem_univ u)) hr0.le
      simp [chamberPoint, hu, hy.2.1, ← hr]
      linarith
  · have hupd : update (chamberPoint c v y) v 0 = r • y := by
      ext u
      rcases eq_or_ne u v with rfl | hu
      · simp [hy.2.1]
      · simp [chamberPoint, hu, ← hr]
    rw [hupd, spread_smul hr0.le]
    simp only [chamberPoint, ← hr, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hy.2.1, mul_zero,
      Pi.single_eq_same, zero_add]
    have : r * (1 - spread y) = 1 - c := div_mul_cancel₀ _ hs'.ne'
    linarith

omit h0 in
theorem pos_lt_one_of_mem_chamber {v : V} {x : V → ℝ} (hx : x ∈ chamber c K v) :
    0 < x v ∧ x v < 1 := by
  obtain ⟨hx, hmax, he⟩ := hx
  have hn := nonneg_of_mem hx
  refine ⟨lt_of_le_of_ne (hn v) fun h ↦ ?_, lt_of_le_of_ne (sum_eq_one_of_mem hx ▸
    Finset.single_le_sum (fun u _ ↦ hn u) (Finset.mem_univ v)) fun h ↦ ?_⟩
  · have := sum_eq_one_of_mem hx
    rw [Finset.sum_eq_zero fun u _ ↦ le_antisymm ((hmax u).trans h.ge) (hn u)] at this
    exact zero_ne_one this
  · have hupd : update x v 0 = 0 := by
      ext u
      rcases eq_or_ne u v with rfl | hu
      · simp
      · rw [update_of_ne hu]
        have := sum_eq_one_of_mem hx
        rw [← Finset.add_sum_erase _ _ (Finset.mem_univ v), h, add_eq_left] at this
        exact (Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ hn i).1 this u
          (Finset.mem_erase.2 ⟨hu, Finset.mem_univ u⟩)
    rw [hupd, spread_eq_of_forall_le (w := v) le_rfl fun _ ↦ le_rfl, h,
      show rest v (0 : V → ℝ) = 0 from le_antisymm ((rest_le_iff le_rfl).2 fun _ _ ↦ le_rfl)
        (rest_nonneg v _)] at he
    simp at he
    linarith

theorem linkPoint_mem_offCells {v : V} {x : V → ℝ} (hx : x ∈ chamber c K v) :
    linkPoint v x ∈ vertexLink K v ∧ linkPoint v x ∈ offCells c ∧
      chamberPoint c v (linkPoint v x) = x := by
  obtain ⟨hpos, hlt⟩ := pos_lt_one_of_mem_chamber h1 hx
  obtain ⟨hxK, hmax, he⟩ := hx
  set y := linkPoint v x with hy
  have hyL : y ∈ vertexLink K v := linkPoint_mem hxK hpos hlt
  have hr : 0 < 1 - x v := sub_pos.2 hlt
  rw [update_eq_smul_linkPoint hlt.ne, ← hy, spread_smul hr.le] at he
  have hxy : ∀ u, u ≠ v → (1 - x v) * y u = x u := fun u hu ↦ by
    rw [hy, linkPoint, if_neg hu, mul_div_cancel₀ _ hr.ne']
  have hs : spread y ≠ 1 := fun h ↦ by rw [h] at he; linarith
  refine ⟨hyL, fun w ↦ ?_, ?_⟩
  · by_contra! h
    have hw : y ∈ cell c w := h.le
    have htop : ∀ u, y u ≤ y w := fun u ↦ (eq_or_ne u w).elim (fun e ↦ e ▸ le_rfl) fun hu ↦
      (lt_of_mem_cell h0 (nonneg_of_mem hyL.1) hw hu).le
    rw [spread_eq_of_forall_le (nonneg_of_mem hyL.1 w) htop] at he
    rcases eq_or_ne w v with rfl | hwv
    · rw [hyL.2.1] at h
      linarith [rest_nonneg w y]
    · have h2 := hmax w
      rw [← hxy w hwv] at h2
      nlinarith [nonneg_of_mem hyL.1 w]
  · have hrad : (1 - c) / (1 - spread y) = 1 - x v := by
      rw [div_eq_iff (sub_ne_zero.2 hs.symm)]
      linarith
    ext u
    rcases eq_or_ne u v with rfl | hu
    · simp [chamberPoint, hrad, hyL.2.1]
    · simp [chamberPoint, hrad, hu, hxy u hu]

/-- The chamber of a vertex is its link without the open cells. -/
def chamberHomeo (v : V) :
    ↥(vertexLink K v ∩ offCells c) ≃ₜ ↥(chamber c K v) where
  toFun y := ⟨chamberPoint c v y, (chamberPoint_mem h0 h1 y.2.1 y.2.2).1⟩
  invFun x := ⟨linkPoint v x, (linkPoint_mem_offCells h0 h1 x.2).1,
    (linkPoint_mem_offCells h0 h1 x.2).2.1⟩
  left_inv y := Subtype.ext (chamberPoint_mem h0 h1 y.2.1 y.2.2).2
  right_inv x := Subtype.ext (linkPoint_mem_offCells h0 h1 x.2).2.2
  continuous_toFun := by
    have hr : Continuous fun y : ↥(vertexLink K v ∩ offCells c) ↦
        (1 - c) / (1 - spread (y : V → ℝ)) :=
      continuous_const.div (continuous_const.sub
        (continuous_spread.comp continuous_subtype_val)) fun y ↦ by
          obtain ⟨w, -, hw⟩ := Finset.exists_max_image Finset.univ (y : V → ℝ)
            Finset.univ_nonempty
          exact sub_ne_zero.2 (spread_le_of_mem_offCells h0 h1 y.2.1 y.2.2
            fun u ↦ hw u (Finset.mem_univ u)).1.ne'
    refine Continuous.subtype_mk ((hr.smul continuous_subtype_val).add ?_) _
    exact (continuous_single v).comp (continuous_const.sub hr)
  continuous_invFun := by
    refine Continuous.subtype_mk (continuous_pi fun u ↦ ?_) _
    simp only [linkPoint]
    split_ifs
    · exact continuous_const
    · exact ((continuous_apply u).comp continuous_subtype_val).div
        (continuous_const.sub ((continuous_apply v).comp continuous_subtype_val)) fun x ↦
        (sub_pos.2 (pos_lt_one_of_mem_chamber h1 x.2).2).ne'

/-- A point of the chamber of `v` lies in that of `w` exactly when its end is in the cell of `w`,
and then the end lies on the boundary of the cell. -/
theorem linkPoint_mem_cell_iff {v w : V} (hvw : v ≠ w) {x : V → ℝ} (hx : x ∈ chamber c K v) :
    linkPoint v x ∈ cell c w ↔ x w = x v := by
  obtain ⟨hyL, ho, -⟩ := linkPoint_mem_offCells h0 h1 hx
  obtain ⟨hpos, hlt⟩ := pos_lt_one_of_mem_chamber h1 hx
  obtain ⟨hxK, hmax, he⟩ := hx
  set y := linkPoint v x with hy
  have hr : 0 < 1 - x v := sub_pos.2 hlt
  rw [update_eq_smul_linkPoint hlt.ne, ← hy, spread_smul hr.le] at he
  have hxy : ∀ u, u ≠ v → (1 - x v) * y u = x u := fun u hu ↦ by
    rw [hy, linkPoint, if_neg hu, mul_div_cancel₀ _ hr.ne']
  have key : (∀ u, y u ≤ y w) → ((1 - x v) * ((2 - c) * y w - c - 2 * rest w y) =
      (x w - x v) * (1 - c)) := fun htop ↦ by
    rw [spread_eq_of_forall_le (nonneg_of_mem hyL.1 w) htop] at he
    rw [← hxy w hvw.symm]
    linear_combination (1 : ℝ) * he
  constructor
  · intro hw
    have htop : ∀ u, y u ≤ y w := fun u ↦ (eq_or_ne u w).elim (fun e ↦ e ▸ le_rfl) fun hu ↦
      (lt_of_mem_cell h0 (nonneg_of_mem hyL.1) hw hu).le
    have e : (2 - c) * y w = c + 2 * rest w y := le_antisymm (ho w) hw
    have := key htop
    rw [e, show c + 2 * rest w y - c - 2 * rest w y = 0 by ring, mul_zero] at this
    rcases mul_eq_zero.1 this.symm with h | h <;> linarith
  · intro e
    have htop : ∀ u, y u ≤ y w := fun u ↦ by
      rcases eq_or_ne u v with rfl | hu
      · rw [hyL.2.1]; exact nonneg_of_mem hyL.1 w
      · exact le_of_mul_le_mul_left ((hxy u hu).trans_le ((hmax u).trans
          (e.ge.trans (hxy w hvw.symm).ge))) hr
    have := key htop
    rw [e, sub_self, zero_mul] at this
    rcases mul_eq_zero.1 this with h | h
    · linarith
    · show c + 2 * rest w y ≤ (2 - c) * y w
      linarith

omit [Fintype V] [Nonempty V] h0 h1 in
/-- Where two weights are equal the two ends are exchanged by the transposition. -/
theorem linkPoint_comp_swap {v w : V} {x : V → ℝ} (e : x w = x v) :
    linkPoint w x = linkPoint v x ∘ Equiv.swap v w := by
  ext u
  rcases eq_or_ne u v with rfl | huv
  · simp [linkPoint, Equiv.swap_apply_left, e, eq_comm (a := u) (b := w)]
  rcases eq_or_ne u w with rfl | huw
  · simp [linkPoint, Equiv.swap_apply_right]
  · simp [linkPoint, Equiv.swap_apply_of_ne_of_ne huv huw, huv, huw, e]

omit h0 in
/-- A point at which two weights lead equally lies in both chambers. -/
theorem mem_chamber_of_eq {v w : V} {x : V → ℝ} (hx : x ∈ chamber c K v) (e : x w = x v) :
    x ∈ chamber c K w := by
  obtain ⟨hpos, hlt⟩ := pos_lt_one_of_mem_chamber h1 hx
  obtain ⟨hxK, hmax, he⟩ := hx
  refine ⟨hxK, fun u ↦ e.symm ▸ hmax u, ?_⟩
  rcases eq_or_ne w v with rfl | hwv
  · exact he
  have hn := nonneg_of_mem hxK
  have hne : ∀ {a b : V}, a ≠ b → x a = x v → x b = x v →
      spread (update x a 0) = x v - 2 * rest b (update x a 0) := fun {a b} hab ha hb ↦ by
    have hb' : update x a 0 b = x v := by rw [update_of_ne hab.symm, hb]
    rw [← hb']
    refine spread_eq_of_forall_le (hb'.symm ▸ hn v) fun u ↦ ?_
    rcases eq_or_ne u a with rfl | hu
    · simp [hb', hn v]
    · rw [update_of_ne hu, hb']; exact hmax u
  have hrest : rest v (update x w 0) = rest w (update x v 0) := by
    refine Finset.sup'_congr _ rfl fun u _ ↦ ?_
    rcases eq_or_ne u v with rfl | huv
    · simp [hwv.symm]
    rcases eq_or_ne u w with rfl | huw
    · simp [huv]
    · simp [huv, huw]
  rw [hne hwv.symm rfl e] at he
  rw [hne hwv e rfl, hrest, e]
  exact he

end Canon.CraneYetter

end
