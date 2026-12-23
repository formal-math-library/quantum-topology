import Canon.Other.Proofs.Lemmas.Knot.WhiteheadDouble.Octagon
import Canon.Other.Proofs.Lemmas.Topology.FacetComplex.Placement

/-!
# The octagon in the join of two polygons

The coordinates are carried onto the join of a triangle, for the angle, and a square, less the
square; this projective map takes the eight edges of the octagon to straight segments. Starrings
at rational points make these segments and the square edges of a full subcomplex.

## Main definitions

* `Canon.WhiteheadOctagon.subdivided`, `Canon.WhiteheadOctagon.link`

## Main results

* `Canon.WhiteheadOctagon.nonempty_homeomorph_complement_link`
-/

noncomputable section

open Set Finset Topology Canon.FacetComplex

namespace Canon.WhiteheadOctagon

/-! ### Data -/

/-- A bound for all vertices: `0, 1, 2` is the triangle and `3, 4, 5, 6` the square. -/
def bound : ℕ := 160

/-- The join of the triangle and the square. -/
def joinFacets : List ℕ :=
  (List.range 3).flatMap fun i => (List.range 4).map fun j =>
    maskOf [i, (i + 1) % 3, 3 + j, 3 + (j + 1) % 4]

/-- The starrings: six corners of the octagon, then midpoints of the chords of the link. -/
def stars : List (ℕ × List (ℕ × ℚ)) :=
  [(7, [(1, 1 / 2), (3, 1 / 4), (4, 1 / 4)]), (8, [(0, 1 / 2), (3, 1 / 2)]),
   (9, [(2, 1 / 2), (3, 1 / 4), (6, 1 / 4)]), (10, [(2, 1 / 2), (4, 1 / 4), (5, 1 / 4)]),
   (11, [(0, 1 / 2), (5, 1 / 2)]), (12, [(1, 1 / 2), (5, 1 / 4), (6, 1 / 4)]),
   (13, [(1, 1 / 2), (2, 1 / 2)]), (14, [(1, 1 / 2), (3, 1 / 2)]), (15, [(1, 1 / 2), (4, 1 / 2)]),
   (16, [(1, 1 / 2), (5, 1 / 2)]), (17, [(1, 1 / 2), (6, 1 / 2)]), (18, [(1, 1 / 2), (7, 1 / 2)]),
   (19, [(1, 1 / 2), (8, 1 / 2)]), (20, [(1, 1 / 2), (11, 1 / 2)]),
   (21, [(1, 1 / 2), (12, 1 / 2)]), (22, [(2, 1 / 2), (3, 1 / 2)]),
   (23, [(2, 1 / 2), (4, 1 / 2)]), (24, [(2, 1 / 2), (5, 1 / 2)]), (25, [(2, 1 / 2), (6, 1 / 2)]),
   (26, [(2, 1 / 2), (8, 1 / 2)]), (27, [(2, 1 / 2), (9, 1 / 2)]),
   (28, [(2, 1 / 2), (10, 1 / 2)]), (29, [(2, 1 / 2), (11, 1 / 2)]),
   (30, [(3, 1 / 2), (7, 1 / 2)]), (31, [(3, 1 / 2), (8, 1 / 2)]), (32, [(3, 1 / 2), (9, 1 / 2)]),
   (33, [(4, 1 / 2), (7, 1 / 2)]), (34, [(4, 1 / 2), (8, 1 / 2)]),
   (35, [(4, 1 / 2), (10, 1 / 2)]), (36, [(4, 1 / 2), (11, 1 / 2)]),
   (37, [(5, 1 / 2), (10, 1 / 2)]), (38, [(5, 1 / 2), (11, 1 / 2)]),
   (39, [(5, 1 / 2), (12, 1 / 2)]), (40, [(6, 1 / 2), (8, 1 / 2)]),
   (41, [(6, 1 / 2), (9, 1 / 2)]), (42, [(6, 1 / 2), (11, 1 / 2)]),
   (43, [(6, 1 / 2), (12, 1 / 2)])]

/-- The subdivided join. -/
def subdivided : List ℕ := (applyStars bound stars joinFacets).getD []

/-- The weights of the vertices at the seven vertices of the join. -/
def vertexPlaces : List (List ℚ) := placesOf 7 stars

/-- An edge of the octagon in coordinates: over the half period from `k / 2`, from `(Y₀, X₀)` to
`(Y₁, X₁)`, between two vertices of the subdivision. -/
structure Piece where
  /-- The place of the half period. -/
  k : ℤ
  /-- The second coordinate at the start. -/
  Y₀ : ℚ
  /-- The height at the start. -/
  X₀ : ℚ
  /-- The second coordinate at the end. -/
  Y₁ : ℚ
  /-- The height at the end. -/
  X₁ : ℚ
  /-- The vertex at the start. -/
  a : ℕ
  /-- The vertex at the end. -/
  b : ℕ

/-- The edges of the octagon. -/
def pieces : List Piece :=
  [⟨-2, 0, 0, 1 / 2, -(1 / 2), 1, 9⟩, ⟨-1, 1 / 2, -(1 / 2), 1, 0, 9, 8⟩,
    ⟨0, 1, 0, 1 / 2, 1 / 2, 8, 7⟩, ⟨1, 1 / 2, 1 / 2, 0, 0, 7, 2⟩,
    ⟨-2, 0, 0, -(1 / 2), 1 / 2, 1, 10⟩, ⟨-1, -(1 / 2), 1 / 2, -1, 0, 10, 11⟩,
    ⟨0, -1, 0, -(1 / 2), -(1 / 2), 11, 12⟩, ⟨1, -(1 / 2), -(1 / 2), 0, 0, 12, 2⟩]

/-- The square as a subcomplex. -/
def squareEdges : List ℕ := (List.range 4).map fun j => maskOf [3 + j, 3 + (j + 1) % 4]

/-- The square and the octagon as a subcomplex. -/
def link : List ℕ := squareEdges ++ pieces.map fun p => maskOf [p.a, p.b]

/-- The weight of a coordinate triple at a vertex of the join, before normalising. -/
def rawWeight (T : Fin 3 → ℚ) (Y X : ℚ) (i : ℕ) : ℚ :=
  [T 0, T 1, T 2, max Y 0, max X 0, max (-Y) 0, max (-X) 0].getD i 0

/-- The tents over the corners at the start of a half period. -/
def cornerTent (k : ℤ) (i : Fin 3) : ℚ := if (k - i.val) % 3 = 0 then 1 else 0

/-- The conditions on a piece: no coordinate changes sign and the ends are placed as computed. -/
def Piece.check (p : Piece) : Bool :=
  decide (0 ≤ p.Y₀ * p.Y₁) && decide (0 ≤ p.X₀ * p.X₁) &&
    decide (p.a < bound ∧ p.b < bound ∧ p.a ≠ p.b) &&
    (List.range 7).all fun i =>
      placeAt vertexPlaces i p.a * (1 + |p.Y₀| + |p.X₀|) ==
          rawWeight (cornerTent p.k) p.Y₀ p.X₀ i &&
      placeAt vertexPlaces i p.b * (1 + |p.Y₁| + |p.X₁|) ==
        rawWeight (cornerTent (p.k + 1)) p.Y₁ p.X₁ i

/-- The starrings lead to the subdivision, which the places respect. -/
theorem certificate : applyStars bound stars joinFacets = some subdivided ∧
    canPlace bound 7 vertexPlaces joinFacets stars = true ∧
    pieces.all Piece.check = true := by
  decide +kernel

/-! ### The tents -/

/-- The tent of height one over the corner `i / 2` of the circle of length `3/2`. -/
def hat (i : ℕ) (x : AddCircle (3 / 2 : ℝ)) : ℝ :=
  max 0 (1 - 2 * ‖x - ((i / 2 : ℝ) : AddCircle (3 / 2 : ℝ))‖)

/-- The tents are continuous. -/
theorem continuous_hat (i : ℕ) : Continuous (hat i) := by unfold hat; fun_prop

/-- The tents on a half period. -/
theorem hat_coe {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (k : ℤ) (i : Fin 3) :
    hat i ((k + u) / 2 : ℝ) = (1 - u) * cornerTent k i + u * cornerTent (k + 1) i := by
  obtain ⟨hu0, hu1⟩ := hu
  have hrep : ∀ r : ℝ, |r| ≤ 3 / 4 →
      ‖(r : AddCircle (3 / 2 : ℝ))‖ = |r| := fun r hr =>
    (AddCircle.norm_coe_eq_abs_iff (3 / 2) (by norm_num)).2 (by
      rw [abs_of_pos (by norm_num : (0 : ℝ) < 3 / 2)]; linarith)
  obtain ⟨q, d, hd, he⟩ : ∃ (q d : ℤ), (d = -1 ∨ d = 0 ∨ d = 1) ∧ k - i.val = 3 * q + d :=
    ⟨(k - i.val + 1) / 3, (k - i.val + 1) % 3 - 1, by omega, by omega⟩
  have hx : (((k + u) / 2 : ℝ) : AddCircle (3 / 2 : ℝ)) -
      (((i : ℕ) / 2 : ℝ) : AddCircle (3 / 2 : ℝ)) =
      (((d + u) / 2 : ℝ) : AddCircle (3 / 2 : ℝ)) := by
    rw [← QuotientAddGroup.mk_sub, QuotientAddGroup.eq_iff_sub_mem,
      AddSubgroup.mem_zmultiples_iff]
    refine ⟨q, ?_⟩
    have : (k : ℝ) - (i : ℕ) = 3 * q + d := by exact_mod_cast he
    rw [zsmul_eq_mul]
    linarith
  rw [hat, hx]
  rcases hd with rfl | rfl | rfl
  · rw [cornerTent, cornerTent, if_neg (by omega), if_pos (by omega),
      hrep _ (by rw [abs_le]; constructor <;> push_cast <;> linarith)]
    push_cast
    rw [abs_of_nonpos (by linarith), max_eq_right (by linarith)]
    ring
  · rw [cornerTent, cornerTent, if_pos (by omega), if_neg (by omega),
      hrep _ (by rw [abs_le]; constructor <;> push_cast <;> linarith)]
    push_cast
    rw [abs_of_nonneg (by linarith), max_eq_right (by linarith)]
    ring
  · rw [cornerTent, cornerTent, if_neg (by omega), if_neg (by omega)]
    push_cast
    simp only [mul_zero, add_zero]
    refine max_eq_left ?_
    rcases le_or_gt ((1 + u) / 2) (3 / 4) with h | h
    · rw [hrep _ (by rw [abs_of_nonneg (by linarith)]; exact h), abs_of_nonneg (by linarith)]
      linarith
    · rw [show (((1 + u) / 2 : ℝ) : AddCircle (3 / 2 : ℝ)) = (((1 + u) / 2 - 3 / 2 : ℝ)) by
          rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
          exact ⟨1, by simp⟩,
        hrep _ (by rw [abs_le]; constructor <;> linarith), abs_of_nonpos (by linarith)]
      linarith

/-- Every point of the circle lies on a half period. -/
theorem exists_halfPeriod (x : AddCircle (3 / 2 : ℝ)) :
    ∃ (k : ℤ) (u : ℝ), (k = 0 ∨ k = 1 ∨ k = 2) ∧ u ∈ Icc (0 : ℝ) 1 ∧
      x = (((k + u) / 2 : ℝ) : AddCircle (3 / 2 : ℝ)) := by
  have : Fact (0 < (3 / 2 : ℝ)) := ⟨by norm_num⟩
  obtain ⟨s, ⟨hs0, hs1⟩, rfl⟩ : ∃ s ∈ Set.Ico (0 : ℝ) (0 + 3 / 2),
      ((s : ℝ) : AddCircle (3 / 2 : ℝ)) = x :=
    ⟨_, (AddCircle.equivIco (3 / 2) 0 x).2, AddCircle.coe_equivIco⟩
  rcases lt_or_ge (2 * s) 1 with h1 | h1
  · exact ⟨0, 2 * s, .inl rfl, ⟨by linarith, h1.le⟩, by congr 1; push_cast; ring⟩
  rcases lt_or_ge (2 * s) 2 with h2 | h2
  · exact ⟨1, 2 * s - 1, .inr (.inl rfl), ⟨by linarith, by linarith⟩, by congr 1; push_cast; ring⟩
  · exact ⟨2, 2 * s - 2, .inr (.inr rfl), ⟨by linarith, by linarith⟩, by congr 1; push_cast; ring⟩

/-! ### The embedding in the join -/

/-- The weights of a point of the coordinates in the join, before normalising. -/
def rawJoin (z : Cover) (i : ℕ) : ℝ :=
  [hat 0 z.1, hat 1 z.1, hat 2 z.1, max z.2.1 0, max z.2.2 0, max (-z.2.1) 0,
    max (-z.2.2) 0].getD i 0

/-- The total weight before normalising. -/
def total (z : Cover) : ℝ := 1 + |z.2.1| + |z.2.2|

/-- The map of the coordinates into the join. -/
def toJoin (z : Cover) (i : ℕ) : ℝ := rawJoin z i / total z

/-- The total weight is positive. -/
theorem total_pos (z : Cover) : 0 < total z := by unfold total; positivity

/-- The seven vertices of the join. -/
theorem range_seven : Finset.range 7 = ({0, 1, 2, 3, 4, 5, 6} : Finset ℕ) := by decide

/-- Nothing sits beyond the seven vertices. -/
theorem rawJoin_of_le (z : Cover) {i : ℕ} (hi : 7 ≤ i) : rawJoin z i = 0 :=
  List.getD_eq_default _ _ hi

/-- The map into the join is continuous. -/
theorem continuous_toJoin : Continuous toJoin := by
  refine continuous_pi fun i => Continuous.div ?_ (by unfold total; fun_prop)
    fun z => (total_pos z).ne'
  have h0 : Continuous fun z : Cover => hat 0 z.1 := (continuous_hat 0).comp continuous_fst
  have h1 : Continuous fun z : Cover => hat 1 z.1 := (continuous_hat 1).comp continuous_fst
  have h2 : Continuous fun z : Cover => hat 2 z.1 := (continuous_hat 2).comp continuous_fst
  unfold rawJoin
  rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp <;> fun_prop

/-- The tents on a half period, one of the three. -/
theorem hat_cases {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {k : ℤ} (hk : k = 0 ∨ k = 1 ∨ k = 2) :
    (hat 0 ((k + u) / 2 : ℝ), hat 1 ((k + u) / 2 : ℝ), hat 2 ((k + u) / 2 : ℝ)) =
      if k = 0 then (1 - u, u, 0) else if k = 1 then (0, 1 - u, u) else (u, 0, 1 - u) := by
  have h := hat_coe hu k
  have h0 := h 0; have h1 := h 1; have h2 := h 2
  simp only [Fin.val_zero, Fin.val_one, Fin.val_two] at h0 h1 h2
  rw [h0, h1, h2]
  rcases hk with rfl | rfl | rfl <;> norm_num [cornerTent]

/-- The facets of the join. -/
theorem mem_joinFacets {t : ℕ} : t ∈ joinFacets ↔
    ∃ i < 3, ∃ j < 4, t = maskOf [i, (i + 1) % 3, 3 + j, 3 + (j + 1) % 4] := by
  simp [joinFacets, List.mem_flatMap, List.mem_map, List.mem_range, eq_comm]

/-- Points of the image lie in the join off the square. -/
theorem toJoin_mem (z : Cover) :
    toJoin z ∈ realization bound joinFacets \ realization bound squareEdges := by
  obtain ⟨k, u, hk, hu, hz⟩ := exists_halfPeriod z.1
  have hh := hat_cases hu hk
  rw [← hz] at hh
  have hsum : ∑ i ∈ range bound, toJoin z i = 1 := by
    rw [← Finset.sum_subset (Finset.range_subset_range.2 (show 7 ≤ bound by decide))
      fun i _ hi => ?_, range_seven]
    · simp only [toJoin, ← Finset.sum_div, div_eq_one_iff_eq (total_pos z).ne']
      have hT : hat 0 z.1 + hat 1 z.1 + hat 2 z.1 = 1 := by
        rcases hk with rfl | rfl | rfl <;> simp at hh <;> obtain ⟨a, b, c⟩ := hh <;>
          rw [a, b, c] <;> ring
      simp [rawJoin, total, Finset.sum_insert]
      rw [← max_zero_add_max_neg_zero_eq_abs_self z.2.1,
        ← max_zero_add_max_neg_zero_eq_abs_self z.2.2]
      linarith
    · simp only [Finset.mem_range, not_lt] at hi
      simp [toJoin, rawJoin_of_le z hi]
  have hnn : ∀ i, 0 ≤ toJoin z i := fun i => by
    refine div_nonneg ?_ (total_pos z).le
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;> simp [rawJoin, hat]
  obtain ⟨j, hj, hY, hX⟩ : ∃ j < 4, (if j = 0 ∨ j = 3 then 0 ≤ z.2.1 else z.2.1 ≤ 0) ∧
      (if j = 0 ∨ j = 1 then 0 ≤ z.2.2 else z.2.2 ≤ 0) := by
    rcases le_total 0 z.2.1 with a | a <;> rcases le_total 0 z.2.2 with b | b
    exacts [⟨0, by simp [a, b]⟩, ⟨3, by simp [a, b]⟩, ⟨1, by simp [a, b]⟩, ⟨2, by simp [a, b]⟩]
  refine ⟨⟨_, mem_joinFacets.2 ⟨k.toNat, by omega, j, hj, rfl⟩, hnn, fun i hi => ?_, hsum⟩,
    fun hsq => ?_⟩
  · refine div_eq_zero_iff.2 (.inl ?_)
    have hb : i < 7 → i ∉ [k.toNat, (k.toNat + 1) % 3, 3 + j, 3 + (j + 1) % 4] := fun h7 hm =>
      hi ⟨h7.trans_le (by decide), testBit_maskOf.2 hm⟩
    rcases i with _ | _ | _ | _ | _ | _ | _ | i <;>
      [skip; skip; skip; skip; skip; skip; skip; simp [rawJoin]] <;>
      simp [rawJoin] at hb ⊢ <;>
      rcases hk with rfl | rfl | rfl <;> simp at hh hb <;> try omega
    all_goals first
      | (obtain ⟨a, b, c⟩ := hh; linarith)
      | (interval_cases j <;> simp at hb hY hX ⊢ <;> linarith)
  · obtain ⟨t, ht, hx⟩ := hsq
    obtain ⟨l, hl, rfl⟩ := List.mem_map.1 ht
    have hz' : ∀ i : Fin 3, toJoin z i = 0 := fun i => hx.2.1 i fun hh' => by
      have := testBit_maskOf.1 hh'.2
      simp at this
      omega
    have h0 := hz' 0; have h1 := hz' 1; have h2 := hz' 2
    simp [toJoin, rawJoin, (total_pos z).ne'] at h0 h1 h2
    rcases hk with rfl | rfl | rfl <;> simp at hh <;> obtain ⟨a, b, c⟩ := hh <;> linarith

/-- The map to the join is a homeomorphism onto the join less the square. -/
theorem exists_joinHomeomorph : ∃ e : Cover ≃ₜ
    (realization bound joinFacets \ realization bound squareEdges : Set (ℕ → ℝ)),
    ∀ z, (e z : ℕ → ℝ) = toJoin z := by
  have : Fact (0 < (3 / 2 : ℝ)) := ⟨by norm_num⟩
  let τ : AddCircle (3 / 2 : ℝ) → ℝ × ℝ × ℝ := fun x => (hat 0 x, hat 1 x, hat 2 x)
  have hτ : Continuous τ :=
    (continuous_hat 0).prodMk ((continuous_hat 1).prodMk (continuous_hat 2))
  have hinj : Function.Injective τ := by
    intro x y hxy
    obtain ⟨k, u, hk, hu, rfl⟩ := exists_halfPeriod x
    obtain ⟨l, w, hl, hw, rfl⟩ := exists_halfPeriod y
    simp only [τ, hat_cases hu hk, hat_cases hw hl] at hxy
    obtain ⟨hu0, hu1⟩ := hu
    obtain ⟨hw0, hw1⟩ := hw
    rw [QuotientAddGroup.eq_iff_sub_mem, AddSubgroup.mem_zmultiples_iff]
    rcases hk with rfl | rfl | rfl <;> rcases hl with rfl | rfl | rfl <;> simp at hxy <;>
      first
        | (refine ⟨0, ?_⟩; simp; linarith)
        | (refine ⟨1, ?_⟩; simp; linarith)
        | (refine ⟨-1, ?_⟩; simp; linarith)
  let g : AddCircle (3 / 2 : ℝ) ≃ₜ range τ :=
    (hτ.isClosedEmbedding hinj).isEmbedding.toHomeomorph
  let J : Set (ℕ → ℝ) := realization bound joinFacets \ realization bound squareEdges
  let side : J → ℝ := fun x => x.1 0 + x.1 1 + x.1 2
  have hside : ∀ x : J, 0 < side x := by
    rintro ⟨x, ⟨t, ht, hx⟩, hsq⟩
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_joinFacets.1 ht
    refine lt_of_le_of_ne (by linarith [hx.1 0, hx.1 1, hx.1 2]) fun h0 => hsq
      ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩, hx.1, fun p hp => ?_, hx.2.2⟩
    by_cases hpt : p < bound ∧ (maskOf [i, (i + 1) % 3, 3 + j, 3 + (j + 1) % 4]).testBit p
    · have hm := testBit_maskOf.1 hpt.2
      simp at hm
      have : p < 3 := by
        by_contra hge
        exact hp ⟨hpt.1, testBit_maskOf.2 (by simp; omega)⟩
      interval_cases p <;> linarith [hx.1 0, hx.1 1, hx.1 2]
    · exact hx.2.1 p hpt
  have hmem : ∀ x : J, (x.1 0 / side x, x.1 1 / side x, x.1 2 / side x) ∈ range τ := by
    intro x
    have hs := hside x
    obtain ⟨⟨t, ht, hx⟩, -⟩ := x.2
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_joinFacets.1 ht
    have hzero : ∀ p, p < 3 → p ≠ i → p ≠ (i + 1) % 3 → x.1 p = 0 := fun p hp h1 h2 =>
      hx.2.1 p fun hh => by
        have := testBit_maskOf.1 hh.2
        simp at this
        omega
    have hnn := hx.1
    refine ⟨(((i : ℤ) + x.1 ((i + 1) % 3) / side x) / 2 : ℝ), ?_⟩
    have hu : x.1 ((i + 1) % 3) / side x ∈ Icc (0 : ℝ) 1 := by
      refine ⟨div_nonneg (hnn _) hs.le, (div_le_one hs).2 ?_⟩
      interval_cases i <;> simp [side] <;> linarith [hnn 0, hnn 1, hnn 2]
    show (hat 0 _, hat 1 _, hat 2 _) = _
    rw [hat_cases hu (by omega)]
    interval_cases i <;> simp [side] at hs hzero ⊢ <;>
      simp [hzero] at hs ⊢ <;> field_simp <;> ring
  let inv : J → Cover := fun x => (g.symm ⟨_, hmem x⟩, (x.1 3 - x.1 5) / side x,
    (x.1 4 - x.1 6) / side x)
  have hsc : Continuous side := (((continuous_apply 0).comp continuous_subtype_val).add
    ((continuous_apply 1).comp continuous_subtype_val)).add
      ((continuous_apply 2).comp continuous_subtype_val)
  have hq : ∀ p : ℕ, Continuous fun x : J => x.1 p / side x := fun p =>
    ((continuous_apply p).comp continuous_subtype_val).div hsc fun x => (hside x).ne'
  have hinv : Continuous inv :=
    (g.symm.continuous.comp (((hq 0).prodMk ((hq 1).prodMk (hq 2))).subtype_mk _)).prodMk
      (((((continuous_apply 3).comp continuous_subtype_val).sub
        ((continuous_apply 5).comp continuous_subtype_val)).div hsc fun x => (hside x).ne').prodMk
      ((((continuous_apply 4).comp continuous_subtype_val).sub
        ((continuous_apply 6).comp continuous_subtype_val)).div hsc fun x => (hside x).ne'))
  have hleft : ∀ z, inv ⟨_, toJoin_mem z⟩ = z := by
    intro z
    obtain ⟨k, u, hk, hu, hz⟩ := exists_halfPeriod z.1
    have hh := hat_cases hu hk
    rw [← hz] at hh
    have hT : hat 0 z.1 + hat 1 z.1 + hat 2 z.1 = 1 := by
      rcases hk with rfl | rfl | rfl <;> simp at hh <;> obtain ⟨a, b, c⟩ := hh <;>
        rw [a, b, c] <;> ring
    have hs : side ⟨_, toJoin_mem z⟩ = 1 / total z := by
      simp only [side, toJoin, rawJoin, List.getD_cons_zero, List.getD_cons_succ, ← add_div, hT]
    have htot := (total_pos z).ne'
    refine Prod.ext (g.injective ?_) (Prod.ext ?_ ?_)
    · rw [g.apply_symm_apply]
      refine Subtype.ext (Prod.ext ?_ (Prod.ext ?_ ?_)) <;>
        simp [hs, g, τ, toJoin, rawJoin, htot]
    · show (toJoin z 3 - toJoin z 5) / side _ = _
      simp [hs, toJoin, rawJoin, htot, ← sub_div, max_zero_sub_max_neg_zero_eq_self]
    · show (toJoin z 4 - toJoin z 6) / side _ = _
      simp [hs, toJoin, rawJoin, htot, ← sub_div, max_zero_sub_max_neg_zero_eq_self]
  have hright : ∀ x : J, toJoin (inv x) = x.1 := by
    intro x
    have hs := hside x
    obtain ⟨⟨t, ht, hx⟩, -⟩ := x.2
    obtain ⟨i, hi, j, hj, rfl⟩ := mem_joinFacets.1 ht
    have hout : ∀ p, p ∉ [i, (i + 1) % 3, 3 + j, 3 + (j + 1) % 4] → x.1 p = 0 := fun p hp =>
      hx.2.1 p fun hh => hp (testBit_maskOf.1 hh.2)
    have hT : (hat 0 (inv x).1, hat 1 (inv x).1, hat 2 (inv x).1) =
        (x.1 0 / side x, x.1 1 / side x, x.1 2 / side x) :=
      congrArg Subtype.val (g.apply_symm_apply ⟨_, hmem x⟩)
    simp only [Prod.mk.injEq] at hT
    have hopp : (x.1 3 = 0 ∨ x.1 5 = 0) ∧ (x.1 4 = 0 ∨ x.1 6 = 0) := by
      interval_cases j <;> constructor <;>
        first
          | exact .inl (hout _ (by simp; omega))
          | exact .inr (hout _ (by simp; omega))
    have hnn := hx.1
    have hsum : x.1 0 + x.1 1 + x.1 2 + x.1 3 + x.1 4 + x.1 5 + x.1 6 = 1 := by
      have := hx.2.2
      rw [← Finset.sum_subset (Finset.range_subset_range.2 (show 7 ≤ bound by decide))
        fun p _ hp => hout p (by simp at hp ⊢; omega), range_seven] at this
      simp [Finset.sum_insert] at this
      linarith
    have hY : max ((inv x).2.1) 0 = x.1 3 / side x ∧ max (-(inv x).2.1) 0 = x.1 5 / side x := by
      show max ((x.1 3 - x.1 5) / side x) 0 = _ ∧ max (-((x.1 3 - x.1 5) / side x)) 0 = _
      rcases hopp.1 with e | e <;> simp [e, neg_div, div_nonneg, hnn, hs.le]
    have hX : max ((inv x).2.2) 0 = x.1 4 / side x ∧ max (-(inv x).2.2) 0 = x.1 6 / side x := by
      show max ((x.1 4 - x.1 6) / side x) 0 = _ ∧ max (-((x.1 4 - x.1 6) / side x)) 0 = _
      rcases hopp.2 with e | e <;> simp [e, neg_div, div_nonneg, hnn, hs.le]
    have htot : total (inv x) = 1 / side x := by
      rw [total, ← max_zero_add_max_neg_zero_eq_abs_self, ← max_zero_add_max_neg_zero_eq_abs_self,
        hY.1, hY.2, hX.1, hX.2]
      field_simp
      simp only [side]
      linarith
    funext p
    rw [toJoin, htot]
    rcases p with _ | _ | _ | _ | _ | _ | _ | p <;>
      simp [rawJoin, hT, hY, hX, hs.ne']
    exact (hout _ (by simp; omega)).symm
  exact ⟨⟨⟨fun z => ⟨_, toJoin_mem z⟩, inv, hleft, fun x => Subtype.ext (hright x)⟩,
    continuous_toJoin.subtype_mk _, hinv⟩, fun _ => rfl⟩

/-! ### The octagon -/

/-- The point of a piece at a parameter. -/
def Piece.point (p : Piece) (u : ℝ) : Cover :=
  ((((p.k + u) / 2 : ℝ) : AddCircle (3 / 2 : ℝ)), (1 - u) * p.Y₀ + u * p.Y₁,
    (1 - u) * p.X₀ + u * p.X₁)

/-- The octagon consists of its pieces. -/
theorem mem_octagon {z : Cover} :
    z ∈ octagon ↔ ∃ p ∈ pieces, ∃ u ∈ Icc (0 : ℝ) 1, p.point u = z := by
  constructor
  · rintro ⟨⟨s, Y⟩, hq, rfl⟩
    change |s| + |Y| = 1 at hq
    obtain ⟨hs0, hs1⟩ := abs_le.1 (show |s| ≤ 1 by linarith [abs_nonneg Y])
    have main : ∀ p ∈ pieces, ∀ u ∈ Icc (0 : ℝ) 1, s = ((p.k : ℝ) + u) / 2 →
        Y = (1 - u) * p.Y₀ + u * p.Y₁ → height s Y = (1 - u) * p.X₀ + u * p.X₁ →
        ∃ p ∈ pieces, ∃ u ∈ Icc (0 : ℝ) 1,
          p.point u = ((s : AddCircle (3 / 2 : ℝ)), Y, height s Y) := by
      intro p hp u hu e1 e2 e3
      exact ⟨p, hp, u, hu, by rw [Piece.point, e3, ← e2, ← e1]⟩
    rcases le_or_gt 0 Y with hY | hY
    · rw [abs_of_nonneg hY] at hq
      rcases le_or_gt s (-1 / 2) with a | a
      · rw [abs_of_nonpos (by linarith)] at hq
        refine main ⟨-2, 0, 0, 1 / 2, -(1 / 2), 1, 9⟩ (by simp [pieces]) (2 * s + 2)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;> norm_num [height, tent, hY, max_def, min_def] <;>
          grind
      rcases le_or_gt s 0 with b | b
      · rw [abs_of_nonpos b] at hq
        refine main ⟨-1, 1 / 2, -(1 / 2), 1, 0, 9, 8⟩ (by simp [pieces]) (2 * s + 1)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;> norm_num [height, tent, hY, max_def, min_def] <;>
          grind
      rw [abs_of_pos b] at hq
      rcases le_or_gt s (1 / 2) with c | c
      · refine main ⟨0, 1, 0, 1 / 2, 1 / 2, 8, 7⟩ (by simp [pieces]) (2 * s)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;> norm_num [height, tent, hY, max_def, min_def] <;>
          grind
      · refine main ⟨1, 1 / 2, 1 / 2, 0, 0, 7, 2⟩ (by simp [pieces]) (2 * s - 1)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;> norm_num [height, tent, hY, max_def, min_def] <;>
          grind
    · rw [abs_of_neg hY] at hq
      rcases le_or_gt s (-1 / 2) with a | a
      · rw [abs_of_nonpos (by linarith)] at hq
        refine main ⟨-2, 0, 0, -(1 / 2), 1 / 2, 1, 10⟩ (by simp [pieces]) (2 * s + 2)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;>
          norm_num [height, tent, hY.not_ge, max_def, min_def] <;> grind
      rcases le_or_gt s 0 with b | b
      · rw [abs_of_nonpos b] at hq
        refine main ⟨-1, -(1 / 2), 1 / 2, -1, 0, 10, 11⟩ (by simp [pieces]) (2 * s + 1)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;>
          norm_num [height, tent, hY.not_ge, max_def, min_def] <;> grind
      rw [abs_of_pos b] at hq
      rcases le_or_gt s (1 / 2) with c | c
      · refine main ⟨0, -1, 0, -(1 / 2), -(1 / 2), 11, 12⟩ (by simp [pieces]) (2 * s)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;>
          norm_num [height, tent, hY.not_ge, max_def, min_def] <;> grind
      · refine main ⟨1, -(1 / 2), -(1 / 2), 0, 0, 12, 2⟩ (by simp [pieces]) (2 * s - 1)
          ⟨by linarith, by linarith⟩ ?_ ?_ ?_ <;>
          norm_num [height, tent, hY.not_ge, max_def, min_def] <;> grind
  · rintro ⟨p, hp, u, ⟨hu0, hu1⟩, rfl⟩
    refine ⟨((p.k + u) / 2, (1 - u) * p.Y₀ + u * p.Y₁), ?_, ?_⟩
    · fin_cases hp <;> norm_num [abs_eq_max_neg, max_def] <;> grind
    · refine Prod.ext rfl (Prod.ext rfl ?_)
      fin_cases hp <;> norm_num [Piece.point, height, tent, max_def, min_def] <;> grind

/-- A piece goes to the segment between its vertices. -/
theorem toJoin_point {p : Piece} (hp : p ∈ pieces) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) {i : ℕ}
    (hi : i < 7) : toJoin (p.point u) i * total (p.point u) =
      (1 - u) * ((1 + |(p.Y₀ : ℝ)| + |(p.X₀ : ℝ)|) * placeAt vertexPlaces i p.a) +
        u * ((1 + |(p.Y₁ : ℝ)| + |(p.X₁ : ℝ)|) * placeAt vertexPlaces i p.b) := by
  have hc := List.all_eq_true.1 certificate.2.2 p hp
  simp only [Piece.check, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_range,
    beq_iff_eq] at hc
  obtain ⟨⟨⟨hY, hX⟩, -⟩, hq⟩ := hc
  obtain ⟨h0, h1⟩ := hq i hi
  have h0' : (placeAt vertexPlaces i p.a : ℝ) * (1 + |(p.Y₀ : ℝ)| + |(p.X₀ : ℝ)|) =
      rawWeight (cornerTent p.k) p.Y₀ p.X₀ i := by exact_mod_cast h0
  have h1' : (placeAt vertexPlaces i p.b : ℝ) * (1 + |(p.Y₁ : ℝ)| + |(p.X₁ : ℝ)|) =
      rawWeight (cornerTent (p.k + 1)) p.Y₁ p.X₁ i := by exact_mod_cast h1
  rw [mul_comm _ (placeAt vertexPlaces i p.a : ℝ), mul_comm _ (placeAt vertexPlaces i p.b : ℝ),
    h0', h1', toJoin, div_mul_cancel₀ _ (total_pos _).ne']
  have hmax : ∀ a b : ℝ, 0 ≤ a * b → max ((1 - u) * a + u * b) 0 =
      (1 - u) * max a 0 + u * max b 0 := by
    intro a b hab
    obtain ⟨hu0, hu1⟩ := hu
    rcases mul_nonneg_iff.1 hab with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [max_eq_left ha, max_eq_left hb, max_eq_left (by nlinarith)]
    · rw [max_eq_right ha, max_eq_right hb, max_eq_right (by nlinarith)]
      simp
  have hY' : (0 : ℝ) ≤ (p.Y₀ : ℝ) * p.Y₁ := by exact_mod_cast hY
  have hX' : (0 : ℝ) ≤ (p.X₀ : ℝ) * p.X₁ := by exact_mod_cast hX
  have h := hat_coe hu p.k
  rcases i with _ | _ | _ | _ | _ | _ | _ | i
  · simpa [rawJoin, rawWeight, Piece.point] using h 0
  · simpa [rawJoin, rawWeight, Piece.point] using h 1
  · simpa [rawJoin, rawWeight, Piece.point] using h 2
  · simpa [rawJoin, rawWeight, Piece.point] using hmax _ _ hY'
  · simpa [rawJoin, rawWeight, Piece.point] using hmax _ _ hX'
  · simpa [rawJoin, rawWeight, Piece.point, neg_add, mul_neg, add_comm] using
      hmax (-p.Y₀) (-p.Y₁) (by linarith [neg_mul_neg (p.Y₀ : ℝ) p.Y₁])
  · simpa [rawJoin, rawWeight, Piece.point, neg_add, mul_neg, add_comm] using
      hmax (-p.X₀) (-p.X₁) (by linarith [neg_mul_neg (p.X₀ : ℝ) p.X₁])
  · omega

/-- The total weight along a piece is linear. -/
theorem total_point {p : Piece} (hp : p ∈ pieces) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) :
    total (p.point u) = (1 - u) * (1 + |(p.Y₀ : ℝ)| + |(p.X₀ : ℝ)|) +
      u * (1 + |(p.Y₁ : ℝ)| + |(p.X₁ : ℝ)|) := by
  obtain ⟨hu0, hu1⟩ := hu
  have hc := List.all_eq_true.1 certificate.2.2 p hp
  simp only [Piece.check, Bool.and_eq_true, decide_eq_true_iff] at hc
  have key : ∀ a b : ℚ, 0 ≤ a * b →
      |(1 - u) * (a : ℝ) + u * b| = (1 - u) * |(a : ℝ)| + u * |(b : ℝ)| := by
    intro a b hab
    have hab' : (0 : ℝ) ≤ (a : ℝ) * b := by exact_mod_cast hab
    rcases mul_nonneg_iff.1 hab' with ⟨ha, hb⟩ | ⟨ha, hb⟩
    · rw [abs_of_nonneg ha, abs_of_nonneg hb, abs_of_nonneg (by nlinarith)]
    · rw [abs_of_nonpos ha, abs_of_nonpos hb, abs_of_nonpos (by nlinarith)]
      ring
  rw [total, Piece.point, key _ _ hc.1.1.1, key _ _ hc.1.1.2]
  ring

/-- The open solid torus without the Whitehead pattern is homeomorphic to the subdivided join
without the link. -/
theorem nonempty_homeomorph_complement_link :
    Nonempty ((SolidTorus.openPart \ whiteheadPattern : Set SolidTorus) ≃ₜ
      (realization bound subdivided \ realization bound link : Set (ℕ → ℝ))) := by
  obtain ⟨hops, hplace, hpieces⟩ := certificate
  obtain ⟨e, he⟩ := exists_homeomorph_place hops hplace
  obtain ⟨f, hf⟩ := exists_joinHomeomorph
  obtain ⟨d⟩ := nonempty_homeomorph_openPart_diff_pattern
  have hsupp : ∀ z, ∀ i, ¬i < 7 → toJoin z i = 0 := fun z i hi => by
    simp [toJoin, rawJoin_of_le z (le_of_not_gt hi)]
  have key : ∀ p ∈ pieces, ∀ u ∈ Icc (0 : ℝ) 1,
      toJoin (p.point u) = place bound 7 vertexPlaces (edgePoint p.a p.b
        (u * (1 + |(p.Y₁ : ℝ)| + |(p.X₁ : ℝ)|) / total (p.point u))) := by
    intro p hp u hu
    have hab := List.all_eq_true.1 hpieces p hp
    simp only [Piece.check, Bool.and_eq_true, decide_eq_true_iff] at hab
    obtain ⟨⟨-, ha, hb, -⟩, -⟩ := hab
    have htot := total_point hp hu
    funext i
    by_cases hi : i < 7
    · rw [place_edgePoint ha hb _ hi, eq_div_iff (total_pos _).ne' |>.2 (toJoin_point hp hu hi)]
      have := (total_pos (p.point u)).ne'
      field_simp
      rw [htot]
      ring
    · rw [hsupp _ _ hi, place, if_neg hi]
  have hiff : ∀ x : realization bound subdivided,
      (x : ℕ → ℝ) ∈ realization bound link ↔
        ((e x : ℕ → ℝ) ∈ realization bound squareEdges ∨
          ∃ z ∈ octagon, toJoin z = (e x : ℕ → ℝ)) := by
    intro x
    have hsq : ∀ j < 4, ∀ c ∈ Icc (0 : ℝ) 1, place bound 7 vertexPlaces
        (edgePoint (3 + j) (3 + (j + 1) % 4) c) = edgePoint (3 + j) (3 + (j + 1) % 4) c := by
      intro j hj c hc
      simp only [canPlace, Bool.and_eq_true, decide_eq_true_iff, List.all_eq_true, List.mem_range,
        beq_iff_eq] at hplace
      funext i
      by_cases hi : i < 7
      · rw [place_edgePoint (by unfold bound; omega) (by unfold bound; omega) _ hi,
          (hplace.2 i hi).1 _ (by omega), (hplace.2 i hi).1 _ (by omega)]
        simp only [edgePoint, eq_comm]
        split_ifs <;> simp
      · rw [place, if_neg hi, edgePoint, if_neg (by omega), if_neg (by omega), add_zero]
    constructor
    · rintro ⟨t, ht, hx⟩
      rcases List.mem_append.1 ht with ht | ht
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
        rw [List.mem_range] at hj
        obtain ⟨c, hc, hxc⟩ := (mem_cell_edge (by unfold bound; omega) (by unfold bound; omega)
          (by omega)).1 hx
        left
        rw [he, hxc, hsq j hj c hc]
        exact ⟨_, List.mem_map.2 ⟨j, List.mem_range.2 hj, rfl⟩,
          (mem_cell_edge (by unfold bound; omega) (by unfold bound; omega) (by omega)).2
            ⟨c, hc, rfl⟩⟩
      · obtain ⟨p, hp, rfl⟩ := List.mem_map.1 ht
        have hab := List.all_eq_true.1 hpieces p hp
        simp only [Piece.check, Bool.and_eq_true, decide_eq_true_iff] at hab
        obtain ⟨⟨-, ha, hb, hne⟩, -⟩ := hab
        obtain ⟨c, ⟨hc0, hc1⟩, hxc⟩ := (mem_cell_edge ha hb hne).1 hx
        right
        set A : ℝ := 1 + |(p.Y₀ : ℝ)| + |(p.X₀ : ℝ)| with hA
        set B : ℝ := 1 + |(p.Y₁ : ℝ)| + |(p.X₁ : ℝ)| with hB
        have hA0 : 0 < A := by positivity
        have hB0 : 0 < B := by positivity
        have hden : 0 < (1 - c) * B + c * A := by
          rcases eq_or_lt_of_le hc0 with rfl | h
          · linarith
          · nlinarith
        have hu : c * A / ((1 - c) * B + c * A) ∈ Icc (0 : ℝ) 1 :=
          ⟨div_nonneg (by positivity) hden.le, (div_le_one hden).2 (by nlinarith)⟩
        refine ⟨p.point _, mem_octagon.2 ⟨p, hp, _, hu, rfl⟩, ?_⟩
        rw [key p hp _ hu, he, hxc]
        congr 2
        set u := c * A / ((1 - c) * B + c * A) with hudef
        have htot : total (p.point u) = (1 - u) * A + u * B := total_point hp hu
        rw [div_eq_iff (total_pos _).ne', htot, hudef]
        field_simp
        ring
    · intro h
      have hinj : ∀ y : realization bound subdivided, (e y : ℕ → ℝ) = e x → y = x := fun y hy =>
        e.injective (Subtype.ext hy)
      have hlift : ∀ (a b : ℕ) (c : ℝ), a < bound → b < bound → a ≠ b → c ∈ Icc (0 : ℝ) 1 →
          maskOf [a, b] ∈ link → subdivided.any (fun t => maskOf [a, b] &&& t == maskOf [a, b]) →
          place bound 7 vertexPlaces (edgePoint a b c) = e x →
          (x : ℕ → ℝ) ∈ realization bound link := by
        intro a b c ha hb hab hc hl hsub hp
        have hcell := (mem_cell_edge ha hb hab).2 ⟨c, hc, rfl⟩
        obtain ⟨t, ht, hts⟩ := List.any_eq_true.1 hsub
        have hmem : edgePoint a b c ∈ realization bound subdivided :=
          ⟨t, ht, hcell.1, fun i hi => hcell.2.1 i fun hh =>
            hi ⟨hh.1, land_eq_left_iff.1 (beq_iff_eq.1 hts) i hh.2⟩, hcell.2.2⟩
        rw [← hinj ⟨_, hmem⟩ ((he _).trans hp)]
        exact ⟨_, hl, hcell⟩
      have hedges : ∀ t ∈ link, subdivided.any (fun s => t &&& s == t) := by decide +kernel
      rcases h with ⟨t, ht, hx⟩ | ⟨z, hz, hzx⟩
      · obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ht
        rw [List.mem_range] at hj
        obtain ⟨c, hc, hxc⟩ := (mem_cell_edge (by unfold bound; omega) (by unfold bound; omega)
          (by omega)).1 hx
        have hl : maskOf [3 + j, 3 + (j + 1) % 4] ∈ link := List.mem_append_left _ ht
        exact hlift _ _ c (by unfold bound; omega) (by unfold bound; omega) (by omega) hc hl
          (hedges _ hl) ((hsq j hj c hc).trans hxc.symm)
      · obtain ⟨p, hp, u, hu, rfl⟩ := mem_octagon.1 hz
        have hab := List.all_eq_true.1 hpieces p hp
        simp only [Piece.check, Bool.and_eq_true, decide_eq_true_iff] at hab
        obtain ⟨⟨-, ha, hb, hne⟩, -⟩ := hab
        have hl : maskOf [p.a, p.b] ∈ link :=
          List.mem_append_right _ (List.mem_map.2 ⟨p, hp, rfl⟩)
        refine hlift _ _ _ ha hb hne ⟨div_nonneg (by obtain ⟨hu0, -⟩ := hu; positivity)
          (total_pos _).le, (div_le_one (total_pos _)).2 ?_⟩ hl (hedges _ hl)
          ((key p hp u hu).symm.trans hzx)
        rw [total_point hp hu]
        obtain ⟨hu0, hu1⟩ := hu
        nlinarith [abs_nonneg (p.Y₀ : ℝ), abs_nonneg (p.X₀ : ℝ)]
  let h₁ : (octagonᶜ : Set Cover) ≃ₜ {x : (realization bound joinFacets \
      realization bound squareEdges : Set (ℕ → ℝ)) // ¬∃ z ∈ octagon, toJoin z = (x : ℕ → ℝ)} :=
    f.subtype fun z => not_congr ⟨fun h => ⟨z, h, (hf z).symm⟩, fun ⟨w, hw, hwz⟩ => by
      rwa [← f.injective (Subtype.ext ((hf w).trans hwz))]⟩
  let P : Set (ℕ → ℝ) := {y | y ∈ realization bound squareEdges ∨ ∃ z ∈ octagon, toJoin z = y}
  let h₂ : {x : (realization bound joinFacets \ realization bound squareEdges : Set (ℕ → ℝ)) //
      ¬∃ z ∈ octagon, toJoin z = (x : ℕ → ℝ)} ≃ₜ
      {y : realization bound joinFacets // (y : ℕ → ℝ) ∉ P} :=
    { toFun := fun x => ⟨⟨x.1.1, x.1.2.1⟩, fun h => h.elim x.1.2.2 x.2⟩
      invFun := fun y => ⟨⟨y.1.1, y.1.2, fun h => y.2 (.inl h)⟩, fun h => y.2 (.inr h)⟩
      left_inv := fun x => rfl
      right_inv := fun y => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  let h₃ : {x : realization bound subdivided // (x : ℕ → ℝ) ∉ realization bound link} ≃ₜ
      (realization bound subdivided \ realization bound link : Set (ℕ → ℝ)) :=
    { toFun := fun x => ⟨x.1.1, x.1.2, x.2⟩
      invFun := fun x => ⟨⟨x.1, x.2.1⟩, x.2.2⟩
      left_inv := fun x => rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  exact ⟨d.trans (h₁.trans (h₂.trans ((e.subtype fun x => not_congr (hiff x)).symm.trans h₃)))⟩

end Canon.WhiteheadOctagon

end
