/-
Beside an essential simple closed curve of the torus runs a closed walk of a fine grid.
-/
import Canon.Lemmas.Surface.CurveSchoenflies
import Canon.Lemmas.Surface.TorusGridWalk
import Canon.Lemmas.Topology.TorusLoop

/-!
# A closed grid walk beside an essential curve of the torus

The torus `Circle × Circle` carries, for each mesh number `N`, the grid whose vertices are the
images of the points `Surface.TorusEven.gridPoint N v`, `v : ℤ × ℤ`, of the plane and whose
edges are the images of the segments between neighbouring points.  A walk in `ℤ × ℤ` from `v` to
`v + N • c` closes up on the torus to a loop of class `c`.

## Main definitions and results

* `Surface.TorusEven.gridPoint`, `Surface.TorusEven.gridEdge`, `Surface.TorusEven.IsUnitStep`:
  the points, the edges and the steps of the grid.
* `Surface.TorusEven.Reach`: two vertices are joined by a walk along a given relation.
* `Surface.TorusEven.exists_reach_of_lift`: a loop of the torus, given by lifts of its two
  coordinates to the real line, which stays at distance at least `δ` from a set `β`, has beside
  it a walk of a fine grid with the same class whose edges miss `β`.
* `Surface.TorusEven.exists_walk_of_not_boundsDisk`: beside a simple closed curve of the torus
  that does not bound a disc there runs a closed walk of a fine grid, by unit steps along edges
  that miss the curve, whose class is not zero.

The proof takes a homeomorphism of the torus that carries the circle `Circle × {1}` to the curve
(`Surface.IsSimpleClosedCurve.exists_homeomorph_image_torus`), follows the image of the parallel
circle `Circle × {-1}`, lifts its two coordinates to the real line (`Circle.exists_lift`) and
rounds a fine sample of the lifted loop to the vertices of a fine grid.
-/

open Set


namespace Surface.TorusEven

/-! ### The grid of the torus -/

/-! ### The covering map of the torus does not increase distances -/

/-- The exponential map of the circle does not increase distances. -/
theorem dist_circle_exp_le (a b : ℝ) : dist (Circle.exp a) (Circle.exp b) ≤ |a - b| := by
  have h1 : ((Circle.exp a : Circle) : ℂ) - (Circle.exp b : Circle) =
      (Circle.exp b : Circle) * (Complex.exp (Complex.I * ((a - b : ℝ) : ℂ)) - 1) := by
    rw [Circle.coe_exp, Circle.coe_exp, mul_sub, mul_one, ← Complex.exp_add]
    congr 2
    push_cast
    ring
  change dist ((Circle.exp a : Circle) : ℂ) ((Circle.exp b : Circle) : ℂ) ≤ |a - b|
  rw [dist_eq_norm, h1, norm_mul, Circle.norm_coe, one_mul]
  exact Real.norm_exp_I_mul_ofReal_sub_one_le

/-- The covering map of the torus by the plane does not increase distances. -/
theorem dist_prodMap_circle_exp_le (x y : ℝ × ℝ) :
    dist (Prod.map Circle.exp Circle.exp x) (Prod.map Circle.exp Circle.exp y) ≤ dist x y := by
  rw [Prod.dist_eq, Prod.dist_eq, Real.dist_eq, Real.dist_eq]
  exact max_le_max (dist_circle_exp_le _ _) (dist_circle_exp_le _ _)

/-! ### Walks along a relation -/

/-- There is a walk from `v` to `w` whose consecutive vertices are related by `ok`. -/
def Reach (ok : ℤ × ℤ → ℤ × ℤ → Prop) (v w : ℤ × ℤ) : Prop :=
  ∃ (n : ℕ) (f : ℕ → ℤ × ℤ), f 0 = v ∧ f n = w ∧ ∀ k < n, ok (f k) (f (k + 1))

/-- The walk without steps. -/
theorem Reach.refl (ok : ℤ × ℤ → ℤ × ℤ → Prop) (v : ℤ × ℤ) : Reach ok v v :=
  ⟨0, fun _ => v, rfl, rfl, fun k hk => absurd hk (Nat.not_lt_zero k)⟩

/-- The walk with one step. -/
theorem Reach.single {ok : ℤ × ℤ → ℤ × ℤ → Prop} {v w : ℤ × ℤ} (h : ok v w) : Reach ok v w :=
  ⟨1, fun k => if k = 0 then v else w, rfl, rfl, fun k hk => by
    have hk0 : k = 0 := by omega
    subst hk0
    simpa using h⟩

/-- Two walks, one after the other. -/
theorem Reach.trans {ok : ℤ × ℤ → ℤ × ℤ → Prop} {v w x : ℤ × ℤ} (h : Reach ok v w)
    (h' : Reach ok w x) : Reach ok v x := by
  obtain ⟨n, f, hf0, hfn, hf⟩ := h
  obtain ⟨m, g, hg0, hgm, hg⟩ := h'
  refine ⟨n + m, fun k => if k ≤ n then f k else g (k - n), by simpa using hf0, ?_, ?_⟩
  · by_cases hm : m = 0
    · subst hm
      simp only [add_zero, le_refl, if_true]
      rw [hfn, ← hg0, hgm]
    · have h1 : ¬ n + m ≤ n := by omega
      simp only [h1, if_false, add_tsub_cancel_left]
      exact hgm
  · intro k hk
    by_cases h1 : k + 1 ≤ n
    · have h2 : k ≤ n := by omega
      simp only [h1, h2, if_true]
      exact hf k (by omega)
    · by_cases h2 : k ≤ n
      · have h3 : k = n := by omega
        subst h3
        simp only [le_refl, if_true, h1, if_false, add_tsub_cancel_left]
        have h4 := hg 0 (by omega)
        rw [zero_add, hg0, ← hfn] at h4
        exact h4
      · simp only [h1, h2, if_false]
        have h4 := hg (k - n) (by omega)
        rwa [show k - n + 1 = k + 1 - n by omega] at h4

/-! ### Rounding down -/

/-- The integer parts of two real numbers at distance less than `1` differ at most by `1`. -/
theorem abs_floor_sub_floor_le_one {x y : ℝ} (h : |x - y| < 1) : |⌊x⌋ - ⌊y⌋| ≤ 1 := by
  rw [abs_lt] at h
  have h1 : ⌊y⌋ ≤ ⌊x + 1⌋ := Int.floor_le_floor (by linarith)
  have h2 : ⌊x⌋ ≤ ⌊y + 1⌋ := Int.floor_le_floor (by linarith)
  rw [Int.floor_add_one] at h1 h2
  rw [abs_le]
  constructor <;> omega

/-- A real number differs from its rounding down to a multiple of `h` by less than `h`. -/
theorem abs_sub_mul_floor_lt {h : ℝ} (hh : 0 < h) (x : ℝ) : |x - h * ⌊x / h⌋| < h := by
  have h3 : h * ⌊x / h⌋ ≤ x := by
    have h1 := mul_le_mul_of_nonneg_left (Int.floor_le (x / h)) hh.le
    rwa [mul_div_cancel₀ _ hh.ne'] at h1
  have h4 : x < h * ⌊x / h⌋ + h := by
    have h2 := mul_lt_mul_of_pos_left (Int.lt_floor_add_one (x / h)) hh
    rwa [mul_div_cancel₀ _ hh.ne', mul_add, mul_one] at h2
  rw [abs_lt]
  constructor <;> linarith

/-- Rounding down to multiples of `h` moves two real numbers at distance less than `h` at most
one step apart. -/
theorem abs_floor_div_sub_floor_div_le_one {h : ℝ} (hh : 0 < h) {x y : ℝ} (hxy : |x - y| < h) :
    |⌊x / h⌋ - ⌊y / h⌋| ≤ 1 := by
  refine abs_floor_sub_floor_le_one ?_
  rwa [← sub_div, abs_div, abs_of_pos hh, div_lt_one hh]

/-! ### Snapping a lifted loop to a fine grid -/

/-- **Snapping a lifted loop to a fine grid.**  Let `F₁`, `F₂` be continuous real functions with
`F_i (2π) = F_i 0 + d_i * 2π`, and suppose that every point of the torus at distance less than
`δ` from a point `(exp (F₁ t), exp (F₂ t))` lies outside `β`.  Then on a grid with an even mesh
number `N ≥ 4` there is a walk from a vertex `u` to `u + N • (d₁, d₂)` whose edges miss `β`: the
vertices next to the sample points `(F₁, F₂) (2π j / K)`, for a large `K`, joined by at most two
unit steps each. -/
theorem exists_reach_of_lift {β : Set (Circle × Circle)} {F₁ F₂ : ℝ → ℝ} (hF₁ : Continuous F₁)
    (hF₂ : Continuous F₂) {d₁ d₂ : ℤ} (hd₁ : F₁ (2 * Real.pi) = F₁ 0 + d₁ * (2 * Real.pi))
    (hd₂ : F₂ (2 * Real.pi) = F₂ 0 + d₂ * (2 * Real.pi)) {δ : ℝ} (hδ : 0 < δ)
    (hβ : ∀ (t : ℝ) (q : Circle × Circle),
      dist q (Circle.exp (F₁ t), Circle.exp (F₂ t)) < δ → q ∉ β) :
    ∃ N : ℕ, 4 ≤ N ∧ Even N ∧ ∃ u : ℤ × ℤ,
      Reach (fun v w => IsUnitStep (w - v) ∧ Disjoint (gridEdge N v w) β) u
        (u + (N : ℤ) • (d₁, d₂)) := by
  have hpi := Real.pi_pos
  -- the mesh
  obtain ⟨M, hM2, hMgt⟩ : ∃ M : ℕ, 2 ≤ M ∧ 2 * Real.pi / δ < M :=
    ⟨⌊2 * Real.pi / δ⌋₊ + 2, by omega, by
      have h1 := Nat.lt_floor_add_one (2 * Real.pi / δ)
      push_cast
      linarith⟩
  have hMpos : (0 : ℝ) < M := by
    have : (2 : ℝ) ≤ M := by exact_mod_cast hM2
    linarith
  have hpos : 0 < Real.pi / M := div_pos hpi hMpos
  have h2h : 2 * (Real.pi / M) < δ := by
    have h1 := (div_lt_iff₀ hδ).1 hMgt
    rw [← mul_div_assoc, div_lt_iff₀ hMpos]
    linarith
  have hN : ((2 * M : ℕ) : ℝ) = 2 * M := by push_cast; ring
  have hgp : ∀ v : ℤ × ℤ, gridPoint (2 * M) v =
      (Real.pi / M * v.1, Real.pi / M * v.2 + Real.pi / M / 2) := fun v => by
    simp only [gridPoint, hN]
    refine Prod.ext ?_ ?_
    · field_simp
    · field_simp
  -- uniform continuity on a period
  obtain ⟨η₁, hη₁, hu₁⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
      hF₁.continuousOn) (Real.pi / M) hpos
  obtain ⟨η₂, hη₂, hu₂⟩ := Metric.uniformContinuousOn_iff.1
    ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).uniformContinuousOn_of_continuous
      hF₂.continuousOn) (Real.pi / M) hpos
  obtain ⟨K, hK1, hKgt⟩ : ∃ K : ℕ, 1 ≤ K ∧ 2 * Real.pi / min η₁ η₂ < K :=
    ⟨⌊2 * Real.pi / min η₁ η₂⌋₊ + 1, by omega, by
      have h1 := Nat.lt_floor_add_one (2 * Real.pi / min η₁ η₂)
      push_cast
      linarith⟩
  have hKpos : (0 : ℝ) < K := by
    have : (1 : ℝ) ≤ K := by exact_mod_cast hK1
    linarith
  have hτ : 2 * Real.pi / K < min η₁ η₂ := by
    have h1 := (div_lt_iff₀ (lt_min hη₁ hη₂)).1 hKgt
    rw [div_lt_iff₀ hKpos]
    linarith
  have ht_mem : ∀ j : ℕ, j ≤ K → 2 * Real.pi / K * j ∈ Icc (0 : ℝ) (2 * Real.pi) := fun j hj => by
    have h1 : (j : ℝ) ≤ K := by exact_mod_cast hj
    have h2 : (0 : ℝ) ≤ j := Nat.cast_nonneg j
    refine ⟨by positivity, ?_⟩
    rw [div_mul_eq_mul_div, div_le_iff₀ hKpos]
    nlinarith
  have ht_succ : ∀ j : ℕ, dist (2 * Real.pi / K * j) (2 * Real.pi / K * (j + 1 : ℕ)) <
      min η₁ η₂ := fun j => by
    rw [Real.dist_eq]
    push_cast
    have e : 2 * Real.pi / K * j - 2 * Real.pi / K * (j + 1) = -(2 * Real.pi / K) := by ring
    rw [e, abs_neg, abs_of_pos (by positivity)]
    exact hτ
  -- the sample points and the vertices next to them
  have hPP : ∀ j : ℕ, j < K →
      dist (F₁ (2 * Real.pi / K * j), F₂ (2 * Real.pi / K * j))
        (F₁ (2 * Real.pi / K * (j + 1 : ℕ)), F₂ (2 * Real.pi / K * (j + 1 : ℕ))) <
          Real.pi / M := fun j hj => by
    rw [Prod.dist_eq]
    exact max_lt
      (hu₁ _ (ht_mem j hj.le) _ (ht_mem (j + 1) hj) ((ht_succ j).trans_le (min_le_left _ _)))
      (hu₂ _ (ht_mem j hj.le) _ (ht_mem (j + 1) hj) ((ht_succ j).trans_le (min_le_right _ _)))
  have hgu : ∀ s : ℝ, dist (gridPoint (2 * M)
      (⌊F₁ s / (Real.pi / M)⌋, ⌊(F₂ s - Real.pi / M / 2) / (Real.pi / M)⌋)) (F₁ s, F₂ s) <
        Real.pi / M := fun s => by
    rw [hgp, Prod.dist_eq, Real.dist_eq, Real.dist_eq, abs_sub_comm,
      abs_sub_comm (Real.pi / M * _ + _)]
    refine max_lt (abs_sub_mul_floor_lt hpos (F₁ s)) ?_
    have h1 := abs_sub_mul_floor_lt hpos (F₂ s - Real.pi / M / 2)
    rwa [show F₂ s - Real.pi / M / 2 -
      Real.pi / M * ⌊(F₂ s - Real.pi / M / 2) / (Real.pi / M)⌋ =
      F₂ s - (Real.pi / M * ⌊(F₂ s - Real.pi / M / 2) / (Real.pi / M)⌋ + Real.pi / M / 2)
      by ring] at h1
  -- an edge with both end points close to a point of the lifted loop misses `β`
  have hedge : ∀ (s : ℝ) (v w : ℤ × ℤ),
      dist (gridPoint (2 * M) v) (F₁ s, F₂ s) < 2 * (Real.pi / M) →
      dist (gridPoint (2 * M) w) (F₁ s, F₂ s) < 2 * (Real.pi / M) →
      Disjoint (gridEdge (2 * M) v w) β := fun s v w hv hw => by
    rw [Set.disjoint_left]
    rintro q ⟨x, hx, rfl⟩
    have hx' : x ∈ Metric.ball (F₁ s, F₂ s) (2 * (Real.pi / M)) :=
      (convex_ball _ _).segment_subset (Metric.mem_ball.2 hv) (Metric.mem_ball.2 hw) hx
    refine hβ s _ (lt_of_le_of_lt ?_ ((Metric.mem_ball.1 hx').trans h2h))
    exact dist_prodMap_circle_exp_le x (F₁ s, F₂ s)
  -- the vertices next to two close points of the lifted loop are joined by at most two steps
  have hstep : ∀ s s' : ℝ, dist (F₁ s, F₂ s) (F₁ s', F₂ s') < Real.pi / M →
      Reach (fun v w => IsUnitStep (w - v) ∧ Disjoint (gridEdge (2 * M) v w) β)
        (⌊F₁ s / (Real.pi / M)⌋, ⌊(F₂ s - Real.pi / M / 2) / (Real.pi / M)⌋)
        (⌊F₁ s' / (Real.pi / M)⌋, ⌊(F₂ s' - Real.pi / M / 2) / (Real.pi / M)⌋) := by
    intro s s' hP
    have ha := hgu s
    have hb := hgu s'
    have hP' := hP
    rw [Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq] at hP'
    obtain ⟨hP1, hP2⟩ := hP'
    have hb1 : |⌊F₁ s' / (Real.pi / M)⌋ - ⌊F₁ s / (Real.pi / M)⌋| ≤ 1 :=
      abs_floor_div_sub_floor_div_le_one hpos (by rwa [abs_sub_comm])
    have hb2 : |⌊(F₂ s' - Real.pi / M / 2) / (Real.pi / M)⌋ -
        ⌊(F₂ s - Real.pi / M / 2) / (Real.pi / M)⌋| ≤ 1 :=
      abs_floor_div_sub_floor_div_le_one hpos (by rwa [sub_sub_sub_cancel_right, abs_sub_comm])
    generalize ⌊F₁ s / (Real.pi / M)⌋ = a1 at ha hb1 ⊢
    generalize ⌊(F₂ s - Real.pi / M / 2) / (Real.pi / M)⌋ = a2 at ha hb2 ⊢
    generalize ⌊F₁ s' / (Real.pi / M)⌋ = b1 at hb hb1 ⊢
    generalize ⌊(F₂ s' - Real.pi / M / 2) / (Real.pi / M)⌋ = b2 at hb hb2 ⊢
    have hA : dist (gridPoint (2 * M) (a1, a2)) (F₁ s, F₂ s) < 2 * (Real.pi / M) := by linarith
    have hB : dist (gridPoint (2 * M) (b1, b2)) (F₁ s, F₂ s) < 2 * (Real.pi / M) := by
      have h3 := dist_triangle (gridPoint (2 * M) (b1, b2)) (F₁ s', F₂ s') (F₁ s, F₂ s)
      rw [dist_comm (F₁ s', F₂ s')] at h3
      linarith
    have hW : dist (gridPoint (2 * M) (b1, a2)) (F₁ s, F₂ s) < 2 * (Real.pi / M) := by
      have e : gridPoint (2 * M) (b1, a2) =
          ((gridPoint (2 * M) (b1, b2)).1, (gridPoint (2 * M) (a1, a2)).2) := rfl
      rw [e, Prod.dist_eq]
      rw [Prod.dist_eq] at hA hB
      exact max_lt ((le_max_left _ _).trans_lt hB) ((le_max_right _ _).trans_lt hA)
    have h1 : Reach (fun v w => IsUnitStep (w - v) ∧ Disjoint (gridEdge (2 * M) v w) β)
        (a1, a2) (b1, a2) := by
      by_cases hab : b1 = a1
      · rw [hab]
        exact Reach.refl _ _
      · refine Reach.single ⟨?_, hedge s _ _ hA hW⟩
        have h3 : b1 - a1 = 1 ∨ b1 - a1 = -1 := by
          rw [abs_le] at hb1
          omega
        rcases h3 with h3 | h3
        · exact Or.inl (Prod.ext (by simpa using h3) (by simp))
        · exact Or.inr (Or.inl (Prod.ext (by simpa using h3) (by simp)))
    have h2 : Reach (fun v w => IsUnitStep (w - v) ∧ Disjoint (gridEdge (2 * M) v w) β)
        (b1, a2) (b1, b2) := by
      by_cases hab : b2 = a2
      · rw [hab]
        exact Reach.refl _ _
      · refine Reach.single ⟨?_, hedge s _ _ hW hB⟩
        have h3 : b2 - a2 = 1 ∨ b2 - a2 = -1 := by
          rw [abs_le] at hb2
          omega
        rcases h3 with h3 | h3
        · exact Or.inr (Or.inr (Or.inl (Prod.ext (by simp) (by simpa using h3))))
        · exact Or.inr (Or.inr (Or.inr (Prod.ext (by simp) (by simpa using h3))))
    exact h1.trans h2
  -- the walk along the sample points
  have hreach : ∀ j : ℕ, j ≤ K →
      Reach (fun v w => IsUnitStep (w - v) ∧ Disjoint (gridEdge (2 * M) v w) β)
        (⌊F₁ (2 * Real.pi / K * (0 : ℕ)) / (Real.pi / M)⌋,
          ⌊(F₂ (2 * Real.pi / K * (0 : ℕ)) - Real.pi / M / 2) / (Real.pi / M)⌋)
        (⌊F₁ (2 * Real.pi / K * j) / (Real.pi / M)⌋,
          ⌊(F₂ (2 * Real.pi / K * j) - Real.pi / M / 2) / (Real.pi / M)⌋) := by
    intro j
    induction j with
    | zero => exact fun _ => Reach.refl _ _
    | succ j ih => exact fun hj => (ih (by omega)).trans (hstep _ _ (hPP j (by omega)))
  -- the end of the walk is the translate of its start
  have hfin := hreach K le_rfl
  have e0 : 2 * Real.pi / K * ((0 : ℕ) : ℝ) = 0 := by simp
  have eK : 2 * Real.pi / K * (K : ℝ) = 2 * Real.pi := div_mul_cancel₀ _ hKpos.ne'
  have e1 : (F₁ 0 + d₁ * (2 * Real.pi)) / (Real.pi / M) =
      F₁ 0 / (Real.pi / M) + (((2 * M : ℕ) : ℤ) * d₁ : ℤ) := by
    push_cast
    field_simp
  have e2 : (F₂ 0 + d₂ * (2 * Real.pi) - Real.pi / M / 2) / (Real.pi / M) =
      (F₂ 0 - Real.pi / M / 2) / (Real.pi / M) + (((2 * M : ℕ) : ℤ) * d₂ : ℤ) := by
    push_cast
    field_simp
    ring
  rw [e0, eK, hd₁, hd₂, e1, e2, Int.floor_add_intCast, Int.floor_add_intCast] at hfin
  refine ⟨2 * M, by omega, even_two_mul M,
    (⌊F₁ 0 / (Real.pi / M)⌋, ⌊(F₂ 0 - Real.pi / M / 2) / (Real.pi / M)⌋), ?_⟩
  have e3 : (⌊F₁ 0 / (Real.pi / M)⌋, ⌊(F₂ 0 - Real.pi / M / 2) / (Real.pi / M)⌋) +
      ((2 * M : ℕ) : ℤ) • (d₁, d₂) =
      (⌊F₁ 0 / (Real.pi / M)⌋ + ((2 * M : ℕ) : ℤ) * d₁,
        ⌊(F₂ 0 - Real.pi / M / 2) / (Real.pi / M)⌋ + ((2 * M : ℕ) : ℤ) * d₂) := by
    rw [Prod.smul_mk, Prod.mk_add_mk, smul_eq_mul, smul_eq_mul]
  rw [e3]
  exact hfin

/-! ### A closed walk beside an essential curve -/

/-- Beside a simple closed curve of the torus that does not bound a disc there runs a closed walk
of a fine grid which is not null-homotopic: its edges miss the curve, and it ends at the
translate of its starting point by `N • c` with `c ≠ 0`. -/
theorem exists_walk_of_not_boundsDisk {β : Set (Circle × Circle)} (hβ : IsSimpleClosedCurve β)
    (hess : ¬ BoundsDisk β) :
    ∃ N : ℕ, 4 ≤ N ∧ Even N ∧ ∃ (n : ℕ) (f : ℕ → ℤ × ℤ) (c : ℤ × ℤ), c ≠ 0 ∧
      f n = f 0 + (N : ℤ) • c ∧
      ∀ k < n, IsUnitStep (f (k + 1) - f k) ∧ Disjoint (gridEdge N (f k) (f (k + 1))) β := by
  obtain ⟨e, he⟩ := hβ.exists_homeomorph_image_torus hess
  -- the curve parallel to `β`: the image of the circle `Circle × {-1}`
  let σ : C(Circle, Circle × Circle) := ⟨fun ζ => (ζ, -1), by fun_prop⟩
  let κ : C(Circle, Circle × Circle) :=
    (⟨e, e.continuous⟩ : C(Circle × Circle, Circle × Circle)).comp σ
  have hne : (-1 : Circle) ≠ 1 := by
    intro h
    have h1 := congrArg (fun z : Circle => (z : ℂ)) h
    norm_num at h1
  have hκβ : ∀ ζ, κ ζ ∉ β := by
    intro ζ hζ
    rw [← he] at hζ
    obtain ⟨p, hp, hpe⟩ := hζ
    have h1 : p = (ζ, -1) := e.injective hpe
    rw [h1] at hp
    exact hne hp
  -- it is not null-homotopic
  have hclass : Torus.loopClass κ ≠ 0 := by
    intro h0
    have hnull : κ.Nullhomotopic := Torus.loopClass_eq_zero_iff.1 h0
    have hσ : σ.Nullhomotopic := by
      have h1 := hnull.comp_right
        (⟨e.symm, e.symm.continuous⟩ : C(Circle × Circle, Circle × Circle))
      have h2 : (⟨e.symm, e.symm.continuous⟩ : C(Circle × Circle, Circle × Circle)).comp κ =
          σ := by
        ext ζ : 1
        exact e.symm_apply_apply _
      rwa [h2] at h1
    have h1 := Torus.loopClass_eq_zero_iff.2 hσ
    have h2 : Circle.degree (ContinuousMap.fst.comp σ) = 0 := congrFun h1 0
    have h3 : ContinuousMap.fst.comp σ = ContinuousMap.id Circle := rfl
    rw [h3, Circle.degree_id] at h2
    exact one_ne_zero h2
  -- lifts of its two coordinates
  obtain ⟨F₁, hF₁⟩ := Circle.exists_lift (ContinuousMap.fst.comp κ)
  obtain ⟨F₂, hF₂⟩ := Circle.exists_lift (ContinuousMap.snd.comp κ)
  have hd₁ : F₁ (2 * Real.pi) =
      F₁ 0 + Circle.degree (ContinuousMap.fst.comp κ) * (2 * Real.pi) := by
    have h1 := Circle.lift_add_two_pi F₁.continuous hF₁ 0
    rwa [zero_add] at h1
  have hd₂ : F₂ (2 * Real.pi) =
      F₂ 0 + Circle.degree (ContinuousMap.snd.comp κ) * (2 * Real.pi) := by
    have h1 := Circle.lift_add_two_pi F₂.continuous hF₂ 0
    rwa [zero_add] at h1
  -- it keeps a positive distance from `β`
  have hβc : IsClosed β := by
    rw [← he]
    exact e.isClosed_image.2 (isClosed_eq continuous_snd continuous_const)
  obtain ⟨δ, hδ, hδsub⟩ := (isCompact_range κ.continuous).exists_thickening_subset_open
    hβc.isOpen_compl (by
      rintro _ ⟨ζ, rfl⟩
      exact hκβ ζ)
  obtain ⟨N, hN, hNe, u, n, f, hf0, hfn, hf⟩ := exists_reach_of_lift F₁.continuous F₂.continuous
    hd₁ hd₂ hδ (fun t q hq => hδsub (Metric.mem_thickening_iff.2
      ⟨κ (Circle.exp t), mem_range_self _, by
        have h1 : κ (Circle.exp t) = (Circle.exp (F₁ t), Circle.exp (F₂ t)) :=
          Prod.ext (hF₁ t).symm (hF₂ t).symm
        rwa [h1]⟩))
  refine ⟨N, hN, hNe, n, f, (Circle.degree (ContinuousMap.fst.comp κ),
    Circle.degree (ContinuousMap.snd.comp κ)), ?_, ?_, hf⟩
  · intro hc
    apply hclass
    have h1 : Circle.degree (ContinuousMap.fst.comp κ) = 0 := congrArg Prod.fst hc
    have h2 : Circle.degree (ContinuousMap.snd.comp κ) = 0 := congrArg Prod.snd hc
    unfold Torus.loopClass
    rw [h1, h2]
    ext i
    fin_cases i <;> rfl
  · rw [hfn, hf0]

end Surface.TorusEven
