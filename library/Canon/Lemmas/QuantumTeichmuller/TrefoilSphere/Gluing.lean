/-
The tetrahedron glued by the shift and the fold is the 3-sphere.
-/
import Canon.Lemmas.QuantumTeichmuller.TrefoilSphere.Radius

/-!
# The glued tetrahedron

The side opposite to `3` is glued to the one opposite to `0` and the side opposite to `1` to the
one opposite to `2`, both in the order of the vertices.  The folded prism identifies exactly the
glued points and reaches every point of the sphere.

## Main definitions

* `QuantumTeichmuller.TrefoilSphere.side`, `perm`: the gluings.
* `QuantumTeichmuller.TrefoilSphere.toSphere`: the map of the glued space.
-/

open TuraevViro

noncomputable section

namespace QuantumTeichmuller.TrefoilSphere

/-- The sides of the two faces. -/
def side : Fin 2 × Bool ≃ Unit × Fin 4 where
  toFun p := ((), match p with
    | (0, false) => 3
    | (0, true) => 0
    | (1, false) => 1
    | (1, true) => 2)
  invFun q := match q.2 with
    | 3 => (0, false)
    | 0 => (0, true)
    | 1 => (1, false)
    | 2 => (1, true)
  left_inv := by decide
  right_inv := by decide

/-- The shift and the fold. -/
def perm (f : Fin 2) : Equiv.Perm (Fin 4) :=
  if f = 0 then finRotate 4 else Equiv.swap 1 2

/-- The points of the tetrahedron. -/
abbrev Point : Type := truncatedTetrahedron fun _ : Fin 4 => False

/-- The glued space. -/
abbrev Glued : Type := GluedSpace side perm fun _ _ => False

/-- The class of a point. -/
def mk (x : Point) : Glued := Quot.mk _ ⟨(), x⟩

/-- The point with given coordinates. -/
def point (a b c d : ℝ) (h : 0 ≤ a ∧ 0 ≤ b ∧ 0 ≤ c ∧ 0 ≤ d) (hs : a + b + c + d = 1) : Point :=
  ⟨![a, b, c, d], ⟨fun i => by fin_cases i <;> simp [h.1, h.2.1, h.2.2.1, h.2.2.2],
    by simp [Fin.sum_univ_four, hs]⟩, fun _ hI => hI.elim⟩

theorem sum_point (x : Point) : x.1 0 + x.1 1 + x.1 2 + x.1 3 = 1 := by
  have := x.2.1.2
  rwa [Fin.sum_univ_four] at this

theorem point_ext {x y : Point} (h0 : x.1 0 = y.1 0) (h1 : x.1 1 = y.1 1) (h2 : x.1 2 = y.1 2)
    (h3 : x.1 3 = y.1 3) : x = y :=
  Subtype.ext (funext fun i => by fin_cases i <;> assumption)

/-- The shift glues a point of the side opposite to `3` to one of the side opposite to `0`. -/
theorem mk_eq_of_shift {x y : Point} (h : x.1 3 = 0) (h0 : y.1 0 = 0) (h1 : y.1 1 = x.1 0)
    (h2 : y.1 2 = x.1 1) (h3 : y.1 3 = x.1 2) : mk x = mk y := by
  refine Quot.sound ⟨(0 : Fin 2), rfl, h, rfl, funext fun i => ?_⟩
  have e : ∀ i, (perm 0).symm i = (![3, 0, 1, 2] : Fin 4 → Fin 4) i := by decide
  rw [Function.comp_apply, e]
  fin_cases i <;> simp [h, h0, h1, h2, h3]

/-- The fold glues a point of the side opposite to `1` to one of the side opposite to `2`. -/
theorem mk_eq_of_fold {x y : Point} (h : x.1 1 = 0) (h0 : y.1 0 = x.1 0) (h1 : y.1 1 = x.1 2)
    (h2 : y.1 2 = 0) (h3 : y.1 3 = x.1 3) : mk x = mk y := by
  refine Quot.sound ⟨(1 : Fin 2), rfl, h, rfl, funext fun i => ?_⟩
  have e : ∀ i, (perm 1).symm i = Equiv.swap 1 2 i := by decide
  rw [Function.comp_apply, e]
  fin_cases i <;> simp [Equiv.swap_apply_def, h, h0, h1, h2, h3]

/-- The image of a point of the tetrahedron. -/
def image (x : Point) : EuclideanSpace ℝ (Fin 4) := spherePoint (prism x.1) (height x.1)

/-- The map of the glued space to the sphere. -/
def toSphere : Glued → Metric.sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  Quot.lift (fun p => ⟨image p.2, by
      simpa [image] using norm_spherePoint (prism_mem p.2.2.1) _⟩) fun p q h => by
    obtain ⟨f, -, h2, -, h4⟩ := h
    refine Subtype.ext ?_
    show image p.2 = image q.2
    have hp := p.2.2.1
    have hs := sum_point p.2
    obtain rfl | rfl : f = 0 ∨ f = 1 := by
      have := f.isLt
      rcases f with ⟨_ | _ | _, _⟩
      exacts [Or.inl rfl, Or.inr rfl, by omega]
    · change (p.2 : Fin 4 → ℝ) 3 = 0 at h2
      have e : ∀ i, (perm 0).symm i = (![3, 0, 1, 2] : Fin 4 → Fin 4) i := by decide
      have hq : (q.2 : Fin 4 → ℝ) = ![0, p.2.1 0, p.2.1 1, p.2.1 2] := by
        rw [h4]; funext i; rw [Function.comp_apply, e]; fin_cases i <;> simp [h2]
      have hr : prism q.2.1 = rot (prism p.2.1) := by
        rw [hq]; funext i; fin_cases i <;> simp [prism, rot, h2]
      have hh : height q.2.1 = height p.2.1 + 1 := by
        rw [hq]; simp [height, h2]; linarith
      rw [image, image, hr, hh, spherePoint_rot (prism_mem hp)]
    · change (p.2 : Fin 4 → ℝ) 1 = 0 at h2
      have e : ∀ i, (perm 1).symm i = Equiv.swap 1 2 i := by decide
      have hq : (q.2 : Fin 4 → ℝ) = ![p.2.1 0, p.2.1 2, 0, p.2.1 3] := by
        rw [h4]; funext i; rw [Function.comp_apply, e]
        fin_cases i <;> simp [Equiv.swap_apply_def, h2]
      rw [image, image, hq, spherePoint_fold hp h2]

/-- Points of one orbit of the shift are glued. -/
theorem mk_eq_of_rot {x y : Point} (d : ℕ) (hp : prism y.1 = rot^[d] (prism x.1))
    (hh : height y.1 = height x.1 + d) : mk x = mk y := by
  have hx := height_mem x.2.1
  have hy := height_mem y.2.1
  have hd : d ≤ 3 := by
    have : (d : ℝ) ≤ (3 : ℕ) := by push_cast; linarith
    exact_mod_cast this
  have h0 := congrFun hp 0; have h1 := congrFun hp 1; have h2 := congrFun hp 2
  have sx := sum_point x; have sy := sum_point y
  have := x.2.1.1 0; have := x.2.1.1 1; have := x.2.1.1 2; have := x.2.1.1 3
  have := y.2.1.1 0; have := y.2.1.1 1; have := y.2.1.1 2; have := y.2.1.1 3
  simp only [height] at hh
  interval_cases d
  · simp [prism] at h0 h1 h2 hh
    exact congrArg mk (point_ext (by linarith) (by linarith) (by linarith) (by linarith))
  · simp [prism, rot] at h0 h1 h2 hh
    exact mk_eq_of_shift (by linarith) (by linarith) (by linarith) (by linarith) (by linarith)
  · simp [prism, rot] at h0 h1 h2 hh
    have hz : x.1 2 = 0 ∧ x.1 3 = 0 := ⟨by linarith, by linarith⟩
    refine (mk_eq_of_shift (y := point 0 (x.1 0) (x.1 1) 0 ⟨le_rfl, x.2.1.1 0, x.2.1.1 1, le_rfl⟩
      (by linarith)) hz.2 rfl rfl rfl ?_).trans (mk_eq_of_shift rfl ?_ ?_ ?_ ?_)
    all_goals (try simp [point])
    all_goals linarith
  · simp [prism, rot] at h0 h1 h2 hh
    have hx0 : x.1 0 = 1 := by linarith
    have hy3 : y.1 3 = 1 := by linarith
    refine (mk_eq_of_shift (y := point 0 1 0 0 (by norm_num) (by norm_num)) ?_ rfl ?_ ?_ ?_).trans
      ((mk_eq_of_shift (y := point 0 0 1 0 (by norm_num) (by norm_num)) rfl rfl ?_ ?_ ?_).trans
        (mk_eq_of_shift rfl ?_ ?_ ?_ ?_))
    all_goals (try simp [point])
    all_goals linarith

/-- A vertex is glued to the vertex `0`. -/
theorem mk_eq_vertex {x : Point} {i : Fin 4} (h : x.1 i = 1) :
    mk x = mk (point 1 0 0 0 (by norm_num) (by norm_num)) := by
  have hs := sum_point x
  have := x.2.1.1 0; have := x.2.1.1 1; have := x.2.1.1 2; have := x.2.1.1 3
  have h1 : mk (point 1 0 0 0 (by norm_num) (by norm_num)) =
      mk (point 0 1 0 0 (by norm_num) (by norm_num)) := mk_eq_of_shift rfl rfl rfl rfl rfl
  have h2 : mk (point 0 1 0 0 (by norm_num) (by norm_num)) =
      mk (point 0 0 1 0 (by norm_num) (by norm_num)) := mk_eq_of_shift rfl rfl rfl rfl rfl
  have h3 : mk (point 0 0 1 0 (by norm_num) (by norm_num)) =
      mk (point 0 0 0 1 (by norm_num) (by norm_num)) := mk_eq_of_shift rfl rfl rfl rfl rfl
  fin_cases i
  · exact congrArg mk (point_ext h (by simp_all [point]; linarith) (by simp_all [point]; linarith)
      (by simp_all [point]; linarith))
  · rw [h1]; apply congrArg mk; apply point_ext <;> simp_all [point] <;> linarith
  · rw [h1, h2]; apply congrArg mk; apply point_ext <;> simp_all [point] <;> linarith
  · rw [h1, h2, h3]; apply congrArg mk; apply point_ext <;> simp_all [point] <;> linarith

/-- A point of the boundary of the prism is glued to one of the side opposite to `2`. -/
theorem exists_base {x : Point} (h : rad (prism x.1) = 1) : ∃ y, y.1 2 = 0 ∧ mk x = mk y := by
  have := x.2.1.1 0; have := x.2.1.1 1; have := x.2.1.1 2; have := x.2.1.1 3
  have hs := sum_point x
  have hz : ((x.1 0 + x.1 3 = 0 ∨ x.1 1 = 0) ∨ x.1 2 = 0) := by simpa [rad, prism] using h
  rcases hz with (hz | hz) | hz
  · refine ⟨point (x.1 1) (x.1 2) 0 0 ⟨x.2.1.1 1, x.2.1.1 2, le_rfl, le_rfl⟩ (by linarith), rfl,
      (mk_eq_of_shift rfl (by linarith) rfl rfl ?_).symm⟩
    change x.1 3 = 0
    linarith
  · exact ⟨point (x.1 0) (x.1 2) 0 (x.1 3) ⟨x.2.1.1 0, x.2.1.1 2, le_rfl, x.2.1.1 3⟩ (by linarith),
      rfl, mk_eq_of_fold hz rfl rfl rfl rfl⟩
  · exact ⟨x, hz, rfl⟩

/-- The values on the side opposite to `2`. -/
theorem base_values {x : Point} (h : x.1 2 = 0) :
    rad (prism x.1) = 1 ∧ ang (prism x.1) + 2 * height x.1 / 3 = x.1 1 + 2 * x.1 3 ∧
      height x.1 + 3 * ang (prism x.1) = 2 * x.1 1 + 3 * x.1 3 := by
  have hs := sum_point x
  have := x.2.1.1 0; have := x.2.1.1 1; have := x.2.1.1 3
  have e : prism x.1 = std 1 (x.1 1) := by
    funext i; fin_cases i <;> simp [prism, std, h]; linarith
  obtain ⟨-, ha, -⟩ := std_values one_pos (x.2.1.1 1) (by linarith : x.1 1 ≤ 1)
  rw [e, ha]
  exact ⟨rad_std_one _, by simp [height, h]; ring, by simp [height, h]; ring⟩

/-- An edge from the vertex `0` to `1` is glued to the one from `1` to `3`. -/
theorem mk_eq_edge {x y : Point} {a : ℝ} (hx : x.1 0 = 1 - a ∧ x.1 1 = a ∧ x.1 2 = 0 ∧ x.1 3 = 0)
    (hy : y.1 0 = 0 ∧ y.1 1 = 1 - a ∧ y.1 2 = 0 ∧ y.1 3 = a) : mk x = mk y := by
  have ha : 0 ≤ a := hx.2.1 ▸ x.2.1.1 1
  have ha' : 0 ≤ 1 - a := hx.1 ▸ x.2.1.1 0
  refine (mk_eq_of_shift (y := point 0 (1 - a) a 0 ⟨le_rfl, ha', ha, le_rfl⟩ (by ring)) hx.2.2.2
    rfl hx.1.symm hx.2.1.symm hx.2.2.1.symm).trans ((mk_eq_of_shift
      (y := point 0 0 (1 - a) a ⟨le_rfl, le_rfl, ha', ha⟩ (by ring)) rfl rfl rfl rfl rfl).trans ?_)
  exact mk_eq_of_fold rfl hy.1 hy.2.1 hy.2.2.1 hy.2.2.2

/-- Points of the side opposite to `2` with the same image are glued. -/
theorem mk_eq_of_base {x y : Point} (hx : x.1 2 = 0) (hy : y.1 2 = 0) (n : ℤ)
    (hθ : y.1 1 + 2 * y.1 3 = x.1 1 + 2 * x.1 3 + n) (m : ℤ)
    (hψ : y.1 1 + 3 * y.1 3 = x.1 1 + 3 * x.1 3 + m ∨
      y.1 1 + 3 * y.1 3 = 2 * x.1 1 + 3 * x.1 3 + m) : mk x = mk y := by
  have sx := sum_point x; have sy := sum_point y
  have := x.2.1.1 0; have := x.2.1.1 1; have := x.2.1.1 3
  have := y.2.1.1 0; have := y.2.1.1 1; have := y.2.1.1 3
  rcases hψ with hψ | hψ
  · have ha : y.1 1 + y.1 3 = x.1 1 + x.1 3 + (2 * n - m : ℤ) := by push_cast; linarith
    have hb : y.1 3 = x.1 3 + (m - n : ℤ) := by push_cast; linarith
    generalize 2 * n - m = i at ha
    generalize m - n = j at hb
    have hi : -1 ≤ i ∧ i ≤ 1 := by
      constructor <;> by_contra hc <;>
        [have : (i : ℝ) ≤ -2 := (by exact_mod_cast (by omega : i ≤ -2));
         have : (2 : ℝ) ≤ i := (by exact_mod_cast (by omega : 2 ≤ i))] <;> linarith
    have hj : -1 ≤ j ∧ j ≤ 1 := by
      constructor <;> by_contra hc <;>
        [have : (j : ℝ) ≤ -2 := (by exact_mod_cast (by omega : j ≤ -2));
         have : (2 : ℝ) ≤ j := (by exact_mod_cast (by omega : 2 ≤ j))] <;> linarith
    by_cases h : i = 0 ∧ j = 0
    · obtain ⟨rfl, rfl⟩ := h
      push_cast at ha hb
      exact congrArg mk (point_ext (by linarith) (by linarith) (by linarith) (by linarith))
    have vert : ∀ {u : Point}, u.1 2 = 0 → (u.1 3 = 1 ∨ u.1 1 = 1 ∨ u.1 0 = 1) →
        mk u = mk (point 1 0 0 0 (by norm_num) (by norm_num)) := fun _ h => by
      rcases h with h | h | h <;> exact mk_eq_vertex h
    have : (x.1 3 = 1 ∨ x.1 1 = 1 ∨ x.1 0 = 1) ∧ (y.1 3 = 1 ∨ y.1 1 = 1 ∨ y.1 0 = 1) := by
      obtain ⟨h1, h2⟩ := hi
      obtain ⟨h3, h4⟩ := hj
      interval_cases i <;> interval_cases j <;> push_cast at ha hb <;>
        first
        | exact absurd ⟨rfl, rfl⟩ h
        | grind
    rw [vert hx this.1, vert hy this.2]
  · have ha : y.1 1 + y.1 3 = x.1 3 + (2 * n - m : ℤ) := by push_cast; linarith
    have hb : y.1 3 = x.1 1 + x.1 3 + (m - n : ℤ) := by push_cast; linarith
    generalize 2 * n - m = i at ha
    generalize m - n = j at hb
    have hi : -1 ≤ i ∧ i ≤ 1 := by
      constructor <;> by_contra hc <;>
        [have : (i : ℝ) ≤ -2 := (by exact_mod_cast (by omega : i ≤ -2));
         have : (2 : ℝ) ≤ i := (by exact_mod_cast (by omega : 2 ≤ i))] <;> linarith
    have hj : -1 ≤ j ∧ j ≤ 1 := by
      constructor <;> by_contra hc <;>
        [have : (j : ℝ) ≤ -2 := (by exact_mod_cast (by omega : j ≤ -2));
         have : (2 : ℝ) ≤ j := (by exact_mod_cast (by omega : 2 ≤ j))] <;> linarith
    obtain ⟨h1, h2⟩ := hi
    obtain ⟨h3, h4⟩ := hj
    interval_cases i <;> interval_cases j <;> push_cast at ha hb
    all_goals first
      | exact congrArg mk (point_ext (by linarith) (by linarith) (by linarith) (by linarith))
      | exact mk_eq_edge (a := x.1 1) ⟨by linarith, rfl, hx, by linarith⟩
          ⟨by linarith, by linarith, hy, by linarith⟩
      | exact (mk_eq_edge (a := y.1 1) ⟨by linarith, rfl, hy, by linarith⟩
          ⟨by linarith, by linarith, hx, by linarith⟩).symm
      | (rcases (show x.1 1 = 1 ∨ x.1 3 = 1 ∨ x.1 0 = 1 by grind) with h | h | h <;>
          rcases (show y.1 1 = 1 ∨ y.1 3 = 1 ∨ y.1 0 = 1 by grind) with h' | h' | h' <;>
          rw [mk_eq_vertex h, mk_eq_vertex h'])

theorem rad_rot_iterate (p : Fin 3 → ℝ) (k : ℕ) : rad (rot^[k] p) = rad p := by
  induction k with
  | zero => rfl
  | succ k ih => rw [Function.iterate_succ_apply', rad_rot]; exact ih

/-- Only the centre has radial coordinate zero. -/
theorem rad_pos {p : Fin 3 → ℝ} (hp : p ∈ stdSimplex ℝ (Fin 3)) (h : 0 < size p) : 0 < rad p := by
  obtain ⟨k, t, t0, t1, e⟩ := exists_std hp h
  rw [e, rad_rot_iterate, ← rad_std_zero t]
  exact rad_std_lt le_rfl h (size_le_one hp) t0 t1.le

/-- The map to the sphere is injective. -/
theorem injective_toSphere : Function.Injective toSphere := by
  intro P Q h
  obtain ⟨⟨⟨⟩, x⟩, rfl⟩ := Quot.exists_rep P
  obtain ⟨⟨⟨⟩, y⟩, rfl⟩ := Quot.exists_rep Q
  show mk x = mk y
  have him : image x = image y := congrArg Subtype.val h
  clear h
  have hx := prism_mem x.2.1
  have hy := prism_mem y.2.1
  obtain ⟨hz, hw⟩ := spherePoint_eq_iff.1 him
  -- the two radial coordinates vanish together
  have zero_iff : ∀ (p : Fin 3 → ℝ) (ψ : ℝ), p ∈ stdSimplex ℝ (Fin 3) →
      (zPart p ψ = 0 ↔ size p = 0) := by
    intro p ψ hp
    constructor
    · intro h0
      by_contra hs
      have hpos := lt_of_le_of_ne (size_nonneg hp) (Ne.symm hs)
      have hr := rad_pos hp hpos
      have := norm_wPart_le hp ψ
      have : 0 < 1 - ‖wPart p ψ‖ ^ 2 := by
        nlinarith [norm_nonneg (wPart p ψ), (rad_mem hp).2]
      simp [zPart, turn_ne_zero, (Real.sqrt_pos.2 this).ne'] at h0
    · intro hs
      have hr : rad p = 0 := by rw [eq_centre_of_size_eq_zero hp hs]; norm_num [rad]
      simp [zPart, wPart, hr, norm_turn]
  rcases (size_nonneg hx).eq_or_lt with hsx | hsx
  · have hsy : size (prism y.1) = 0 := by
      rw [← zero_iff _ (height y.1) hy, ← hz, zero_iff _ _ hx]; exact hsx.symm
    have ex := eq_centre_of_size_eq_zero hx hsx.symm
    have ey := eq_centre_of_size_eq_zero hy hsy
    have hr : rad (fun _ : Fin 3 => (1 / 3 : ℝ)) = 0 := by norm_num [rad]
    rw [ex, ey, wPart, wPart, hr] at hw
    obtain ⟨n, hn⟩ := turn_eq_iff.1 (show turn (height x.1) = turn (height y.1) by simpa using hw)
    have hfix : ∀ d : ℕ, rot^[d] (fun _ : Fin 3 => (1 / 3 : ℝ)) = fun _ => 1 / 3 := fun d =>
      Function.iterate_fixed (by funext i; fin_cases i <;> rfl) d
    rcases Int.eq_nat_or_neg n with ⟨d, rfl | rfl⟩
    · refine (mk_eq_of_rot d (by rw [ex, ey, hfix]) ?_).symm
      push_cast at hn; exact hn
    · refine mk_eq_of_rot d (by rw [ex, ey, hfix]) ?_
      push_cast at hn; linarith
  have hsy : 0 < size (prism y.1) := by
    refine lt_of_le_of_ne (size_nonneg hy) fun h0 => hsx.ne' ?_
    rw [← zero_iff _ (height x.1) hx, hz, zero_iff _ _ hy]; exact h0.symm
  obtain ⟨k, t, t0, t1, e⟩ := exists_std hx hsx
  obtain ⟨k', t', t0', t1', e'⟩ := exists_std hy hsy
  set ρ := size (prism x.1) with hρdef
  set ρ' := size (prism y.1) with hρdef'
  have hs1 := std_mem hsx.le (size_le_one hx) t0 t1.le
  have hs2 := std_mem hsy.le (size_le_one hy) t0' t1'.le
  set ψ := height x.1 - k with hψ
  set ψ' := height y.1 - k' with hψ'
  have hx' : spherePoint (std ρ t) ψ = image x := by
    rw [← spherePoint_rot_iterate hs1 ψ k, ← e, hψ, sub_add_cancel]; rfl
  have hy' : spherePoint (std ρ' t') ψ' = image y := by
    rw [← spherePoint_rot_iterate hs2 ψ' k', ← e', hψ', sub_add_cancel]; rfl
  obtain ⟨hz', hw'⟩ := spherePoint_eq_iff.1 ((hx'.trans him).trans hy'.symm)
  obtain ⟨-, hang, -⟩ := std_values hsx t0 t1.le
  obtain ⟨-, hang', -⟩ := std_values hsy t0' t1'.le
  have hne : Real.sqrt (1 - ‖wPart (std ρ t) ψ‖ ^ 2) ≠ 0 := by
    intro h0
    have : zPart (std ρ t) ψ = 0 := by simp [zPart, h0]
    rw [zero_iff _ _ hs1, (std_values hsx t0 t1.le).1] at this
    exact hsx.ne' this
  simp only [zPart, ← hw', hang, hang'] at hz'
  have hT := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hne) hz'
  obtain ⟨n, hn⟩ := turn_eq_iff.1 hT.symm
  have hθ : turn (t' + 2 * ψ') = turn (t + 2 * ψ) :=
    turn_eq_iff.2 ⟨3 * n, by push_cast; linarith⟩
  have ew : ∀ (r a b : ℝ), turn a * ((1 - 3 / 4 * r : ℝ) + (r / 4 : ℝ) * turn b) =
      ellipse r (turn (b + 2 * a)) (turn a) := by
    intro r a b
    rw [ellipse, conj_turn, ← turn_add, show b + 2 * a + -a = a + b by ring, turn_add]
    ring
  simp only [wPart, hang, hang'] at hw'
  rw [ew, ew, show 3 * (t / 3) + 2 * ψ = t + 2 * ψ by ring,
    show 3 * (t' / 3) + 2 * ψ' = t' + 2 * ψ' by ring, hθ] at hw'
  obtain ⟨hrad, hlow, hone⟩ := ellipse_inj (rad_mem hs1).2 (rad_mem hs2).2 hw'
  have radx : rad (prism x.1) = rad (std ρ t) := by rw [e, rad_rot_iterate]
  have rady : rad (prism y.1) = rad (std ρ' t') := by rw [e', rad_rot_iterate]
  rcases (rad_mem hs1).2.lt_or_eq with hr | hr
  · obtain ⟨m, hm⟩ := turn_eq_iff.1 (hlow hr).symm
    have ht : t' = t + (3 * n - 2 * m : ℤ) := by push_cast; linarith
    have hz0 : (3 * n - 2 * m : ℤ) = 0 := by
      have a : ((3 * n - 2 * m : ℤ) : ℝ) < (1 : ℤ) := by push_cast at ht ⊢; linarith
      have b : ((-1 : ℤ) : ℝ) < ((3 * n - 2 * m : ℤ) : ℝ) := by push_cast at ht ⊢; linarith
      have := Int.cast_lt.1 a; have := Int.cast_lt.1 b
      omega
    rw [hz0, Int.cast_zero, add_zero] at ht
    subst ht
    have hρ : ρ = ρ' := rad_std_inj hsx.le (size_le_one hx) hsy.le (size_le_one hy) t0 t1.le hrad
    rw [← hρ] at e'
    obtain ⟨l, hl⟩ : ∃ l, m = 3 * l := ⟨m - n, by omega⟩
    have hd : height y.1 = height x.1 + ((k' : ℤ) - k + 3 * l : ℤ) := by
      rw [hl] at hm; simp only [hψ, hψ'] at hm; push_cast at hm ⊢; linarith
    rcases Int.eq_nat_or_neg ((k' : ℤ) - k + 3 * l) with ⟨d, hd' | hd'⟩ <;> rw [hd'] at hd
    · refine mk_eq_of_rot d ?_ (by exact_mod_cast hd)
      rw [e, e', ← Function.iterate_add_apply, rot_iterate_mod k', rot_iterate_mod (d + k),
        show (d + k) % 3 = k' % 3 by omega]
    · refine (mk_eq_of_rot d ?_ (by push_cast at hd; linarith)).symm
      rw [e, e', ← Function.iterate_add_apply, rot_iterate_mod k, rot_iterate_mod (d + k'),
        show (d + k') % 3 = k % 3 by omega]
  · obtain ⟨u, hu, hxu⟩ := exists_base (radx.trans hr)
    obtain ⟨v, hv, hyv⟩ := exists_base ((rady.trans hrad.symm).trans hr)
    rw [hxu, hyv]
    have hi : image u = image v := by
      have a := congrArg (fun g => (toSphere g : EuclideanSpace ℝ (Fin 4))) hxu
      have b := congrArg (fun g => (toSphere g : EuclideanSpace ℝ (Fin 4))) hyv
      exact a.symm.trans (him.trans b)
    obtain ⟨hz1, hw1⟩ := spherePoint_eq_iff.1 hi
    obtain ⟨ru, au, bu⟩ := base_values hu
    obtain ⟨rv, av, bv⟩ := base_values hv
    have hne' : Real.sqrt (1 - ‖wPart (prism u.1) (height u.1)‖ ^ 2) ≠ 0 := by
      intro h0
      have h1 : size (prism u.1) = 0 := by
        rw [← zero_iff _ (height u.1) (prism_mem u.2.1)]; simp [zPart, h0]
      have := eq_centre_of_size_eq_zero (prism_mem u.2.1) h1
      rw [this] at ru; norm_num [rad] at ru
    simp only [zPart, ← hw1, au, av] at hz1
    obtain ⟨n', hn'⟩ := turn_eq_iff.1 (mul_left_cancel₀ (Complex.ofReal_ne_zero.2 hne') hz1).symm
    simp only [wPart, ru, rv] at hw1
    rw [ew, ew, show 3 * ang (prism v.1) + 2 * height v.1 = 3 * (v.1 1 + 2 * v.1 3) by linarith,
      show 3 * ang (prism u.1) + 2 * height u.1 = 3 * (u.1 1 + 2 * u.1 3) by linarith,
      show turn (3 * (v.1 1 + 2 * v.1 3)) = turn (3 * (u.1 1 + 2 * u.1 3)) from
        turn_eq_iff.2 ⟨3 * n', by push_cast; linarith⟩] at hw1
    rcases (ellipse_inj le_rfl le_rfl hw1).2.2 rfl with hh | hh <;>
      obtain ⟨m, hm⟩ := turn_eq_iff.1 hh
    · exact mk_eq_of_base hu hv n' hn' m (Or.inl (by simp [height, hu, hv] at hm; linarith))
    · refine mk_eq_of_base hu hv n' hn' m (Or.inr ?_)
      simp [height, hu, hv] at hm ⊢
      linarith

end QuantumTeichmuller.TrefoilSphere

end
