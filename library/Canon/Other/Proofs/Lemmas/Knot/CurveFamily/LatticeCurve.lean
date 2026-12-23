import Canon.Other.Proofs.Lemmas.Knot.Polygon.KnotType
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Arms
import Canon.Other.Proofs.Lemmas.Manifold.GridExterior.Tube

/-!
# The rounded lattice polygon and its slanted normals

A lattice polygon is run through at one step a unit of time and its corners are rounded. Near a
corner the sum of the two unit steps is a normal whose product with the rounded curve is linear in
time; in the middle of each step the normal turns from one corner's to the next's.

## Main definitions

* `Canon.LatticePolygon.polygonPoint`, `Canon.LatticePolygon.roundedCurve`,
  `Canon.LatticePolygon.slantNormal`.

## Main results

* `Canon.IsLatticePolygon.near_time`: near points of the polygon are passed at near times.
* `Canon.IsLatticePolygon.one_le_inner_deriv`: the normal makes an acute angle with the velocity.
-/

noncomputable section

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

namespace Canon

open GridExterior GridPoint LatticePolygon

private abbrev E := EuclideanSpace ℝ (Fin 3)

namespace LatticePolygon

variable (L : List (ℤ × ℤ × ℤ))

/-- The vertices, numbered by the integers periodically. -/
def vertex (k : ℤ) : E := latticePoint (coord (point L (k % L.length).toNat))

/-- The step after a vertex. -/
def edge (k : ℤ) : E := vertex L (k + 1) - vertex L k

/-- The point of the polygon at a time, with one step a unit of time. -/
def polygonPoint (s : ℝ) : E := vertex L ⌊s⌋ + Int.fract s • edge L ⌊s⌋

/-- The rise from `0` to `1` between the quarters of a step. -/
def slantProfile (x : ℝ) : ℝ := Braiding.step (1 / 8) ((x - 1 / 4) * (5 / 2) - 1 / 8)

/-- The normal of the slice at a time. -/
def slantNormal (s : ℝ) : E :=
  edge L ⌊s⌋ + (1 - slantProfile (Int.fract s)) • edge L (⌊s⌋ - 1) +
    slantProfile (Int.fract s) • edge L (⌊s⌋ + 1)

/-- The rounded polygon, with one step a unit of time. -/
def roundedCurve (δ s : ℝ) : E :=
  Polygon.curve L.length (fun k => latticePoint (coord (point L k)))
    (Polygon.uniformTime L.length) (Polygon.smoothedMax δ) (s / L.length)

variable {L}

/-- The rise is `0` before the first quarter. -/
theorem slantProfile_eq_zero {x : ℝ} (hx : x ≤ 1 / 4) : slantProfile x = 0 :=
  Braiding.step_eq_zero (by norm_num) (by linarith)

/-- The rise is `1` after the last quarter. -/
theorem slantProfile_eq_one {x : ℝ} (hx : 3 / 4 ≤ x) : slantProfile x = 1 :=
  Braiding.step_eq_one (by norm_num) (by linarith)

/-- The rise stays between `0` and `1`. -/
theorem slantProfile_mem (x : ℝ) : slantProfile x ∈ Icc (0 : ℝ) 1 :=
  ⟨Braiding.step_nonneg (by norm_num) _, Braiding.step_le_one (by norm_num) _⟩

/-- The rise is smooth. -/
theorem contDiff_slantProfile : ContDiff ℝ ∞ slantProfile :=
  Braiding.contDiff_step.comp (((contDiff_id.sub contDiff_const).mul contDiff_const).sub
    contDiff_const)

/-- The rise is at most five halves as steep as time. -/
theorem exists_hasDerivAt_slantProfile (x : ℝ) :
    ∃ d, HasDerivAt slantProfile d x ∧ |d| ≤ 5 / 2 := by
  refine ⟨_, (Braiding.hasDerivAt_step (by norm_num) _).comp x
    ((((hasDerivAt_id x).sub_const _).mul_const (5 / 2)).sub_const (1 / 8)), ?_⟩
  set y := (x - 1 / 4) * (5 / 2) - 1 / 8
  simp only [one_mul]
  have h1 : Braiding.stepSlope (1 / 8) y ≤ 1 :=
    (sub_le_self _ (Real.smoothTransition.nonneg _)).trans (Real.smoothTransition.le_one _)
  have h0 := Braiding.stepSlope_nonneg (show (0 : ℝ) < 1 / 8 by norm_num) y
  rw [abs_of_nonneg (mul_nonneg h0 (by norm_num))]
  nlinarith

/-- The vertices repeat. -/
theorem vertex_add_mul (k m : ℤ) : vertex L (k + m * L.length) = vertex L k := by
  simp [vertex]

/-- The steps repeat. -/
theorem edge_add_mul (k m : ℤ) : edge L (k + m * L.length) = edge L k := by
  rw [edge, add_right_comm, vertex_add_mul, vertex_add_mul, edge]

/-- A vertex is a point of the polygon. -/
theorem vertex_natCast (k : ℕ) : vertex L k = latticePoint (coord (point L k)) := by
  rw [vertex, ← Int.natCast_mod, Int.toNat_natCast, point_congr L (Nat.mod_modEq k L.length)]

/-- A point of the polygon at a time inside the step after a vertex. -/
theorem polygonPoint_intCast_add (k : ℤ) {x : ℝ} (hx : x ∈ Icc (0 : ℝ) 1) :
    polygonPoint L (k + x) = vertex L k + x • edge L k := by
  rcases hx.2.lt_or_eq with h | rfl
  · rw [polygonPoint, Int.floor_intCast_add, Int.fract_intCast_add,
      Int.fract_eq_self.2 ⟨hx.1, h⟩, Int.floor_eq_zero_iff.2 ⟨hx.1, h⟩, add_zero]
  · rw [show (k : ℝ) + 1 = ((k + 1 : ℤ) : ℝ) by push_cast; ring, polygonPoint, Int.floor_intCast,
      Int.fract_intCast, zero_smul, add_zero, one_smul, edge, add_sub_cancel]

/-- The polygon repeats. -/
theorem polygonPoint_add_mul (s : ℝ) (m : ℤ) :
    polygonPoint L (s + (m : ℝ) * L.length) = polygonPoint L s := by
  rw [show s + (m : ℝ) * L.length = s + ((m * L.length : ℤ) : ℝ) by push_cast; rfl, polygonPoint,
    Int.floor_add_intCast, Int.fract_add_intCast, vertex_add_mul, edge_add_mul, polygonPoint]

/-- The normal repeats. -/
theorem slantNormal_add_mul (s : ℝ) (m : ℤ) :
    slantNormal L (s + (m : ℝ) * L.length) = slantNormal L s := by
  rw [show s + (m : ℝ) * L.length = s + ((m * L.length : ℤ) : ℝ) by push_cast; rfl, slantNormal,
    Int.floor_add_intCast, Int.fract_add_intCast, edge_add_mul,
    show ⌊s⌋ + m * (L.length : ℤ) - 1 = ⌊s⌋ - 1 + m * L.length by ring, edge_add_mul,
    show ⌊s⌋ + m * (L.length : ℤ) + 1 = ⌊s⌋ + 1 + m * L.length by ring, edge_add_mul, slantNormal]

/-- The normal near a corner is the sum of its two steps. -/
theorem slantNormal_corner (k : ℤ) {x : ℝ} (hx : |x| ≤ 1 / 4) :
    slantNormal L (k + x) = edge L (k - 1) + edge L k := by
  obtain ⟨h1, h2⟩ := abs_le.1 hx
  rcases le_or_gt 0 x with h0 | h0
  · rw [slantNormal, Int.floor_intCast_add, Int.fract_intCast_add,
      Int.fract_eq_self.2 ⟨h0, by linarith⟩, Int.floor_eq_zero_iff.2 ⟨h0, by linarith⟩, add_zero,
      slantProfile_eq_zero h2]
    module
  · rw [show (k : ℝ) + x = ((k - 1 : ℤ) : ℝ) + (1 + x) by push_cast; ring, slantNormal,
      Int.floor_intCast_add, Int.fract_intCast_add,
      Int.fract_eq_self.2 ⟨by linarith, by linarith⟩,
      Int.floor_eq_zero_iff.2 ⟨by linarith, by linarith⟩, add_zero,
      slantProfile_eq_one (by linarith), sub_add_cancel]
    module

/-- The normal inside a step. -/
theorem slantNormal_step (k : ℤ) {x : ℝ} (hx : x ∈ Ico (0 : ℝ) 1) :
    slantNormal L (k + x) = edge L k + (1 - slantProfile x) • edge L (k - 1) +
      slantProfile x • edge L (k + 1) := by
  rw [slantNormal, Int.floor_intCast_add, Int.fract_intCast_add, Int.fract_eq_self.2 hx,
    Int.floor_eq_zero_iff.2 hx, add_zero]

/-- Near every time the normal is constant or the interpolation inside one step. -/
theorem eventually_slantNormal (s : ℝ) : ∃ (k : ℤ) (x : ℝ), s = k + x ∧
    ((|x| ≤ 1 / 4 ∧ ∀ᶠ t in 𝓝 s, slantNormal L t = edge L (k - 1) + edge L k) ∨
      (x ∈ Icc (1 / 4 : ℝ) (3 / 4) ∧ ∀ᶠ t in 𝓝 s, slantNormal L t =
        edge L k + (1 - slantProfile (t - k)) • edge L (k - 1) +
          slantProfile (t - k) • edge L (k + 1))) := by
  set j := ⌊s⌋
  have hj : s = j + Int.fract s := (Int.floor_add_fract s).symm
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  have key : ∀ (k : ℤ) (x : ℝ), s = k + x → |x| < 1 / 4 →
      ∀ᶠ t in 𝓝 s, slantNormal L t = edge L (k - 1) + edge L k := fun k x hk hx => by
    have hk' : |s - k| < 1 / 4 := by rwa [hk, add_sub_cancel_left]
    filter_upwards [(continuous_abs.comp (continuous_id.sub continuous_const)).tendsto s
      |>.eventually_lt_const hk'] with t ht
    have := slantNormal_corner (L := L) k (x := t - k) ht.le
    rwa [add_sub_cancel] at this
  rcases lt_or_ge (Int.fract s) (1 / 4) with h | h
  · exact ⟨j, _, hj, .inl ⟨by rw [abs_of_nonneg h0]; exact h.le,
      key j _ hj (by rwa [abs_of_nonneg h0])⟩⟩
  rcases le_or_gt (Int.fract s) (3 / 4) with h' | h'
  · refine ⟨j, _, hj, .inr ⟨⟨h, h'⟩, ?_⟩⟩
    filter_upwards [Ioo_mem_nhds (show (j : ℝ) < s by linarith) (show s < (j : ℝ) + 1 by linarith)]
      with t ht
    have := slantNormal_step (L := L) j (x := t - j) ⟨by linarith [ht.1], by linarith [ht.2]⟩
    rwa [add_sub_cancel] at this
  · have hk : s = ((j + 1 : ℤ) : ℝ) + (Int.fract s - 1) := by push_cast; linarith
    have hx : |Int.fract s - 1| < 1 / 4 := by rw [abs_lt]; constructor <;> linarith
    exact ⟨j + 1, _, hk, .inl ⟨hx.le, key _ _ hk hx⟩⟩

/-- The normal is smooth. -/
theorem contDiff_slantNormal : ContDiff ℝ ∞ (slantNormal L) := by
  refine contDiff_iff_contDiffAt.2 fun s => ?_
  obtain ⟨k, x, -, ⟨-, h⟩ | ⟨-, h⟩⟩ := eventually_slantNormal (L := L) s
  · exact contDiffAt_const.congr_of_eventuallyEq h
  · refine ContDiffAt.congr_of_eventuallyEq ?_ h
    have hp : ContDiff ℝ ∞ fun t : ℝ => slantProfile (t - k) :=
      contDiff_slantProfile.comp (contDiff_id.sub contDiff_const)
    exact ((contDiff_const.add ((contDiff_const.sub hp).smul contDiff_const)).add
      (hp.smul contDiff_const)).contDiffAt

end LatticePolygon

namespace IsLatticePolygon

variable {L : List (ℤ × ℤ × ℤ)} (h : IsLatticePolygon L)
include h

/-- A step is a signed unit vector of the lattice. -/
theorem exists_edge (k : ℤ) : ∃ (a : Fin 3) (e : ℤ), |e| = 1 ∧
    (∀ i, coord (point L ((k + 1) % L.length).toNat) i =
      coord (point L (k % L.length).toNat) i + if i = a then e else 0) ∧
    ∀ i, edge L k i = if i = a then (e : ℝ) else 0 := by
  obtain ⟨a, e, he, hd⟩ := h.exists_direction (k % L.length).toNat
  have hm := Int.emod_nonneg k (Int.natCast_ne_zero.2 h.length_pos.ne')
  have hp : point L ((k + 1) % L.length).toNat = point L ((k % L.length).toNat + 1) := by
    refine point_congr L (Int.natCast_modEq_iff.1 ?_)
    rw [Int.toNat_of_nonneg (Int.emod_nonneg _ (Int.natCast_ne_zero.2 h.length_pos.ne'))]
    push_cast
    rw [Int.toNat_of_nonneg hm]
    exact (Int.mod_modEq _ _).trans ((Int.mod_modEq k _).symm.add_right 1)
  have hi : ∀ i, coord (point L ((k + 1) % L.length).toNat) i =
      coord (point L (k % L.length).toNat) i + if i = a then e else 0 := fun i => by
    rw [hp, ← hd, direction, add_sub_cancel]
  refine ⟨a, e, he, hi, fun i => ?_⟩
  simp only [edge, vertex, latticePoint, PiLp.sub_apply, hi]
  push_cast
  split_ifs <;> simp

/-- Vertices that agree stand at one place of the polygon. -/
theorem eq_of_vertex_eq {j k : ℤ}
    (e : ∀ i, coord (point L (j % L.length).toNat) i = coord (point L (k % L.length).toNat) i) :
    ∃ m : ℤ, j = k + m * L.length := by
  have hn : ((L.length : ℕ) : ℤ) ≠ 0 := Int.natCast_ne_zero.2 h.length_pos.ne'
  have e' := h.modEq_of_point_eq (GridPoint.ext e)
  rw [← Int.natCast_modEq_iff, Int.toNat_of_nonneg (Int.emod_nonneg _ hn),
    Int.toNat_of_nonneg (Int.emod_nonneg _ hn)] at e'
  obtain ⟨m, hm⟩ := Int.modEq_iff_dvd.1 ((Int.mod_modEq j _).symm.trans (e'.trans (Int.mod_modEq k _)))
  exact ⟨-m, by linear_combination -hm⟩

/-- Two successive steps are at right angles or equal. -/
theorem inner_edge_succ (k : ℤ) :
    ⟪edge L (k - 1), edge L k⟫ = 0 ∨
      ⟪edge L (k - 1), edge L k⟫ = 1 ∧ edge L (k - 1) = edge L k := by
  obtain ⟨a, e, he, hc, hd⟩ := h.exists_edge (k - 1)
  obtain ⟨b, f, hf, hc', hd'⟩ := h.exists_edge k
  rcases ne_or_eq a b with hab | rfl
  · left
    simp only [PiLp.inner_apply, hd, hd', RCLike.inner_apply, conj_trivial]
    exact Finset.sum_eq_zero fun i _ => by split_ifs with h1 h2 <;> simp_all
  · right
    have hef : e = f := by
      by_contra hne
      have hfe : f = -e := by
        rcases (abs_eq zero_le_one).1 he with rfl | rfl <;>
          rcases (abs_eq zero_le_one).1 hf with rfl | rfl <;> omega
      obtain ⟨m, hm⟩ := h.eq_of_vertex_eq (j := k + 1) (k := k - 1) fun i => by
        rw [hc', show (k : ℤ) = k - 1 + 1 by ring, hc, show k - 1 + 1 - 1 = k - 1 by ring, hfe]
        split_ifs <;> ring
      have h4 : (4 : ℤ) ≤ L.length := by exact_mod_cast h.four_le
      rcases lt_trichotomy m 0 with h' | rfl | h' <;> nlinarith
    refine ⟨?_, PiLp.ext fun i => by rw [hd, hd', hef]⟩
    simp only [PiLp.inner_apply, hd, hd', hef, RCLike.inner_apply, conj_trivial]
    rcases (abs_eq zero_le_one).1 hf with rfl | rfl <;> simp

/-- A step has length one. -/
theorem norm_edge (k : ℤ) : ‖edge L k‖ = 1 := by
  obtain ⟨a, e, he, -, hd⟩ := h.exists_edge k
  rw [EuclideanSpace.norm_eq]
  simp only [hd, Real.norm_eq_abs, sq_abs]
  rcases (abs_eq zero_le_one).1 he with rfl | rfl <;> simp

/-- Successive steps never make an obtuse angle. -/
theorem inner_edge_succ_nonneg (k : ℤ) : 0 ≤ ⟪edge L (k - 1), edge L k⟫ := by
  rcases h.inner_edge_succ k with e | ⟨e, -⟩ <;> rw [e]; exact zero_le_one

/-- Steps of the lattice with points nearer than one half share an end. -/
private theorem shares_end {j k : ℤ} {l r : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hr : r ∈ Icc (0 : ℝ) 1)
    (hd : ∀ i, |(vertex L j + l • edge L j) i - (vertex L k + r • edge L k) i| < 1 / 2) :
    ∃ j' ∈ ({j, j + 1} : Finset ℤ), ∃ k' ∈ ({k, k + 1} : Finset ℤ),
      ∃ m : ℤ, j' = k' + m * L.length := by
  obtain ⟨a, e, he, hc, hde⟩ := h.exists_edge j
  obtain ⟨b, f, hf, hc', hdf⟩ := h.exists_edge k
  suffices H : ∀ (p q : Fin 3 → ℤ) (s t : ℤ) (l r : ℝ), |s| = 1 → |t| = 1 →
      l ∈ Icc (0 : ℝ) (1 / 2) → r ∈ Icc (0 : ℝ) (1 / 2) →
      (∀ i, |(p i : ℝ) + l * (if i = a then (s : ℝ) else 0) -
        ((q i : ℝ) + r * (if i = b then (t : ℝ) else 0))| < 1 / 2) →
      (∀ i, p i = q i) ∨ ∀ i, p i = q i + if i = b then t else 0 by
    set P := coord (point L (j % L.length).toNat)
    set Q := coord (point L (k % L.length).toNat)
    set P' := coord (point L ((j + 1) % L.length).toNat)
    set Q' := coord (point L ((k + 1) % L.length).toNat)
    have hP : ∀ i, (P' i : ℝ) = P i + if i = a then (e : ℝ) else 0 := fun i => by
      rw [hc]; push_cast; rfl
    have hQ : ∀ i, (Q' i : ℝ) = Q i + if i = b then (f : ℝ) else 0 := fun i => by
      rw [hc']; push_cast; rfl
    have hd' : ∀ i, |(P i : ℝ) + l * (if i = a then (e : ℝ) else 0) -
        ((Q i : ℝ) + r * (if i = b then (f : ℝ) else 0))| < 1 / 2 := fun i => by
      simpa [vertex, latticePoint, hde, hdf, P, Q] using hd i
    have flip : ∀ (x y : ℝ) (i : Fin 3) (c : Fin 3) (u : ℤ),
        x + y * (if i = c then (u : ℝ) else 0) =
          x + (if i = c then (u : ℝ) else 0) + (1 - y) * (if i = c then ((-u : ℤ) : ℝ) else 0) :=
      fun x y i c u => by split_ifs <;> push_cast <;> ring
    have he' : |-e| = 1 := by rwa [abs_neg]
    have hf' : |-f| = 1 := by rwa [abs_neg]
    rcases le_total l (1 / 2) with hl2 | hl2 <;> rcases le_total r (1 / 2) with hr2 | hr2
    · rcases H P Q e f l r he hf ⟨hl.1, hl2⟩ ⟨hr.1, hr2⟩ hd' with H' | H'
      · exact ⟨j, by simp, k, by simp, h.eq_of_vertex_eq H'⟩
      · exact ⟨j, by simp, k + 1, by simp, h.eq_of_vertex_eq fun i => (H' i).trans (hc' i).symm⟩
    · rcases H P Q' e (-f) l (1 - r) he hf' ⟨hl.1, hl2⟩ ⟨by linarith [hr.2], by linarith⟩
        (fun i => by rw [hQ, ← flip]; exact hd' i) with H' | H'
      · exact ⟨j, by simp, k + 1, by simp, h.eq_of_vertex_eq H'⟩
      · exact ⟨j, by simp, k, by simp,
          h.eq_of_vertex_eq fun i => (H' i).trans (by rw [hc']; split_ifs <;> ring)⟩
    · rcases H P' Q (-e) f (1 - l) r he' hf ⟨by linarith [hl.2], by linarith⟩ ⟨hr.1, hr2⟩
        (fun i => by rw [hP, ← flip]; exact hd' i) with H' | H'
      · exact ⟨j + 1, by simp, k, by simp, h.eq_of_vertex_eq H'⟩
      · exact ⟨j + 1, by simp, k + 1, by simp, h.eq_of_vertex_eq fun i => (H' i).trans (hc' i).symm⟩
    · rcases H P' Q' (-e) (-f) (1 - l) (1 - r) he' hf' ⟨by linarith [hl.2], by linarith⟩
        ⟨by linarith [hr.2], by linarith⟩
        (fun i => by rw [hP, hQ, ← flip, ← flip]; exact hd' i) with H' | H'
      · exact ⟨j + 1, by simp, k + 1, by simp, h.eq_of_vertex_eq H'⟩
      · exact ⟨j + 1, by simp, k, by simp,
          h.eq_of_vertex_eq fun i => (H' i).trans (by rw [hc']; split_ifs <;> ring)⟩
  intro p q s t l r hs ht hl hr hd
  by_cases heq : ∀ i, p i = q i
  · exact .inl heq
  have key : ∀ i, p i ≠ q i → i = b ∧ p i = q i + t ∧ i = a := fun i hne => by
    have hi := abs_lt.1 (hd i)
    have hD : (1 : ℝ) ≤ (p i : ℝ) - q i ∨ (p i : ℝ) - q i ≤ -1 := by
      rcases lt_or_gt_of_ne hne with hlt | hgt
      · right; have : (p i : ℝ) + 1 ≤ q i := by exact_mod_cast hlt
        linarith
      · left; have : (q i : ℝ) + 1 ≤ p i := by exact_mod_cast hgt
        linarith
    have hia : i = a := by
      by_contra hia
      rw [if_neg hia, mul_zero, add_zero] at hi
      rcases (abs_eq zero_le_one).1 ht with rfl | rfl <;>
        rcases hD with hD | hD <;> split_ifs at hi <;> push_cast at hi <;>
          linarith [hr.1, hr.2]
    have hib : i = b := by
      by_contra hib
      rw [if_neg hib, mul_zero, add_zero] at hi
      rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;>
        rcases hD with hD | hD <;> split_ifs at hi <;> push_cast at hi <;>
          linarith [hl.1, hl.2]
    refine ⟨hib, ?_, hia⟩
    rw [if_pos hia, if_pos hib] at hi
    have hlt : ((p i - q i - t : ℤ) : ℝ) < 1 ∧ (-1 : ℝ) < ((p i - q i - t : ℤ) : ℝ) := by
      rcases (abs_eq zero_le_one).1 hs with rfl | rfl <;>
        rcases (abs_eq zero_le_one).1 ht with rfl | rfl <;> rcases hD with hD | hD <;>
          constructor <;> push_cast at hi ⊢ <;> linarith [hl.1, hl.2, hr.1, hr.2]
    have h1 : p i - q i - t < 1 := by exact_mod_cast hlt.1
    have h2 : -1 < p i - q i - t := by exact_mod_cast hlt.2
    omega
  obtain ⟨i₀, hi₀⟩ := not_forall.1 heq
  refine .inr fun i => ?_
  obtain ⟨rfl, hv, -⟩ := key i₀ hi₀
  split_ifs with hib
  · rw [hib, hv]
  · rw [add_zero]
    by_contra hne
    exact hib (key i hne).1

/-- Points of the polygon at distance at most `η` are passed within time `2η` of each other. -/
theorem near_time {s t η : ℝ} (hη : η < 1 / 2)
    (hd : ‖polygonPoint L s - polygonPoint L t‖ ≤ η) :
    ∃ m : ℤ, |t + m * L.length - s| ≤ 2 * η := by
  set l := Int.fract s
  set r := Int.fract t
  have hs : s = ⌊s⌋ + l := (Int.floor_add_fract s).symm
  have ht : t = ⌊t⌋ + r := (Int.floor_add_fract t).symm
  have hl : l ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg s, (Int.fract_lt_one s).le⟩
  have hr : r ∈ Icc (0 : ℝ) 1 := ⟨Int.fract_nonneg t, (Int.fract_lt_one t).le⟩
  obtain ⟨d, m, hd1, hm⟩ : ∃ d m : ℤ, |d| ≤ 1 ∧ ⌊t⌋ = ⌊s⌋ + d + m * L.length := by
    obtain ⟨j', hj, k', hk, m, e⟩ := h.shares_end hl hr fun i => by
      have := (PiLp.norm_apply_le _ i).trans_lt (hd.trans_lt hη)
      rwa [PiLp.sub_apply] at this
    simp only [Finset.mem_insert, Finset.mem_singleton] at hj hk
    refine ⟨(j' - ⌊s⌋) - (k' - ⌊t⌋), -m, ?_, by linear_combination -e⟩
    rcases hj with rfl | rfl <;> rcases hk with rfl | rfl <;> rw [abs_le] <;> omega
  refine ⟨-m, ?_⟩
  rw [show t + ((-m : ℤ) : ℝ) * L.length - s = (d : ℝ) + (r - l) by
    rw [hs, ht, hm]; push_cast; ring]
  have hq : polygonPoint L t = vertex L (⌊s⌋ + d) + r • edge L (⌊s⌋ + d) := by
    show vertex L ⌊t⌋ + r • edge L ⌊t⌋ = _
    rw [hm, vertex_add_mul, edge_add_mul]
  rw [show polygonPoint L s = vertex L ⌊s⌋ + l • edge L ⌊s⌋ from rfl, hq] at hd
  set k := ⌊s⌋
  have hdot : ∀ i : ℤ, |⟪edge L i, vertex L k + l • edge L k -
      (vertex L (k + d) + r • edge L (k + d))⟫| ≤ η := fun i =>
    (abs_real_inner_le_norm _ _).trans (by rw [h.norm_edge, one_mul]; exact hd)
  have hkk : ∀ i, ⟪edge L i, edge L i⟫ = 1 := fun i => by
    rw [real_inner_self_eq_norm_sq, h.norm_edge, one_pow]
  obtain rfl | rfl | rfl : d = -1 ∨ d = 0 ∨ d = 1 := by
    rw [abs_le] at hd1; omega
  · have c0 := h.inner_edge_succ_nonneg k
    have h1 := hdot k
    have h2 := hdot (k - 1)
    have e : vertex L k + l • edge L k - (vertex L (k + -1) + r • edge L (k + -1)) =
        l • edge L k + (1 - r) • edge L (k - 1) := by
      rw [← sub_eq_add_neg, show vertex L k = vertex L (k - 1) + edge L (k - 1) by
        rw [edge, sub_add_cancel, add_sub_cancel]]
      module
    rw [e] at h1 h2
    simp only [inner_add_right, real_inner_smul_right, hkk, mul_one,
      real_inner_comm (edge L (k - 1)) (edge L k)] at h1 h2
    rw [abs_le] at *
    push_cast
    constructor <;> nlinarith [hl.1, hl.2, hr.1, hr.2]
  · have h1 := hdot k
    rw [add_zero] at h1
    rw [show vertex L k + l • edge L k - (vertex L k + r • edge L k) = (l - r) • edge L k by
      module, real_inner_smul_right, hkk, mul_one] at h1
    rw [Int.cast_zero, zero_add, abs_sub_comm]
    linarith [(abs_nonneg (l - r)).trans h1]
  · have c0 := h.inner_edge_succ_nonneg (k + 1)
    rw [add_sub_cancel_right] at c0
    have h1 := hdot k
    have h2 := hdot (k + 1)
    have e : vertex L k + l • edge L k - (vertex L (k + 1) + r • edge L (k + 1)) =
        -((1 - l) • edge L k + r • edge L (k + 1)) := by
      rw [show vertex L (k + 1) = vertex L k + edge L k by rw [edge, add_sub_cancel]]
      module
    rw [e, inner_neg_right, abs_neg] at h1 h2
    simp only [inner_add_right, real_inner_smul_right, hkk, mul_one,
      real_inner_comm (edge L k) (edge L (k + 1))] at h1 h2
    rw [abs_le] at *
    push_cast
    constructor <;> nlinarith [hl.1, hl.2, hr.1, hr.2]

variable {δ : ℝ}

/-- Near a vertex the rounded curve is its motion round this one corner. -/
theorem roundedCurve_corner (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16) (k : ℤ) {x : ℝ}
    (hx : |x| ≤ 7 / 8) :
    roundedCurve L δ (k + x) = vertex L k + x • edge L (k - 1) +
      (Polygon.smoothedMax δ (x / L.length) * L.length) • (edge L k - edge L (k - 1)) := by
  set n := L.length with hn
  have hn0 : (0 : ℝ) < n := by exact_mod_cast h.length_pos
  set p := fun i => latticePoint (coord (point L i)) with hp
  have ht : Polygon.IsTimed n p (Polygon.uniformTime n) :=
    Polygon.isTimed_uniformTime h.length_pos
      (congrArg (fun q => latticePoint (coord q)) (point_congr L (by simp [Nat.ModEq, n])))
  have hne : (n : ℤ) ≠ 0 := Int.natCast_ne_zero.2 h.length_pos.ne'
  set j := (k % n).toNat with hj'
  have hj : j < n := by
    have := Int.emod_lt_of_pos k (by omega : (0 : ℤ) < n)
    omega
  have hkj : k = (j : ℤ) + k / n * n := by
    rw [hj', Int.toNat_of_nonneg (Int.emod_nonneg k hne), Int.emod_add_ediv_mul]
  have hgap : ∀ i, Polygon.uniformTime n (i + 1) - Polygon.uniformTime n i = 1 / n := fun i => by
    simp only [Polygon.uniformTime]; push_cast; ring
  have hdom : Polygon.InDomain n (Polygon.uniformTime n) δ j (x / n) := by
    obtain ⟨i, -, e⟩ := ht.exists_prev_gap hj
    rw [hgap] at e
    obtain ⟨x1, x2⟩ := abs_le.1 hx
    have a1 : -(1 / n) + δ < x / n := by
      rw [lt_div_iff₀ hn0, add_mul, neg_mul, one_div_mul_cancel hn0.ne']; linarith
    have a2 : x / n < 1 / n - δ := by
      rw [div_lt_iff₀ hn0, sub_mul, one_div_mul_cancel hn0.ne']; linarith
    constructor <;> linarith [hgap j]
  have hvel : ∀ i : ℕ, Polygon.velocity n p (Polygon.uniformTime n) i = (n : ℝ) • edge L i :=
    fun i => by
    rw [Polygon.velocity, hgap, one_div, inv_inv, hp, edge, vertex_natCast,
      show ((i : ℤ) + 1) = ((i + 1 : ℕ) : ℤ) by push_cast; rfl, vertex_natCast,
      point_congr L (((Nat.mod_modEq i n).add_right 1)).symm,
      point_congr L (Nat.mod_modEq i n).symm]
  have e := ht.curve_eq_corner (Polygon.isHinge_smoothedMax hδ) hj hdom (k / n)
  have hs : (((k / n : ℤ)) : ℝ) + (Polygon.uniformTime n j + x / n) = ((k : ℝ) + x) / n := by
    rw [Polygon.uniformTime, eq_div_iff hn0.ne', add_mul, add_mul, div_mul_cancel₀ _ hn0.ne',
      div_mul_cancel₀ _ hn0.ne']
    conv_rhs => rw [hkj]
    push_cast
    ring
  rw [hs] at e
  rw [roundedCurve, e, Polygon.corner, Polygon.bend, hvel, hvel,
    show ((j + (n - 1) : ℕ) : ℤ) = k - 1 + (1 - k / n) * n by
      rw [Nat.cast_add, Nat.cast_sub h.length_pos]; push_cast; linear_combination -hkj,
    edge_add_mul, show edge L (j : ℤ) = edge L k by conv_rhs => rw [hkj, edge_add_mul],
    show p j = vertex L k by conv_rhs => rw [hkj, vertex_add_mul, vertex_natCast]]
  rw [smul_smul, div_mul_cancel₀ _ hn0.ne', ← smul_sub, smul_smul]

/-- The rounded curve stays near the polygon. -/
theorem norm_roundedCurve_sub_le (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16) (s : ℝ) :
    ‖roundedCurve L δ s - polygonPoint L s‖ ≤ 2 * (δ * L.length) := by
  have hn0 : (0 : ℝ) < L.length := by exact_mod_cast h.length_pos
  have hm : ∀ x : ℝ, |Polygon.smoothedMax δ (x / L.length) * L.length - max x 0| ≤ δ * L.length :=
    fun x => by
      have e : max x 0 = max (x / L.length) 0 * L.length := by
        rw [max_mul_of_nonneg _ _ hn0.le, div_mul_cancel₀ _ hn0.ne', zero_mul]
      rw [e, ← sub_mul, abs_mul, abs_of_pos hn0]
      exact mul_le_mul_of_nonneg_right (Polygon.abs_smoothedMax_sub_max_le hδ _) hn0.le
  have hb : ∀ i, ‖edge L i - edge L (i - 1)‖ ≤ 2 := fun i =>
    (norm_sub_le _ _).trans (by rw [h.norm_edge, h.norm_edge]; norm_num)
  have key : ∀ (k : ℤ) (x : ℝ), |x| ≤ 3 / 4 →
      polygonPoint L (k + x) = vertex L k + x • edge L (k - 1) +
        max x 0 • (edge L k - edge L (k - 1)) →
      ‖roundedCurve L δ (k + x) - polygonPoint L (k + x)‖ ≤ 2 * (δ * L.length) := fun k x hx e => by
    rw [h.roundedCurve_corner hδ hδn k (hx.trans (by norm_num)), e, add_sub_add_left_eq_sub, ← sub_smul, norm_smul,
      Real.norm_eq_abs]
    exact (mul_le_mul (hm x) (hb k) (norm_nonneg _) (by positivity)).trans_eq (mul_comm _ _)
  have h0 := Int.fract_nonneg s
  have h1 := Int.fract_lt_one s
  rw [← Int.floor_add_fract s]
  rcases le_total (Int.fract s) (1 / 2) with h2 | h2
  · refine key _ _ (by rw [abs_of_nonneg h0]; linarith) ?_
    rw [polygonPoint_intCast_add _ ⟨h0, h1.le⟩, max_eq_left h0]
    module
  · have hx : |Int.fract s - 1| ≤ 3 / 4 := by rw [abs_le]; constructor <;> linarith
    have := key (⌊s⌋ + 1) _ hx (by
      rw [show ((⌊s⌋ + 1 : ℤ) : ℝ) + (Int.fract s - 1) = ⌊s⌋ + Int.fract s by push_cast; ring,
        polygonPoint_intCast_add _ ⟨h0, h1.le⟩, max_eq_right (by linarith), add_sub_cancel_right,
        show vertex L (⌊s⌋ + 1) = vertex L ⌊s⌋ + edge L ⌊s⌋ by rw [edge, add_sub_cancel]]
      module)
    rwa [show ((⌊s⌋ + 1 : ℤ) : ℝ) + (Int.fract s - 1) = ⌊s⌋ + Int.fract s by push_cast; ring]
      at this

/-- The velocity of the rounded curve near a vertex is between the two steps there. -/
theorem exists_hasDerivAt_roundedCurve (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16) (k : ℤ) {x : ℝ}
    (hx : |x| < 7 / 8) : ∃ c ∈ Icc (0 : ℝ) 1,
      (δ * L.length ≤ x → c = 1) ∧
      HasDerivAt (roundedCurve L δ) ((1 - c) • edge L (k - 1) + c • edge L k) (k + x) := by
  have hn0 : (0 : ℝ) < L.length := by exact_mod_cast h.length_pos
  refine ⟨Braiding.rampSlope (x / L.length / δ), ⟨Real.smoothTransition.nonneg _,
    Real.smoothTransition.le_one _⟩, fun hle => Braiding.rampSlope_eq_one ?_, ?_⟩
  · rw [div_div, le_div_iff₀ (by positivity), one_mul, mul_comm]
    exact hle
  have hd : HasDerivAt (fun t : ℝ => vertex L k + (t - k) • edge L (k - 1) +
      (Polygon.smoothedMax δ ((t - k) / L.length) * L.length) • (edge L k - edge L (k - 1)))
      ((1 : ℝ) • edge L (k - 1) +
        (Braiding.rampSlope (x / L.length / δ) * (1 / L.length) * L.length) •
          (edge L k - edge L (k - 1))) (k + x) := by
    have h1 : HasDerivAt (fun t : ℝ => (t - k)) 1 (k + x) := (hasDerivAt_id _).sub_const _
    have h2 := (Polygon.hasDerivAt_smoothedMax hδ.ne' (x / L.length)).comp_of_eq (k + x : ℝ)
      (h1.div_const (L.length : ℝ)) (by ring)
    exact ((h1.smul_const _).const_add _).add ((h2.mul_const _).smul_const _)
  have hev : roundedCurve L δ =ᶠ[𝓝 ((k : ℝ) + x)] fun t => vertex L k + (t - k) • edge L (k - 1) +
      (Polygon.smoothedMax δ ((t - k) / L.length) * L.length) • (edge L k - edge L (k - 1)) := by
    have hk' : |(k : ℝ) + x - k| < 7 / 8 := by rwa [add_sub_cancel_left]
    filter_upwards [(continuous_abs.comp (continuous_id.sub continuous_const)).tendsto _
      |>.eventually_lt_const hk'] with t ht
    have := h.roundedCurve_corner hδ hδn k (x := t - k) ht.le
    rwa [add_sub_cancel] at this
  refine (hd.congr_of_eventuallyEq hev).congr_deriv ?_
  rw [one_div, mul_assoc, inv_mul_cancel₀ hn0.ne', mul_one]
  module

/-- The rounded curve never runs faster than the polygon. -/
theorem norm_deriv_roundedCurve_le (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16) (s : ℝ) :
    DifferentiableAt ℝ (roundedCurve L δ) s ∧ ‖deriv (roundedCurve L δ) s‖ ≤ 1 := by
  obtain ⟨c, hc, -, hd⟩ := h.exists_hasDerivAt_roundedCurve hδ hδn (round s) (x := s - round s)
    ((abs_sub_round s).trans_lt (by norm_num))
  rw [add_sub_cancel] at hd
  refine ⟨hd.differentiableAt, ?_⟩
  rw [hd.deriv]
  exact (norm_add_le _ _).trans (by
    rw [norm_smul, norm_smul, h.norm_edge, h.norm_edge, Real.norm_of_nonneg hc.1,
      Real.norm_of_nonneg (sub_nonneg.2 hc.2)]
    linarith)

/-- The normal makes an acute angle with the velocity. -/
theorem one_le_inner_deriv (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16) (s : ℝ) :
    1 ≤ ⟪deriv (roundedCurve L δ) s, slantNormal L s⟫ := by
  obtain ⟨k, x, rfl, ⟨hx, -⟩ | ⟨hx, -⟩⟩ := eventually_slantNormal (L := L) s
  · obtain ⟨c, hc, -, hd⟩ :=
      h.exists_hasDerivAt_roundedCurve hδ hδn k (hx.trans_lt (by norm_num))
    rw [hd.deriv, slantNormal_corner k hx]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h.norm_edge, real_inner_comm (edge L (k - 1)) (edge L k)]
    nlinarith [h.inner_edge_succ_nonneg k]
  · obtain ⟨c, -, hc, hd⟩ := h.exists_hasDerivAt_roundedCurve hδ hδn k (x := x) (by
      rw [abs_lt]; constructor <;> linarith [hx.1, hx.2])
    rw [hd.deriv, hc (hδn.trans (by linarith [hx.1])), sub_self, zero_smul, zero_add, one_smul,
      slantNormal_step k ⟨by linarith [hx.1], by linarith [hx.2]⟩]
    simp only [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, h.norm_edge]
    have h1 := h.inner_edge_succ_nonneg k
    have h2 := h.inner_edge_succ_nonneg (k + 1)
    rw [add_sub_cancel_right] at h2
    rw [real_inner_comm] at h1
    nlinarith [(slantProfile_mem x).1, (slantProfile_mem x).2]

/-- At a rounded corner the product with the normal is linear in time. -/
theorem inner_roundedCurve_sub_vertex (hδ : 0 < δ) (hδn : δ * L.length ≤ 1 / 16) (k : ℤ) {x : ℝ}
    (hx : |x| ≤ 1 / 4) :
    ⟪roundedCurve L δ (k + x) - vertex L k, slantNormal L (k + x)⟫ =
      x * (1 + ⟪edge L (k - 1), edge L k⟫) := by
  rw [h.roundedCurve_corner hδ hδn k (hx.trans (by norm_num)), slantNormal_corner k hx,
    add_assoc, add_sub_cancel_left]
  simp only [inner_add_left, inner_sub_left, inner_add_right, real_inner_smul_left,
    real_inner_self_eq_norm_sq, h.norm_edge, real_inner_comm (edge L (k - 1)) (edge L k)]
  ring

/-- The normal turns slowly. -/
theorem norm_deriv_slantNormal_le (s : ℝ) : ‖deriv (slantNormal L) s‖ ≤ 5 := by
  obtain ⟨k, x, -, ⟨-, hev⟩ | ⟨-, hev⟩⟩ := eventually_slantNormal (L := L) s
  · rw [Filter.EventuallyEq.deriv_eq hev, deriv_const, norm_zero]
    norm_num
  · obtain ⟨d, hd, hd'⟩ := exists_hasDerivAt_slantProfile (s - k)
    have hd1 := hd.comp s ((hasDerivAt_id s).sub_const (k : ℝ))
    have hf := ((((hd1.const_sub 1).smul_const (edge L (k - 1))).const_add (edge L k)).add
      (hd1.smul_const (edge L (k + 1))))
    rw [Filter.EventuallyEq.deriv_eq hev]
    refine (le_of_eq (congrArg norm hf.deriv)).trans ?_
    rw [mul_one]
    exact (norm_add_le _ _).trans (by
      rw [norm_smul, norm_smul, h.norm_edge, h.norm_edge, norm_neg, Real.norm_eq_abs]; linarith)

/-- The normal is no longer than three. -/
theorem norm_slantNormal_le (s : ℝ) : ‖slantNormal L s‖ ≤ 3 := by
  obtain ⟨h0, h1⟩ := slantProfile_mem (Int.fract s)
  refine (norm_add₃_le).trans ?_
  rw [norm_smul, norm_smul, h.norm_edge, h.norm_edge, h.norm_edge, Real.norm_of_nonneg h0,
    Real.norm_of_nonneg (sub_nonneg.2 h1)]
  linarith

/-- The diagonal of the cube is normal to no slice. -/
theorem diagonal_ne_smul (s c : ℝ) : (!₂[1, 1, 1] : E) ≠ c • slantNormal L s := fun e => by
  obtain ⟨a, u, hu, -, ha⟩ := h.exists_edge ⌊s⌋
  obtain ⟨b, v, hv, -, hb⟩ := h.exists_edge (⌊s⌋ - 1)
  obtain ⟨d, w, hw, -, hd⟩ := h.exists_edge (⌊s⌋ + 1)
  obtain ⟨h0, h1⟩ := slantProfile_mem (Int.fract s)
  set σ := slantProfile (Int.fract s)
  have hi : ∀ i, 1 = c * slantNormal L s i := fun i => by
    have := congrArg (fun y : E => y i) e
    fin_cases i <;> simpa using this
  have hu' : |(u : ℝ)| = 1 := by exact_mod_cast hu
  have hv' : |(v : ℝ)| = 1 := by exact_mod_cast hv
  have hw' : |(w : ℝ)| = 1 := by exact_mod_cast hw
  have hsum : ∑ i, |slantNormal L s i| ≤ 2 := by
    calc ∑ i, |slantNormal L s i|
        ≤ ∑ i, ((if i = a then (1 : ℝ) else 0) + (1 - σ) * (if i = b then 1 else 0) +
          σ * (if i = d then 1 else 0)) := by
          refine Finset.sum_le_sum fun i _ => ?_
          simp only [slantNormal, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, ha, hb, hd]
          refine (abs_add_three _ _ _).trans (add_le_add_three ?_ ?_ ?_) <;>
            split_ifs <;> simp [abs_mul, hu', hv', hw', abs_of_nonneg h0,
            abs_of_nonneg (sub_nonneg.2 h1), σ]
      _ = 2 := by simp [Finset.sum_add_distrib]; ring
  have h3 : (3 : ℝ) = |c| * ∑ i, |slantNormal L s i| := by
    simp [Finset.mul_sum, ← abs_mul, ← hi]
  have hge : 1 ≤ ⟪slantNormal L s, edge L ⌊s⌋⟫ := by
    have h1' := h.inner_edge_succ_nonneg ⌊s⌋
    have h2' := h.inner_edge_succ_nonneg (⌊s⌋ + 1)
    rw [add_sub_cancel_right] at h2'
    simp only [slantNormal, inner_add_left, real_inner_smul_left, real_inner_self_eq_norm_sq,
      h.norm_edge, real_inner_comm (edge L ⌊s⌋) (edge L (⌊s⌋ + 1))]
    nlinarith
  have hc : |c| * ⟪slantNormal L s, edge L ⌊s⌋⟫ ≤ 1 := by
    have : c * ⟪slantNormal L s, edge L ⌊s⌋⟫ = u := by
      rw [← real_inner_smul_left, ← e]
      simp only [PiLp.inner_apply, ha, RCLike.inner_apply, conj_trivial]
      fin_cases a <;> simp
    calc |c| * ⟪slantNormal L s, edge L ⌊s⌋⟫ = |c * ⟪slantNormal L s, edge L ⌊s⌋⟫| := by
          rw [abs_mul, abs_of_nonneg (zero_le_one.trans hge)]
      _ ≤ 1 := by rw [this, hu']
  nlinarith [mul_le_mul_of_nonneg_left hsum (abs_nonneg c), abs_nonneg c]

end IsLatticePolygon

end Canon

end
