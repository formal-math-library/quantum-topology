/-
A tetrahedron cut into eight by two inner points.
-/
import Canon.Lemmas.Topology.TetrahedralGluing.MoveCuts

/-!
# The eight tetrahedra of an octagon subdivision

In the tetrahedron with corners `a`, `b`, `c`, `d` take a point `n` near the edge `ab` and a point
`m` near the edge `cd`.  The segment `nm` is surrounded by four tetrahedra, and four more join `n`
to the faces at `ab` and `m` to the faces at `cd`.  The eight tetrahedra form a patch with the
ports of the tetrahedron, and assembled with any surroundings both give homeomorphic spaces.

## Main results

* `NormalSurfaces.octagonPatch`: the patch.
* `NormalSurfaces.octagonPoint`, `NormalSurfaces.octagonWeight`: the piecewise affine
  correspondence of the points.
* `NormalSurfaces.nonempty_octagonPatch_space_homeomorph`: the homeomorphism.

This file contains lemmas and auxiliary definitions only.
-/

namespace NormalSurfaces

open Equiv Finset TetrahedralGluing TetrahedralGluing.Patch

/-- The vertex at each corner of the eight tetrahedra: `0` to `3` for the old corners, `4` for the
point near the edge `01` and `5` for the point near the edge `23`. -/
def octagonName : Fin 8 → Fin 4 → Fin 6 :=
  ![![0, 1, 2, 4], ![0, 1, 4, 3], ![0, 5, 2, 3], ![5, 1, 2, 3],
    ![0, 4, 2, 5], ![0, 4, 5, 3], ![4, 1, 2, 5], ![4, 1, 5, 3]]

/-- The face across an inner face of the eight tetrahedra; `none` at the faces of the old
tetrahedron. -/
def octagonNeighbour : Fin 8 → Fin 4 → Option (Fin 8 × Fin 4) :=
  ![![some (6, 3), some (4, 3), some (1, 3), none],
    ![some (7, 2), some (5, 2), none, some (0, 2)],
    ![some (3, 1), none, some (5, 1), some (4, 1)],
    ![none, some (2, 0), some (7, 0), some (6, 0)],
    ![some (6, 1), some (2, 3), some (5, 3), some (0, 1)],
    ![some (7, 1), some (2, 2), some (1, 1), some (4, 2)],
    ![some (3, 3), some (4, 0), some (7, 3), some (0, 0)],
    ![some (3, 2), some (5, 0), some (1, 0), some (6, 2)]]

/-- The tetrahedron at each face of the old one. -/
def octagonPortCell : Fin 4 → Fin 8 :=
  ![3, 2, 1, 0]

/-- The eight tetrahedra, with the four faces of the old tetrahedron as ports. -/
def octagonPatch : Patch (Fin 8) (Fin 4) where
  partner
    | .inl (k, a) => (octagonNeighbour k a).elim (.inr a) .inl
    | .inr i => .inl (octagonPortCell i, i)
  map
    | .inl (k, a) => swap a ((octagonNeighbour k a).elim 3 Prod.snd)
    | .inr i => swap i 3
  partner_partner := by decide +kernel
  partner_ne := by decide +kernel
  map_self := by decide +kernel
  map_partner := by decide +kernel
  isLeft_port _ := rfl

/-- The tetrahedron of the eight at a port. -/
theorem octagonPatch_portFace (i : Fin 4) :
    octagonPatch.portFace i = (octagonPortCell i, i) :=
  Sum.inl_injective (octagonPatch.inl_portFace i)

/-- The coordinates of the six vertices in the old tetrahedron. -/
noncomputable def octagonCoord : Fin 6 → Fin 4 → ℝ :=
  ![![1, 0, 0, 0], ![0, 1, 0, 0], ![0, 0, 1, 0], ![0, 0, 0, 1],
    ![3 / 8, 3 / 8, 1 / 8, 1 / 8], ![1 / 8, 1 / 8, 3 / 8, 3 / 8]]

/-- The affine image in the old tetrahedron of a point of the tetrahedron `k` of the eight. -/
noncomputable def octagonPoint (k : Fin 8) (y : stdSimplex ℝ (Fin 4)) : stdSimplex ℝ (Fin 4) :=
  ⟨fun c => ∑ p, y p * octagonCoord (octagonName k p) c, fun c => Finset.sum_nonneg fun p _ =>
    mul_nonneg (y.2.1 p) (by
      generalize octagonName k p = e
      fin_cases e <;> fin_cases c <;> norm_num [octagonCoord]), by
    rw [Finset.sum_comm]
    have h : ∀ e, ∑ c, octagonCoord e c = 1 := fun e => by
      fin_cases e <;> simp [octagonCoord, Fin.sum_univ_four] <;> norm_num
    simp_rw [← Finset.mul_sum, h, mul_one]
    exact y.2.2⟩

/-- The coordinates of the image of a point. -/
theorem octagonPoint_apply (k : Fin 8) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    octagonPoint k y c = ∑ p, y p * octagonCoord (octagonName k p) c :=
  rfl

/-- The weight of the point near the edge `01`. -/
noncomputable def nearWeight (x : Fin 4 → ℝ) : ℝ :=
  min (8 * min (x 2) (x 3)) (max (3 * min (x 0) (x 1) - min (x 2) (x 3)) 0)

/-- The weight of the point near the edge `23`. -/
noncomputable def farWeight (x : Fin 4 → ℝ) : ℝ :=
  min (8 * min (x 0) (x 1)) (max (3 * min (x 2) (x 3) - min (x 0) (x 1)) 0)

/-- The weights of the six vertices in a point of the old tetrahedron. -/
noncomputable def octagonWeight (x : Fin 4 → ℝ) : Fin 6 → ℝ :=
  ![x 0 - (3 * nearWeight x + farWeight x) / 8, x 1 - (3 * nearWeight x + farWeight x) / 8,
    x 2 - (nearWeight x + 3 * farWeight x) / 8, x 3 - (nearWeight x + 3 * farWeight x) / 8,
    nearWeight x, farWeight x]

/-- The weights of the six vertices in a point of the tetrahedron `k`. -/
noncomputable def namedWeight (k : Fin 8) (y : Fin 4 → ℝ) (e : Fin 6) : ℝ :=
  ∑ p, if octagonName k p = e then y p else 0

/-- The weights give the point. -/
theorem sum_namedWeight_mul (k : Fin 8) (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) :
    ∑ e, namedWeight k y e * octagonCoord e c = octagonPoint k y c := by
  simp only [namedWeight, Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  simp [octagonPoint_apply]

/-- The weight of a vertex of the tetrahedron is its coordinate. -/
theorem namedWeight_name (k : Fin 8) (y : Fin 4 → ℝ) (p : Fin 4) :
    namedWeight k y (octagonName k p) = y p := by
  have inj : ∀ k p q, octagonName k q = octagonName k p → q = p := by decide +kernel
  rw [namedWeight, Finset.sum_eq_single p (fun q _ hq => if_neg fun h => hq (inj k p q h))
    (fun h => absurd (Finset.mem_univ p) h), if_pos rfl]

/-- The weight of a vertex off the tetrahedron is zero. -/
theorem namedWeight_eq_zero {k : Fin 8} (y : Fin 4 → ℝ) {e : Fin 6}
    (h : ∀ p, octagonName k p ≠ e) : namedWeight k y e = 0 :=
  Finset.sum_eq_zero fun p _ => if_neg (h p)

/-- Crossing an inner face at a point of it keeps the weights. -/
theorem namedWeight_neighbour {k j : Fin 8} {a b : Fin 4}
    (h : octagonNeighbour k a = some (j, b)) {y : Fin 4 → ℝ} (hy : y a = 0) :
    namedWeight j (fun q => y (swap a b q)) = namedWeight k y := by
  have key : ∀ k a j b, octagonNeighbour k a = some (j, b) → ∀ p, p ≠ a →
      octagonName j (swap a b p) = octagonName k p := by decide +kernel
  funext e
  unfold namedWeight
  rw [← Equiv.sum_comp (swap a b)]
  refine Finset.sum_congr rfl fun p _ => ?_
  rcases eq_or_ne p a with rfl | hp
  · simp [hy]
  · simp [swap_apply_self, key k a j b h p hp]

/-- Near the edge `01` the point near `23` has no weight. -/
theorem weights_of_near {x : Fin 4 → ℝ} {v : ℝ} (hv : min (x 2) (x 3) = v) (hv0 : 0 ≤ v)
    (h0 : 3 * v ≤ x 0) (h1 : 3 * v ≤ x 1) : nearWeight x = 8 * v ∧ farWeight x = 0 := by
  have hu : 3 * v ≤ min (x 0) (x 1) := le_min h0 h1
  refine ⟨?_, ?_⟩
  · rw [nearWeight, hv]
    exact min_eq_left (le_max_of_le_left (by linarith))
  · rw [farWeight, hv, max_eq_right (by linarith)]
    exact min_eq_right (by linarith)

/-- Near the edge `23` the point near `01` has no weight. -/
theorem weights_of_far {x : Fin 4 → ℝ} {u : ℝ} (hu : min (x 0) (x 1) = u) (hu0 : 0 ≤ u)
    (h2 : 3 * u ≤ x 2) (h3 : 3 * u ≤ x 3) : nearWeight x = 0 ∧ farWeight x = 8 * u := by
  have hv : 3 * u ≤ min (x 2) (x 3) := le_min h2 h3
  refine ⟨?_, ?_⟩
  · rw [nearWeight, hu, max_eq_right (by linarith)]
    exact min_eq_right (by linarith)
  · rw [farWeight, hu]
    exact min_eq_left (le_max_of_le_left (by linarith))

/-- Between the two caps both weights are given by one formula. -/
theorem weights_of_axis {x : Fin 4 → ℝ} {u v : ℝ} (hu : min (x 0) (x 1) = u)
    (hv : min (x 2) (x 3) = v) (h : u ≤ 3 * v) (h' : v ≤ 3 * u) :
    nearWeight x = 3 * u - v ∧ farWeight x = 3 * v - u := by
  refine ⟨?_, ?_⟩
  · rw [nearWeight, hu, hv, max_eq_left (by linarith)]
    exact min_eq_right (by linarith)
  · rw [farWeight, hu, hv, max_eq_left (by linarith)]
    exact min_eq_right (by linarith)

/-- The weights of the image of a point are its weights. -/
theorem octagonWeight_octagonPoint (k : Fin 8) (y : stdSimplex ℝ (Fin 4)) :
    octagonWeight (octagonPoint k y) = namedWeight k y := by
  have h0 : 0 ≤ y 0 := y.2.1 0
  have h1 : 0 ≤ y 1 := y.2.1 1
  have h2 : 0 ≤ y 2 := y.2.1 2
  have h3 : 0 ≤ y 3 := y.2.1 3
  obtain ⟨x, hx⟩ : ∃ x : Fin 4 → ℝ, ∀ c, x c = octagonPoint k y c :=
    ⟨_, fun _ => rfl⟩
  rw [show octagonWeight (octagonPoint k y) = octagonWeight x from
    congrArg octagonWeight (funext fun c => (hx c).symm)]
  have e0 := hx 0
  have e1 := hx 1
  have e2 := hx 2
  have e3 := hx 3
  simp only [octagonPoint_apply, Fin.sum_univ_four] at e0 e1 e2 e3
  clear hx
  fin_cases k <;> simp [octagonName, octagonCoord] at e0 e1 e2 e3
  · obtain ⟨hn, hm⟩ := weights_of_near (x := x) ((min_eq_right (by linarith)) :
      min (x 2) (x 3) = x 3) (by linarith) (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_near (x := x) ((min_eq_left (by linarith)) :
      min (x 2) (x 3) = x 2) (by linarith) (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_far (x := x) ((min_eq_right (by linarith)) :
      min (x 0) (x 1) = x 1) (by linarith) (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_far (x := x) ((min_eq_left (by linarith)) :
      min (x 0) (x 1) = x 0) (by linarith) (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_axis (x := x) (u := x 1) (v := x 3)
      (min_eq_right (by linarith)) (min_eq_right (by linarith))
      (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_axis (x := x) (u := x 1) (v := x 2)
      (min_eq_right (by linarith)) (min_eq_left (by linarith))
      (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_axis (x := x) (u := x 0) (v := x 3)
      (min_eq_left (by linarith)) (min_eq_right (by linarith))
      (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith
  · obtain ⟨hn, hm⟩ := weights_of_axis (x := x) (u := x 0) (v := x 2)
      (min_eq_left (by linarith)) (min_eq_left (by linarith))
      (by linarith) (by linarith)
    funext e
    fin_cases e <;>
      simp [octagonWeight, namedWeight, octagonName, Fin.sum_univ_four, hn, hm, e0, e1, e2, e3] <;>
      linarith

/-- Every point of the old tetrahedron lies in one of the eight. -/
theorem exists_octagonPoint_eq (x : stdSimplex ℝ (Fin 4)) :
    ∃ k y, octagonPoint k y = x := by
  have h0 : 0 ≤ x 0 := x.2.1 0
  have h1 : 0 ≤ x 1 := x.2.1 1
  have h2 : 0 ≤ x 2 := x.2.1 2
  have h3 : 0 ≤ x 3 := x.2.1 3
  have hu0 := le_min h0 h1
  have hv0 := le_min h2 h3
  have hu1 := min_le_left (x 0) (x 1)
  have hu2 := min_le_right (x 0) (x 1)
  have hv1 := min_le_left (x 2) (x 3)
  have hv2 := min_le_right (x 2) (x 3)
  suffices hsupp : (∀ e, 0 ≤ octagonWeight x e) ∧
      ∃ k, ∀ e, (∀ p, octagonName k p ≠ e) → octagonWeight x e = 0 by
    obtain ⟨hnonneg, k, hk⟩ := hsupp
    have hinj : Function.Injective (octagonName k) :=
      (by decide +kernel : ∀ k, Function.Injective (octagonName k)) k
    have hsum : ∀ f : Fin 6 → ℝ,
        ∑ p, octagonWeight x (octagonName k p) * f (octagonName k p) =
          ∑ e, octagonWeight x e * f e := fun f => by
      rw [← Finset.sum_image (f := fun e => octagonWeight x e * f e) fun p _ q _ h => hinj h]
      refine Finset.sum_subset (Finset.subset_univ _) fun e _ he => ?_
      rw [hk e fun p hp => he (Finset.mem_image.2 ⟨p, Finset.mem_univ p, hp⟩), zero_mul]
    have hx1 : x 0 + x 1 + x 2 + x 3 = 1 :=
      (Fin.sum_univ_four (x : Fin 4 → ℝ)).symm.trans x.2.2
    refine ⟨k, ⟨fun p => octagonWeight x (octagonName k p), fun p => hnonneg _, ?_⟩, ?_⟩
    · have h := hsum fun _ => 1
      simp only [mul_one] at h
      rw [h]
      simp [octagonWeight, Fin.sum_univ_six]
      linarith
    · ext c
      refine (hsum fun e => octagonCoord e c).trans ?_
      fin_cases c <;> simp [octagonWeight, octagonCoord, Fin.sum_univ_six] <;> ring
  have off : ∀ k e, (∀ p, octagonName k p ≠ e) ↔ e ∈ (![[3, 5], [2, 5], [1, 4], [0, 4],
      [1, 3], [1, 2], [0, 3], [0, 2]] : Fin 8 → List (Fin 6)) k := by decide +kernel
  simp only [off]
  rcases le_total (3 * min (x 2) (x 3)) (min (x 0) (x 1)) with hv | hv
  · obtain ⟨hn, hm⟩ := weights_of_near (x := x) (v := min (x 2) (x 3)) rfl hv0
      (by linarith) (by linarith)
    refine ⟨fun e => ?_, ?_⟩
    · fin_cases e <;> simp [octagonWeight, hn, hm] <;> linarith
    rcases le_total (x 3) (x 2) with h | h
    · refine ⟨0, ?_⟩
      simp [octagonWeight, hn, hm, min_eq_right h]
    · refine ⟨1, ?_⟩
      simp [octagonWeight, hn, hm, min_eq_left h]
  rcases le_total (3 * min (x 0) (x 1)) (min (x 2) (x 3)) with hu | hu
  · obtain ⟨hn, hm⟩ := weights_of_far (x := x) (u := min (x 0) (x 1)) rfl hu0
      (by linarith) (by linarith)
    refine ⟨fun e => ?_, ?_⟩
    · fin_cases e <;> simp [octagonWeight, hn, hm] <;> linarith
    rcases le_total (x 0) (x 1) with h | h
    · refine ⟨3, ?_⟩
      simp [octagonWeight, hn, hm, min_eq_left h]
    · refine ⟨2, ?_⟩
      simp [octagonWeight, hn, hm, min_eq_right h]
  obtain ⟨hn, hm⟩ := weights_of_axis (x := x) (u := min (x 0) (x 1)) (v := min (x 2) (x 3)) rfl rfl
    hv hu
  refine ⟨fun e => ?_, ?_⟩
  · fin_cases e <;> simp only [octagonWeight, hn, hm, Fin.reduceFinMk, Matrix.cons_val] <;> linarith
  rcases le_total (x 0) (x 1) with h | h <;> rcases le_total (x 2) (x 3) with h' | h'
  · refine ⟨7, ?_⟩
    simp [octagonWeight, hn, hm, min_eq_left h, min_eq_left h']
    constructor <;> ring
  · refine ⟨6, ?_⟩
    simp [octagonWeight, hn, hm, min_eq_left h, min_eq_right h']
    constructor <;> ring
  · refine ⟨5, ?_⟩
    simp [octagonWeight, hn, hm, min_eq_right h, min_eq_left h']
    constructor <;> ring
  · refine ⟨4, ?_⟩
    simp [octagonWeight, hn, hm, min_eq_right h, min_eq_right h']
    constructor <;> ring

variable {τ : Type} (C : Context τ (Fin 4))

/-- The number of vertices of the tetrahedron `k` that are vertices of the tetrahedron `k'`. -/
def sharedCount (k k' : Fin 8) : ℕ :=
  #{p | ∃ q, octagonName k' q = octagonName k p}

/-- Two points of the eight tetrahedra with the same weights are one point of the assembled
gluing. -/
theorem mk_eq_mk_of_namedWeight_eq :
    ∀ (m : ℕ) (k k' : Fin 8), 4 ≤ sharedCount k k' + m → ∀ y y' : stdSimplex ℝ (Fin 4),
      namedWeight k y = namedWeight k' y' →
        (Quot.mk _ ⟨.inr k, y⟩ : (octagonPatch.assemble C).space) = Quot.mk _ ⟨.inr k', y'⟩ := by
  intro m
  induction m with
  | zero =>
    intro k k' hm y y' h
    obtain rfl : k = k' := by
      have key : ∀ k k', k ≠ k' → sharedCount k k' < 4 := by decide +kernel
      by_contra hne
      have := key k k' hne
      omega
    have hy : y = y' := by
      ext p
      rw [← namedWeight_name k y p, ← namedWeight_name k y' p, h]
    rw [hy]
  | succ m ih =>
    intro k k' hm y y' h
    rcases eq_or_ne k k' with rfl | hne
    · have hy : y = y' := by
        ext p
        rw [← namedWeight_name k y p, ← namedWeight_name k y' p, h]
      rw [hy]
    have key : ∀ k k', k ≠ k' → ∃ a j b, octagonNeighbour k a = some (j, b) ∧
        (∀ q, octagonName k' q ≠ octagonName k a) ∧
          sharedCount k k' < sharedCount j k' := by decide +kernel
    obtain ⟨a, j, b, hn, hoff, hlt⟩ := key k k' hne
    have hy : y a = 0 := by
      rw [← namedWeight_name k y a, h, namedWeight_eq_zero y' hoff]
    have hp : octagonPatch.partner (.inl (k, a)) = .inl (j, b) := by simp [octagonPatch, hn]
    obtain ⟨h1, h2⟩ := octagonPatch.assemble_inner C hp
    rw [mk_eq_mk_partner (octagonPatch.assemble C) (.inr k, a) y hy, h1, h2]
    refine ih j k' (by omega) _ y' (Eq.trans ?_ h)
    rw [← namedWeight_neighbour hn hy]
    simp [octagonPatch, hn]
    rfl

/-- The map to the tetrahedron, before passing to the quotient. -/
noncomputable def fromOctagon :
    (Σ _ : τ ⊕ Fin 8, stdSimplex ℝ (Fin 4)) → (tetrahedron.assemble C).space
  | ⟨.inl t, y⟩ => Quot.mk _ ⟨.inl t, y⟩
  | ⟨.inr k, y⟩ => Quot.mk _ ⟨.inr 0, octagonPoint k y⟩

/-- The map to the eight tetrahedra, before passing to the quotient. -/
noncomputable def toOctagon :
    (Σ _ : τ ⊕ Fin 1, stdSimplex ℝ (Fin 4)) → (octagonPatch.assemble C).space
  | ⟨.inl t, x⟩ => Quot.mk _ ⟨.inl t, x⟩
  | ⟨.inr _, x⟩ => Quot.mk _ ⟨.inr (exists_octagonPoint_eq x).choose,
      (exists_octagonPoint_eq x).choose_spec.choose⟩

/-- The image in the eight tetrahedra does not depend on the preimage that is chosen. -/
theorem toOctagon_octagonPoint (s : Fin 1) (k : Fin 8) (y : stdSimplex ℝ (Fin 4)) :
    toOctagon C ⟨.inr s, octagonPoint k y⟩ = Quot.mk _ ⟨.inr k, y⟩ := by
  refine mk_eq_mk_of_namedWeight_eq C 4 _ k (by omega) _ y ?_
  rw [← octagonWeight_octagonPoint,
    (exists_octagonPoint_eq (octagonPoint k y)).choose_spec.choose_spec,
    octagonWeight_octagonPoint]

/-- A point of an old face has the same coordinates in the tetrahedron at that face. -/
theorem octagonPoint_portCell {i : Fin 4} {x : stdSimplex ℝ (Fin 4)} (hx : x i = 0) :
    octagonPoint (octagonPortCell i) x = x := by
  ext c
  rw [octagonPoint_apply, Fin.sum_univ_four]
  fin_cases i <;> fin_cases c <;>
    simp [octagonPortCell, octagonName, octagonCoord] <;> simp at hx <;> simp [hx]

/-- The eight tetrahedra and the tetrahedron give, with any surroundings, homeomorphic spaces. -/
theorem nonempty_octagonPatch_space_homeomorph [Finite τ] :
    Nonempty ((octagonPatch.assemble C).space ≃ₜ (tetrahedron.assemble C).space) := by
  have hone : ∀ b : Fin 4, tetrahedron.portFace b = (0, b) := by decide +kernel
  have hmap : ∀ b : Fin 4, octagonPatch.map (.inr b) = swap b 3 ∧
      tetrahedron.map (.inr b) = swap b 3 := fun b => ⟨rfl, rfl⟩
  have hf : ∀ p q, (octagonPatch.assemble C).Glued p q → fromOctagon C p = fromOctagon C q := by
    intro p q h
    refine apply_eq_of_ports C (fromOctagon C) ?_ (fun i g hi x hx => ?_) h
    · rintro (f | b) x hx
      · rfl
      have hb : x (swap b 3 b) = 0 := by rw [swap_apply_left]; exact hx
      simp only [embed, octagonPatch_portFace, hone, (hmap b).1, (hmap b).2, fromOctagon]
      refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) (octagonPoint_portCell ?_)
      simpa using hb
    · obtain ⟨k, a⟩ := i
      obtain ⟨j, b⟩ := g
      have hn : octagonNeighbour k a = some (j, b) := by
        cases h : octagonNeighbour k a with
        | none => simp [octagonPatch, h] at hi
        | some g => simpa [octagonPatch, h] using hi
      refine congrArg (fun y => Quot.mk _ (Sigma.mk _ y)) ?_
      ext c
      rw [← sum_namedWeight_mul, ← sum_namedWeight_mul, ← namedWeight_neighbour hn hx]
      simp [octagonPatch, hn]
      rfl
  have hg : ∀ p q, (tetrahedron.assemble C).Glued p q → toOctagon C p = toOctagon C q := by
    intro p q h
    refine apply_eq_of_ports C (toOctagon C) ?_ (fun i g hi => ?_) h
    · rintro (f | b) x hx
      · rfl
      have hb : x (swap b 3 b) = 0 := by rw [swap_apply_left]; exact hx
      simp only [embed, octagonPatch_portFace, hone, (hmap b).1, (hmap b).2]
      have hz : relabelPoint (swap b 3)⁻¹ x b = 0 := by simpa using hb
      conv_lhs => rw [← octagonPoint_portCell hz]
      rw [toOctagon_octagonPoint]
    · exact absurd hi (by
        have : ∀ i g, tetrahedron.partner (.inl i) ≠ .inl g := fun _ _ => Sum.inr_ne_inl
        exact this i g)
  let f : (octagonPatch.assemble C).space → (tetrahedron.assemble C).space :=
    Quot.lift (fromOctagon C) hf
  let g : (tetrahedron.assemble C).space → (octagonPatch.assemble C).space :=
    Quot.lift (toOctagon C) hg
  have hgf : ∀ z, g (f z) = z := by
    refine Quot.ind ?_
    rintro ⟨t | k, y⟩
    · rfl
    exact toOctagon_octagonPoint C 0 k y
  have hfg : ∀ z, f (g z) = z := by
    refine Quot.ind ?_
    rintro ⟨t | s, x⟩
    · rfl
    obtain ⟨k, y, rfl⟩ := exists_octagonPoint_eq x
    show f (toOctagon C ⟨.inr s, octagonPoint k y⟩) = _
    rw [toOctagon_octagonPoint, Subsingleton.elim s 0]
    rfl
  have hfc : Continuous f := by
    refine continuous_quot_lift _ (continuous_sigma ?_)
    rintro (t | k)
    · exact continuous_quot_mk.comp
        (continuous_sigmaMk (σ := fun _ : τ ⊕ Fin 1 => stdSimplex ℝ (Fin 4)) (i := .inl t))
    · refine continuous_quot_mk.comp ((continuous_sigmaMk
        (σ := fun _ : τ ⊕ Fin 1 => stdSimplex ℝ (Fin 4)) (i := .inr 0)).comp ?_)
      exact (continuous_pi fun c => continuous_finsetSum _ fun p _ =>
        ((continuous_apply p).comp continuous_subtype_val).mul continuous_const :
        Continuous fun (y : stdSimplex ℝ (Fin 4)) (c : Fin 4) =>
          ∑ p, (y : Fin 4 → ℝ) p * octagonCoord (octagonName k p) c).subtype_mk _
  have := (octagonPatch.assemble C).compactSpace_space
  have := (tetrahedron.assemble C).t2Space_space
  exact ⟨hfc.homeoOfEquivCompactToT2 (f := ⟨f, g, hgf, hfg⟩)⟩

end NormalSurfaces
