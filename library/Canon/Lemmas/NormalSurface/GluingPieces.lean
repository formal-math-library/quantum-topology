/-
Edges, vertices and connectedness of the pieces of almost normal surfaces in one tetrahedron.
-/
import Canon.NormalSurface.Gluing
import Mathlib.Analysis.Convex.Topology
import Mathlib.Tactic

/-!
# Pieces in one tetrahedron

A face-preserving homeomorphism fixes the vertices and carries each edge onto itself, so the
points in which a piece meets an edge are counted on its model: a normal disc meets an edge in one
point exactly when it separates the ends, an octagon in two points or one, a tubed piece twice on
the edge of its tube.  The model of the octagon is connected.
-/

open Set

namespace NormalSurface

variable {φ : stdSimplex ℝ (Fin 4) ≃ₜ stdSimplex ℝ (Fin 4)} {c : Fin 4 → ℝ}

/-- The closed edge with the ends `a` and `b`. -/
def edgeOf (a b : Fin 4) : Set (stdSimplex ℝ (Fin 4)) :=
  {x | ∀ i, i ≠ a → i ≠ b → (x : Fin 4 → ℝ) i = 0}

/-- The corner `a` of the tetrahedron. -/
noncomputable def cornerPoint (a : Fin 4) : stdSimplex ℝ (Fin 4) :=
  ⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩

/-- A face-preserving map keeps each edge. -/
theorem IsFacePreserving.mem_edgeOf_iff (h : IsFacePreserving φ) (a b : Fin 4)
    (x : stdSimplex ℝ (Fin 4)) : φ x ∈ edgeOf a b ↔ x ∈ edgeOf a b := by
  simp only [edgeOf, mem_ofPred_eq, h x]

/-- The identity preserves the faces. -/
theorem isFacePreserving_refl : IsFacePreserving (Homeomorph.refl _) := fun _ _ => Iff.rfl

/-- The coordinates of a corner. -/
theorem cornerPoint_apply (a i : Fin 4) :
    (cornerPoint a : Fin 4 → ℝ) i = (Pi.single a 1 : Fin 4 → ℝ) i := rfl

/-- A corner is the point with one coordinate that may be nonzero. -/
theorem eq_cornerPoint_iff (a : Fin 4) (x : stdSimplex ℝ (Fin 4)) :
    x = cornerPoint a ↔ ∀ i, i ≠ a → (x : Fin 4 → ℝ) i = 0 := by
  constructor
  · rintro rfl i hi
    rw [cornerPoint_apply, Pi.single_eq_of_ne hi]
  · intro h
    apply Subtype.ext
    funext i
    change (x : Fin 4 → ℝ) i = (cornerPoint a : Fin 4 → ℝ) i
    rw [cornerPoint_apply]
    by_cases hi : i = a
    · subst hi
      have hs : ∑ j, (x : Fin 4 → ℝ) j = 1 := x.2.2
      rw [Fintype.sum_eq_single i h] at hs
      rw [Pi.single_eq_same, hs]
    · rw [Pi.single_eq_of_ne hi, h i hi]

/-- A face-preserving map fixes the corners. -/
theorem IsFacePreserving.apply_cornerPoint (h : IsFacePreserving φ) (a : Fin 4) :
    φ (cornerPoint a) = cornerPoint a := by
  rw [eq_cornerPoint_iff]
  intro i hi
  rw [h, cornerPoint_apply, Pi.single_eq_of_ne hi]

/-- A corner lies in the image of a set exactly when it lies in the set. -/
theorem IsFacePreserving.cornerPoint_mem_image (h : IsFacePreserving φ)
    {Z : Set (stdSimplex ℝ (Fin 4))} (a : Fin 4) :
    cornerPoint a ∈ φ '' Z ↔ cornerPoint a ∈ Z := by
  conv_lhs => rw [← h.apply_cornerPoint a, φ.injective.mem_set_image]

/-- The image of a set meets an edge in the image of its trace there. -/
theorem IsFacePreserving.image_inter_edgeOf (h : IsFacePreserving φ)
    (Z : Set (stdSimplex ℝ (Fin 4))) (a b : Fin 4) :
    φ '' Z ∩ edgeOf a b = φ '' (Z ∩ edgeOf a b) := by
  ext y
  constructor
  · rintro ⟨⟨x, hx, rfl⟩, hy⟩
    exact ⟨x, ⟨hx, (h.mem_edgeOf_iff a b x).1 hy⟩, rfl⟩
  · rintro ⟨x, ⟨hx, hx'⟩, rfl⟩
    exact ⟨⟨x, hx, rfl⟩, (h.mem_edgeOf_iff a b x).2 hx'⟩

/-- An affine function takes its given value at a corner. -/
theorem affineValue_cornerPoint (c : Fin 4 → ℝ) (a : Fin 4) :
    affineValue c (cornerPoint a) = c a := by
  simp [affineValue, cornerPoint_apply, Pi.single_apply]

/-- The point of the edge `a b` with the coordinate `s` at `a`. -/
noncomputable def edgePoint (a b : Fin 4) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    stdSimplex ℝ (Fin 4) :=
  ⟨fun i => s * (Pi.single a 1 : Fin 4 → ℝ) i + (1 - s) * (Pi.single b 1 : Fin 4 → ℝ) i,
    convex_stdSimplex ℝ (Fin 4) (single_mem_stdSimplex ℝ a) (single_mem_stdSimplex ℝ b) h₀
      (by linarith) (by ring)⟩

/-- The coordinates of a point of an edge. -/
theorem edgePoint_apply (a b : Fin 4) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) (i : Fin 4) :
    (edgePoint a b s h₀ h₁ : Fin 4 → ℝ) i =
      s * (Pi.single a 1 : Fin 4 → ℝ) i + (1 - s) * (Pi.single b 1 : Fin 4 → ℝ) i := rfl

/-- The coordinate at the first end. -/
theorem edgePoint_apply_left {a b : Fin 4} (hab : a ≠ b) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (edgePoint a b s h₀ h₁ : Fin 4 → ℝ) a = s := by
  simp [edgePoint_apply, hab]

/-- The coordinate at the second end. -/
theorem edgePoint_apply_right {a b : Fin 4} (hab : a ≠ b) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    (edgePoint a b s h₀ h₁ : Fin 4 → ℝ) b = 1 - s := by
  simp [edgePoint_apply, hab.symm]

/-- A point of an edge lies on it. -/
theorem edgePoint_mem (a b : Fin 4) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    edgePoint a b s h₀ h₁ ∈ edgeOf a b := fun i hia hib => by
  simp [edgePoint_apply, Pi.single_eq_of_ne hia, Pi.single_eq_of_ne hib]

/-- An affine function interpolates along an edge. -/
theorem affineValue_edgePoint (c : Fin 4 → ℝ) (a b : Fin 4) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    affineValue c (edgePoint a b s h₀ h₁) = s * c a + (1 - s) * c b := by
  simp only [affineValue, edgePoint_apply, mul_add, Finset.sum_add_distrib]
  simp [Pi.single_apply, mul_comm]

/-- Coordinates are not negative. -/
theorem coord_nonneg (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) : 0 ≤ (x : Fin 4 → ℝ) i := x.2.1 i

/-- Coordinates add up to one. -/
theorem coord_sum (x : stdSimplex ℝ (Fin 4)) : ∑ i, (x : Fin 4 → ℝ) i = 1 := x.2.2

/-- Coordinates are at most one. -/
theorem coord_le_one (x : stdSimplex ℝ (Fin 4)) (i : Fin 4) : (x : Fin 4 → ℝ) i ≤ 1 :=
  (Finset.single_le_sum (fun j _ => coord_nonneg x j) (Finset.mem_univ i)).trans_eq (coord_sum x)

/-- Every point of an edge is given by its coordinate at the first end. -/
theorem eq_edgePoint_of_mem {a b : Fin 4} (hab : a ≠ b) {x : stdSimplex ℝ (Fin 4)}
    (hx : x ∈ edgeOf a b) :
    x = edgePoint a b ((x : Fin 4 → ℝ) a) (coord_nonneg x a) (coord_le_one x a) := by
  apply Subtype.ext
  funext i
  change (x : Fin 4 → ℝ) i = (edgePoint a b ((x : Fin 4 → ℝ) a) _ _ : Fin 4 → ℝ) i
  have hs : (x : Fin 4 → ℝ) a + (x : Fin 4 → ℝ) b = 1 := by
    rw [← coord_sum x, ← Finset.sum_pair (f := fun j => (x : Fin 4 → ℝ) j) hab]
    refine Finset.sum_subset (Finset.subset_univ _) fun j _ hj => ?_
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hj
    exact hx j hj.1 hj.2
  by_cases hia : i = a
  · subst hia; rw [edgePoint_apply_left hab]
  by_cases hib : i = b
  · subst hib; rw [edgePoint_apply_right hab]; linarith
  rw [hx i hia hib]
  exact (edgePoint_mem a b _ _ _ i hia hib).symm

/-- An affine function with nonzero values at the vertices vanishes at most once on an edge. -/
theorem zero_inter_edgeOf_subsingleton (hc : ∀ i, c i ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    ({x | affineValue c x = 0} ∩ edgeOf a b).Subsingleton := by
  rintro x ⟨hx, hxe⟩ y ⟨hy, hye⟩
  rw [mem_ofPred_eq] at hx hy
  rw [eq_edgePoint_of_mem hab hxe, affineValue_edgePoint] at hx
  rw [eq_edgePoint_of_mem hab hye, affineValue_edgePoint] at hy
  have hne : c a - c b ≠ 0 := fun h => hc a <| by
    have : c a = c b := by linarith
    rw [this] at hx ⊢
    linarith
  have : (x : Fin 4 → ℝ) a = (y : Fin 4 → ℝ) a := by
    have h := mul_right_cancel₀ hne
      (show (x : Fin 4 → ℝ) a * (c a - c b) = (y : Fin 4 → ℝ) a * (c a - c b) by linarith)
    exact h
  rw [eq_edgePoint_of_mem hab hxe, eq_edgePoint_of_mem hab hye]
  simp only [this]

/-- An affine function with nonzero values at the vertices vanishes on an edge exactly when the
values at its ends have opposite signs. -/
theorem zero_inter_edgeOf_nonempty_iff (hc : ∀ i, c i ≠ 0) {a b : Fin 4} (hab : a ≠ b) :
    ({x | affineValue c x = 0} ∩ edgeOf a b).Nonempty ↔ c a * c b < 0 := by
  constructor
  · rintro ⟨x, hx, hxe⟩
    rw [mem_ofPred_eq, eq_edgePoint_of_mem hab hxe, affineValue_edgePoint] at hx
    set s := (x : Fin 4 → ℝ) a with hs
    have h1 : s ≤ 1 := coord_le_one x a
    have h0 : 0 ≤ s := coord_nonneg x a
    rcases lt_trichotomy (c a * c b) 0 with h | h | h
    · exact h
    · exact absurd h (mul_ne_zero (hc a) (hc b))
    · exfalso
      rcases h1.eq_or_lt with e | e
      · rw [e] at hx; exact hc a (by linarith)
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · nlinarith [mul_pos (sub_pos.2 e) hb, mul_nonneg h0 ha.le]
      · nlinarith [mul_neg_of_pos_of_neg (sub_pos.2 e) hb, mul_nonpos_of_nonneg_of_nonpos h0 ha.le]
  · intro h
    have hne : c b - c a ≠ 0 := fun e => by
      rw [sub_eq_zero.1 e] at h
      nlinarith [mul_self_nonneg (c a)]
    refine ⟨edgePoint a b (c b / (c b - c a)) ?_ ?_, ?_, edgePoint_mem a b _ _ _⟩
    · rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · exact div_nonneg_of_nonpos hb.le (by linarith)
      · exact div_nonneg hb.le (by linarith)
    · rcases mul_neg_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [div_le_one_of_neg (by linarith)]; linarith
      · rw [div_le_one (by linarith)]; linarith
    · rw [mem_ofPred_eq, affineValue_edgePoint]
      field_simp
      ring

/-- A normal disc misses the vertices. -/
theorem IsNormalDisc.cornerPoint_notMem {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D)
    (a : Fin 4) : cornerPoint a ∉ D := by
  obtain ⟨φ, c, hφ, hc, -, -, rfl⟩ := h
  rw [hφ.cornerPoint_mem_image, mem_ofPred_eq, affineValue_cornerPoint]
  exact hc a

/-- A normal disc meets every edge at most once. -/
theorem IsNormalDisc.inter_edgeOf_subsingleton {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsNormalDisc D) {a b : Fin 4} (hab : a ≠ b) : (D ∩ edgeOf a b).Subsingleton := by
  obtain ⟨φ, c, hφ, hc, -, -, rfl⟩ := h
  rw [hφ.image_inter_edgeOf]
  exact (zero_inter_edgeOf_subsingleton hc hab).image φ

/-- A disc separating a proper set of vertices from the others is a normal disc. -/
theorem IsDiscSeparating.isNormalDisc {P : Finset (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsDiscSeparating P D) (hP : P.Nonempty) (hP' : P ≠ Finset.univ) : IsNormalDisc D := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  obtain ⟨i, hi⟩ := hP
  obtain ⟨j, hj⟩ : ∃ j, j ∉ P := by simpa [Finset.eq_univ_iff_forall] using hP'
  exact ⟨φ, c, hφ, fun k => if hk : k ∈ P then (hneg k hk).ne else (hpos k hk).ne',
    ⟨i, hneg i hi⟩, ⟨j, hpos j hj⟩, rfl⟩

/-- A disc separating `P` meets an edge exactly when it separates its ends. -/
theorem IsDiscSeparating.inter_edgeOf_nonempty_iff {P : Finset (Fin 4)}
    {D : Set (stdSimplex ℝ (Fin 4))} (h : IsDiscSeparating P D) {a b : Fin 4} (hab : a ≠ b) :
    (D ∩ edgeOf a b).Nonempty ↔ (a ∈ P ↔ b ∉ P) := by
  obtain ⟨φ, c, hφ, hneg, hpos, rfl⟩ := h
  have hc : ∀ k, c k ≠ 0 := fun k => if hk : k ∈ P then (hneg k hk).ne else (hpos k hk).ne'
  rw [hφ.image_inter_edgeOf, image_nonempty, zero_inter_edgeOf_nonempty_iff hc hab]
  by_cases ha : a ∈ P <;> by_cases hb : b ∈ P <;> simp only [ha, hb, not_true, not_false_iff,
    iff_true, iff_false]
  · exact fun h' => by nlinarith [hneg a ha, hneg b hb]
  · exact mul_neg_of_neg_of_pos (hneg a ha) (hpos b hb)
  · exact mul_neg_of_pos_of_neg (hpos a ha) (hneg b hb)
  · exact fun h' => by nlinarith [hpos a ha, hpos b hb]

/-- A normal disc is nonempty. -/
theorem IsNormalDisc.nonempty {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    D.Nonempty := by
  obtain ⟨φ, c, hφ, hc, ⟨i, hi⟩, ⟨j, hj⟩, rfl⟩ := h
  have hij : i ≠ j := fun e => by subst e; linarith
  exact (((zero_inter_edgeOf_nonempty_iff hc hij).2 (mul_neg_of_neg_of_pos hi hj)).mono
    inter_subset_left).image φ

/-- Affine functions are continuous. -/
theorem continuous_affineValue (c : Fin 4 → ℝ) : Continuous (affineValue c) := by
  exact continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).comp continuous_subtype_val)

/-- A normal disc is closed. -/
theorem IsNormalDisc.isClosed {D : Set (stdSimplex ℝ (Fin 4))} (h : IsNormalDisc D) :
    IsClosed D := by
  obtain ⟨φ, c, -, -, -, -, rfl⟩ := h
  exact φ.isClosedMap _ (isClosed_eq (continuous_affineValue c) continuous_const)

/-- The saddle on its first doubled edge. -/
theorem octagonValue_edgePoint_twice (π : Equiv.Perm (Fin 4)) (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1) :
    octagonValue π (edgePoint (π 0) (π 1) s h₀ h₁) = 5 * s ^ 2 - 5 * s + 1 := by
  simp only [octagonValue, edgePoint_apply]
  simp [π.injective.eq_iff]
  ring

/-- The saddle on its second doubled edge. -/
theorem octagonValue_edgePoint_twice' (π : Equiv.Perm (Fin 4)) (s : ℝ) (h₀ : 0 ≤ s)
    (h₁ : s ≤ 1) :
    octagonValue π (edgePoint (π 2) (π 3) s h₀ h₁) = -(5 * s ^ 2 - 5 * s + 1) := by
  simp only [octagonValue, edgePoint_apply]
  simp [π.injective.eq_iff]
  ring

/-- An octagon misses the vertices. -/
theorem IsOctagon.cornerPoint_notMem {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D)
    (a : Fin 4) : cornerPoint a ∉ D := by
  obtain ⟨π, φ, hφ, rfl⟩ := h
  rw [hφ.cornerPoint_mem_image]
  obtain ⟨k, rfl⟩ := π.surjective a
  intro h0
  simp only [mem_ofPred_eq, octagonValue, cornerPoint_apply] at h0
  fin_cases k <;> simp [π.injective.eq_iff] at h0

/-- An octagon meets two opposite edges twice each. -/
theorem IsOctagonOfType.two_le_edge {π : Equiv.Perm (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsOctagonOfType π D) :
    ¬ (D ∩ edgeOf (π 0) (π 1)).Subsingleton ∧ ¬ (D ∩ edgeOf (π 2) (π 3)).Subsingleton := by
  obtain ⟨φ, hφ, rfl⟩ := h
  obtain ⟨s, hs, hs0, hs1⟩ : ∃ s : ℝ, 5 * s ^ 2 - 5 * s + 1 = 0 ∧ 0 ≤ s ∧ s < 1 / 2 := by
    refine ⟨(5 - Real.sqrt 5) / 10, ?_, ?_, ?_⟩
    · have := Real.sq_sqrt (show (0 : ℝ) ≤ 5 by norm_num)
      nlinarith
    · have : Real.sqrt 5 ≤ 3 := Real.sqrt_le_iff.2 ⟨by norm_num, by norm_num⟩
      linarith
    · have : 0 < Real.sqrt 5 := by positivity
      linarith
  have hs' : 5 * (1 - s) ^ 2 - 5 * (1 - s) + 1 = 0 := by linarith [hs]
  constructor
  · have hne : π 0 ≠ π 1 := π.injective.ne (by decide)
    intro hsub
    rw [hφ.image_inter_edgeOf] at hsub
    have := hsub ⟨edgePoint (π 0) (π 1) s hs0 (by linarith),
        ⟨by rw [mem_ofPred_eq, octagonValue_edgePoint_twice]; exact hs, edgePoint_mem _ _ _ _ _⟩,
          rfl⟩
      ⟨edgePoint (π 0) (π 1) (1 - s) (by linarith) (by linarith),
        ⟨by rw [mem_ofPred_eq, octagonValue_edgePoint_twice]; exact hs', edgePoint_mem _ _ _ _ _⟩,
          rfl⟩
    have := congrArg (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) (π 0)) (φ.injective this)
    simp only [edgePoint_apply_left hne] at this
    linarith
  · have hne : π 2 ≠ π 3 := π.injective.ne (by decide)
    intro hsub
    rw [hφ.image_inter_edgeOf] at hsub
    have := hsub ⟨edgePoint (π 2) (π 3) s hs0 (by linarith),
        ⟨by rw [mem_ofPred_eq, octagonValue_edgePoint_twice']; linarith, edgePoint_mem _ _ _ _ _⟩,
          rfl⟩
      ⟨edgePoint (π 2) (π 3) (1 - s) (by linarith) (by linarith),
        ⟨by rw [mem_ofPred_eq, octagonValue_edgePoint_twice']; linarith, edgePoint_mem _ _ _ _ _⟩,
          rfl⟩
    have := congrArg (fun x : stdSimplex ℝ (Fin 4) => (x : Fin 4 → ℝ) (π 2)) (φ.injective this)
    simp only [edgePoint_apply_left hne] at this
    linarith

/-- An octagon meets each of the other four edges exactly once. -/
theorem IsOctagonOfType.once_edge {π : Equiv.Perm (Fin 4)} {D : Set (stdSimplex ℝ (Fin 4))}
    (h : IsOctagonOfType π D) {i j : Fin 4} (hi : i = 0 ∨ i = 1) (hj : j = 2 ∨ j = 3) :
    ∃! x, x ∈ D ∩ edgeOf (π i) (π j) := by
  obtain ⟨φ, hφ, rfl⟩ := h
  have hij : π i ≠ π j := π.injective.ne (by
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;> decide)
  have hval : ∀ (s : ℝ) (h₀ : 0 ≤ s) (h₁ : s ≤ 1),
      octagonValue π (edgePoint (π i) (π j) s h₀ h₁) = 2 * s - 1 := by
    intro s h₀ h₁
    simp only [octagonValue, edgePoint_apply]
    rcases hi with rfl | rfl <;> rcases hj with rfl | rfl <;>
      simp [π.injective.eq_iff] <;> ring
  refine ⟨φ (edgePoint (π i) (π j) (1 / 2) (by norm_num) (by norm_num)), ?_, ?_⟩
  · rw [hφ.image_inter_edgeOf]
    exact ⟨_, ⟨by rw [mem_ofPred_eq, hval]; norm_num, edgePoint_mem _ _ _ _ _⟩, rfl⟩
  · rw [hφ.image_inter_edgeOf]
    rintro _ ⟨x, ⟨hx, hxe⟩, rfl⟩
    rw [mem_ofPred_eq, eq_edgePoint_of_mem hij hxe, hval] at hx
    rw [eq_edgePoint_of_mem hij hxe]
    congr 2
    linarith

/-- An octagon meets every edge. -/
theorem IsOctagon.inter_edgeOf_nonempty {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D)
    {a b : Fin 4} (hab : a ≠ b) : (D ∩ edgeOf a b).Nonempty := by
  obtain ⟨π, hπ⟩ := h
  obtain ⟨i, rfl⟩ := π.surjective a
  obtain ⟨j, rfl⟩ := π.surjective b
  have hcomm : edgeOf (π i) (π j) = edgeOf (π j) (π i) := by
    ext x; exact forall_congr' fun k => forall_comm
  have key : ∀ S : Set (stdSimplex ℝ (Fin 4)), ¬ S.Subsingleton → S.Nonempty := fun S hS => by
    rcases S.eq_empty_or_nonempty with e | e
    · exact absurd (e ▸ subsingleton_empty) hS
    · exact e
  obtain ⟨h01, h23⟩ := hπ.two_le_edge
  have hcomm' : ∀ k l, edgeOf (π k) (π l) = edgeOf (π l) (π k) := fun k l => by
    ext x; exact forall_congr' fun k => forall_comm
  fin_cases i <;> fin_cases j <;> first
    | exact absurd rfl hab
    | exact key _ h01
    | exact key _ h23
    | (rw [hcomm]; exact key _ h01)
    | (rw [hcomm]; exact key _ h23)
    | exact (hπ.once_edge (by decide) (by decide)).exists
    | (rw [hcomm]; exact (hπ.once_edge (by decide) (by decide)).exists)

/-- The inequality that keeps the rays of the model octagon in the tetrahedron. -/
theorem octagon_bound {a b t : ℝ} (ha : 0 ≤ a) (ht₀ : 0 ≤ t) (ht₁ : t ≤ 1)
    (hg : 0 ≤ 1 / 2 - a + 5 / 2 * (a ^ 2 - b ^ 2))
    (hh : 0 ≤ 1 / 2 - b - 5 / 2 * (a ^ 2 - b ^ 2)) (hb : 0 ≤ b) :
    0 ≤ 1 / 2 - t * a + 5 / 2 * t ^ 2 * (a ^ 2 - b ^ 2) := by
  have ha1 : a ≤ 1 := by linarith
  by_cases hd : a ^ 2 ≤ 5 * (a ^ 2 - b ^ 2)
  · nlinarith [sq_nonneg (t * a - 1), mul_nonneg (sq_nonneg t) (sub_nonneg.2 hd)]
  · have h5 : 5 * (a ^ 2 - b ^ 2) ≤ a := by nlinarith
    nlinarith [mul_nonneg (mul_nonneg (sub_nonneg.2 ht₁) ht₀) (sub_nonneg.2 h5),
      mul_nonneg (sub_nonneg.2 ht₁) (sub_nonneg.2 h5),
      mul_nonneg (mul_nonneg (sub_nonneg.2 ht₁) (sub_nonneg.2 ht₁)) ha]

/-- The model octagon is connected: it is a disc, star-shaped about its centre in the coordinates
that present it as a graph. -/
theorem isPreconnected_octagonValue_zero (π : Equiv.Perm (Fin 4)) :
    IsPreconnected {x : stdSimplex ℝ (Fin 4) | octagonValue π x = 0} := by
  have hsum : ∀ x : stdSimplex ℝ (Fin 4), (x : Fin 4 → ℝ) (π 0) + (x : Fin 4 → ℝ) (π 1) +
      (x : Fin 4 → ℝ) (π 2) + (x : Fin 4 → ℝ) (π 3) = 1 := fun x => by
    rw [← coord_sum x, ← Equiv.sum_comp π, Fin.sum_univ_four]
  set centre : stdSimplex ℝ (Fin 4) :=
    ⟨fun _ => 1 / 4, fun _ => by norm_num, by simp⟩ with hcentre
  refine isPreconnected_of_forall centre fun x hx => ?_
  set v := (x : Fin 4 → ℝ) (π 0) - (x : Fin 4 → ℝ) (π 1) with hv
  set w := (x : Fin 4 → ℝ) (π 2) - (x : Fin 4 → ℝ) (π 3) with hw
  have hs := hsum x
  have h0 := coord_nonneg x (π 0)
  have h1 := coord_nonneg x (π 1)
  have h2 := coord_nonneg x (π 2)
  have h3 := coord_nonneg x (π 3)
  have hp : (x : Fin 4 → ℝ) (π 0) + (x : Fin 4 → ℝ) (π 1) = 1 / 2 + 5 / 2 * (v ^ 2 - w ^ 2) := by
    simp only [mem_ofPred_eq, octagonValue] at hx
    rw [hv, hw]
    have e : (x : Fin 4 → ℝ) (π 3) = 1 - (x : Fin 4 → ℝ) (π 0) - (x : Fin 4 → ℝ) (π 1) -
        (x : Fin 4 → ℝ) (π 2) := by linarith
    rw [e] at hx ⊢
    linarith
  have hv' : |v| ≤ 1 / 2 + 5 / 2 * (v ^ 2 - w ^ 2) := by
    rw [← hp, abs_le]; constructor <;> rw [hv] <;> linarith
  have hw' : |w| ≤ 1 / 2 + 5 / 2 * (w ^ 2 - v ^ 2) := by
    rw [abs_le]; constructor <;> rw [hw] <;> linarith
  let q : ℝ → Fin 4 → ℝ := fun t => ![(1 / 2 + 5 / 2 * t ^ 2 * (v ^ 2 - w ^ 2) + t * v) / 2,
    (1 / 2 + 5 / 2 * t ^ 2 * (v ^ 2 - w ^ 2) - t * v) / 2,
    (1 / 2 - 5 / 2 * t ^ 2 * (v ^ 2 - w ^ 2) + t * w) / 2,
    (1 / 2 - 5 / 2 * t ^ 2 * (v ^ 2 - w ^ 2) - t * w) / 2]
  have hmem : ∀ t : unitInterval, (fun i => q t (π.symm i)) ∈ stdSimplex ℝ (Fin 4) := by
    intro t
    have hv1 : -|v| ≤ v ∧ v ≤ |v| := ⟨neg_abs_le v, le_abs_self v⟩
    have hw1 : -|w| ≤ w ∧ w ≤ |w| := ⟨neg_abs_le w, le_abs_self w⟩
    have A := octagon_bound (abs_nonneg v) t.2.1 t.2.2 (b := |w|)
      (by rw [sq_abs, sq_abs]; linarith) (by rw [sq_abs, sq_abs]; linarith) (abs_nonneg w)
    have B := octagon_bound (abs_nonneg w) t.2.1 t.2.2 (b := |v|)
      (by rw [sq_abs, sq_abs]; linarith) (by rw [sq_abs, sq_abs]; linarith) (abs_nonneg v)
    rw [sq_abs, sq_abs] at A B
    have ev := mul_le_mul_of_nonneg_left hv1.2 t.2.1
    have ev' := mul_le_mul_of_nonneg_left hv1.1 t.2.1
    have ew := mul_le_mul_of_nonneg_left hw1.2 t.2.1
    have ew' := mul_le_mul_of_nonneg_left hw1.1 t.2.1
    refine ⟨fun i => ?_, ?_⟩
    · obtain ⟨k, rfl⟩ := π.surjective i
      simp only [Equiv.symm_apply_apply]
      fin_cases k <;> simp [q] <;> linarith
    · rw [← Equiv.sum_comp π]
      simp [q, Fin.sum_univ_four]
      ring
  let γ : unitInterval → stdSimplex ℝ (Fin 4) := fun t => ⟨_, hmem t⟩
  have hγ : ∀ t i, (γ t : Fin 4 → ℝ) i = q t (π.symm i) := fun _ _ => rfl
  have hq : ∀ k : Fin 4, Continuous fun t : ℝ => q t k := fun k => by
    fin_cases k <;> simp [q] <;> fun_prop
  have hγc : Continuous γ :=
    Continuous.subtype_mk (continuous_pi fun i => (hq _).comp continuous_subtype_val) _
  refine ⟨range γ, ?_, ⟨0, ?_⟩, ⟨1, ?_⟩, isPreconnected_range hγc⟩
  · rintro _ ⟨t, rfl⟩
    simp only [mem_ofPred_eq, octagonValue, hγ, Equiv.symm_apply_apply, q]
    simp
    ring
  · apply Subtype.ext
    funext i
    change (γ 0 : Fin 4 → ℝ) i = (centre : Fin 4 → ℝ) i
    rw [hγ]
    obtain ⟨k, rfl⟩ := π.surjective i
    simp only [Equiv.symm_apply_apply]
    change q 0 k = 1 / 4
    fin_cases k <;> simp [q] <;> norm_num
  · apply Subtype.ext
    funext i
    change (γ 1 : Fin 4 → ℝ) i = (x : Fin 4 → ℝ) i
    rw [hγ]
    obtain ⟨k, rfl⟩ := π.surjective i
    simp only [Equiv.symm_apply_apply]
    fin_cases k <;> simp [q] <;> linarith

/-- An octagon is connected. -/
theorem IsOctagon.isPreconnected {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    IsPreconnected D := by
  obtain ⟨π, φ, -, rfl⟩ := h
  exact (isPreconnected_octagonValue_zero π).image _ φ.continuous.continuousOn

/-- An octagon is no union of pairwise disjoint normal discs. -/
theorem IsOctagon.not_isNormalPieces {D : Set (stdSimplex ℝ (Fin 4))} (h : IsOctagon D) :
    ¬ IsNormalPieces D := by
  rintro ⟨F, hF, hdisj, hnd, hU⟩
  obtain ⟨π, hπ⟩ := h
  obtain ⟨p, hp⟩ := IsOctagon.inter_edgeOf_nonempty ⟨π, hπ⟩ (show (0 : Fin 4) ≠ 1 by decide)
  obtain ⟨E, hE, hpE⟩ := (hU ▸ hp.1 : p ∈ ⋃₀ F)
  have hother : IsClosed (⋃₀ (F \ {E})) := by
    rw [sUnion_eq_biUnion]
    exact (hF.subset sdiff_subset).isClosed_biUnion fun G hG => (hnd G hG.1).isClosed
  have hcover : D ⊆ E ∪ ⋃₀ (F \ {E}) := by
    rw [← hU]
    rintro y ⟨G, hG, hy⟩
    by_cases hGE : G = E
    · exact Or.inl (hGE ▸ hy)
    · exact Or.inr ⟨G, ⟨hG, hGE⟩, hy⟩
  have hdE : Disjoint E (⋃₀ (F \ {E})) :=
    disjoint_sUnion_right.2 fun G hG => hdisj hE hG.1 fun e => hG.2 e.symm
  have hDE : D ⊆ E := by
    by_contra hne
    obtain ⟨y, hy, hyE⟩ := Set.not_subset.1 hne
    obtain ⟨z, -, hz⟩ := isPreconnected_closed_iff.1 (IsOctagon.isPreconnected ⟨π, hπ⟩) E _
      (hnd E hE).isClosed hother hcover ⟨p, hp.1, hpE⟩
      ⟨y, hy, (hcover hy).resolve_left hyE⟩
    exact Set.disjoint_left.1 hdE hz.1 hz.2
  exact hπ.two_le_edge.1 (((hnd E hE).inter_edgeOf_subsingleton
    (π.injective.ne (by decide))).anti (inter_subset_inter_left _ hDE))

/-- A tubed piece meets the edge of its tube at least twice. -/
theorem IsTubedPiece.exists_edge_twice {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A) :
    ∃ a b : Fin 4, a ≠ b ∧ ¬ (A ∩ edgeOf a b).Subsingleton := by
  obtain ⟨φ, π, c, d, r, hφ, ⟨hcd, hc0, hc1, hd0, hd1, hdisj, hr, -, -⟩, rfl⟩ := h
  have hab : π 0 ≠ π 1 := π.injective.ne (by decide)
  refine ⟨π 0, π 1, hab, fun hsub => ?_⟩
  have hρ : ∀ x ∈ edgeOf (π 0) (π 1), r ^ 2 ≤ tubeRadiusSq π r x := fun x hx => by
    rw [tubeRadiusSq, hx (π 2) (π.injective.ne (by decide)) (π.injective.ne (by decide)),
      hx (π 3) (π.injective.ne (by decide)) (π.injective.ne (by decide))]
    nlinarith
  obtain ⟨x, hx, hxe⟩ := (zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).1) hab).2
    (mul_neg_of_neg_of_pos hc0 hc1)
  obtain ⟨y, hy, hye⟩ := (zero_inter_edgeOf_nonempty_iff (fun i => (hcd i).2) hab).2
    (mul_neg_of_neg_of_pos hd0 hd1)
  rw [hφ.image_inter_edgeOf] at hsub
  have := φ.injective <| hsub ⟨x, ⟨Or.inl ⟨Or.inl hx, hρ x hxe⟩, hxe⟩, rfl⟩
    ⟨y, ⟨Or.inl ⟨Or.inr hy, hρ y hye⟩, hye⟩, rfl⟩
  exact hdisj x hx (this ▸ hy)

/-- A tubed piece misses the vertices. -/
theorem IsTubedPiece.cornerPoint_notMem {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A)
    (a : Fin 4) : cornerPoint a ∉ A := by
  obtain ⟨φ, π, c, d, r, hφ, ⟨hcd, -, -, -, -, -, hr, hr6, -⟩, rfl⟩ := h
  rw [hφ.cornerPoint_mem_image]
  rintro (⟨h0 | h0, -⟩ | ⟨h0, -⟩)
  · exact (hcd a).1 (affineValue_cornerPoint c a ▸ h0)
  · exact (hcd a).2 (affineValue_cornerPoint d a ▸ h0)
  · obtain ⟨k, rfl⟩ := π.surjective a
    rw [tubeRadiusSq] at h0
    simp only [cornerPoint_apply] at h0
    fin_cases k <;> simp [π.injective.eq_iff] at h0 <;> nlinarith

/-- When the two discs of a tube are of different types, some edge at an end of the edge of the
tube is crossed by exactly one of them, so the piece meets that edge in a single point. -/
theorem exists_edge_once_of_ne_type {π : Equiv.Perm (Fin 4)} {c d : Fin 4 → ℝ} {r : ℝ}
    (hφ : IsFacePreserving φ) (hdata : IsTubeData π c d r) {i : Fin 4}
    (hi : ¬(0 < c i ↔ 0 < d i)) :
    ∃ a b : Fin 4, a ≠ b ∧ (φ '' tubedModel π c d r ∩ edgeOf a b).Nonempty ∧
      (φ '' tubedModel π c d r ∩ edgeOf a b).Subsingleton := by
  obtain ⟨hcd, hc0, hc1, hd0, hd1, -, hr, -, -⟩ := hdata
  have hi0 : π 0 ≠ i := fun e => hi (e ▸ iff_of_false hc0.not_gt hd0.not_gt)
  have hi1 : π 1 ≠ i := fun e => hi (e ▸ iff_of_true hc1 hd1)
  have hρ : ∀ x ∈ edgeOf (π 0) i, r ^ 2 < tubeRadiusSq π r x := fun x hx => by
    obtain ⟨k, rfl⟩ := π.surjective i
    rw [tubeRadiusSq]
    rcases eq_or_ne k 2 with rfl | hk
    · rw [hx (π 3) (π.injective.ne (by decide)) (π.injective.ne (by decide))]
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 2) - 2 * r)]
    · rw [hx (π 2) (π.injective.ne (by decide)) (π.injective.ne (fun e => hk e.symm))]
      nlinarith [sq_nonneg ((x : Fin 4 → ℝ) (π 3) - 2 * r)]
  have htrace : tubedModel π c d r ∩ edgeOf (π 0) i =
      ({x | affineValue c x = 0} ∩ edgeOf (π 0) i) ∪
        ({x | affineValue d x = 0} ∩ edgeOf (π 0) i) := by
    ext x
    constructor
    · rintro ⟨⟨h0 | h0, -⟩ | ⟨h0, -⟩, he⟩
      · exact Or.inl ⟨h0, he⟩
      · exact Or.inr ⟨h0, he⟩
      · exact absurd h0 (hρ x he).ne'
    · rintro (⟨h0, he⟩ | ⟨h0, he⟩)
      · exact ⟨Or.inl ⟨Or.inl h0, (hρ x he).le⟩, he⟩
      · exact ⟨Or.inl ⟨Or.inr h0, (hρ x he).le⟩, he⟩
  refine ⟨π 0, i, hi0, ?_⟩
  rw [hφ.image_inter_edgeOf, htrace]
  have hcs := zero_inter_edgeOf_subsingleton (fun j => (hcd j).1) hi0
  have hds := zero_inter_edgeOf_subsingleton (fun j => (hcd j).2) hi0
  have hcn := zero_inter_edgeOf_nonempty_iff (fun j => (hcd j).1) hi0
  have hdn := zero_inter_edgeOf_nonempty_iff (fun j => (hcd j).2) hi0
  rcases lt_or_gt_of_ne (hcd i).1 with hci | hci
  · have hdi : 0 < d i := by
      by_contra hn
      exact hi (iff_of_false hci.not_gt hn)
    rw [Set.not_nonempty_iff_eq_empty.1 fun hne =>
      absurd (hcn.1 hne) (mul_pos_of_neg_of_neg hc0 hci).not_gt, empty_union]
    exact ⟨(hdn.2 (mul_neg_of_neg_of_pos hd0 hdi)).image _, hds.image _⟩
  · have hdi : d i < 0 := by
      rcases lt_or_gt_of_ne (hcd i).2 with hdi | hdi
      · exact hdi
      · exact absurd (iff_of_true hci hdi) hi
    rw [Set.not_nonempty_iff_eq_empty.1 fun hne =>
      absurd (hdn.1 hne) (mul_pos_of_neg_of_neg hd0 hdi).not_gt, union_empty]
    exact ⟨(hcn.2 (mul_neg_of_neg_of_pos hc0 hci)).image _, hcs.image _⟩

/-- A tubed piece whose discs are not parallel meets some edge in a single point. -/
theorem IsTubedPiece.exists_edge_once {A : Set (stdSimplex ℝ (Fin 4))} (h : IsTubedPiece A)
    (hne : ¬ IsParallelTubedPiece A) :
    ∃ a b : Fin 4, a ≠ b ∧ (A ∩ edgeOf a b).Nonempty ∧ (A ∩ edgeOf a b).Subsingleton := by
  obtain ⟨φ, π, c, d, r, hφ, hdata, rfl⟩ := h
  obtain ⟨i, hi⟩ := not_forall.1 fun e => hne ⟨φ, π, c, d, r, hφ, hdata, e, rfl⟩
  exact exists_edge_once_of_ne_type hφ hdata hi

end NormalSurface
