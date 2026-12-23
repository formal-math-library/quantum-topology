/-
The group of a torus less two points, read on the plane less the centres of the unit squares.
-/
import Canon.Lemmas.Covering.GaugeClassesFinite
import Canon.Lemmas.Covering.TransportGluing
import Canon.Lemmas.NormalSurfaces.Conjugacy.StraightPath
import Canon.Lemmas.Surface.PlanarMatching.PathValue
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The group of an unrolled torus

A space is the plane less the centres of the unit squares modulo the periods `(2, 0)` and
`(0, 1)`. A path transport on it is determined on the loops at the image of the origin by the two
upright unit segments and the level segment of length two; the circle round a missing point is a
conjugate of the boundary of its square.

## Main definitions

* `Manifold3.SeifertIsotopy.gridStrips`: the plane less the centres, as a union of strips.
* `Manifold3.SeifertIsotopy.IsTorusUnrolling`: the quotient map.

## Main results

* `Manifold3.SeifertIsotopy.IsTorusUnrolling.toFun_mem_closure`: three segments generate.
* `Manifold3.SeifertIsotopy.IsTorusUnrolling.segValue_square`: the two square boundaries.
* `Manifold3.SeifertIsotopy.IsTorusUnrolling.toFun_circle`: the circle round a centre.
* `Manifold3.SeifertIsotopy.toFun_band`: loops on two levels of a band.

This file contains lemmas and auxiliary definitions only.
-/

open Set Function Topology NormalSurfaces.Conjugacy
open scoped unitInterval Real

noncomputable section

namespace Manifold3.SeifertIsotopy

variable {X : Type} [TopologicalSpace X] {G : Type*} [Group G]

/-- The plane less the centres of the unit squares, as the union of the strips round the lines
of the grid. -/
def gridStrips : Set (ℝ × ℝ) :=
  {z | (∃ n : ℤ, |z.1 - n| < 1 / 2) ∨ ∃ n : ℤ, |z.2 - n| < 1 / 2}

theorem notMem_gridStrips_iff {z : ℝ × ℝ} :
    z ∉ gridStrips ↔ ∃ a b : ℤ, z = ((a : ℝ) + 1 / 2, (b : ℝ) + 1 / 2) := by
  have key : ∀ x : ℝ, (¬∃ n : ℤ, |x - n| < 1 / 2) ↔ ∃ a : ℤ, x = a + 1 / 2 := by
    intro x
    constructor
    · intro h
      refine ⟨⌊x⌋, ?_⟩
      have h1 := not_exists.1 h ⌊x⌋
      have h2 := not_exists.1 h (⌊x⌋ + 1)
      rw [not_lt, le_abs] at h1 h2
      push_cast at h2
      have := Int.floor_le x
      have := Int.lt_floor_add_one x
      rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> linarith
    · rintro ⟨a, rfl⟩ ⟨n, hn⟩
      rw [abs_lt] at hn
      have h1 : (n : ℝ) < a + 1 := by linarith
      have h2 : (a : ℝ) < n := by linarith
      norm_cast at h1 h2
      omega
  simp only [gridStrips, mem_ofPred_eq, not_or, key, Prod.ext_iff, exists_and_left,
    exists_and_right]

/-- The point with integer coordinates `k`. -/
def gridPoint (k : ℤ × ℤ) : ℝ × ℝ :=
  ((k.1 : ℝ), (k.2 : ℝ))

/-- `X` is the plane less the centres of the unit squares modulo `(2, 0)` and `(0, 1)`. -/
structure IsTorusUnrolling (Ψ : ℝ × ℝ → X) : Prop where
  /-- The map is continuous off the centres. -/
  continuousOn : ContinuousOn Ψ gridStrips
  /-- It is onto. -/
  exists_apply_eq : ∀ y, ∃ z ∈ gridStrips, Ψ z = y
  /-- The fibres are the orbits of the periods. -/
  apply_eq_iff : ∀ z w, z ∈ gridStrips → w ∈ gridStrips →
    (Ψ z = Ψ w ↔ ∃ a b : ℤ, w = z + gridPoint (2 * a, b))
  /-- It is open. -/
  isOpen_image : ∀ V ⊆ gridStrips, IsOpen V → IsOpen (Ψ '' V)

namespace IsTorusUnrolling

variable {Ψ : ℝ × ℝ → X} (h : IsTorusUnrolling Ψ) (hol : PathTransport X G)

/-- The restricted map. -/
def restriction : C(gridStrips, X) :=
  ⟨gridStrips.domRestrict Ψ, h.continuousOn.domRestrict⟩

/-- The value on the straight path from `a` to `b`. -/
def segValue (a b : ℝ × ℝ) : G :=
  segVal (hol.comap h.restriction) a b

variable {h hol}

theorem segValue_mul {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKU : K ⊆ gridStrips) {a b c : ℝ × ℝ}
    (ha : a ∈ K) (hb : b ∈ K) (hc : c ∈ K) :
    h.segValue hol a b * h.segValue hol b c = h.segValue hol a c :=
  segVal_mul hK hKU ha hb hc

theorem segValue_self {a : ℝ × ℝ} (ha : a ∈ gridStrips) : h.segValue hol a a = 1 :=
  segVal_self (convex_singleton a) (singleton_subset_iff.2 ha) rfl

theorem segValue_symm {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKU : K ⊆ gridStrips) {a b : ℝ × ℝ}
    (ha : a ∈ K) (hb : b ∈ K) : h.segValue hol b a = (h.segValue hol a b)⁻¹ :=
  eq_inv_of_mul_eq_one_right (segVal_mul_symm hK hKU ha hb)

theorem toFun_eq_segValue {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKU : K ⊆ gridStrips) {x y : X}
    (γ : Path x y) (f : I → ℝ × ℝ) (hf : Continuous f) (hfK : ∀ t, f t ∈ K)
    (hγ : ∀ t, Ψ (f t) = γ t) : hol.toFun γ = h.segValue hol (f 0) (f 1) := by
  let δ : Path (⟨f 0, hKU (hfK 0)⟩ : gridStrips) ⟨f 1, hKU (hfK 1)⟩ :=
    { toFun := fun t => ⟨f t, hKU (hfK t)⟩
      continuous_toFun := by fun_prop
      source' := rfl
      target' := rfl }
  obtain ⟨ε, hε⟩ := exists_isStraight (⟨f 0, hKU (hfK 0)⟩ : gridStrips) ⟨f 1, hKU (hfK 1)⟩
    ((hK.segment_subset (hfK 0) (hfK 1)).trans hKU)
  rw [segValue, segVal_eq _ (x := ⟨f 0, hKU (hfK 0)⟩) (y := ⟨f 1, hKU (hfK 1)⟩) hε,
    ← (hol.comap h.restriction).map_homotopic (homotopic_of_convex hK hKU (γ := δ) hfK
      fun t => hε t ▸ hK (hfK 0) (hfK 1) (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _))]
  exact hol.toFun_congr _ _ fun t => (hγ t).symm

theorem segValue_translate {K : Set (ℝ × ℝ)} (hK : Convex ℝ K) (hKU : K ⊆ gridStrips)
    {a b : ℝ × ℝ} (ha : a ∈ K) (hb : b ∈ K) (m n : ℤ) :
    h.segValue hol (a + gridPoint (2 * m, n)) (b + gridPoint (2 * m, n)) =
      h.segValue hol a b := by
  have htr : ∀ z ∈ gridStrips, z + gridPoint (2 * m, n) ∈ gridStrips := by
    rintro z (⟨k, hk⟩ | ⟨k, hk⟩)
    · refine Or.inl ⟨k + 2 * m, ?_⟩
      simpa [gridPoint] using hk
    · refine Or.inr ⟨k + n, ?_⟩
      simpa [gridPoint] using hk
  obtain ⟨γ, hγ⟩ := exists_isStraight (⟨a, hKU ha⟩ : gridStrips) ⟨b, hKU hb⟩
    ((hK.segment_subset ha hb).trans hKU)
  let δ : Path (⟨a + gridPoint (2 * m, n), htr a (hKU ha)⟩ : gridStrips)
      ⟨b + gridPoint (2 * m, n), htr b (hKU hb)⟩ :=
    { toFun := fun t => ⟨(γ t : ℝ × ℝ) + gridPoint (2 * m, n), htr _ (γ t).2⟩
      continuous_toFun := by fun_prop
      source' := by simp
      target' := by simp }
  have hδ : IsStraight δ := fun t => by
    show (γ t : ℝ × ℝ) + gridPoint (2 * m, n) = _
    rw [hγ t]
    module
  rw [segValue, segValue, segVal_eq _ (x := ⟨a, hKU ha⟩) (y := ⟨b, hKU hb⟩) hγ,
    segVal_eq _ (x := ⟨_, htr a (hKU ha)⟩) (y := ⟨_, htr b (hKU hb)⟩) hδ]
  refine hol.toFun_congr _ _ fun t => ((h.apply_eq_iff _ _ (γ t).2 (δ t).2).2 ⟨m, n, rfl⟩).symm

variable (h hol) in
/-- The value of a path from the origin to a point of the grid. -/
def corner (k : ℤ × ℤ) : G :=
  h.segValue hol (gridPoint (0, 0)) (gridPoint (k.1, 0)) *
    h.segValue hol (gridPoint (k.1, 0)) (gridPoint k)

variable (h hol) in
/-- The group generated by the three segments. -/
def segGroup : Subgroup G :=
  Subgroup.closure {h.segValue hol (gridPoint (0, 0)) (gridPoint (0, 1)),
    h.segValue hol (gridPoint (0, 0)) (gridPoint (2, 0)),
    h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)) *
      h.segValue hol (gridPoint (1, 0)) (gridPoint (1, 1)) *
      (h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)))⁻¹}

theorem gridPoint_add (k l : ℤ × ℤ) : gridPoint k + gridPoint l = gridPoint (k + l) :=
  Prod.ext (by simp [gridPoint]) (by simp [gridPoint])

theorem convex_row (n : ℤ) : Convex ℝ {z : ℝ × ℝ | |z.2 - n| < 1 / 2} := by
  have : {z : ℝ × ℝ | |z.2 - n| < 1 / 2} =
      (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Metric.ball (n : ℝ) (1 / 2) := by
    ext z; simp [Real.dist_eq]
  exact this ▸ (convex_ball _ _).linear_preimage _

theorem convex_column (n : ℤ) : Convex ℝ {z : ℝ × ℝ | |z.1 - n| < 1 / 2} := by
  have : {z : ℝ × ℝ | |z.1 - n| < 1 / 2} =
      (LinearMap.fst ℝ ℝ ℝ) ⁻¹' Metric.ball (n : ℝ) (1 / 2) := by
    ext z; simp [Real.dist_eq]
  exact this ▸ (convex_ball _ _).linear_preimage _

theorem row_subset (n : ℤ) : {z : ℝ × ℝ | |z.2 - n| < 1 / 2} ⊆ gridStrips :=
  fun _ hz => Or.inr ⟨n, hz⟩

theorem column_subset (n : ℤ) : {z : ℝ × ℝ | |z.1 - n| < 1 / 2} ⊆ gridStrips :=
  fun _ hz => Or.inl ⟨n, hz⟩

theorem gridPoint_mem_gridStrips (k : ℤ × ℤ) : gridPoint k ∈ gridStrips :=
  Or.inl ⟨k.1, by simp [gridPoint]⟩

theorem row_mul (n a b c : ℤ) :
    h.segValue hol (gridPoint (a, n)) (gridPoint (b, n)) *
        h.segValue hol (gridPoint (b, n)) (gridPoint (c, n)) =
      h.segValue hol (gridPoint (a, n)) (gridPoint (c, n)) :=
  segValue_mul (convex_row n) (row_subset n) (by simp [gridPoint]) (by simp [gridPoint])
    (by simp [gridPoint])

theorem column_mul (m a b c : ℤ) :
    h.segValue hol (gridPoint (m, a)) (gridPoint (m, b)) *
        h.segValue hol (gridPoint (m, b)) (gridPoint (m, c)) =
      h.segValue hol (gridPoint (m, a)) (gridPoint (m, c)) :=
  segValue_mul (convex_column m) (column_subset m) (by simp [gridPoint]) (by simp [gridPoint])
    (by simp [gridPoint])

theorem row_shift (a b n i j : ℤ) :
    h.segValue hol (gridPoint (i + 2 * a, n + b)) (gridPoint (j + 2 * a, n + b)) =
      h.segValue hol (gridPoint (i, n)) (gridPoint (j, n)) := by
  simpa [gridPoint_add] using segValue_translate (h := h) (hol := hol) (convex_row n)
    (row_subset n) (a := gridPoint (i, n)) (b := gridPoint (j, n)) (by simp [gridPoint])
    (by simp [gridPoint]) a b

theorem column_shift (a b m i j : ℤ) :
    h.segValue hol (gridPoint (m + 2 * a, i + b)) (gridPoint (m + 2 * a, j + b)) =
      h.segValue hol (gridPoint (m, i)) (gridPoint (m, j)) := by
  simpa [gridPoint_add] using segValue_translate (h := h) (hol := hol) (convex_column m)
    (column_subset m) (a := gridPoint (m, i)) (b := gridPoint (m, j)) (by simp [gridPoint])
    (by simp [gridPoint]) a b

theorem segValue_level_even (a : ℤ) :
    h.segValue hol (gridPoint (0, 0)) (gridPoint (2 * a, 0)) =
      h.segValue hol (gridPoint (0, 0)) (gridPoint (2, 0)) ^ a := by
  induction a with
  | zero => simpa using segValue_self (gridPoint_mem_gridStrips (0, 0))
  | succ a ih =>
    have hs := row_shift (h := h) (hol := hol) a 0 0 0 2
    simp only [zero_add, add_zero] at hs
    rw [← row_mul 0 0 (2 * a) (2 * (a + 1)), ih, zpow_add_one,
      show 2 * ((a : ℤ) + 1) = 2 + 2 * a by ring, hs]
  | pred a ih =>
    have hs := row_shift (h := h) (hol := hol) (-(a : ℤ) - 1) 0 0 0 2
    simp only [zero_add, add_zero] at hs
    rw [show 2 + 2 * (-(a : ℤ) - 1) = 2 * -(a : ℤ) by ring] at hs
    rw [zpow_sub_one, ← ih, ← hs, eq_mul_inv_iff_mul_eq, row_mul]

theorem segValue_upright (m n : ℤ) :
    h.segValue hol (gridPoint (m, 0)) (gridPoint (m, n)) =
      h.segValue hol (gridPoint (m, 0)) (gridPoint (m, 1)) ^ n := by
  induction n with
  | zero => simpa using segValue_self (gridPoint_mem_gridStrips (m, 0))
  | succ a ih =>
    have hs := column_shift (h := h) (hol := hol) 0 a m 0 1
    simp only [zero_add, mul_zero, add_zero] at hs
    rw [← column_mul m 0 a (a + 1), ih, zpow_add_one, show (a : ℤ) + 1 = 1 + a by ring, hs]
  | pred a ih =>
    have hs := column_shift (h := h) (hol := hol) 0 (-(a : ℤ) - 1) m 0 1
    simp only [zero_add, mul_zero, add_zero] at hs
    rw [show 1 + (-(a : ℤ) - 1) = -(a : ℤ) by ring] at hs
    rw [zpow_sub_one, ← ih, ← hs, eq_mul_inv_iff_mul_eq, column_mul]

theorem level_mem (a : ℤ) :
    h.segValue hol (gridPoint (0, 0)) (gridPoint (2 * a, 0)) ∈ h.segGroup hol := by
  rw [segValue_level_even]
  exact zpow_mem (Subgroup.subset_closure (by simp)) a

/-- The loop up the line through `(m, 0)` lies in the group. -/
theorem upright_mem (m n : ℤ) :
    h.segValue hol (gridPoint (0, 0)) (gridPoint (m, 0)) *
        h.segValue hol (gridPoint (m, 0)) (gridPoint (m, n)) *
        (h.segValue hol (gridPoint (0, 0)) (gridPoint (m, 0)))⁻¹ ∈ h.segGroup hol := by
  obtain ⟨a, rfl | rfl⟩ := m.even_or_odd'
  all_goals rw [segValue_upright, ← conj_zpow]
  all_goals refine zpow_mem ?_ n
  · have hs := column_shift (h := h) (hol := hol) a 0 0 0 1
    simp only [zero_add, add_zero] at hs
    rw [hs]
    exact mul_mem (mul_mem (level_mem a) (Subgroup.subset_closure (by simp)))
      (inv_mem (level_mem a))
  · have hs := column_shift (h := h) (hol := hol) a 0 1 0 1
    have hr := row_shift (h := h) (hol := hol) a 0 0 0 1
    simp only [zero_add, add_zero] at hs hr
    rw [add_comm (2 * a) 1, hs, ← row_mul 0 0 (2 * a) (1 + 2 * a), hr]
    have := mul_mem (mul_mem (level_mem (h := h) (hol := hol) a)
      (Subgroup.subset_closure (by simp : h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)) *
        h.segValue hol (gridPoint (1, 0)) (gridPoint (1, 1)) *
        (h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)))⁻¹ ∈ _)))
      (inv_mem (level_mem (h := h) (hol := hol) a))
    simpa [mul_assoc, segGroup] using this

theorem corner_translate_mem (k : ℤ × ℤ) (a b : ℤ) :
    h.corner hol (k + (2 * a, b)) * (h.corner hol k)⁻¹ ∈ h.segGroup hol := by
  obtain ⟨m, n⟩ := k
  have hr := row_shift (h := h) (hol := hol) a 0 0 0 m
  have hc := column_shift (h := h) (hol := hol) a 0 m 0 (n + b)
  simp only [zero_add, add_zero] at hr hc
  have e : h.corner hol ((m, n) + (2 * a, b)) =
      h.segValue hol (gridPoint (0, 0)) (gridPoint (2 * a, 0)) *
        (h.segValue hol (gridPoint (0, 0)) (gridPoint (m, 0)) *
          h.segValue hol (gridPoint (m, 0)) (gridPoint (m, n + b))) := by
    rw [corner, Prod.mk_add_mk, hc, ← mul_assoc, ← hr, row_mul]
  rw [e, corner]
  have := mul_mem (mul_mem (level_mem (h := h) (hol := hol) a)
    (upright_mem (h := h) (hol := hol) m (n + b))) (inv_mem (upright_mem (h := h) (hol := hol) m n))
  simpa [mul_assoc] using this

/-- A point of the grid is seen from `z` when it lies in a strip round `z`. -/
def Sees (k : ℤ × ℤ) (z : ℝ × ℝ) : Prop :=
  |z.2 - k.2| < 1 / 2 ∨ |z.1 - k.1| < 1 / 2

theorem exists_sees {z : ℝ × ℝ} (hz : z ∈ gridStrips) : ∃ k, Sees k z := by
  rcases hz with ⟨n, hn⟩ | ⟨n, hn⟩
  exacts [⟨(n, 0), Or.inr hn⟩, ⟨(0, n), Or.inl hn⟩]

theorem corner_column_eq (m n n' : ℤ) :
    h.corner hol (m, n) * h.segValue hol (gridPoint (m, n)) (gridPoint (m, n')) =
      h.corner hol (m, n') := by
  rw [corner, corner, mul_assoc, column_mul]

theorem corner_row_mem (m m' n : ℤ) :
    h.corner hol (m, n) * h.segValue hol (gridPoint (m, n)) (gridPoint (m', n)) *
        (h.corner hol (m', n))⁻¹ ∈ h.segGroup hol := by
  have hs := row_shift (h := h) (hol := hol) 0 n 0 m m'
  simp only [zero_add, mul_zero, add_zero] at hs
  rw [hs, corner, corner]
  have := mul_mem (upright_mem (h := h) (hol := hol) m n)
    (inv_mem (upright_mem (h := h) (hol := hol) m' n))
  rw [show h.segValue hol (gridPoint (m, 0)) (gridPoint (m', 0)) =
    (h.segValue hol (gridPoint (0, 0)) (gridPoint (m, 0)))⁻¹ *
      h.segValue hol (gridPoint (0, 0)) (gridPoint (m', 0)) by
    rw [eq_inv_mul_iff_mul_eq, row_mul]]
  simpa [mul_assoc] using this

theorem sees_mem {k k' : ℤ × ℤ} {z : ℝ × ℝ} (hk : Sees k z) (hk' : Sees k' z) :
    h.corner hol k * h.segValue hol (gridPoint k) z *
        (h.corner hol k' * h.segValue hol (gridPoint k') z)⁻¹ ∈ h.segGroup hol := by
  obtain ⟨m, n⟩ := k
  obtain ⟨m', n'⟩ := k'
  have mixed : ∀ m n m' n' : ℤ, |z.2 - n| < 1 / 2 → |z.1 - m'| < 1 / 2 →
      h.corner hol (m, n) * h.segValue hol (gridPoint (m, n)) z *
        (h.corner hol (m', n') * h.segValue hol (gridPoint (m', n')) z)⁻¹ ∈ h.segGroup hol := by
    intro m n m' n' hr hc
    rw [← segValue_mul (convex_row n) (row_subset n) (a := gridPoint (m, n))
        (b := gridPoint (m', n)) (c := z) (by simp [gridPoint]) (by simp [gridPoint]) hr,
      ← corner_column_eq m' n n', mul_assoc (h.corner hol (m', n)),
      segValue_mul (convex_column m') (column_subset m') (a := gridPoint (m', n))
        (b := gridPoint (m', n')) (c := z) (by simp [gridPoint]) (by simp [gridPoint]) hc]
    simpa [mul_assoc] using corner_row_mem (h := h) (hol := hol) m m' n
  have same : ∀ {a b : ℤ} {x : ℝ}, |x - a| < 1 / 2 → |x - b| < 1 / 2 → a = b := by
    intro a b x ha hb
    rw [abs_lt] at ha hb
    have h1 : (a : ℝ) < b + 1 := by linarith
    have h2 : (b : ℝ) < a + 1 := by linarith
    norm_cast at h1 h2
    omega
  rcases hk with hk | hk <;> rcases hk' with hk' | hk'
  · obtain rfl : n = n' := same hk hk'
    rw [← segValue_mul (convex_row n) (row_subset n) (a := gridPoint (m, n))
        (b := gridPoint (m', n)) (c := z) (by simp [gridPoint]) (by simp [gridPoint]) hk]
    simpa [mul_assoc] using corner_row_mem (h := h) (hol := hol) m m' n
  · exact mixed m n m' n' hk hk'
  · simpa using inv_mem (mixed m' n' m n hk' hk)
  · obtain rfl : m = m' := same hk hk'
    rw [← corner_column_eq m n n', mul_assoc (h.corner hol (m, n)) _ (h.segValue hol _ z),
      segValue_mul (convex_column m) (column_subset m) (a := gridPoint (m, n))
        (b := gridPoint (m, n')) (c := z) (by simp [gridPoint]) (by simp [gridPoint]) hk,
      mul_inv_cancel]
    exact one_mem _

theorem sees_translate_mem {k : ℤ × ℤ} {z : ℝ × ℝ} (hk : Sees k z) (a b : ℤ) :
    Sees (k + (2 * a, b)) (z + gridPoint (2 * a, b)) ∧
      h.corner hol (k + (2 * a, b)) *
          h.segValue hol (gridPoint (k + (2 * a, b))) (z + gridPoint (2 * a, b)) *
          (h.corner hol k * h.segValue hol (gridPoint k) z)⁻¹ ∈ h.segGroup hol := by
  refine ⟨by simpa [Sees, gridPoint] using hk, ?_⟩
  have e : h.segValue hol (gridPoint (k + (2 * a, b))) (z + gridPoint (2 * a, b)) =
      h.segValue hol (gridPoint k) z := by
    rw [← gridPoint_add]
    rcases hk with hk | hk
    · exact segValue_translate (convex_row k.2) (row_subset k.2) (by simp [gridPoint]) hk a b
    · exact segValue_translate (convex_column k.1) (column_subset k.1) (by simp [gridPoint]) hk a b
  rw [e]
  simpa [mul_assoc] using corner_translate_mem (h := h) (hol := hol) k a b

/-- **Three segments generate.** -/
theorem toFun_mem_closure (γ : Path (Ψ (gridPoint (0, 0))) (Ψ (gridPoint (0, 0)))) :
    hol.toFun γ ∈ h.segGroup hol := by
  set K := h.segGroup hol with hK
  let e : ℤ × ℤ → ℝ × ℝ → G := fun k z => h.corner hol k * h.segValue hol (gridPoint k) z
  let R : ∀ y y' : X, Path.Homotopic.Quotient y y' → Prop := fun y y' q =>
    ∀ z ∈ gridStrips, ∀ z' ∈ gridStrips, Ψ z = y → Ψ z' = y' → ∀ k k', Sees k z → Sees k' z' →
      ∀ p : Path y y', Path.Homotopic.Quotient.mk p = q → e k z * hol.toFun p * (e k' z')⁻¹ ∈ K
  -- moving to another lift
  have change : ∀ {z w : ℝ × ℝ} (k l : ℤ × ℤ), z ∈ gridStrips → w ∈ gridStrips → Ψ z = Ψ w →
      Sees k z → Sees l w → e l w * (e k z)⁻¹ ∈ K := by
    intro z w k l hz hw hzw hk hl
    obtain ⟨a, b, rfl⟩ := (h.apply_eq_iff z w hz hw).1 hzw
    obtain ⟨hk', hm⟩ := sees_translate_mem (h := h) (hol := hol) hk a b
    simpa [e, mul_assoc] using mul_mem (sees_mem (h := h) (hol := hol) hl hk') hm
  have hstrip : ∀ i : gridStrips, ∃ (k : ℤ × ℤ) (S : Set (ℝ × ℝ)), Convex ℝ S ∧ IsOpen S ∧
      S ⊆ gridStrips ∧ (i : ℝ × ℝ) ∈ S ∧ gridPoint k ∈ S ∧ ∀ w ∈ S, Sees k w := by
    rintro ⟨i, ⟨n, hn⟩ | ⟨n, hn⟩⟩
    · exact ⟨(n, 0), _, convex_column n, isOpen_lt (by fun_prop) continuous_const,
        column_subset n, hn, by simp [gridPoint], fun w hw => Or.inr hw⟩
    · exact ⟨(0, n), _, convex_row n, isOpen_lt (by fun_prop) continuous_const,
        row_subset n, hn, by simp [gridPoint], fun w hw => Or.inl hw⟩
  choose k₀ S hSconv hSopen hSU hSmem hSk hSsees using hstrip
  let W : gridStrips → Set (ℝ × ℝ) := fun i => Metric.ball (i : ℝ × ℝ) (1 / 4) ∩ S i
  have hWmem : ∀ i : gridStrips, (i : ℝ × ℝ) ∈ W i := fun i => ⟨by simp, hSmem i⟩
  have hWconv : ∀ i, Convex ℝ (W i) := fun i => (convex_ball _ _).inter (hSconv i)
  have hWU : ∀ i, W i ⊆ gridStrips := fun i => inter_subset_right.trans (hSU i)
  have hWopen : ∀ i, IsOpen (W i) := fun i => Metric.isOpen_ball.inter (hSopen i)
  have hWinj : ∀ z, InjOn Ψ (W z) := by
    intro z u hu w hw huw
    obtain ⟨a, b, rfl⟩ := (h.apply_eq_iff u w (hWU z hu) (hWU z hw)).1 huw
    have hd : dist (u + gridPoint (2 * a, b)) u < 1 / 2 :=
      (dist_triangle_right _ _ (z : ℝ × ℝ)).trans_lt
        (by linarith [Metric.mem_ball.1 hu.1, Metric.mem_ball.1 hw.1])
    rw [dist_eq_norm, add_sub_cancel_left, Prod.norm_def, max_lt_iff] at hd
    have ha : a = 0 := by
      by_contra ha
      have h2 : (1 : ℝ) ≤ |((2 * a : ℤ) : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs (by omega)
      have := hd.1
      rw [Real.norm_eq_abs] at this
      simp only [gridPoint] at this
      linarith
    have hb : b = 0 := by
      by_contra hb
      have h2 : (1 : ℝ) ≤ |(b : ℝ)| := by
        rw [← Int.cast_abs]
        exact_mod_cast Int.one_le_abs hb
      have := hd.2
      rw [Real.norm_eq_abs] at this
      simp only [gridPoint] at this
      linarith
    simp [ha, hb, gridPoint]
  have htrans : ∀ (a b c : X) (p : Path.Homotopic.Quotient a b) (q : Path.Homotopic.Quotient b c),
      R a b p → R b c q → R a c (p.trans q) := by
    intro a b c p q hp hq z hz z' hz' hza hzc k k' hk hk' r hr
    obtain ⟨w, hw, hwb⟩ := h.exists_apply_eq b
    obtain ⟨l, hl⟩ := exists_sees hw
    induction p using Path.Homotopic.Quotient.ind with | mk p₁ =>
    induction q using Path.Homotopic.Quotient.ind with | mk q₁ =>
    have := mul_mem (hp z hz w hw hza hwb k l hk hl p₁ rfl)
      (hq w hw z' hz' hwb hzc l k' hl hk' q₁ rfl)
    rw [← Path.Homotopic.Quotient.mk_trans] at hr
    rw [hol.map_homotopic (Path.Homotopic.Quotient.eq.1 hr), hol.map_trans]
    simpa [mul_assoc] using this
  have hlocal : ∀ (i : gridStrips) (a b : X) (p : Path a b), range p ⊆ Ψ '' W i →
      R a b (Path.Homotopic.Quotient.mk p) := by
    intro i a b p hp z hz z' hz' hza hzb k k' hk hk' r hr
    rw [hol.map_homotopic (Path.Homotopic.Quotient.eq.1 hr)]
    choose f hfW hf using fun t => hp (mem_range_self t)
    have hfc : Continuous f := continuous_def.2 fun O hO => by
      have he : f ⁻¹' O = p ⁻¹' (Ψ '' (O ∩ W i)) := by
        ext t
        refine ⟨fun ht => ⟨f t, ⟨ht, hfW t⟩, hf t⟩, fun ⟨u, hu, hut⟩ => ?_⟩
        show f t ∈ O
        rw [hWinj i (hfW t) hu.2 ((hf t).trans hut.symm)]
        exact hu.1
      rw [he]
      exact (h.isOpen_image _ (inter_subset_right.trans (hWU i))
        (hO.inter (hWopen i))).preimage p.continuous
    have hp' : hol.toFun p = h.segValue hol (f 0) (f 1) :=
      toFun_eq_segValue (hWconv i) (hWU i) p f hfc hfW hf
    have hmid : hol.toFun p = (e (k₀ i) (f 0))⁻¹ * e (k₀ i) (f 1) := by
      rw [hp', eq_inv_mul_iff_mul_eq, mul_assoc,
        segValue_mul (hSconv i) (hSU i) (hSk i) (hfW 0).2 (hfW 1).2]
    have h0 := change k (k₀ i) hz (hWU i (hfW 0)) (by rw [hza, hf, p.source]) hk
      (hSsees i _ (hfW 0).2)
    have h1 := change k' (k₀ i) hz' (hWU i (hfW 1)) (by rw [hzb, hf, p.target]) hk'
      (hSsees i _ (hfW 1).2)
    have := mul_mem (inv_mem h0) h1
    rw [hmid]
    simpa [e, mul_assoc] using this
  have key : R _ _ (Path.Homotopic.Quotient.mk γ) :=
    PlanarMatching.PathClass.induction_of_local (U := fun i : gridStrips => Ψ '' W i)
      (fun i => h.isOpen_image _ (hWU i) (hWopen i))
      (fun y => by
        obtain ⟨z, hz, rfl⟩ := h.exists_apply_eq y
        exact ⟨⟨z, hz⟩, z, hWmem ⟨z, hz⟩, rfl⟩) htrans hlocal _
  have he0 : e (0, 0) (gridPoint (0, 0)) = 1 := by
    simp [e, corner, segValue_self (gridPoint_mem_gridStrips _)]
  simpa [he0] using key _ (gridPoint_mem_gridStrips (0, 0)) _ (gridPoint_mem_gridStrips (0, 0))
    rfl rfl (0, 0) (0, 0) (Or.inl (by simp [gridPoint])) (Or.inl (by simp [gridPoint])) γ rfl

/-- The plane less the centres is path connected. -/
theorem isPathConnected_gridStrips : IsPathConnected gridStrips := by
  refine ⟨gridPoint (0, 0), gridPoint_mem_gridStrips _, fun {z} hz => ?_⟩
  have seg : ∀ {K : Set (ℝ × ℝ)}, Convex ℝ K → K ⊆ gridStrips → ∀ {a b : ℝ × ℝ}, a ∈ K → b ∈ K →
      JoinedIn gridStrips a b := fun hK hKU a b ha hb =>
    JoinedIn.of_segment_subset ((hK.segment_subset ha hb).trans hKU)
  obtain ⟨k, hk⟩ := exists_sees hz
  refine (seg (convex_row 0) (row_subset 0) (b := gridPoint (k.1, 0))
    (by simp [gridPoint]) (by simp [gridPoint])).trans
    ((seg (convex_column k.1) (column_subset k.1) (b := gridPoint k)
      (by simp [gridPoint]) (by simp [gridPoint])).trans ?_)
  rcases hk with hk | hk
  · exact seg (convex_row k.2) (row_subset k.2) (by simp [gridPoint]) hk
  · exact seg (convex_column k.1) (column_subset k.1) (by simp [gridPoint]) hk

include h in
/-- The space is path connected. -/
theorem joined_origin (y : X) : Joined (Ψ (gridPoint (0, 0))) y := by
  obtain ⟨z, hz, rfl⟩ := h.exists_apply_eq y
  exact ((isPathConnected_gridStrips.image' h.continuousOn).joinedIn _
    (mem_image_of_mem Ψ (gridPoint_mem_gridStrips _)) _ (mem_image_of_mem Ψ hz)).joined

variable (h hol) in
/-- The value round the square with lower left corner `k`, from that corner. -/
def square (k : ℤ × ℤ) : G :=
  h.segValue hol (gridPoint k) (gridPoint (k + (1, 0))) *
    h.segValue hol (gridPoint (k + (1, 0))) (gridPoint (k + (1, 1))) *
    h.segValue hol (gridPoint (k + (1, 1))) (gridPoint (k + (0, 1))) *
    h.segValue hol (gridPoint (k + (0, 1))) (gridPoint k)

/-- The two square boundaries in the three segments. -/
theorem segValue_square :
    h.square hol (0, 0) =
        h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)) *
          h.segValue hol (gridPoint (1, 0)) (gridPoint (1, 1)) *
          (h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)))⁻¹ *
          (h.segValue hol (gridPoint (0, 0)) (gridPoint (0, 1)))⁻¹ ∧
      h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)) * h.square hol (1, 0) *
          (h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)))⁻¹ =
        h.segValue hol (gridPoint (0, 0)) (gridPoint (2, 0)) *
          h.segValue hol (gridPoint (0, 0)) (gridPoint (0, 1)) *
          (h.segValue hol (gridPoint (0, 0)) (gridPoint (2, 0)))⁻¹ *
          (h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)) *
            h.segValue hol (gridPoint (1, 0)) (gridPoint (1, 1)) *
            (h.segValue hol (gridPoint (0, 0)) (gridPoint (1, 0)))⁻¹)⁻¹ := by
  have top := fun i j => row_shift (h := h) (hol := hol) 0 1 0 i j
  have right := column_shift (h := h) (hol := hol) 1 0 0 0 1
  simp only [zero_add, mul_zero, mul_one, add_zero] at top right
  have back : ∀ i j : ℤ, h.segValue hol (gridPoint (j, 0)) (gridPoint (i, 0)) =
      (h.segValue hol (gridPoint (i, 0)) (gridPoint (j, 0)))⁻¹ := fun i j =>
    segValue_symm (convex_row 0) (row_subset 0) (by simp [gridPoint]) (by simp [gridPoint])
  have down : ∀ m : ℤ, h.segValue hol (gridPoint (m, 1)) (gridPoint (m, 0)) =
      (h.segValue hol (gridPoint (m, 0)) (gridPoint (m, 1)))⁻¹ := fun m =>
    segValue_symm (convex_column m) (column_subset m) (by simp [gridPoint]) (by simp [gridPoint])
  constructor
  · simp only [square, Prod.mk_add_mk, zero_add]
    rw [top, back 0 1, down 0]
  · simp only [square, Prod.mk_add_mk, add_zero, zero_add]
    norm_num
    rw [top, back 1 2, down 1, right, ← row_mul (h := h) (hol := hol) 0 0 1 2]
    group

/-- The part of the square of side two round the centre of the square at `k` on the side `ν`. -/
def halfSquare (k : ℤ × ℤ) (ν : ℝ × ℝ) : Set (ℝ × ℝ) :=
  {w | 0 < ν.1 * (w.1 - (k.1 + 1 / 2)) + ν.2 * (w.2 - (k.2 + 1 / 2))} ∩
    Metric.ball ((k.1 : ℝ) + 1 / 2, (k.2 : ℝ) + 1 / 2) 1

theorem convex_halfSquare (k : ℤ × ℤ) (ν : ℝ × ℝ) : Convex ℝ (halfSquare k ν) := by
  refine Convex.inter ?_ (convex_ball _ _)
  have : {w : ℝ × ℝ | 0 < ν.1 * (w.1 - (k.1 + 1 / 2)) + ν.2 * (w.2 - (k.2 + 1 / 2))} =
      {w | ν.1 * (k.1 + 1 / 2) + ν.2 * (k.2 + 1 / 2) < ν.1 * w.1 + ν.2 * w.2} := by
    ext w; simp only [mem_ofPred_eq]; constructor <;> intro hw <;> linarith
  rw [this]
  exact convex_halfSpace_gt ⟨fun x y => by simp; ring, fun a x => by simp; ring⟩ _

theorem halfSquare_subset (k : ℤ × ℤ) (ν : ℝ × ℝ) : halfSquare k ν ⊆ gridStrips := by
  rintro w ⟨hν, hw⟩
  by_contra hn
  obtain ⟨a, b, rfl⟩ := notMem_gridStrips_iff.1 hn
  rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq, abs_lt, abs_lt] at hw
  have ha : (a : ℝ) < k.1 + 1 ∧ (k.1 : ℝ) < a + 1 := ⟨by linarith [hw.1.2], by linarith [hw.1.1]⟩
  have hb : (b : ℝ) < k.2 + 1 ∧ (k.2 : ℝ) < b + 1 := ⟨by linarith [hw.2.2], by linarith [hw.2.1]⟩
  norm_cast at ha hb
  obtain rfl : a = k.1 := by omega
  obtain rfl : b = k.2 := by omega
  simp at hν

theorem mem_halfSquare {k : ℤ × ℤ} {ν : ℝ × ℝ} {u v : ℝ} (hu : |u| < 1) (hv : |v| < 1)
    (hp : 0 < ν.1 * u + ν.2 * v) :
    ((k.1 : ℝ) + 1 / 2 + u, (k.2 : ℝ) + 1 / 2 + v) ∈ halfSquare k ν := by
  refine ⟨by simpa using hp, ?_⟩
  simpa [Prod.dist_eq, Real.dist_eq] using And.intro hu hv

theorem segValue_halfSquare (k : ℤ × ℤ) (ν : ℝ × ℝ) {a b c : ℝ × ℝ} (ha : a ∈ halfSquare k ν)
    (hb : b ∈ halfSquare k ν) (hc : c ∈ halfSquare k ν) :
    h.segValue hol a b * h.segValue hol b c = h.segValue hol a c :=
  segValue_mul (convex_halfSquare k ν) (halfSquare_subset k ν) ha hb hc

/-- The signs of the cosine and sine on the four quarters of a turn. -/
theorem quarter_signs {t : ℝ} (h0 : 0 ≤ t) (h1 : t ≤ 1) :
    (t ≤ 1 / 4 → 0 < Real.cos (2 * π * t) + Real.sin (2 * π * t)) ∧
      (1 / 4 ≤ t → t ≤ 1 / 2 → 0 < -Real.cos (2 * π * t) + Real.sin (2 * π * t)) ∧
      (1 / 2 ≤ t → t ≤ 3 / 4 → 0 < -Real.cos (2 * π * t) + -Real.sin (2 * π * t)) ∧
      (3 / 4 ≤ t → 0 < Real.cos (2 * π * t) + -Real.sin (2 * π * t)) := by
  have hp := Real.pi_pos
  have hone := Real.sin_sq_add_cos_sq (2 * π * t)
  refine ⟨fun hq => ?_, fun hq hm => ?_, fun hm hq => ?_, fun hq => ?_⟩
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * t) (by positivity) (by nlinarith)
    have := Real.cos_nonneg_of_mem_Icc (x := 2 * π * t) ⟨by nlinarith, by nlinarith⟩
    nlinarith
  · have := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * t) (by positivity) (by nlinarith)
    have := Real.cos_nonpos_of_pi_div_two_le_of_le (x := 2 * π * t) (by nlinarith) (by nlinarith)
    nlinarith
  · have hs := Real.sin_nonneg_of_nonneg_of_le_pi (x := 2 * π * t - π) (by nlinarith) (by nlinarith)
    have hc := Real.cos_nonneg_of_mem_Icc (x := 2 * π * t - π) ⟨by nlinarith, by nlinarith⟩
    rw [Real.sin_sub_pi] at hs
    rw [Real.cos_sub_pi] at hc
    nlinarith
  · have hs := Real.sin_nonpos_of_nonpos_of_neg_pi_le (x := 2 * π * t - 2 * π) (by nlinarith)
      (by nlinarith)
    have hc := Real.cos_nonneg_of_mem_Icc (x := 2 * π * t - 2 * π) ⟨by nlinarith, by nlinarith⟩
    rw [Real.sin_sub_two_pi] at hs
    rw [Real.cos_sub_two_pi] at hc
    nlinarith

/-- The point at angle `2 π t` on the circle of radius `r` round the centre of the square. -/
def circlePoint (k : ℤ × ℤ) (r t : ℝ) : ℝ × ℝ :=
  (k.1 + 1 / 2 + r * Real.cos (2 * π * t), k.2 + 1 / 2 + r * Real.sin (2 * π * t))

theorem toFun_arc {k : ℤ × ℤ} {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {y : X} {γ : Path y y}
    (hγ : ∀ t : I, Ψ (circlePoint k r t) = γ t) (ν : ℝ × ℝ) {a b : I} (hab : a ≤ b)
    (hpos : ∀ t : ℝ, (a : ℝ) ≤ t → t ≤ b →
      0 < ν.1 * Real.cos (2 * π * t) + ν.2 * Real.sin (2 * π * t)) :
    hol.toFun (γ.subpath a b) = h.segValue hol (circlePoint k r a) (circlePoint k r b) := by
  have hmem : ∀ t : ℝ, (a : ℝ) ≤ t → t ≤ b → circlePoint k r t ∈ halfSquare k ν := by
    intro t h1 h2
    refine mem_halfSquare ?_ ?_ (by have := hpos t h1 h2; nlinarith)
    · rw [abs_mul, abs_of_pos hr0]; nlinarith [Real.abs_cos_le_one (2 * π * t)]
    · rw [abs_mul, abs_of_pos hr0]; nlinarith [Real.abs_sin_le_one (2 * π * t)]
  let f : I → ℝ × ℝ := fun t => circlePoint k r ((1 - (t : ℝ)) * a + t * b)
  have hval : ∀ t : I, Ψ (f t) = γ.subpath a b t := fun t => by
    rw [show γ.subpath a b t = γ (Icc.convexComb a b t) from rfl, ← hγ (Icc.convexComb a b t),
      Icc.coe_convexComb]
  have := toFun_eq_segValue (h := h) (hol := hol) (convex_halfSquare k ν) (halfSquare_subset k ν)
    (γ.subpath a b) f (by unfold f circlePoint; fun_prop)
    (fun t => hmem _ (by nlinarith [t.2.1, t.2.2, Subtype.coe_le_coe.2 hab])
      (by nlinarith [t.2.1, t.2.2, Subtype.coe_le_coe.2 hab])) hval
  simpa [f] using this

/-- **The circle round a centre is a conjugate of the square boundary.** -/
theorem toFun_circle (k : ℤ × ℤ) {r : ℝ} (hr0 : 0 < r) (hr : r < 1 / 2) {y : X} (γ : Path y y)
    (hγ : ∀ t : I, Ψ (circlePoint k r t) = γ t) :
    hol.toFun γ =
      (h.segValue hol (gridPoint k) (gridPoint (k + (1, 0))) *
        h.segValue hol (gridPoint (k + (1, 0))) (circlePoint k r 0))⁻¹ *
      h.square hol k *
      (h.segValue hol (gridPoint k) (gridPoint (k + (1, 0))) *
        h.segValue hol (gridPoint (k + (1, 0))) (circlePoint k r 0)) := by
  have split : ∀ a b d : I,
      hol.toFun (γ.subpath a b) * hol.toFun (γ.subpath b d) = hol.toFun (γ.subpath a d) :=
    fun a b d => by
      rw [← hol.map_trans, hol.map_homotopic ⟨Path.Homotopy.subpathTransSubpath γ a b d⟩]
  let q : I := ⟨1 / 4, by norm_num, by norm_num⟩
  let m : I := ⟨1 / 2, by norm_num, by norm_num⟩
  let q' : I := ⟨3 / 4, by norm_num, by norm_num⟩
  have h1 := toFun_arc (h := h) (hol := hol) hr0 hr hγ (1, 1) (a := 0) (b := q)
    (Subtype.coe_le_coe.1 (by norm_num [q])) fun t ha hb => by
      simp only [q, Icc.coe_zero] at ha hb
      simpa using (quarter_signs ha (by linarith)).1 hb
  have h2 := toFun_arc (h := h) (hol := hol) hr0 hr hγ (-1, 1) (a := q) (b := m)
    (Subtype.coe_le_coe.1 (by norm_num [q, m])) fun t ha hb => by
      simp only [q, m] at ha hb
      simpa using (quarter_signs (t := t) (by linarith) (by linarith)).2.1 ha hb
  have h3 := toFun_arc (h := h) (hol := hol) hr0 hr hγ (-1, -1) (a := m) (b := q')
    (Subtype.coe_le_coe.1 (by norm_num [q', m])) fun t ha hb => by
      simp only [q', m] at ha hb
      simpa using (quarter_signs (t := t) (by linarith) (by linarith)).2.2.1 ha hb
  have h4 := toFun_arc (h := h) (hol := hol) hr0 hr hγ (1, -1) (a := q') (b := 1)
    (Subtype.coe_le_coe.1 (by norm_num [q'])) fun t ha hb => by
      simp only [q', Icc.coe_one] at ha hb
      simpa using (quarter_signs (t := t) (by linarith) hb).2.2.2 ha
  rw [hol.toFun_congr γ (γ.subpath 0 1) (fun t => by simp [Path.subpath_zero_one]),
    ← split 0 q' 1, ← split 0 m q', ← split 0 q m, h1, h2, h3, h4]
  rw [show circlePoint k r (1 : I) = circlePoint k r 0 by simp [circlePoint],
    show circlePoint k r (0 : I) = circlePoint k r 0 by simp]
  set e := circlePoint k r 0 with he
  set n := circlePoint k r q with hn
  set w := circlePoint k r m with hw
  set d := circlePoint k r q' with hd
  have me : ∀ ν : ℝ × ℝ, 0 < ν.1 → e ∈ halfSquare k ν := fun ν hs => by
    simpa [he, circlePoint] using mem_halfSquare (k := k) (ν := ν) (u := r) (v := 0)
      (by rw [abs_of_pos hr0]; linarith) (by simp) (by simp; positivity)
  have mn : ∀ ν : ℝ × ℝ, 0 < ν.2 → n ∈ halfSquare k ν := fun ν hs => by
    simpa [hn, q, circlePoint, show 2 * π * 4⁻¹ = π / 2 by ring] using
      mem_halfSquare (k := k) (ν := ν) (u := 0) (v := r)
        (by simp) (by rw [abs_of_pos hr0]; linarith) (by simp; positivity)
  have mw : ∀ ν : ℝ × ℝ, ν.1 < 0 → w ∈ halfSquare k ν := fun ν hs => by
    simpa [hw, m, circlePoint, show 2 * π * 2⁻¹ = π by ring] using
      mem_halfSquare (k := k) (ν := ν) (u := -r) (v := 0)
        (by rw [abs_neg, abs_of_pos hr0]; linarith) (by simp) (by simp; nlinarith)
  have md : ∀ ν : ℝ × ℝ, ν.2 < 0 → d ∈ halfSquare k ν := fun ν hs => by
    simpa [hd, q', circlePoint, show 2 * π * (3 / 4) = π / 2 + π by ring] using
      mem_halfSquare (k := k) (ν := ν) (u := 0) (v := -r)
        (by simp) (by rw [abs_neg, abs_of_pos hr0]; linarith) (by simp; nlinarith)
  set O := gridPoint k with hO
  set B := gridPoint (k + (1, 0)) with hB
  set T := gridPoint (k + (1, 1)) with hT
  set L := gridPoint (k + (0, 1)) with hL
  have mO : ∀ ν : ℝ × ℝ, ν.1 + ν.2 < 0 → O ∈ halfSquare k ν := fun ν hs => by
    convert mem_halfSquare (k := k) (ν := ν) (u := -(1 / 2)) (v := -(1 / 2)) (by norm_num)
      (by norm_num) (by linarith) using 1
    simp [hO, gridPoint]
  have mB : ∀ ν : ℝ × ℝ, ν.2 < ν.1 → B ∈ halfSquare k ν := fun ν hs => by
    convert mem_halfSquare (k := k) (ν := ν) (u := 1 / 2) (v := -(1 / 2)) (by norm_num)
      (by norm_num) (by linarith) using 1
    simp [hB, gridPoint]; ring
  have mT : ∀ ν : ℝ × ℝ, 0 < ν.1 + ν.2 → T ∈ halfSquare k ν := fun ν hs => by
    convert mem_halfSquare (k := k) (ν := ν) (u := 1 / 2) (v := 1 / 2) (by norm_num)
      (by norm_num) (by linarith) using 1
    simp [hT, gridPoint]; constructor <;> ring
  have mL : ∀ ν : ℝ × ℝ, ν.1 < ν.2 → L ∈ halfSquare k ν := fun ν hs => by
    convert mem_halfSquare (k := k) (ν := ν) (u := -(1 / 2)) (v := 1 / 2) (by norm_num)
      (by norm_num) (by linarith) using 1
    simp [hL, gridPoint]; ring
  -- each quarter through its corner, two corners along a side
  rw [← segValue_halfSquare k (1, 1) (me _ (by norm_num)) (mT _ (by norm_num)) (mn _ (by norm_num)),
    ← segValue_halfSquare k (-1, 1) (mn _ (by norm_num)) (mL _ (by norm_num)) (mw _ (by norm_num)),
    ← segValue_halfSquare k (-1, -1) (mw _ (by norm_num)) (mO _ (by norm_num))
      (md _ (by norm_num)),
    ← segValue_halfSquare k (1, -1) (md _ (by norm_num)) (mB _ (by norm_num)) (me _ (by norm_num))]
  have e1 := segValue_halfSquare (h := h) (hol := hol) k (0, 1) (mT _ (by norm_num))
    (mn _ (by norm_num)) (mL _ (by norm_num))
  have e2 := segValue_halfSquare (h := h) (hol := hol) k (-1, 0) (mL _ (by norm_num))
    (mw _ (by norm_num)) (mO _ (by norm_num))
  have e3 := segValue_halfSquare (h := h) (hol := hol) k (0, -1) (mO _ (by norm_num))
    (md _ (by norm_num)) (mB _ (by norm_num))
  have e4 := segValue_halfSquare (h := h) (hol := hol) k (1, 0) (mB _ (by norm_num))
    (me _ (by norm_num)) (mT _ (by norm_num))
  simp only [square, ← hO, ← hB, ← hT, ← hL]
  rw [← e1, ← e2, ← e3, ← e4]
  group

end IsTorusUnrolling

/-- **Across a band.** The loops on two levels of a band differ by the path across it. -/
theorem toFun_band {Y : Type} [TopologicalSpace Y] (hol : PathTransport Y G)
    (b : Circle × ℝ → Y) (hb : ContinuousOn b {p | |p.2| < 1}) {s s' : ℝ} (hs : |s| < 1)
    (hs' : |s'| < 1) {x x' : Y} (γ : Path x x) (γ' : Path x' x') (δ : Path x x')
    (hγ : ∀ t : I, b (Circle.exp (2 * π * t), s) = γ t)
    (hγ' : ∀ t : I, b (Circle.exp (2 * π * t), s') = γ' t)
    (hδ : ∀ t : I, b (1, (1 - t) * s + t * s') = δ t) :
    hol.toFun γ * hol.toFun δ = hol.toFun δ * hol.toFun γ' := by
  set V : Set (ℝ × ℝ) := {p | |p.2| < 1} with hV
  have hVc : Convex ℝ V := by
    have : V = (LinearMap.snd ℝ ℝ ℝ) ⁻¹' Metric.ball (0 : ℝ) 1 := by
      ext z; simp [hV]
    exact this ▸ (convex_ball _ _).linear_preimage _
  let F : C(V, Y) := ⟨fun p => b (Circle.exp (2 * π * p.1.1), p.1.2),
    hb.comp_continuous (by fun_prop) fun p => p.2⟩
  have val : ∀ (a c : V) {y y' : Y} (p : Path y y'),
      (∀ t : I, F ⟨(1 - (t : ℝ)) • (a : ℝ × ℝ) + (t : ℝ) • (c : ℝ × ℝ),
        hVc a.2 c.2 (sub_nonneg.2 t.2.2) t.2.1 (sub_add_cancel _ _)⟩ = p t) →
      hol.toFun p = segVal (hol.comap F) (a : ℝ × ℝ) c := by
    intro a c y y' p hp
    obtain ⟨ε, hε⟩ := exists_isStraight a c (hVc.segment_subset a.2 c.2)
    rw [segVal_eq _ hε]
    refine hol.toFun_congr _ _ fun t => ?_
    rw [← hp t]
    exact congrArg F (Subtype.ext (hε t).symm)
  have m0 : ((0 : ℝ), s) ∈ V := hs
  have m1 : ((1 : ℝ), s) ∈ V := hs
  have m0' : ((0 : ℝ), s') ∈ V := hs'
  have m1' : ((1 : ℝ), s') ∈ V := hs'
  have e1 : hol.toFun γ = segVal (hol.comap F) ((0 : ℝ), s) (1, s) :=
    val ⟨_, m0⟩ ⟨_, m1⟩ γ fun t => by rw [← hγ t]; simp [F]; congr 2; ring_nf
  have e2 : hol.toFun γ' = segVal (hol.comap F) ((0 : ℝ), s') (1, s') :=
    val ⟨_, m0'⟩ ⟨_, m1'⟩ γ' fun t => by rw [← hγ' t]; simp [F]; congr 2; ring_nf
  have e3 : hol.toFun δ = segVal (hol.comap F) ((0 : ℝ), s) (0, s') :=
    val ⟨_, m0⟩ ⟨_, m0'⟩ δ fun t => by rw [← hδ t]; simp [F]
  have e4 : hol.toFun δ = segVal (hol.comap F) ((1 : ℝ), s) (1, s') :=
    val ⟨_, m1⟩ ⟨_, m1'⟩ δ fun t => by
      have ht : 2 * π * ((1 - (t : ℝ)) * 1 + t * 1) = 2 * π := by ring
      rw [← hδ t]
      simp [F]
  calc hol.toFun γ * hol.toFun δ
      = segVal (hol.comap F) ((0 : ℝ), s) (1, s') := by
        rw [e1, e4, segVal_mul hVc subset_rfl m0 m1 m1']
    _ = hol.toFun δ * hol.toFun γ' := by rw [e3, e2, segVal_mul hVc subset_rfl m0 m0' m1']

end Manifold3.SeifertIsotopy

end
