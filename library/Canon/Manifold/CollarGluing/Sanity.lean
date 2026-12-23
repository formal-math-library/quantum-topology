/-
Tests for collar-gluings as data and for the open cover that a collar-gluing records.
-/
import Canon.Manifold.CollarGluing
import Canon.FactorizationHomology.CollarGluing.Sanity

/-!
# Tests for collar-gluings and their covers

* A collar-gluing is a real function with the property `IsCollarGluing`, and every such function
  is the map of a collar-gluing (`CollarGluing.isCollarGluing`,
  `CollarGluing.exists_toContinuousMap_eq_iff`).
* The two pieces are open, cover the manifold and meet in the collar, which is the product of
  the core with a line; all level sets over the open interval are homeomorphic to the core; the
  core is closed and lies in both pieces; the pieces are manifolds of the dimension of `M` and
  the core is one of dimension one less.
* Examples: the product of a manifold with the line, cut along the line, in two forms: clamped
  to the interval, with pieces `M₀ × (-∞, 1)` and `M₀ × (-1, ∞)`, and squeezed into the open
  interval, where both pieces are the whole manifold; the circle cut by its height into two
  arcs; a disjoint union cut into its summands, with empty core.
* Non-examples: a constant function `0`, the identity of the line, the plane as a manifold of
  dimension `1`, a point as a manifold of dimension `1`, the line with a doubled point.
* Reversing the interval exchanges the two pieces and keeps the core.
-/

namespace Manifold

namespace CollarGluing

open Set FactorizationHomology

variable {n : ℕ} {M : Type*} [TopologicalSpace M]

/-! ### The link with the property of real functions -/

/-- The map of a collar-gluing has the property `IsCollarGluing`. -/
theorem isCollarGluing (c : CollarGluing n M) : IsCollarGluing n c.toContinuousMap :=
  haveI := c.t2Space
  haveI := c.secondCountableTopology
  ⟨⟨c.t2Space, c.secondCountableTopology, c.nonempty_chartedSpace⟩, c.mem_Icc,
    ⟨inferInstance, inferInstance, c.nonempty_chartedSpace_zero⟩, c.exists_trivialization⟩

/-- A real function with the property `IsCollarGluing`, as a collar-gluing. -/
def ofIsCollarGluing {f : C(M, ℝ)} (h : IsCollarGluing n f) : CollarGluing n M where
  toContinuousMap := f
  mem_Icc := h.2.1
  t2Space := h.1.1
  secondCountableTopology := h.1.2.1
  nonempty_chartedSpace := h.1.2.2
  nonempty_chartedSpace_zero := h.2.2.1.2.2
  exists_trivialization := h.2.2.2

/-- The maps of the collar-gluings of `M` are exactly the real functions on `M` with the
property `IsCollarGluing`. -/
theorem exists_toContinuousMap_eq_iff (f : C(M, ℝ)) :
    (∃ c : CollarGluing n M, c.toContinuousMap = f) ↔ IsCollarGluing n f :=
  ⟨fun ⟨c, hc⟩ => hc ▸ c.isCollarGluing, fun h => ⟨ofIsCollarGluing h, rfl⟩⟩

/-- A collar-gluing is determined by its map. -/
theorem toContinuousMap_injective :
    Function.Injective (toContinuousMap : CollarGluing n M → C(M, ℝ)) := by
  rintro ⟨f, _, _, _, _, _, _⟩ ⟨g, _, _, _, _, _, _⟩ h
  cases h
  rfl

/-! ### The cover -/

/-- The first piece is the part of `M` below the level `1`. -/
theorem left_eq (c : CollarGluing n M) : c.left = {x | c.toContinuousMap x < 1} := by
  ext x
  exact ⟨fun h => h.2, fun h => ⟨(c.mem_Icc x).1, h⟩⟩

/-- The second piece is the part of `M` above the level `-1`. -/
theorem right_eq (c : CollarGluing n M) : c.right = {x | -1 < c.toContinuousMap x} := by
  ext x
  exact ⟨fun h => h.1, fun h => ⟨h, (c.mem_Icc x).2⟩⟩

/-- The first piece is open. -/
theorem isOpen_left (c : CollarGluing n M) : IsOpen c.left :=
  c.isCollarGluing.isOpen_preimage_Ico

/-- The second piece is open. -/
theorem isOpen_right (c : CollarGluing n M) : IsOpen c.right :=
  c.isCollarGluing.isOpen_preimage_Ioc

/-- The two pieces cover `M`. -/
theorem left_union_right (c : CollarGluing n M) : c.left ∪ c.right = univ :=
  c.isCollarGluing.preimage_Ico_union_preimage_Ioc

/-- The two pieces meet in the collar, the part of `M` strictly between the levels `-1` and
`1`. -/
theorem left_inter_right (c : CollarGluing n M) :
    c.left ∩ c.right = c.toContinuousMap ⁻¹' Ioo (-1 : ℝ) 1 :=
  preimage_Ico_inter_preimage_Ioc c.toContinuousMap

/-- The overlap of the two pieces is the product of the core with a line. -/
theorem nonempty_homeomorph_left_inter_right (c : CollarGluing n M) :
    Nonempty (↥(c.left ∩ c.right) ≃ₜ c.core × ℝ) := by
  obtain ⟨φ⟩ := c.isCollarGluing.nonempty_homeomorph_prod_real
  exact ⟨(Homeomorph.setCongr c.left_inter_right).trans φ⟩

/-- The core lies in both pieces. -/
theorem core_subset_left_inter_right (c : CollarGluing n M) : c.core ⊆ c.left ∩ c.right := by
  intro x hx
  have h0 : c.toContinuousMap x = 0 := hx
  refine ⟨?_, ?_⟩
  · change c.toContinuousMap x ∈ Ico (-1 : ℝ) 1
    rw [h0]
    constructor <;> norm_num
  · change c.toContinuousMap x ∈ Ioc (-1 : ℝ) 1
    rw [h0]
    constructor <;> norm_num

/-- The core is closed. -/
theorem isClosed_core (c : CollarGluing n M) : IsClosed c.core :=
  isClosed_singleton.preimage c.toContinuousMap.continuous

/-- Every level set of a collar-gluing over the open interval is homeomorphic to the core. -/
theorem nonempty_homeomorph_preimage_core (c : CollarGluing n M) (t : ℝ)
    (ht : t ∈ Ioo (-1 : ℝ) 1) : Nonempty ((c.toContinuousMap ⁻¹' {t}) ≃ₜ c.core) :=
  c.isCollarGluing.nonempty_fibre_homeomorph ht

/-- The pieces of a collar-gluing of a manifold of dimension `n` are manifolds of dimension
`n`, and the core is a manifold of dimension `n - 1`. -/
theorem isManifold_left_right_core (c : CollarGluing n M) :
    IsCollarGluing.IsManifold n c.left ∧ IsCollarGluing.IsManifold n c.right ∧
      IsCollarGluing.IsManifold (n - 1) c.core :=
  ⟨c.isCollarGluing.isManifold_pieces.1, c.isCollarGluing.isManifold_pieces.2.1,
    c.isCollarGluing.2.2.1⟩

/-- If the map never takes the value `1`, the first piece is all of `M`; if it never takes the
value `-1`, the second piece is. -/
theorem left_eq_univ_iff (c : CollarGluing n M) :
    c.left = univ ↔ ∀ x, c.toContinuousMap x ≠ 1 := by
  rw [left_eq, eq_univ_iff_forall]
  exact forall_congr' fun x => ⟨fun h => h.ne, fun h => lt_of_le_of_ne (c.mem_Icc x).2 h⟩

theorem right_eq_univ_iff (c : CollarGluing n M) :
    c.right = univ ↔ ∀ x, c.toContinuousMap x ≠ -1 := by
  rw [right_eq, eq_univ_iff_forall]
  exact forall_congr' fun x =>
    ⟨fun h => (ne_of_lt h).symm, fun h => lt_of_le_of_ne (c.mem_Icc x).1 (Ne.symm h)⟩

/-- A collar-gluing of a manifold of dimension `0`, a countable discrete space, has empty core:
the manifold is the disjoint union of its two pieces. -/
theorem core_eq_empty_of_zero (c : CollarGluing 0 M) : c.core = ∅ := by
  have h := (isCollarGluing_zero_iff c.toContinuousMap).1 c.isCollarGluing
  ext x
  simp only [core, mem_preimage, mem_singleton_iff, mem_empty_iff_false, iff_false]
  intro h0
  rcases h.2 x with h1 | h1 <;> rw [h1] at h0 <;> norm_num at h0

/-! ### Reversal -/

/-- The collar-gluing with the interval reversed. -/
def neg (c : CollarGluing n M) : CollarGluing n M :=
  ofIsCollarGluing c.isCollarGluing.neg

/-- Reversing the interval exchanges the two pieces and keeps the core. -/
theorem neg_left (c : CollarGluing n M) : c.neg.left = c.right := by
  ext x
  change -c.toContinuousMap x ∈ Ico (-1 : ℝ) 1 ↔ c.toContinuousMap x ∈ Ioc (-1 : ℝ) 1
  simp only [mem_Ico, mem_Ioc]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem neg_right (c : CollarGluing n M) : c.neg.right = c.left := by
  ext x
  change -c.toContinuousMap x ∈ Ioc (-1 : ℝ) 1 ↔ c.toContinuousMap x ∈ Ico (-1 : ℝ) 1
  simp only [mem_Ico, mem_Ioc]
  constructor <;> rintro ⟨a, b⟩ <;> constructor <;> linarith

theorem neg_core (c : CollarGluing n M) : c.neg.core = c.core := by
  ext x
  change -c.toContinuousMap x = 0 ↔ c.toContinuousMap x = 0
  exact neg_eq_zero

/-! ### Examples -/

/-- Example: the product of a manifold `M₀` of dimension `n` with the real line, cut along the
real coordinate clamped to `[-1, 1]`. -/
def product (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀] (h : IsCollarGluing.IsManifold n M₀) :
    CollarGluing (n + 1) (M₀ × ℝ) :=
  ofIsCollarGluing (isCollarGluing_clampSnd n M₀ h)

/-- The pieces of the product collar-gluing are `M₀ × (-∞, 1)` and `M₀ × (-1, ∞)`, and its
core is `M₀ × {0}`. -/
theorem product_left (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (h : IsCollarGluing.IsManifold n M₀) : (product n M₀ h).left = univ ×ˢ Iio (1 : ℝ) :=
  clampSnd_preimage_Ico M₀

theorem product_right (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (h : IsCollarGluing.IsManifold n M₀) : (product n M₀ h).right = univ ×ˢ Ioi (-1 : ℝ) :=
  clampSnd_preimage_Ioc M₀

theorem product_core (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (h : IsCollarGluing.IsManifold n M₀) : (product n M₀ h).core = univ ×ˢ {(0 : ℝ)} := by
  ext ⟨x, t⟩
  change max (-1 : ℝ) (min t 1) = 0 ↔ _
  rw [clamp_eq_zero_iff]
  simp

/-- In the product collar-gluing a point at height `1` lies in the second piece only, a point
at height `-1` in the first piece only, and a point at height `0` in the core. -/
theorem product_mem (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (h : IsCollarGluing.IsManifold n M₀) (x : M₀) :
    (x, (1 : ℝ)) ∉ (product n M₀ h).left ∧ (x, (1 : ℝ)) ∈ (product n M₀ h).right ∧
      (x, (-1 : ℝ)) ∈ (product n M₀ h).left ∧ (x, (-1 : ℝ)) ∉ (product n M₀ h).right ∧
      (x, (0 : ℝ)) ∈ (product n M₀ h).core ∧ (x, (1 : ℝ)) ∉ (product n M₀ h).core := by
  rw [product_left, product_right, product_core]
  simp

/-- Example: the real line, a point times `ℝ`, is glued from the rays `(-∞, 1)` and `(-1, ∞)`
along an interval; the map is the coordinate clamped to `[-1, 1]`. -/
theorem exists_toContinuousMap_eq_clamp_line :
    ∃ c : CollarGluing 1 (EuclideanSpace ℝ (Fin 0) × ℝ),
      ∀ p, c.toContinuousMap p = max (-1) (min p.2 1) :=
  ⟨product 0 _ (IsCollarGluing.isManifold_euclidean 0), fun _ => rfl⟩

/-- The second coordinate of a product `M₀ × ℝ`, squeezed into the open interval `(-1, 1)` by
the homeomorphism of the line with its open unit ball. -/
noncomputable def squeezeSnd (M₀ : Type*) [TopologicalSpace M₀] : C(M₀ × ℝ, ℝ) :=
  ⟨fun p => (Homeomorph.unitBall p.2 : ℝ), by fun_prop⟩

theorem squeezeSnd_mem_Ioo (M₀ : Type*) [TopologicalSpace M₀] (p : M₀ × ℝ) :
    squeezeSnd M₀ p ∈ Ioo (-1 : ℝ) 1 := by
  rw [Ioo_eq_ball]
  exact (Homeomorph.unitBall p.2).2

theorem squeezeSnd_eq_zero_iff (M₀ : Type*) [TopologicalSpace M₀] (p : M₀ × ℝ) :
    squeezeSnd M₀ p = 0 ↔ p.2 = 0 := by
  constructor
  · intro h
    have h1 : Homeomorph.unitBall p.2 = Homeomorph.unitBall (0 : ℝ) :=
      Subtype.ext (h.trans Homeomorph.coe_unitBall_apply_zero.symm)
    exact Homeomorph.unitBall.injective h1
  · intro h
    change (Homeomorph.unitBall p.2 : ℝ) = 0
    rw [h]
    exact Homeomorph.coe_unitBall_apply_zero

/-- The squeezed second coordinate of `M₀ × ℝ` is a collar-gluing function. -/
theorem isCollarGluing_squeezeSnd (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (hM₀ : IsCollarGluing.IsManifold n M₀) : IsCollarGluing (n + 1) (squeezeSnd M₀) := by
  have hP := hM₀.prod_real
  obtain ⟨-, -, ⟨c⟩⟩ := hM₀
  let _ : ChartedSpace (EuclideanSpace ℝ (Fin (n + 1 - 1))) M₀ := c
  let σ : ℝ ≃ₜ Ioo (-1 : ℝ) 1 :=
    Homeomorph.unitBall.trans (Homeomorph.setCongr Ioo_eq_ball.symm)
  have hσ : ∀ t : ℝ, (σ t : ℝ) = (Homeomorph.unitBall t : ℝ) := fun _ => rfl
  let φ : (squeezeSnd M₀ ⁻¹' {(0 : ℝ)}) ≃ₜ M₀ :=
    { toFun := fun p => p.1.1
      invFun := fun x => ⟨(x, 0), (squeezeSnd_eq_zero_iff M₀ (x, 0)).2 rfl⟩
      left_inv := by
        rintro ⟨⟨x, t⟩, ht⟩
        have : t = 0 := (squeezeSnd_eq_zero_iff M₀ (x, t)).1 ht
        subst this
        rfl
      right_inv := fun x => rfl
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  refine isCollarGluing_of_homeomorph _ hP (fun p => ?_) ⟨φ.symm.chartedSpace⟩
    { toFun := fun p => (σ p.1.2, ⟨(p.1.1, 0), (squeezeSnd_eq_zero_iff M₀ _).2 rfl⟩)
      invFun := fun q => ⟨(q.2.1.1, σ.symm q.1), squeezeSnd_mem_Ioo M₀ _⟩
      left_inv := ?_
      right_inv := ?_
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop } ?_
  · exact ⟨(squeezeSnd_mem_Ioo M₀ p).1.le, (squeezeSnd_mem_Ioo M₀ p).2.le⟩
  · rintro ⟨⟨x, t⟩, ht⟩
    apply Subtype.ext
    change (x, σ.symm (σ t)) = (x, t)
    rw [Homeomorph.symm_apply_apply]
  · rintro ⟨s, ⟨⟨x, t⟩, ht⟩⟩
    have : t = 0 := (squeezeSnd_eq_zero_iff M₀ (x, t)).1 ht
    subst this
    refine Prod.ext ?_ rfl
    change σ (σ.symm s) = s
    rw [Homeomorph.apply_symm_apply]
  · rintro ⟨⟨x, t⟩, ht⟩
    rfl

/-- Example: the product of a manifold `M₀` with the real line, cut along the real coordinate
squeezed into the open interval. The map never takes the values `-1` and `1`. -/
noncomputable def squeezed (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (h : IsCollarGluing.IsManifold n M₀) : CollarGluing (n + 1) (M₀ × ℝ) :=
  ofIsCollarGluing (isCollarGluing_squeezeSnd n M₀ h)

/-- For the squeezed collar-gluing of `M₀ × ℝ` both pieces are the whole manifold, and the core
is `M₀ × {0}`. For `M₀` a point this is the real line, glued from two copies of itself along
itself. -/
theorem squeezed_left_right_core (n : ℕ) (M₀ : Type*) [TopologicalSpace M₀]
    (h : IsCollarGluing.IsManifold n M₀) :
    (squeezed n M₀ h).left = univ ∧ (squeezed n M₀ h).right = univ ∧
      (squeezed n M₀ h).core = univ ×ˢ {(0 : ℝ)} := by
  refine ⟨(left_eq_univ_iff _).2 fun p => ?_, (right_eq_univ_iff _).2 fun p => ?_, ?_⟩
  · exact (squeezeSnd_mem_Ioo M₀ p).2.ne
  · exact (squeezeSnd_mem_Ioo M₀ p).1.ne'
  · ext p
    change squeezeSnd M₀ p = 0 ↔ _
    rw [squeezeSnd_eq_zero_iff]
    simp

/-- Example: the circle `ℝ/ℤ`, cut by its height function into two open arcs. -/
noncomputable def circle : CollarGluing 1 (AddCircle (1 : ℝ)) :=
  ofIsCollarGluing isCollarGluing_circleHeight.1

/-- The pieces of the circle are the complements of its top and of its bottom point, and the
core consists of the two points at height `0`. -/
theorem circle_left_right_core :
    circle.left = {((1 / 2 : ℝ) : AddCircle (1 : ℝ))}ᶜ ∧
      circle.right = {(0 : AddCircle (1 : ℝ))}ᶜ ∧
      circle.core = {((1 / 4 : ℝ) : AddCircle (1 : ℝ)), ((-1 / 4 : ℝ) : AddCircle (1 : ℝ))} :=
  isCollarGluing_circleHeight.2

/-- Example: a disjoint union of two manifolds of dimension `n`, cut into its summands. -/
def sum (n : ℕ) (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsCollarGluing.IsManifold n M) (hN : IsCollarGluing.IsManifold n N) :
    CollarGluing n (M ⊕ N) :=
  ofIsCollarGluing (isCollarGluing_sumElim n M N hM hN)

/-- The pieces of a disjoint union cut into its summands are the summands, and the core is
empty. -/
theorem sum_left_right_core (n : ℕ) (M N : Type*) [TopologicalSpace M] [TopologicalSpace N]
    (hM : IsCollarGluing.IsManifold n M) (hN : IsCollarGluing.IsManifold n N) :
    (sum n M N hM hN).left = range Sum.inl ∧ (sum n M N hM hN).right = range Sum.inr ∧
      (sum n M N hM hN).core = ∅ := by
  refine ⟨?_, ?_, ?_⟩
  · ext (x | x)
    · simp [left, sum, ofIsCollarGluing]
    · simp [left, sum, ofIsCollarGluing]
  · ext (x | x)
    · simp [right, sum, ofIsCollarGluing]
    · simp [right, sum, ofIsCollarGluing]
  · ext (x | x)
    · simp [core, sum, ofIsCollarGluing]
    · simp [core, sum, ofIsCollarGluing]

/-! ### Non-examples -/

/-- The constant function `0` on a non-empty space is the map of no collar-gluing: over the
open interval it is not onto. -/
theorem toContinuousMap_ne_zero [Nonempty M] (c : CollarGluing n M) :
    c.toContinuousMap ≠ 0 := fun h =>
  not_isCollarGluing_zero n M (h ▸ c.isCollarGluing)

/-- The identity of the real line is the map of no collar-gluing: it leaves the interval. -/
theorem toContinuousMap_ne_id (c : CollarGluing n ℝ) :
    c.toContinuousMap ≠ ContinuousMap.id ℝ := fun h =>
  not_isCollarGluing_id n (h ▸ c.isCollarGluing)

/-- The plane, cut along a line, is no collar-gluing of a manifold of dimension `1`: the core
would be a line, not a manifold of dimension `0`. -/
theorem toContinuousMap_ne_clampSnd_real (c : CollarGluing 1 (ℝ × ℝ)) :
    c.toContinuousMap ≠ clampSnd ℝ := fun h =>
  not_isCollarGluing_one_clampSnd_real (h ▸ c.isCollarGluing)

/-- A point is not a manifold of dimension `1`, so it has no collar-gluing of dimension `1`. -/
theorem isEmpty_one_punit : IsEmpty (CollarGluing 1 PUnit) :=
  ⟨fun c => IsCollarGluing.not_isManifold_one_punit c.isCollarGluing.1⟩

/-- The line with a doubled origin is not Hausdorff, so it has no collar-gluing. -/
theorem isEmpty_one_doubledPoint : IsEmpty (CollarGluing 1 (DoubledPoint ℝ (0 : ℝ))) :=
  ⟨fun c => IsCollarGluing.not_isManifold_one_doubledPoint c.isCollarGluing.1⟩

end CollarGluing

end Manifold
