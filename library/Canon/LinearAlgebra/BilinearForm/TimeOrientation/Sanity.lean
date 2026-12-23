import Canon.AlgebraicTopology.TQFT.SymmetryType.Minkowski
import Canon.Lemmas.Minkowski.TimelikeCone
import Canon.LinearAlgebra.BilinearForm.TimeOrientation
import Mathlib.GroupTheory.Index
import Mathlib.LinearAlgebra.AffineSpace.AffineEquiv
import Mathlib.LinearAlgebra.Matrix.ToLin
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination

/-!
# Tests for time orientations of Minkowski spacetime

Timelike vectors: the criterion in coordinates, the first basis vector, vectors that are not
timelike (the zero vector, the other basis vectors, a vector on the light cone), and the fact
that the timelike vectors form an open set preserved by negation and by the isometries of
Minkowski space.

Time orientations: the future and the past orientation of `ℝ^{1,n}`, with their cones in
coordinates; every time orientation is one of the two, so that there are exactly two; there is
none in dimension zero, and in dimension one the cones are the two open half-lines.  The cone of
a time orientation is open, convex and not empty, it does not meet its negative, and together
with its negative it covers the timelike vectors; the set of all timelike vectors is not a cone.

Isometries: an affine automorphism is an isometry exactly when it preserves the square of the
difference of any two points, and every bijection that does so is an affine automorphism.
Translations and reflections through a point are isometries, a homothety of ratio `2` is not.

Isometries preserving a time orientation: the linear part of an isometry maps the cone onto
itself or onto its negative, and the first case holds as soon as one vector of the cone is
mapped into the cone.  Translations and a boost of `ℝ^{1,1}` preserve the orientation,
reflections through a point do not, and the subgroup has index two.

The last section compares these notions with the set of timelike vectors, the time orientations
and the groups of pairs of a translation and a Lorentz matrix beneath the symmetry types.
-/

namespace MinkowskiSpace

namespace TimeOrientationSanity

open Set

variable {n : ℕ}

section IsTimelike

/-- In coordinates, a vector of `ℝ^{1,n}` is timelike when the square of its first coordinate
exceeds the sum of the squares of the others. -/
theorem isTimelike_iff_sum_lt (v : Fin (n + 1) → ℝ) :
    IsTimelike v ↔ ∑ i : Fin n, v i.succ ^ 2 < v 0 ^ 2 := by
  rw [IsTimelike, form_self_succ, sub_pos]

/-- The first basis vector is timelike. -/
theorem isTimelike_single_zero : IsTimelike (Pi.single 0 1 : Fin (n + 1) → ℝ) :=
  single_zero_mem_futureCone.2

/-- The other basis vectors are not timelike. -/
theorem not_isTimelike_single_succ (i : Fin n) :
    ¬ IsTimelike (Pi.single i.succ 1 : Fin (n + 1) → ℝ) := by
  rw [isTimelike_iff_sum_lt, not_lt]
  have h : (0 : Fin (n + 1)) ≠ i.succ := (Fin.succ_ne_zero i).symm
  rw [Pi.single_eq_of_ne h]
  exact le_trans (by norm_num) (Finset.sum_nonneg fun j _ => sq_nonneg _)

/-- The zero vector is not timelike. -/
theorem not_isTimelike_zero : ¬ IsTimelike (0 : Fin n → ℝ) := by
  simp [IsTimelike]

/-- In dimension zero no vector is timelike. -/
theorem not_isTimelike_of_dim_zero (v : Fin 0 → ℝ) : ¬ IsTimelike v := by
  rw [IsTimelike, form_self_zero]
  exact lt_irrefl 0

/-- A vector of `ℝ^{1,1}` on the light cone is not timelike. -/
theorem not_isTimelike_lightlike : ¬ IsTimelike (![1, 1] : Fin 2 → ℝ) := by
  rw [isTimelike_iff_sum_lt]
  simp

/-- In `ℝ^{1,3}` the vector `(2, 1, 1, 1)` is timelike: `4 > 1 + 1 + 1`. -/
theorem isTimelike_four : IsTimelike (![2, 1, 1, 1] : Fin 4 → ℝ) := by
  rw [isTimelike_iff_sum_lt, Fin.sum_univ_three]
  simp
  norm_num

/-- In `ℝ^{1,3}` the vector `(1, 1, 1, 0)` is not timelike: `1 < 1 + 1`. -/
theorem not_isTimelike_four : ¬ IsTimelike (![1, 1, 1, 0] : Fin 4 → ℝ) := by
  rw [isTimelike_iff_sum_lt, Fin.sum_univ_three]
  simp

/-- A nonzero multiple of a timelike vector is timelike. -/
theorem IsTimelike.smul {v : Fin n → ℝ} (hv : IsTimelike v) {c : ℝ} (hc : c ≠ 0) :
    IsTimelike (c • v) := by
  rw [IsTimelike, map_smul, map_smul, LinearMap.smul_apply, smul_eq_mul, smul_eq_mul, ← mul_assoc]
  exact mul_pos (mul_self_pos.2 hc) hv

/-- The negative of a timelike vector is timelike. -/
theorem isTimelike_neg_iff (v : Fin n → ℝ) : IsTimelike (-v) ↔ IsTimelike v := by
  rw [IsTimelike, form_neg_neg, IsTimelike]

/-- The timelike vectors form an open set. -/
theorem isOpen_setOf_isTimelike : IsOpen {v : Fin n → ℝ | IsTimelike v} :=
  isOpen_lt continuous_const (continuous_form_self n)

/-- The isometries of Minkowski space preserve the timelike vectors. -/
theorem isTimelike_map_iff {A : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ)} (hA : A ∈ orthogonalGroup n)
    (v : Fin n → ℝ) : IsTimelike (A v) ↔ IsTimelike v := by
  rw [IsTimelike, hA v v, IsTimelike]

/-- The timelike vectors are those of the set `Minkowski.timelike` beneath the symmetry types. -/
theorem setOf_isTimelike_eq_timelike : {v : Fin n → ℝ | IsTimelike v} = Minkowski.timelike n :=
  rfl

end IsTimelike

section TimeOrientation

/-- The future time orientation of `ℝ^{1,n}`: the timelike vectors with positive first
coordinate. -/
def future (n : ℕ) : TimeOrientation (n + 1) where
  cone := {v | 0 < v 0 ∧ IsTimelike v}
  exists_eq_connectedComponentIn :=
    ⟨Pi.single 0 1, isTimelike_single_zero,
      (connectedComponentIn_of_mem_futureCone single_zero_mem_futureCone).symm⟩

/-- The past time orientation of `ℝ^{1,n}`: the timelike vectors with negative first
coordinate. -/
def past (n : ℕ) : TimeOrientation (n + 1) where
  cone := {v | v 0 < 0 ∧ IsTimelike v}
  exists_eq_connectedComponentIn :=
    ⟨-Pi.single 0 1, (isTimelike_neg_iff _).2 isTimelike_single_zero, by
      rw [show {w : Fin (n + 1) → ℝ | IsTimelike w} = {w | 0 < form (n + 1) w w} from rfl,
        connectedComponentIn_of_mem_neg_futureCone neg_single_zero_mem_neg_futureCone]
      ext v
      exact (mem_neg_futureCone_iff v).symm⟩

/-- The cone of the past orientation is the negative of the cone of the future orientation. -/
theorem past_cone_eq_neg : (past n).cone = -(future n).cone := by
  ext v
  exact (mem_neg_futureCone_iff v).symm

/-- In coordinates, the future cone of `ℝ^{1,n}` consists of the vectors whose first coordinate
exceeds the Euclidean length of the rest. -/
theorem mem_future_cone_iff (v : Fin (n + 1) → ℝ) :
    v ∈ (future n).cone ↔ √(∑ i : Fin n, v i.succ ^ 2) < v 0 := by
  change 0 < v 0 ∧ IsTimelike v ↔ _
  rw [isTimelike_iff_sum_lt]
  have h0 : 0 ≤ ∑ i : Fin n, v i.succ ^ 2 := Finset.sum_nonneg fun i _ => sq_nonneg _
  constructor
  · rintro ⟨h1, h2⟩
    rw [Real.sqrt_lt' h1]
    exact h2
  · intro h
    have h1 : 0 < v 0 := lt_of_le_of_lt (Real.sqrt_nonneg _) h
    exact ⟨h1, (Real.sqrt_lt' h1).1 h⟩

/-- In `ℝ^{1,0}` the cone of the future orientation is the open half-line of positive vectors. -/
theorem future_zero_cone : (future 0).cone = {v | 0 < v 0} := by
  ext v
  rw [mem_future_cone_iff]
  simp

/-- In `ℝ^{1,0}` the cone of the past orientation is the open half-line of negative vectors. -/
theorem past_zero_cone : (past 0).cone = {v | v 0 < 0} := by
  ext v
  change v 0 < 0 ∧ IsTimelike v ↔ v 0 < 0
  rw [isTimelike_iff_sum_lt]
  simp only [Finset.univ_eq_empty, Finset.sum_empty, and_iff_left_iff_imp]
  intro h
  exact sq_pos_of_neg h

/-- A time orientation is determined by its cone. -/
theorem eq_of_cone_eq {o o' : TimeOrientation n} (h : o.cone = o'.cone) : o = o' := by
  cases o
  cases o'
  simpa using h

/-- Every time orientation of `ℝ^{1,n}` is the future or the past one. -/
theorem eq_future_or_eq_past (o : TimeOrientation (n + 1)) : o = future n ∨ o = past n := by
  obtain ⟨v, hv, ho⟩ := o.exists_eq_connectedComponentIn
  have hv' : v ∈ futureCone n ∪ -futureCone n := by
    rw [← setOf_form_self_pos_eq]
    exact hv
  rcases hv' with h | h
  · left
    apply eq_of_cone_eq
    rw [ho]
    exact connectedComponentIn_of_mem_futureCone h
  · right
    apply eq_of_cone_eq
    rw [ho, past_cone_eq_neg]
    exact connectedComponentIn_of_mem_neg_futureCone h

/-- The future and the past orientation differ. -/
theorem future_ne_past : future n ≠ past n := by
  intro h
  have h1 : (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ (past n).cone :=
    h ▸ (⟨by simp, isTimelike_single_zero⟩ : _ ∈ (future n).cone)
  have h2 : (Pi.single 0 1 : Fin (n + 1) → ℝ) 0 < 0 := h1.1
  rw [Pi.single_eq_same] at h2
  exact absurd h2 (by norm_num)

/-- The set of timelike vectors of `ℝ^{1,n}` has exactly two connected components: there are
exactly two time orientations. -/
theorem card_timeOrientation : Nat.card (TimeOrientation (n + 1)) = 2 := by
  rw [Nat.card_eq_two_iff]
  exact ⟨future n, past n, future_ne_past,
    Set.eq_univ_of_forall fun o => by simpa using eq_future_or_eq_past o⟩

/-- In dimension zero there is no time orientation. -/
theorem isEmpty_timeOrientation_zero : IsEmpty (TimeOrientation 0) :=
  ⟨fun o => by
    obtain ⟨v, hv, -⟩ := o.exists_eq_connectedComponentIn
    exact not_isTimelike_of_dim_zero v hv⟩

/-- The cone of a time orientation consists of timelike vectors. -/
theorem cone_subset (o : TimeOrientation n) : o.cone ⊆ {v | IsTimelike v} := by
  obtain ⟨v, -, ho⟩ := o.exists_eq_connectedComponentIn
  rw [ho]
  exact connectedComponentIn_subset _ _

/-- The cone of a time orientation of `ℝ^{1,n}` is the future cone or its negative. -/
theorem cone_eq_or (o : TimeOrientation (n + 1)) :
    o.cone = futureCone n ∨ o.cone = -futureCone n := by
  rcases eq_future_or_eq_past o with rfl | rfl
  · exact Or.inl rfl
  · exact Or.inr past_cone_eq_neg

/-- The cone of a time orientation is open. -/
theorem isOpen_cone (o : TimeOrientation n) : IsOpen o.cone := by
  rcases n with _ | n
  · exact (isEmpty_timeOrientation_zero.false o).elim
  · rcases cone_eq_or o with h | h <;> rw [h]
    · exact isOpen_futureCone
    · exact isOpen_futureCone.neg

/-- The cone of a time orientation is convex. -/
theorem convex_cone (o : TimeOrientation n) : Convex ℝ o.cone := by
  rcases n with _ | n
  · exact (isEmpty_timeOrientation_zero.false o).elim
  · rcases cone_eq_or o with h | h <;> rw [h]
    · exact convex_futureCone
    · exact convex_futureCone.neg

/-- The cone of a time orientation is not empty. -/
theorem cone_nonempty (o : TimeOrientation n) : o.cone.Nonempty := by
  obtain ⟨v, hv, ho⟩ := o.exists_eq_connectedComponentIn
  exact ⟨v, ho ▸ mem_connectedComponentIn hv⟩

/-- The cone of a time orientation does not meet its negative: it contains no two opposite
vectors. -/
theorem disjoint_cone_neg (o : TimeOrientation n) : Disjoint o.cone (-o.cone) := by
  rcases n with _ | n
  · exact (isEmpty_timeOrientation_zero.false o).elim
  · rcases cone_eq_or o with h | h <;> rw [h]
    · exact disjoint_futureCone_neg
    · rw [neg_neg]
      exact disjoint_futureCone_neg.symm

/-- The cone of a time orientation and its negative cover the timelike vectors. -/
theorem cone_union_neg (o : TimeOrientation n) : o.cone ∪ -o.cone = {v | IsTimelike v} := by
  rcases n with _ | n
  · exact (isEmpty_timeOrientation_zero.false o).elim
  · rcases cone_eq_or o with h | h <;> rw [h]
    · exact setOf_form_self_pos_eq.symm
    · rw [neg_neg, union_comm]
      exact setOf_form_self_pos_eq.symm

/-- The set of all timelike vectors is not the cone of a time orientation. -/
theorem cone_ne_setOf_isTimelike (o : TimeOrientation n) : o.cone ≠ {v | IsTimelike v} := by
  intro h
  obtain ⟨v, hv⟩ := cone_nonempty o
  have h1 : -v ∈ o.cone := by
    rw [h]
    exact (isTimelike_neg_iff v).2 (cone_subset o hv)
  exact Set.disjoint_left.1 (disjoint_cone_neg o) h1 (by rwa [Set.mem_neg, neg_neg])

/-- The time orientations are the components in `Minkowski.TimeOrientation` beneath the symmetry
types: the cones are the same sets. -/
theorem exists_cone_eq_iff (C : Set (Fin n → ℝ)) :
    (∃ o : TimeOrientation n, o.cone = C) ↔ ∃ o : Minkowski.TimeOrientation n, o.1 = C := by
  constructor
  · rintro ⟨o, rfl⟩
    exact ⟨⟨o.cone, o.exists_eq_connectedComponentIn⟩, rfl⟩
  · rintro ⟨o, rfl⟩
    exact ⟨⟨o.1, o.2⟩, rfl⟩

end TimeOrientation

section IsometryGroup

variable {P : Type*} [AddTorsor (Fin n → ℝ) P]

/-- The form is symmetric. -/
theorem form_comm (v w : Fin n → ℝ) : form n v w = form n w v := by
  rw [form_eq_sum, form_eq_sum]
  exact Finset.sum_congr rfl fun i _ => by ring

/-- Polarisation: the form is determined by the squares. -/
theorem form_eq_half (v w : Fin n → ℝ) :
    form n v w = (form n v v + form n w w - form n (v - w) (v - w)) / 2 := by
  simp only [map_sub, LinearMap.sub_apply]
  rw [form_comm w v]
  ring

/-- The difference of the images of two points under an affine automorphism is the image of
their difference under the linear part. -/
theorem vsub_eq_linear (f : P ≃ᵃ[ℝ] P) (x y : P) : f x -ᵥ f y = f.linear (x -ᵥ y) := by
  conv_lhs => rw [← vsub_vadd x y, f.map_vadd, vadd_vsub]

/-- An affine automorphism of Minkowski spacetime is an isometry exactly when it preserves the
square `⟨x - y, x - y⟩` of the difference of any two points. -/
theorem mem_isometryGroup_iff_vsub (f : P ≃ᵃ[ℝ] P) :
    f ∈ isometryGroup P ↔
      ∀ x y : P, form n (f x -ᵥ f y) (f x -ᵥ f y) = form n (x -ᵥ y) (x -ᵥ y) := by
  constructor
  · intro h x y
    rw [vsub_eq_linear]
    exact h _ _
  · intro h v w
    obtain ⟨p⟩ := (inferInstance : Nonempty P)
    have hQ : ∀ u : Fin n → ℝ, form n (f.linear u) (f.linear u) = form n u u := by
      intro u
      have h1 := h (u +ᵥ p) p
      rwa [vsub_eq_linear, vadd_vsub] at h1
    change form n (f.linear v) (f.linear w) = form n v w
    rw [form_eq_half (f.linear v), form_eq_half v, ← map_sub, hQ, hQ, hQ]

/-- The isometries of Minkowski spacetime are the bijections that preserve the square of the
difference of any two points: such a bijection is an affine map. -/
theorem exists_mem_isometryGroup_of_vsub (f : P ≃ P)
    (hf : ∀ x y : P, form n (f x -ᵥ f y) (f x -ᵥ f y) = form n (x -ᵥ y) (x -ᵥ y)) :
    ∃ g ∈ isometryGroup P, ∀ x, g x = f x := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  let g : (Fin n → ℝ) → (Fin n → ℝ) := fun v => f (v +ᵥ p) -ᵥ f p
  have hQ : ∀ v w, form n (g v - g w) (g v - g w) = form n (v - w) (v - w) := by
    intro v w
    have h1 := hf (v +ᵥ p) (w +ᵥ p)
    rwa [← vsub_sub_vsub_cancel_right _ _ (f p), vadd_vsub_vadd_cancel_right] at h1
  have hQ0 : ∀ v, form n (g v) (g v) = form n v v := by
    intro v
    have h1 := hf (v +ᵥ p) p
    rwa [vadd_vsub] at h1
  have hB : ∀ v w, form n (g v) (g w) = form n v w := by
    intro v w
    rw [form_eq_half (g v) (g w), form_eq_half v w, hQ, hQ0, hQ0]
  have hsurj : Function.Surjective g := by
    intro u
    refine ⟨f.symm (u +ᵥ f p) -ᵥ p, ?_⟩
    simp [g]
  have hinj : Function.Injective g := by
    intro v w hvw
    have h1 : f (v +ᵥ p) = f (w +ᵥ p) := vsub_left_cancel hvw
    exact vadd_right_cancel p (f.injective h1)
  have hnd : ∀ w : Fin n → ℝ, (∀ u, form n w (g u) = 0) → w = 0 := by
    intro w hw
    funext i
    obtain ⟨u, hu⟩ := hsurj (Pi.single i 1)
    have h1 := hw u
    rw [hu, form_eq_sum, Finset.sum_eq_single i] at h1
    · rw [Pi.single_eq_same, mul_one] at h1
      rcases mul_eq_zero.1 h1 with h2 | h2
      · split_ifs at h2 <;> norm_num at h2
      · exact h2
    · intro j _ hj
      rw [Pi.single_eq_of_ne hj, mul_zero, mul_zero]
    · intro hi
      exact absurd (Finset.mem_univ i) hi
  have hadd : ∀ v w, g (v + w) = g v + g w := by
    intro v w
    rw [← sub_eq_zero]
    apply hnd
    intro u
    simp only [map_sub, map_add, LinearMap.sub_apply, LinearMap.add_apply, hB]
    ring
  have hsmul : ∀ (c : ℝ) v, g (c • v) = c • g v := by
    intro c v
    rw [← sub_eq_zero]
    apply hnd
    intro u
    simp only [map_sub, map_smul, LinearMap.sub_apply, LinearMap.smul_apply, hB]
    ring
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
    LinearEquiv.ofBijective { toFun := g, map_add' := hadd, map_smul' := hsmul } ⟨hinj, hsurj⟩
  refine ⟨AffineEquiv.mk' f L p fun q => ?_, fun v w => hB v w, fun x => rfl⟩
  change f q = (f ((q -ᵥ p) +ᵥ p) -ᵥ f p) +ᵥ f p
  rw [vsub_vadd, vsub_vadd]

/-- Translations are isometries of Minkowski spacetime. -/
theorem constVAdd_mem_isometryGroup (v : Fin n → ℝ) :
    AffineEquiv.constVAdd ℝ P v ∈ isometryGroup P :=
  fun _ _ => rfl

/-- The reflection through a point is an isometry of Minkowski spacetime. -/
theorem pointReflection_mem_isometryGroup (p : P) :
    AffineEquiv.pointReflection ℝ p ∈ isometryGroup P := by
  intro v w
  change form n (-v) (-w) = form n v w
  simp

/-- The homothety of ratio `2` about a point is an affine automorphism of Minkowski spacetime
that is not an isometry. -/
theorem homothety_notMem_isometryGroup {P : Type*} [AddTorsor (Fin (n + 1) → ℝ) P] (p : P) :
    AffineEquiv.homothetyUnitsMulHom p (Units.mk0 (2 : ℝ) two_ne_zero) ∉ isometryGroup P := by
  rw [mem_isometryGroup_iff_vsub]
  intro h
  have h1 := h ((Pi.single 0 1 : Fin (n + 1) → ℝ) +ᵥ p) p
  simp only [AffineEquiv.coe_homothetyUnitsMulHom_apply, Units.val_mk0, AffineMap.homothety_apply,
    vadd_vsub, vsub_self, smul_zero, zero_vadd, map_smul, LinearMap.smul_apply, smul_eq_mul] at h1
  have h2 : form (n + 1) (Pi.single 0 1) (Pi.single 0 1) = 1 := by
    rw [form_self_succ]
    simp
  rw [h2] at h1
  norm_num at h1

end IsometryGroup

section OrthochronousGroup

variable {P : Type*} [AddTorsor (Fin n → ℝ) P]

/-- The linear part of an isometry maps the cone of a time orientation onto itself or onto its
negative. -/
theorem image_cone_eq_or (f : isometryGroup P) (o : TimeOrientation n) :
    (f : P ≃ᵃ[ℝ] P).linear '' o.cone = o.cone ∨ (f : P ≃ᵃ[ℝ] P).linear '' o.cone = -o.cone := by
  rcases n with _ | n
  · exact (isEmpty_timeOrientation_zero.false o).elim
  · exact image_eq_or_of_eq_futureCone_or (cone_eq_or o) f.2

/-- The negative of the cone of a time orientation is a different set. -/
theorem neg_cone_ne (o : TimeOrientation n) : -o.cone ≠ o.cone := by
  intro h
  obtain ⟨v, hv⟩ := cone_nonempty o
  exact Set.disjoint_left.1 (disjoint_cone_neg o) hv (h.symm ▸ hv)

/-- An isometry preserves a time orientation as soon as its linear part maps one vector of the
chosen cone into the cone. -/
theorem mem_orthochronousGroup_iff_exists (f : isometryGroup P) (o : TimeOrientation n) :
    f ∈ orthochronousGroup P o ↔ ∃ v ∈ o.cone, (f : P ≃ᵃ[ℝ] P).linear v ∈ o.cone := by
  constructor
  · intro h
    obtain ⟨v, hv⟩ := cone_nonempty o
    have h' : (f : P ≃ᵃ[ℝ] P).linear '' o.cone = o.cone := h
    exact ⟨v, hv, h' ▸ Set.mem_image_of_mem _ hv⟩
  · rintro ⟨v, hv, hfv⟩
    rcases image_cone_eq_or f o with h | h
    · exact h
    · exfalso
      have h1 : (f : P ≃ᵃ[ℝ] P).linear v ∈ -o.cone := h ▸ Set.mem_image_of_mem _ hv
      exact Set.disjoint_left.1 (disjoint_cone_neg o) hfv h1

/-- An isometry preserves the future orientation exactly when its linear part maps the first
basis vector to a vector with positive first coordinate. -/
theorem mem_orthochronousGroup_future_iff {P : Type*} [AddTorsor (Fin (n + 1) → ℝ) P]
    (f : isometryGroup P) :
    f ∈ orthochronousGroup P (future n) ↔ 0 < (f : P ≃ᵃ[ℝ] P).linear (Pi.single 0 1) 0 := by
  have he : (Pi.single 0 1 : Fin (n + 1) → ℝ) ∈ (future n).cone :=
    ⟨by simp, isTimelike_single_zero⟩
  constructor
  · intro h
    have h' : (f : P ≃ᵃ[ℝ] P).linear '' (future n).cone = (future n).cone := h
    have h1 : (f : P ≃ᵃ[ℝ] P).linear (Pi.single 0 1) ∈ (future n).cone :=
      h' ▸ Set.mem_image_of_mem _ he
    exact h1.1
  · intro h
    rw [mem_orthochronousGroup_iff_exists]
    exact ⟨Pi.single 0 1, he, h, (isTimelike_map_iff f.2 _).2 isTimelike_single_zero⟩

/-- A time orientation and the opposite one are preserved by the same isometries. -/
theorem orthochronousGroup_future_eq_past {P : Type*} [AddTorsor (Fin (n + 1) → ℝ) P] :
    orthochronousGroup P (future n) = orthochronousGroup P (past n) := by
  ext f
  change (f : P ≃ᵃ[ℝ] P).linear '' (future n).cone = (future n).cone ↔
    (f : P ≃ᵃ[ℝ] P).linear '' (past n).cone = (past n).cone
  rw [past_cone_eq_neg, image_neg_eq_neg_image, neg_inj]

/-- Translations preserve every time orientation. -/
theorem constVAdd_mem_orthochronousGroup (v : Fin n → ℝ) (o : TimeOrientation n) :
    (⟨AffineEquiv.constVAdd ℝ P v, constVAdd_mem_isometryGroup v⟩ : isometryGroup P) ∈
      orthochronousGroup P o :=
  Set.image_id _

/-- The linear part of the reflection through a point maps each set onto its negative. -/
theorem pointReflection_linear_image (p : P) (C : Set (Fin n → ℝ)) :
    (AffineEquiv.pointReflection ℝ p).linear '' C = -C := by
  ext w
  constructor
  · rintro ⟨v, hv, rfl⟩
    change - -v ∈ C
    rwa [neg_neg]
  · intro hw
    exact ⟨-w, hw, neg_neg w⟩

/-- The reflection through a point is an isometry that preserves no time orientation. -/
theorem pointReflection_notMem_orthochronousGroup (p : P) (o : TimeOrientation n) :
    (⟨AffineEquiv.pointReflection ℝ p, pointReflection_mem_isometryGroup p⟩ : isometryGroup P) ∉
      orthochronousGroup P o := fun h =>
  neg_cone_ne o ((pointReflection_linear_image p o.cone).symm.trans h)

/-- The isometries that preserve a time orientation form a subgroup of index two in the group of
all isometries. -/
theorem index_orthochronousGroup (o : TimeOrientation n) : (orthochronousGroup P o).index = 2 := by
  obtain ⟨p⟩ := (inferInstance : Nonempty P)
  rw [Subgroup.index_eq_two_iff]
  refine ⟨⟨AffineEquiv.pointReflection ℝ p, pointReflection_mem_isometryGroup p⟩, fun b => ?_⟩
  have hba : ((b * ⟨AffineEquiv.pointReflection ℝ p, pointReflection_mem_isometryGroup p⟩ :
      isometryGroup P) : P ≃ᵃ[ℝ] P).linear '' o.cone = -((b : P ≃ᵃ[ℝ] P).linear '' o.cone) := by
    change (fun v => (b : P ≃ᵃ[ℝ] P).linear ((AffineEquiv.pointReflection ℝ p).linear v)) ''
      o.cone = _
    rw [← Set.image_image, pointReflection_linear_image, image_neg_eq_neg_image]
  rcases image_cone_eq_or b o with h | h
  · refine Or.inr ⟨h, fun h' => neg_cone_ne o ?_⟩
    rw [h] at hba
    exact hba.symm.trans h'
  · refine Or.inl ⟨?_, fun h' => neg_cone_ne o (h.symm.trans h')⟩
    rw [h, neg_neg] at hba
    exact hba

/-- The form of `ℝ^{1,1}` in coordinates. -/
theorem form_two_apply (v w : Fin 2 → ℝ) : form 2 v w = v 0 * w 0 - v 1 * w 1 := by
  rw [form_eq_sum, Fin.sum_univ_two]
  simp
  ring

/-- The Lorentz boost of `ℝ^{1,1}` with matrix `[[5/3, 4/3], [4/3, 5/3]]`. -/
noncomputable def boost : (Fin 2 → ℝ) ≃ₗ[ℝ] (Fin 2 → ℝ) where
  toFun v := ![5 / 3 * v 0 + 4 / 3 * v 1, 4 / 3 * v 0 + 5 / 3 * v 1]
  invFun v := ![5 / 3 * v 0 - 4 / 3 * v 1, -(4 / 3) * v 0 + 5 / 3 * v 1]
  map_add' v w := by
    ext i
    fin_cases i <;> simp <;> ring
  map_smul' c v := by
    ext i
    fin_cases i <;> simp <;> ring
  left_inv v := by
    ext i
    fin_cases i <;> simp <;> ring
  right_inv v := by
    ext i
    fin_cases i <;> simp <;> ring

/-- The boost is a linear isometry of `ℝ^{1,1}`. -/
theorem boost_mem_orthogonalGroup : boost ∈ orthogonalGroup 2 := by
  intro v w
  rw [form_two_apply, form_two_apply]
  simp only [boost, LinearEquiv.coe_mk, LinearMap.coe_mk, AddHom.coe_mk, Matrix.cons_val_zero,
    Matrix.cons_val_one]
  ring

/-- The boost, as an isometry of the Minkowski spacetime `ℝ^{1,1}`. -/
noncomputable def boostIsometry : isometryGroup (Fin 2 → ℝ) :=
  ⟨boost.toAffineEquiv, boost_mem_orthogonalGroup⟩

/-- The boost preserves the future orientation of `ℝ^{1,1}`. -/
theorem boostIsometry_mem_orthochronousGroup :
    boostIsometry ∈ orthochronousGroup (Fin 2 → ℝ) (future 1) := by
  rw [mem_orthochronousGroup_future_iff]
  change 0 < boost (Pi.single 0 1) 0
  simp [boost]

end OrthochronousGroup

section SymmetryTypes

open Matrix

/-- The linear automorphism of Minkowski space given by a matrix of the Lorentz group
`Minkowski.lorentzGroup` beneath the symmetry types. -/
noncomputable def lorentzLinearEquiv (A : Minkowski.lorentzGroup n) :
    (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) :=
  Matrix.toLin'OfInv (M := ((A : GL (Fin n) ℝ)⁻¹ : GL (Fin n) ℝ).1) (M' := (A : GL (Fin n) ℝ).1)
    (Units.inv_mul _) (Units.mul_inv _)

/-- The automorphism of a Lorentz matrix multiplies vectors by the matrix. -/
theorem lorentzLinearEquiv_apply (A : Minkowski.lorentzGroup n) (v : Fin n → ℝ) :
    lorentzLinearEquiv A v = ((A : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ v :=
  rfl

/-- The automorphism of a Lorentz matrix is in the orthogonal group `O_{1,n-1}`. -/
theorem lorentzLinearEquiv_mem (A : Minkowski.lorentzGroup n) :
    lorentzLinearEquiv A ∈ orthogonalGroup n := by
  intro v w
  have hA : ∀ u, form n (lorentzLinearEquiv A u) (lorentzLinearEquiv A u) = form n u u :=
    fun u => A.2 u
  rw [form_eq_half (lorentzLinearEquiv A v), form_eq_half v, ← map_sub, hA, hA, hA]

/-- The isometry of the Minkowski spacetime `ℝ^{1,n-1}` given by an element of the group
`Minkowski.IsometryGroup` of pairs of a translation and a Lorentz matrix. -/
noncomputable def ofSemidirect (g : Minkowski.IsometryGroup n) : isometryGroup (Fin n → ℝ) :=
  ⟨(lorentzLinearEquiv g.right).toAffineEquiv.trans (AffineEquiv.constVAdd ℝ _ g.left.toAdd),
    lorentzLinearEquiv_mem g.right⟩

/-- The isometry of an element of `Minkowski.IsometryGroup` moves the points as that element
does. -/
theorem ofSemidirect_apply (g : Minkowski.IsometryGroup n) (x : Fin n → ℝ) :
    (ofSemidirect g : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) x = g • x :=
  add_comm _ _

/-- The passage from `Minkowski.IsometryGroup` to the isometries of `ℝ^{1,n-1}` is
multiplicative. -/
theorem ofSemidirect_mul (g h : Minkowski.IsometryGroup n) :
    ofSemidirect (g * h) = ofSemidirect g * ofSemidirect h := by
  apply Subtype.ext
  ext x : 1
  rw [ofSemidirect_apply, mul_smul, ← ofSemidirect_apply h, ← ofSemidirect_apply g]
  rfl

/-- Every isometry of the Minkowski spacetime `ℝ^{1,n-1}` comes from an element of
`Minkowski.IsometryGroup`. -/
theorem ofSemidirect_surjective : Function.Surjective (ofSemidirect (n := n)) := by
  intro f
  let L : (Fin n → ℝ) ≃ₗ[ℝ] (Fin n → ℝ) := (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)).linear
  let A : GL (Fin n) ℝ :=
    ⟨LinearMap.toMatrix' L.toLinearMap, LinearMap.toMatrix' L.symm.toLinearMap, by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.comp_symm, LinearMap.toMatrix'_id], by
      rw [← LinearMap.toMatrix'_comp, LinearEquiv.symm_comp, LinearMap.toMatrix'_id]⟩
  have hA : ∀ v : Fin n → ℝ, (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v = L v := fun v => by
    change LinearMap.toMatrix' L.toLinearMap *ᵥ v = L v
    rw [← Matrix.toLin'_apply, Matrix.toLin'_toMatrix']
    rfl
  have hmem : A ∈ Minkowski.lorentzGroup n := fun v => by
    change form n ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) ((A : Matrix (Fin n) (Fin n) ℝ) *ᵥ v) =
      form n v v
    rw [hA]
    exact f.2 v v
  refine ⟨⟨Multiplicative.ofAdd ((f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) 0), ⟨A, hmem⟩⟩, ?_⟩
  apply Subtype.ext
  ext x : 1
  rw [ofSemidirect_apply]
  change (A : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + (f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)) 0 = _
  rw [hA]
  conv_rhs => rw [← add_zero x]
  exact ((f : (Fin n → ℝ) ≃ᵃ[ℝ] (Fin n → ℝ)).map_vadd 0 x).symm

/-- Different elements of `Minkowski.IsometryGroup` give different isometries. -/
theorem ofSemidirect_injective : Function.Injective (ofSemidirect (n := n)) := by
  intro g h hgh
  have key : ∀ x : Fin n → ℝ, g • x = h • x := fun x => by
    rw [← ofSemidirect_apply, ← ofSemidirect_apply, hgh]
  have hl : g.left = h.left := by
    have h0 := key 0
    change ((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ 0 + g.left.toAdd =
      ((h.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ 0 + h.left.toAdd at h0
    rw [Matrix.mulVec_zero, Matrix.mulVec_zero, zero_add, zero_add] at h0
    exact h0
  have hr : g.right = h.right := by
    apply Subtype.ext
    apply Units.ext
    apply Matrix.toLin'.injective
    refine LinearMap.ext fun x => ?_
    have hx := key x
    change ((g.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + g.left.toAdd =
      ((h.right : GL (Fin n) ℝ) : Matrix (Fin n) (Fin n) ℝ) *ᵥ x + h.left.toAdd at hx
    rw [hl] at hx
    rw [Matrix.toLin'_apply, Matrix.toLin'_apply]
    exact add_right_cancel hx
  exact SemidirectProduct.ext hl hr

/-- An element of `Minkowski.IsometryGroup` is in the subgroup
`Minkowski.timeOrientationPreserving` of a time orientation exactly when its isometry preserves
the time orientation with the same cone. -/
theorem mem_timeOrientationPreserving_iff (g : Minkowski.IsometryGroup n)
    (o : TimeOrientation n) :
    g ∈ Minkowski.timeOrientationPreserving
        (⟨o.cone, o.exists_eq_connectedComponentIn⟩ : Minkowski.TimeOrientation n) ↔
      ofSemidirect g ∈ orthochronousGroup (Fin n → ℝ) o :=
  Iff.rfl

/-- A Lorentz matrix is in the subgroup `Minkowski.orthochronousGroup` of a time orientation
exactly when its automorphism maps the cone onto itself. -/
theorem mem_orthochronousGroup_iff (A : Minkowski.lorentzGroup n) (o : TimeOrientation n) :
    A ∈ Minkowski.orthochronousGroup
        (⟨o.cone, o.exists_eq_connectedComponentIn⟩ : Minkowski.TimeOrientation n) ↔
      lorentzLinearEquiv A '' o.cone = o.cone :=
  Iff.rfl

end SymmetryTypes

end TimeOrientationSanity

end MinkowskiSpace
