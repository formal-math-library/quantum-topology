import Canon.LinearAlgebra.CliffordAlgebra.PinGroup
import Canon.LinearAlgebra.CliffordAlgebra.InnerProduct.Sanity
import Canon.AlgebraicTopology.OrthogonalSpace.Clifford
import Mathlib.LinearAlgebra.CliffordAlgebra.SpinGroup

/-!
# Tests for the pin group of a real inner product space

`Pin(V)` contains `-1` and the unit vectors, which are invertible with inverse `-v`; its elements
are unitary for the Clifford conjugation and homogeneous for the grading; the only scalars in it
are `±1` and the only vectors the unit vectors. It is `{±1}` for `V = 0` and cyclic of order four
for `V = ℝ`. For `V ≠ 0` it is Mathlib's pin group of the form `-‖·‖²`, which for `V = 0` misses
`-1`. An algebra map `Cl(φ)` over a linear isometric embedding `φ` carries `Pin(V)` into `Pin(W)`.
-/

namespace InnerProductSpace

namespace PinGroupTests

open CliffordAlgebra

section General

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- `-1` lies in `Pin(V)`, for every `V`. -/
theorem neg_one_mem_pinGroup : (-1 : (Clifford V)ˣ) ∈ pinGroup V :=
  Subgroup.subset_closure (Or.inl (by rw [Units.val_neg, Units.val_one]))

/-- A unit of `Cl(V)` that is a unit vector of `V` lies in `Pin(V)`. -/
theorem mem_pinGroup_of_val_eq_ι (u : V) (hu : ‖u‖ = 1) (x : (Clifford V)ˣ)
    (hx : (x : Clifford V) = ι (cliffordForm V) u) : x ∈ pinGroup V :=
  Subgroup.subset_closure (Or.inr ⟨u, hu, hx⟩)

/-- Every unit vector `u` is invertible in `Cl(V)`, with inverse `-u`, and so gives an element
of `Pin(V)`. -/
theorem exists_mem_pinGroup_val_eq_ι (u : V) (hu : ‖u‖ = 1) :
    ∃ x ∈ pinGroup V, (x : Clifford V) = ι (cliffordForm V) u ∧
      ((x⁻¹ : (Clifford V)ˣ) : Clifford V) = -ι (cliffordForm V) u := by
  have h := Clifford.ι_mul_ι_self_of_norm_eq_one u hu
  exact ⟨⟨ι _ u, -ι _ u, by rw [mul_neg, h, neg_neg], by rw [neg_mul, h, neg_neg]⟩,
    Subgroup.subset_closure (Or.inr ⟨u, hu, rfl⟩), rfl, rfl⟩

/-- `-1 ≠ 1` in the units of `Cl(V)`: `Pin(V)` is never trivial. -/
theorem neg_one_ne_one_units : (-1 : (Clifford V)ˣ) ≠ 1 := fun h => by
  have h1 : algebraMap ℝ (Clifford V) (-1) = algebraMap ℝ (Clifford V) 1 := by
    rw [map_neg, map_one]
    exact congrArg Units.val h
  have h2 : (-1 : ℝ) = 1 := Clifford.algebraMap_injective h1
  norm_num at h2

/-- Every element of `Pin(V)` is unitary for the Clifford conjugation `x ↦ x̄`: `x̄ x = 1`. -/
theorem star_mul_self_of_mem_pinGroup (x : (Clifford V)ˣ) (hx : x ∈ pinGroup V) :
    star (x : Clifford V) * x = 1 := by
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    obtain hs | ⟨v, hv, hs⟩ := hs
    · rw [hs, star_neg, star_one, neg_mul_neg, one_mul]
    · rw [hs, star_def, involute_ι, map_neg, reverse_ι, neg_mul,
        Clifford.ι_mul_ι_self_of_norm_eq_one v hv, neg_neg]
  | one => rw [Units.val_one, star_one, one_mul]
  | mul a b _ _ ha hb =>
    rw [Units.val_mul, star_mul, mul_assoc, ← mul_assoc (star a.val), ha, one_mul, hb]
  | inv a _ ha =>
    have h : (a⁻¹).val = star a.val := Units.inv_eq_of_mul_eq_one_left ha
    rw [h, star_star, ← h, Units.mul_inv]

/-- The only scalars in `Pin(V)` are `1` and `-1`. -/
theorem eq_one_or_neg_one_of_algebraMap_mem_pinGroup (x : (Clifford V)ˣ) (hx : x ∈ pinGroup V)
    (c : ℝ) (hc : (x : Clifford V) = algebraMap ℝ (Clifford V) c) : c = 1 ∨ c = -1 := by
  have h := star_mul_self_of_mem_pinGroup x hx
  rw [hc, star_def, AlgHom.commutes, reverse.commutes, ← map_mul] at h
  have h2 : c * c = 1 := Clifford.algebraMap_injective (by rw [h, map_one])
  exact mul_self_eq_one_iff.1 h2

/-- The only vectors in `Pin(V)` are the unit vectors. -/
theorem norm_eq_one_of_ι_mem_pinGroup (v : V) (x : (Clifford V)ˣ) (hx : x ∈ pinGroup V)
    (hv : (x : Clifford V) = ι (cliffordForm V) v) : ‖v‖ = 1 := by
  have h := star_mul_self_of_mem_pinGroup x hx
  rw [hv, star_def, involute_ι, map_neg, reverse_ι, neg_mul, Clifford.ι_mul_ι_self, ← map_neg,
    neg_neg] at h
  have h2 : ‖v‖ ^ 2 = 1 := Clifford.algebraMap_injective (by rw [h, map_one])
  exact (pow_eq_one_iff_of_nonneg (norm_nonneg v) two_ne_zero).1 h2

/-- Every element of `Pin(V)` is homogeneous for the `ℤ/2`-grading of `Cl(V)`: it is even or
odd. -/
theorem mem_evenOdd_of_mem_pinGroup (x : (Clifford V)ˣ) (hx : x ∈ pinGroup V) :
    (x : Clifford V) ∈ cliffordGradedAlgebra.evenOdd V 0 ∨
      (x : Clifford V) ∈ cliffordGradedAlgebra.evenOdd V 1 := by
  have key : ∀ y : (Clifford V)ˣ, y ∈ pinGroup V →
      ∃ i : ZMod 2, (y : Clifford V) ∈ cliffordGradedAlgebra.evenOdd V i ∧
        ((y⁻¹ : (Clifford V)ˣ) : Clifford V) ∈ cliffordGradedAlgebra.evenOdd V i := by
    intro y hy
    induction hy using Subgroup.closure_induction with
    | mem s hs =>
      obtain hs | ⟨v, hv, hs⟩ := hs
      · have hinv : ((s⁻¹ : (Clifford V)ˣ) : Clifford V) = -1 :=
          Units.inv_eq_of_mul_eq_one_right (by rw [hs, neg_mul_neg, one_mul])
        exact ⟨0, by rw [hs]; exact neg_mem Clifford.one_mem_evenOdd_zero,
          by rw [hinv]; exact neg_mem Clifford.one_mem_evenOdd_zero⟩
      · have hinv : ((s⁻¹ : (Clifford V)ˣ) : Clifford V) = -ι (cliffordForm V) v :=
          Units.inv_eq_of_mul_eq_one_right (by
            rw [hs, mul_neg, Clifford.ι_mul_ι_self_of_norm_eq_one v hv, neg_neg])
        exact ⟨1, by rw [hs]; exact Clifford.ι_mem_evenOdd_one v,
          by rw [hinv]; exact neg_mem (Clifford.ι_mem_evenOdd_one v)⟩
    | one => exact ⟨0, by rw [Units.val_one]; exact Clifford.one_mem_evenOdd_zero,
        by rw [inv_one, Units.val_one]; exact Clifford.one_mem_evenOdd_zero⟩
    | mul a b _ _ ha hb =>
      obtain ⟨i, hi, hi'⟩ := ha
      obtain ⟨j, hj, hj'⟩ := hb
      exact ⟨i + j, by rw [Units.val_mul]; exact Clifford.mul_mem_evenOdd hi hj, by
        rw [mul_inv_rev, Units.val_mul, add_comm]
        exact Clifford.mul_mem_evenOdd hj' hi'⟩
    | inv a _ ha =>
      obtain ⟨i, hi, hi'⟩ := ha
      exact ⟨i, hi', by rw [inv_inv]; exact hi⟩
  obtain ⟨i, hi, -⟩ := key x hx
  fin_cases i
  · exact Or.inl hi
  · exact Or.inr hi

/-- For `V = 0` the group `Pin(V)` is `{1, -1}`. -/
theorem mem_pinGroup_iff_of_subsingleton [Subsingleton V] (x : (Clifford V)ˣ) :
    x ∈ pinGroup V ↔ x = 1 ∨ x = -1 := by
  constructor
  · intro hx
    induction hx using Subgroup.closure_induction with
    | mem s hs =>
      obtain hs | ⟨u, hu, -⟩ := hs
      · exact Or.inr (Units.ext (by rw [hs, Units.val_neg, Units.val_one]))
      · rw [Subsingleton.elim u 0, norm_zero] at hu
        exact absurd hu zero_ne_one
    | one => exact Or.inl rfl
    | mul a b _ _ ha hb =>
      rcases ha with rfl | rfl <;> rcases hb with rfl | rfl
      · exact Or.inl (one_mul 1)
      · exact Or.inr (one_mul _)
      · exact Or.inr (mul_one _)
      · exact Or.inl (by rw [neg_mul_neg, one_mul])
    | inv a _ ha =>
      rcases ha with rfl | rfl
      · exact Or.inl inv_one
      · exact Or.inr (by rw [inv_neg, inv_one])
  · rintro (rfl | rfl)
    · exact one_mem _
    · exact neg_one_mem_pinGroup

end General

section Line

/-- In `Cl(ℝ)` the unit vector `e = 1` of `ℝ` has `e⁴ = 1`. -/
theorem ι_one_pow_four : ι (cliffordForm ℝ) (1 : ℝ) ^ 4 = 1 := by
  have h := Clifford.ι_mul_ι_self_of_norm_eq_one (1 : ℝ) norm_one
  rw [show 4 = 2 + 2 from rfl, pow_add, pow_two, h, neg_mul_neg, one_mul]

/-- In `Cl(ℝ)` the unit vector `e = 1` of `ℝ` is neither `1` nor `-1`: it has order four. -/
theorem ι_one_ne_one_and_ne_neg_one :
    ι (cliffordForm ℝ) (1 : ℝ) ≠ 1 ∧ ι (cliffordForm ℝ) (1 : ℝ) ≠ -1 := by
  have h := Clifford.ι_mul_ι_self_of_norm_eq_one (1 : ℝ) norm_one
  have hne : (-1 : Clifford ℝ) ≠ 1 := fun h1 => by
    have h2 : algebraMap ℝ (Clifford ℝ) (-1) = algebraMap ℝ (Clifford ℝ) 1 := by
      rw [map_neg, map_one, h1]
    have h3 : (-1 : ℝ) = 1 := Clifford.algebraMap_injective h2
    norm_num at h3
  constructor
  · intro h1
    rw [h1, one_mul] at h
    exact hne h.symm
  · intro h1
    rw [h1, neg_mul_neg, one_mul] at h
    exact hne h.symm

/-- For `V = ℝ` the group `Pin(V)` is cyclic of order four, generated by the unit vector `e = 1`
with `e² = -1`: its elements are `1`, `e`, `-1` and `-e`. -/
theorem mem_pinGroup_real_iff (x : (Clifford ℝ)ˣ) :
    x ∈ pinGroup ℝ ↔ (x : Clifford ℝ) = 1 ∨ (x : Clifford ℝ) = ι (cliffordForm ℝ) (1 : ℝ) ∨
      (x : Clifford ℝ) = -1 ∨ (x : Clifford ℝ) = -ι (cliffordForm ℝ) (1 : ℝ) := by
  have h2 := Clifford.ι_mul_ι_self_of_norm_eq_one (1 : ℝ) norm_one
  have h4 := ι_one_pow_four
  constructor
  · intro hx
    have key : ∃ k : ℕ, (x : Clifford ℝ) = ι (cliffordForm ℝ) (1 : ℝ) ^ k := by
      induction hx using Subgroup.closure_induction with
      | mem s hs =>
        obtain hs | ⟨v, hv, hs⟩ := hs
        · exact ⟨2, by rw [hs, pow_two, h2]⟩
        · rw [Real.norm_eq_abs] at hv
          rcases (abs_eq zero_le_one).mp hv with rfl | rfl
          · exact ⟨1, by rw [hs, pow_one]⟩
          · exact ⟨3, by rw [hs, map_neg, pow_succ, pow_two, h2, neg_one_mul]⟩
      | one => exact ⟨0, by rw [Units.val_one, pow_zero]⟩
      | mul a b _ _ ha hb =>
        obtain ⟨j, hj⟩ := ha
        obtain ⟨k, hk⟩ := hb
        exact ⟨j + k, by rw [Units.val_mul, hj, hk, pow_add]⟩
      | inv a _ ha =>
        obtain ⟨k, hk⟩ := ha
        exact ⟨3 * k, Units.inv_eq_of_mul_eq_one_right (by
          rw [hk, ← pow_add, show k + 3 * k = 4 * k by ring, pow_mul, h4, one_pow])⟩
    obtain ⟨k, hk⟩ := key
    have hmod : ι (cliffordForm ℝ) (1 : ℝ) ^ k = ι (cliffordForm ℝ) (1 : ℝ) ^ (k % 4) := by
      conv_lhs => rw [← Nat.mod_add_div k 4, pow_add, pow_mul, h4, one_pow, mul_one]
    rw [hk, hmod]
    have hlt : k % 4 < 4 := Nat.mod_lt k (by norm_num)
    interval_cases k % 4
    · exact Or.inl (pow_zero _)
    · exact Or.inr (Or.inl (pow_one _))
    · exact Or.inr (Or.inr (Or.inl (by rw [pow_two, h2])))
    · exact Or.inr (Or.inr (Or.inr (by rw [pow_succ, pow_two, h2, neg_one_mul])))
  · rintro (hx | hx | hx | hx)
    · rw [show x = 1 from Units.ext (by rw [hx, Units.val_one])]
      exact one_mem _
    · exact mem_pinGroup_of_val_eq_ι 1 norm_one x hx
    · rw [show x = -1 from Units.ext (by rw [hx, Units.val_neg, Units.val_one])]
      exact neg_one_mem_pinGroup
    · exact mem_pinGroup_of_val_eq_ι (-1) (by rw [norm_neg, norm_one]) x (by rw [hx, map_neg])

end Line

section Mathlib

variable {V : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]

/-- Every element of the Lipschitz group of `-‖·‖²` is a positive multiple of an element of
`Pin(V)`. -/
theorem exists_smul_pinGroup_of_mem_lipschitzGroup (x : (Clifford V)ˣ)
    (hx : x ∈ lipschitzGroup (cliffordForm V)) :
    ∃ c : ℝ, 0 < c ∧ ∃ y ∈ pinGroup V, (x : Clifford V) = c • (y : Clifford V) := by
  have hnt : Nontrivial (Clifford V) := ⟨⟨1, 0, fun h => by
    have h1 : algebraMap ℝ (Clifford V) 1 = algebraMap ℝ (Clifford V) 0 := by
      rw [map_one, map_zero, h]
    exact one_ne_zero (Clifford.algebraMap_injective h1)⟩⟩
  induction hx using Subgroup.closure_induction with
  | mem s hs =>
    obtain ⟨m, hm⟩ := hs
    have hm0 : m ≠ 0 := by
      rintro rfl
      rw [map_zero] at hm
      exact s.ne_zero hm.symm
    have hn : 0 < ‖m‖ := norm_pos_iff.2 hm0
    obtain ⟨p, hp, hpv, -⟩ := exists_mem_pinGroup_val_eq_ι (‖m‖⁻¹ • m)
      (by rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne'])
    exact ⟨‖m‖, hn, p, hp, by rw [hpv, ← map_smul, smul_inv_smul₀ hn.ne', hm]⟩
  | one => exact ⟨1, one_pos, 1, one_mem _, by rw [one_smul]⟩
  | mul a b _ _ ha hb =>
    obtain ⟨c, hc, y, hy, hay⟩ := ha
    obtain ⟨d, hd, z, hz, hbz⟩ := hb
    exact ⟨c * d, mul_pos hc hd, y * z, mul_mem hy hz, by
      rw [Units.val_mul, hay, hbz, Units.val_mul, smul_mul_smul_comm]⟩
  | inv a _ ha =>
    obtain ⟨c, hc, y, hy, hay⟩ := ha
    refine ⟨c⁻¹, inv_pos.2 hc, y⁻¹, inv_mem hy, Units.inv_eq_of_mul_eq_one_right ?_⟩
    rw [hay, smul_mul_smul_comm, mul_inv_cancel₀ hc.ne', Units.mul_inv, one_smul]

/-- For `V ≠ 0` the group `Pin(V)`, generated by `-1` and the unit vectors, is Mathlib's pin group
of the form `-‖·‖²`: the unitary elements of the Lipschitz group. -/
theorem mem_pinGroup_iff_mem_mathlib_pinGroup [Nontrivial V] (x : (Clifford V)ˣ) :
    x ∈ pinGroup V ↔ (x : Clifford V) ∈ _root_.pinGroup (cliffordForm V) := by
  rw [_root_.pinGroup.units_mem_iff]
  constructor
  · intro hx
    have h := star_mul_self_of_mem_pinGroup x hx
    refine ⟨?_, Unitary.mem_iff.2 ⟨h, by rw [← Units.inv_eq_of_mul_eq_one_left h, Units.mul_inv]⟩⟩
    obtain ⟨w, hw⟩ := exists_ne (0 : V)
    have hn : 0 < ‖w‖ := norm_pos_iff.2 hw
    have he : ‖(‖w‖⁻¹ • w)‖ = 1 := by
      rw [norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ hn.ne']
    obtain ⟨p, -, hpv, -⟩ := exists_mem_pinGroup_val_eq_ι (‖w‖⁻¹ • w) he
    have hp : p ∈ lipschitzGroup (cliffordForm V) := Subgroup.subset_closure ⟨_, hpv.symm⟩
    have hle : pinGroup V ≤ lipschitzGroup (cliffordForm V) := by
      refine (Subgroup.closure_le _).2 ?_
      rintro s (hs | ⟨v, -, hs⟩)
      · rw [show s = p * p from Units.ext (by
          rw [hs, Units.val_mul, hpv, Clifford.ι_mul_ι_self_of_norm_eq_one _ he])]
        exact mul_mem hp hp
      · exact Subgroup.subset_closure ⟨v, hs.symm⟩
    exact hle hx
  · rintro ⟨hl, hu⟩
    obtain ⟨c, hc, y, hy, hxy⟩ := exists_smul_pinGroup_of_mem_lipschitzGroup x hl
    have h1 : star (x : Clifford V) * x = 1 := (Unitary.mem_iff.1 hu).1
    rw [hxy, CliffordAlgebra.star_smul, smul_mul_smul_comm, star_mul_self_of_mem_pinGroup y hy,
      Algebra.smul_def, mul_one] at h1
    have h2 : c * c = 1 := Clifford.algebraMap_injective (by rw [h1, map_one])
    have h3 : c = 1 := by nlinarith
    rw [show x = y from Units.ext (by rw [hxy, h3, one_smul])]
    exact hy

/-- For `V = 0` Mathlib's pin group is trivial and misses `-1`, which the page puts into `Pin(V)`
by hand. -/
theorem neg_one_notMem_mathlib_pinGroup [Subsingleton V] :
    (-1 : Clifford V) ∉ _root_.pinGroup (cliffordForm V) := fun h => by
  have h1 : ((-1 : (Clifford V)ˣ) : Clifford V) ∈ _root_.pinGroup (cliffordForm V) := by
    rwa [Units.val_neg, Units.val_one]
  have h2 := _root_.pinGroup.units_mem_lipschitzGroup h1
  have h3 : lipschitzGroup (cliffordForm V) = ⊥ := by
    refine Subgroup.closure_eq_bot_iff.2 ?_
    rintro s ⟨m, hm⟩
    rw [Subsingleton.elim m 0, map_zero] at hm
    have h0 := s.mul_inv
    rw [← hm, zero_mul] at h0
    have h01 : algebraMap ℝ (Clifford V) 0 = algebraMap ℝ (Clifford V) 1 := by
      rw [map_zero, map_one, h0]
    exact absurd (Clifford.algebraMap_injective h01) zero_ne_one
  rw [h3, Subgroup.mem_bot] at h2
  exact neg_one_ne_one_units h2

/-- The link with the second description `InnerProductSpace.pin` of the pin group, generated by
the scalars `±1` and the unit vectors, on which `Pin^c` and `Spin^c` are built: it is the same
subgroup. -/
theorem pinGroup_eq_pin : pinGroup V = pin V := by
  refine le_antisymm ((Subgroup.closure_le _).2 ?_) ((Subgroup.closure_le _).2 ?_)
  · rintro s (hs | ⟨v, hv, hs⟩)
    · exact Subgroup.subset_closure (Or.inl ⟨-1, by rw [abs_neg, abs_one], by
        rw [hs, map_neg, map_one]; rfl⟩)
    · exact Subgroup.subset_closure (Or.inr ⟨v, hv, hs⟩)
  · rintro s (⟨r, hr, hs⟩ | ⟨v, hv, hs⟩)
    · rcases (abs_eq zero_le_one).mp hr with rfl | rfl
      · rw [show s = 1 from Units.ext (by rw [hs, map_one, Units.val_one])]
        exact one_mem _
      · exact Subgroup.subset_closure (Or.inl (by rw [hs, map_neg, map_one]; rfl))
    · exact Subgroup.subset_closure (Or.inr ⟨v, hv, hs⟩)

end Mathlib

section Functoriality

variable {V W : Type} [NormedAddCommGroup V] [InnerProductSpace ℝ V]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- An algebra map `Cl(V) → Cl(W)` that restricts to a linear isometric embedding `φ : V → W` on
the vectors sends `Pin(V)` into `Pin(W)`. -/
theorem map_mem_pinGroup (φ : V →ₗᵢ[ℝ] W) (F : Clifford V →ₐ[ℝ] Clifford W)
    (hF : ∀ v, F (ι (cliffordForm V) v) = ι (cliffordForm W) (φ v)) (x : (Clifford V)ˣ)
    (hx : x ∈ pinGroup V) : Units.map (F : Clifford V →* Clifford W) x ∈ pinGroup W := by
  have hle : pinGroup V ≤ (pinGroup W).comap (Units.map (F : Clifford V →* Clifford W)) := by
    refine (Subgroup.closure_le _).2 ?_
    rintro s (hs | ⟨v, hv, hs⟩) <;> refine Subgroup.subset_closure ?_
    · exact Or.inl (by rw [Units.coe_map, MonoidHom.coe_coe, hs, map_neg, map_one])
    · exact Or.inr ⟨φ v, by rw [LinearIsometry.norm_map, hv], by
        rw [Units.coe_map, MonoidHom.coe_coe, hs, hF]⟩
  exact hle hx

/-- A linear isometric embedding `φ : V → W` extends to an algebra map `Cl(φ) : Cl(V) → Cl(W)`,
which sends `Pin(V)` into `Pin(W)`: this restriction is `Pin(φ)`. -/
theorem exists_algHom_map_pinGroup (φ : V →ₗᵢ[ℝ] W) :
    ∃ F : Clifford V →ₐ[ℝ] Clifford W,
      (∀ v, F (ι (cliffordForm V) v) = ι (cliffordForm W) (φ v)) ∧
        ∀ x ∈ pinGroup V, Units.map (F : Clifford V →* Clifford W) x ∈ pinGroup W := by
  have hφ : ∀ v, cliffordForm W (φ v) = cliffordForm V v := fun v => by
    rw [Clifford.cliffordForm_apply, Clifford.cliffordForm_apply, LinearIsometry.norm_map]
  have hF : ∀ v, CliffordAlgebra.map ⟨φ.toLinearMap, hφ⟩ (ι (cliffordForm V) v) =
      ι (cliffordForm W) (φ v) := fun v => map_apply_ι _ v
  exact ⟨CliffordAlgebra.map ⟨φ.toLinearMap, hφ⟩, hF, fun x hx => map_mem_pinGroup φ _ hF x hx⟩

end Functoriality

end PinGroupTests

end InnerProductSpace
