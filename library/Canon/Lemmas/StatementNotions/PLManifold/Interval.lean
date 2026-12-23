/-
The interval as a compact piecewise-linear manifold.
-/
import Canon.Lemmas.StatementNotions.PLTopology.GluingOfCover

/-!
# The interval

The interval is covered by its two halves, and so it is glued from two copies of itself.

## Main definitions

* `PLBlob.point`, `PLBlob.interval`: the point and the interval.
* `PLBlob.interval.affine c d`: the affine map `t ↦ c t + d` from the interval to itself.

## Main results

* `PLBlob.interval.exists_isCover_halves`: the interval is covered by its two halves.
-/

open Set

noncomputable section

namespace PLBlob

/-- The point. -/
abbrev point : Manifold 0 := ⟨0, cube 0, isCompact_Icc, fun _ _ => isLocallyCube_cube⟩

/-- The interval `[0, 1]`. -/
abbrev interval : Manifold 1 := ⟨1, cube 1, isCompact_Icc, fun _ _ => isLocallyCube_cube⟩

/-- The only point. -/
def point.mk : point := ⟨0, le_rfl, fun _ => zero_le_one⟩

theorem point.eq (x y : point) : x = y := Subtype.ext (Subsingleton.elim (α := Fin 0 → ℝ) _ _)

theorem isPL_const_point {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {Q : Set V} (q : Q) :
    IsPL fun _ : point => q :=
  isPL_of_affine continuous_const (AffineMap.const ℝ _ (q : V)) fun _ => rfl

namespace interval

/-- The coordinate of a point. -/
def coord (x : interval) : ℝ := x.1 (0 : Fin 1)

/-- The point with coordinate `t`. -/
def mk (t : ℝ) (h : t ∈ Icc (0 : ℝ) 1) : interval := ⟨fun _ => t, fun _ => h.1, fun _ => h.2⟩

@[simp] theorem coord_mk {t : ℝ} (h : t ∈ Icc (0 : ℝ) 1) : coord (mk t h) = t := rfl

theorem coord_mem (x : interval) : coord x ∈ Icc (0 : ℝ) 1 :=
  ⟨x.2.1 (0 : Fin 1), x.2.2 (0 : Fin 1)⟩

theorem ext {x y : interval} (h : coord x = coord y) : x = y :=
  Subtype.ext (funext (Fin.forall_fin_one.2 h))

theorem continuous_coord : Continuous coord :=
  (continuous_apply (0 : Fin 1)).comp continuous_subtype_val

/-- The boundary consists of the two ends. -/
theorem mem_range_incl_iff (x : interval) :
    x ∈ range interval.incl ↔ coord x = 0 ∨ coord x = 1 := by
  have h : (x : Fin 1 → ℝ) ∈ boundarySet 1 (cube 1) ↔ ∃ i, x.1 i = 0 ∨ x.1 i = 1 :=
    mem_boundarySet_Icc_iff (fun _ => zero_lt_one) x.2
  exact (show _ ↔ _ from ⟨fun ⟨y, hy⟩ => hy ▸ y.2, fun h => ⟨⟨x.1, h⟩, rfl⟩⟩).trans
    (h.trans Fin.exists_fin_one)

/-- The affine map `t ↦ c t + d` from the interval to itself. -/
def affine (c d : ℝ) (h0 : d ∈ Icc (0 : ℝ) 1) (h1 : c + d ∈ Icc (0 : ℝ) 1) (x : interval) :
    interval :=
  interval.mk (c * coord x + d) <| by
    have h := (convex_Icc (0 : ℝ) 1) h0 h1 (sub_nonneg.2 (coord_mem x).2) (coord_mem x).1
      (sub_add_cancel 1 (coord x))
    convert h using 1
    simp only [smul_eq_mul]
    ring

variable {c d : ℝ} (h0 : d ∈ Icc (0 : ℝ) 1) (h1 : c + d ∈ Icc (0 : ℝ) 1)

@[simp] theorem coord_affine (x : interval) : coord (affine c d h0 h1 x) = c * coord x + d := rfl

theorem isPL_affine : IsPL (affine c d h0 h1) :=
  isPL_of_affine (Continuous.subtype_mk (continuous_pi fun _ =>
    (continuous_coord.const_mul c).add continuous_const) _)
    (AffineMap.pi fun _ => c • AffineMap.proj (0 : Fin 1) + AffineMap.const ℝ _ d) fun x =>
      funext fun _ => by simp [affine, mk, coord]

theorem affine_injective (hc : c ≠ 0) : Function.Injective (affine c d h0 h1) := fun _ _ h =>
  ext (mul_left_cancel₀ hc (add_right_cancel (b := d) (congrArg coord h)))

/-- The upper half of the interval. -/
def upperHalf : interval → interval := affine 2⁻¹ 2⁻¹ (by norm_num) (by norm_num)

/-- The interval is covered by its upper half and an interval embedded as the lower half. -/
theorem exists_isCover {a : interval → interval} (ha : IsPL a) (ha' : Function.Injective a)
    (hr : range a = {x | coord x ≤ 2⁻¹}) {p : interval.boundary}
    (hp : coord (a (interval.incl p)) = 2⁻¹) : ∃ q : interval.boundary,
      coord (interval.incl q) = 0 ∧
        PLTopology.IsCover a upperHalf (fun _ : point => p) fun _ => q := by
  obtain ⟨q, hq⟩ := (mem_range_incl_iff (mk 0 (by simp))).2 (Or.inl rfl)
  have hq0 : coord (interval.incl q) = 0 := congrArg coord hq
  have hinj : Function.Injective upperHalf := affine_injective _ _ (by norm_num)
  have hle (x : interval) : coord (a x) ≤ 2⁻¹ := hr.subset (mem_range_self x)
  refine ⟨q, hq0, ha, isPL_affine _ _, ha', hinj, fun x => ?_, isPL_const_point p,
    isPL_const_point q, fun _ _ _ => point.eq _ _, fun _ _ _ => point.eq _ _, fun x y => ?_⟩
  · refine (le_total (coord x) 2⁻¹).imp (fun h => hr.superset h) fun h => ?_
    have h1 := (coord_mem x).2
    refine ⟨mk (2 * coord x - 1) ⟨by linarith, by linarith⟩, ext ?_⟩
    show 2⁻¹ * (2 * coord x - 1) + 2⁻¹ = coord x
    ring
  · have hy : coord (upperHalf y) = 2⁻¹ * coord y + 2⁻¹ := rfl
    constructor
    · intro h
      have h1 := hle x
      have h2 := (coord_mem y).1
      rw [h, hy] at h1
      have h3 : coord y = 0 := by linarith
      refine ⟨point.mk, ha' (ext ?_), ext (h3.trans hq0.symm)⟩
      rw [h, hy, h3, hp, mul_zero, zero_add]
    · rintro ⟨-, rfl, rfl⟩
      refine ext (hp.trans ?_)
      rw [hy, hq0, mul_zero, zero_add]

/-- The lower half of the interval. -/
def lowerHalf : interval → interval := affine 2⁻¹ 0 (by norm_num) (by norm_num)

theorem isPL_lowerHalf : IsPL lowerHalf := isPL_affine _ _

theorem lowerHalf_injective : Function.Injective lowerHalf :=
  affine_injective _ _ (by norm_num)

theorem coord_lowerHalf (x : interval) : coord (lowerHalf x) = 2⁻¹ * coord x := add_zero _

theorem range_lowerHalf : range lowerHalf = {x | coord x ≤ 2⁻¹} := by
  refine subset_antisymm (range_subset_iff.2 fun x => ?_) fun x hx => ?_
  · show coord (lowerHalf x) ≤ 2⁻¹
    rw [coord_lowerHalf]
    linarith [(coord_mem x).2]
  · replace hx : coord x ≤ 2⁻¹ := hx
    refine ⟨mk (2 * coord x) ⟨by linarith [(coord_mem x).1], by linarith⟩, ext ?_⟩
    exact (coord_lowerHalf _).trans (inv_mul_cancel_left₀ two_ne_zero _)

/-- The interval is covered by its two halves. -/
theorem exists_isCover_halves : ∃ p q : interval.boundary, coord (interval.incl p) = 1 ∧
    coord (interval.incl q) = 0 ∧
      PLTopology.IsCover lowerHalf upperHalf (fun _ : point => p) fun _ => q := by
  obtain ⟨p, hp⟩ := (mem_range_incl_iff (mk 1 (by norm_num))).2 (Or.inr rfl)
  have hp1 : coord (interval.incl p) = 1 := congrArg coord hp
  exact ⟨p, (exists_isCover isPL_lowerHalf lowerHalf_injective range_lowerHalf
    (by rw [coord_lowerHalf, hp1, mul_one])).imp fun q h => ⟨hp1, h⟩⟩

end interval

end PLBlob

end
