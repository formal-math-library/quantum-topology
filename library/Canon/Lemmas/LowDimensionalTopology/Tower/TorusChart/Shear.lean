/-
Shears between two tori with charts.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusLift
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Periods

/-!
# Shears of tori

The linear map `(x, y) ↦ (x + k * y, ε * y)` of the plane respects the lattice, so between two tori
with charts it gives a bijection with boundedly many pieces.  It pulls periods back by
`(a, b) ↦ (a, k * a + ε * b)`.

## Main definitions and results

* `LowDimensionalTopology.Tower.shearPlane`: the map of the plane.
* `LowDimensionalTopology.Tower.IsTorusChart.exists_shear`: the shear between two tori with charts.
* `LowDimensionalTopology.Tower.periods_comp_shear`: its action on periods.
-/

open Set Complex

noncomputable section

namespace LowDimensionalTopology.Tower

/-- The map `(x, y) ↦ (x + k * y, ε * y)` of the plane. -/
def shearPlane (k ε : ℤ) : ℂ →ₗ[ℝ] ℂ :=
  reLm.smulRight (1 : ℂ) + imLm.smulRight ((k : ℂ) + ε * I)

/-- The formula. -/
theorem shearPlane_apply (k ε : ℤ) (z : ℂ) :
    shearPlane k ε z = (z.re + k * z.im : ℝ) + (ε * z.im : ℝ) * I := by
  simp [shearPlane, Complex.real_smul]
  ring

/-- Real translations commute with it. -/
theorem shearPlane_add_ofReal (k ε : ℤ) (z : ℂ) (s : ℝ) :
    shearPlane k ε (z + s) = shearPlane k ε z + s := by
  simp [shearPlane_apply]
  ring

/-- It carries the lattice into itself. -/
theorem shearPlane_add_lattice (k ε : ℤ) (z : ℂ) (a b : ℤ) :
    shearPlane k ε (z + (a + b * I)) =
      shearPlane k ε z + (((a + k * b : ℤ) : ℂ) + (ε * b : ℤ) * I) := by
  simp [shearPlane_apply]
  ring

/-- The inverse map. -/
theorem shearPlane_shearPlane {k ε : ℤ} (hε : IsUnit ε) (z : ℂ) :
    shearPlane (-(k * ε)) ε (shearPlane k ε z) = z := by
  rcases Int.isUnit_iff.1 hε with rfl | rfl <;> simp [shearPlane_apply]

variable {V W : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]
  [NormedSpace ℝ W] {N N' : ℕ} {T : Set V} {c : ℂ → V} {d : V → ℂ} {T' : Set W} {c' : ℂ → W}
  {d' : W → ℂ}

/-- **The shear of a torus.**  Between two tori with charts the shear gives a bijection with
boundedly many pieces. -/
theorem IsTorusChart.exists_shear (hc : IsTorusChart N T c d) (hc' : IsTorusChart N' T' c' d')
    (k : ℤ) {ε : ℤ} (hε : IsUnit ε) :
    ∃ g : V → W, HasPiecesOn ((2 * k.natAbs + 5) ^ 2 * N' * N) g T ∧ ContinuousOn g T ∧
      BijOn g T T' ∧ ∀ z, g (c z) = c' (shearPlane k ε z) := by
  have hgc : ∀ z, c' (shearPlane k ε (d (c z))) = c' (shearPlane k ε z) := fun z => by
    obtain ⟨a, b, hab⟩ := (hc.eq_iff _ z).1 (hc.section_spec _ (hc.apply_mem z)).1
    rw [show d (c z) = z + (a + b * I) by rw [← hab]; ring, shearPlane_add_lattice, hc'.apply_add]
  refine ⟨fun x => c' (shearPlane k ε (d x)), ?_, ?_, ⟨fun x _ => hc'.apply_mem _, ?_, ?_⟩, hgc⟩
  · refine ((hc'.hasPiecesOn_box (k.natAbs + 1)).comp
      ((hasPiecesOn_affine (shearPlane k ε).toAffineMap _).comp hc.piecesSection
        fun x hx => (hc.section_spec x hx).2) fun x hx => ?_).mono (le_of_eq (by ring))
    obtain ⟨⟨a0, a1⟩, b0, b1⟩ := mem_reProdIm.1 (hc.section_spec x hx).2
    have hk : |(k : ℝ) * (d x).im| ≤ k.natAbs := by
      rw [abs_mul, abs_of_nonneg b0, Nat.cast_natAbs, Int.cast_abs]
      exact mul_le_of_le_one_right (abs_nonneg _) b1
    refine ⟨?_, ?_⟩
    · rw [Function.comp_apply, LinearMap.coe_toAffineMap, shearPlane_apply]
      simp only [add_re, mul_re, ofReal_re, ofReal_im, I_re, I_im, mul_zero, zero_mul, sub_zero,
        add_zero]
      refine (abs_add_le _ _).trans ?_
      rw [abs_of_nonneg a0]
      push_cast
      linarith
    · rw [Function.comp_apply, LinearMap.coe_toAffineMap, shearPlane_apply]
      simp only [add_im, mul_im, ofReal_re, ofReal_im, I_re, I_im, mul_zero, mul_one, zero_add,
        add_zero]
      rw [abs_mul, show |(ε : ℝ)| = 1 by rcases Int.isUnit_iff.1 hε with rfl | rfl <;> simp,
        one_mul, abs_of_nonneg b0]
      exact b1.trans (by simp)
  · refine hc.continuousOn_of_comp ?_
    rw [show (fun x => c' (shearPlane k ε (d x))) ∘ c = fun z => c' (shearPlane k ε z) from
      funext hgc]
    exact hc'.continuous.comp (shearPlane k ε).continuous_of_finiteDimensional
  · intro x hx y hy h
    obtain ⟨a, b, hab⟩ := (hc'.eq_iff _ _).1 h
    have := congrArg (shearPlane (-(k * ε)) ε) (sub_eq_iff_eq_add'.1 hab)
    rw [shearPlane_shearPlane hε, shearPlane_add_lattice, shearPlane_shearPlane hε] at this
    rw [← (hc.section_spec x hx).1, ← (hc.section_spec y hy).1, this, hc.apply_add]
  · intro y hy
    refine ⟨c (shearPlane (-(k * ε)) ε (d' y)), hc.apply_mem _, (hgc _).trans ?_⟩
    have h := shearPlane_shearPlane (k := -(k * ε)) hε (d' y)
    rw [show -(-(k * ε) * ε) = k by rw [neg_mul, neg_neg, mul_assoc, Int.isUnit_mul_self hε,
      mul_one]] at h
    rw [h, (hc'.section_spec y hy).1]

/-- **The periods behind a shear.** -/
theorem periods_comp_shear {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y] {b : C(ℂ, X)}
    {b' : C(ℂ, Y)} (hb : IsLatticeCover b) (hb' : IsLatticeCover b') {g : C(X, Y)} {k ε : ℤ}
    (hg : ∀ z, g (b z) = b' (shearPlane k ε z)) (f : C(Y, Circle)) :
    periods b (f.comp g) = ((periods b' f).1, k * (periods b' f).1 + ε * (periods b' f).2) := by
  obtain ⟨G, hG, hGper⟩ := hb'.exists_lift_periods f
  refine hb.periods_eq (G := G.comp ⟨shearPlane k ε,
    (shearPlane k ε).continuous_of_finiteDimensional⟩) ⟨fun z => ?_, fun z a c => ?_⟩
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, hG, hg]
  · simp only [ContinuousMap.comp_apply, ContinuousMap.coe_mk, shearPlane_add_lattice, hGper]
    push_cast
    ring

end LowDimensionalTopology.Tower

end
