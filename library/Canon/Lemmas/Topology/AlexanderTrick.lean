/-
The Alexander trick.
-/
import Canon.Lemmas.Topology.Isotopy
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph

/-!
# The Alexander trick

A homeomorphism of the closed unit ball of a real normed space that fixes the unit sphere
pointwise is isotopic to the identity.  The isotopy shrinks the support of the homeomorphism
towards the centre: at time `t > 0` it is `x ↦ t • h (t⁻¹ • x)` on the ball of radius `t`
and the identity outside it.

To avoid case distinctions, a self-map `k` of the ball is described through its displacement
`d y = k (ρ y) - ρ y`, where `ρ` is the radial retraction of the space onto the ball; the
isotopy is then `(t, x) ↦ x + t • d (t⁻¹ • x)`.

## Main results

* `Homeomorph.exists_isotopy_of_forall_norm_eq_one`: the isotopy, with every stage fixing the
  unit sphere pointwise.
* `Homeomorph.isotopic_refl_of_forall_norm_eq_one`: the Alexander trick.
-/

open Metric Set Filter Topology

namespace AlexanderTrick

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The radial retraction of a normed space onto its closed unit ball. -/
noncomputable def radial (y : E) : E := (max 1 ‖y‖)⁻¹ • y

/-- The radial retraction is continuous. -/
theorem continuous_radial : Continuous (radial : E → E) := by
  unfold radial
  refine Continuous.smul (Continuous.inv₀ (by fun_prop) fun y => ?_) continuous_id
  exact (lt_of_lt_of_le zero_lt_one (le_max_left _ _)).ne'

/-- The radial retraction takes values in the closed unit ball. -/
theorem norm_radial_le (y : E) : ‖radial y‖ ≤ 1 := by
  unfold radial
  have h0 : (0 : ℝ) < max 1 ‖y‖ := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  rw [norm_smul, norm_inv, Real.norm_of_nonneg h0.le, inv_mul_le_iff₀ h0, mul_one]
  exact le_max_right _ _

/-- The radial retraction takes values in the closed unit ball. -/
theorem radial_mem (y : E) : radial y ∈ closedBall (0 : E) 1 := by
  simpa using norm_radial_le y

/-- The radial retraction fixes the closed unit ball. -/
theorem radial_of_norm_le {y : E} (hy : ‖y‖ ≤ 1) : radial y = y := by
  unfold radial
  rw [max_eq_left hy, inv_one, one_smul]

/-- The radial retraction sends the outside of the open unit ball to the unit sphere. -/
theorem norm_radial_of_one_le {y : E} (hy : 1 ≤ ‖y‖) : ‖radial y‖ = 1 := by
  unfold radial
  have h0 : (0 : ℝ) < ‖y‖ := lt_of_lt_of_le zero_lt_one hy
  rw [max_eq_right hy, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ h0.ne']

/-- The displacement of a self-map `k` of the closed unit ball, extended to the whole space:
`y ↦ k (ρ y) - ρ y` with `ρ` the radial retraction. -/
noncomputable def disp (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (y : E) : E :=
  (k ⟨radial y, radial_mem y⟩ : E) - radial y

/-- The displacement of a continuous map is continuous. -/
theorem continuous_disp {k : closedBall (0 : E) 1 → closedBall (0 : E) 1} (hk : Continuous k) :
    Continuous (disp k) := by
  unfold disp
  refine Continuous.sub ?_ continuous_radial
  exact continuous_subtype_val.comp (hk.comp (continuous_radial.subtype_mk _))

/-- The displacement is bounded by `2`. -/
theorem norm_disp_le (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (y : E) :
    ‖disp k y‖ ≤ 2 := by
  unfold disp
  have h1 : ‖(k ⟨radial y, radial_mem y⟩ : E)‖ ≤ 1 :=
    mem_closedBall_zero_iff.1 (k ⟨radial y, radial_mem y⟩).2
  calc ‖(k ⟨radial y, radial_mem y⟩ : E) - radial y‖
      ≤ ‖(k ⟨radial y, radial_mem y⟩ : E)‖ + ‖radial y‖ := norm_sub_le _ _
    _ ≤ 1 + 1 := add_le_add h1 (norm_radial_le y)
    _ = 2 := by norm_num

/-- On the closed unit ball the displacement is `k y - y`. -/
theorem disp_of_norm_le (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) {y : E}
    (hy : ‖y‖ ≤ 1) : disp k y = (k ⟨y, by simpa using hy⟩ : E) - y := by
  unfold disp
  have h := radial_of_norm_le hy
  congr 1
  · congr 2
    exact Subtype.ext h

/-- Outside the open unit ball the displacement of a map fixing the sphere vanishes. -/
theorem disp_of_one_le {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) {y : E} (hy : 1 ≤ ‖y‖) :
    disp k y = 0 := by
  unfold disp
  rw [hk ⟨radial y, radial_mem y⟩ (norm_radial_of_one_le hy), sub_self]

/-- The extension by the identity of a self-map of the ball: `y ↦ y + disp k y`. -/
noncomputable def ext (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (y : E) : E :=
  y + disp k y

/-- On the closed unit ball the extension agrees with `k`. -/
theorem ext_of_norm_le (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) {y : E}
    (hy : ‖y‖ ≤ 1) : ext k y = k ⟨y, by simpa using hy⟩ := by
  unfold ext
  rw [disp_of_norm_le k hy]
  abel

/-- Outside the open unit ball the extension of a map fixing the sphere is the identity. -/
theorem ext_of_one_le {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) {y : E} (hy : 1 ≤ ‖y‖) :
    ext k y = y := by
  unfold ext
  rw [disp_of_one_le hk hy, add_zero]

/-- The extension preserves the norm condition `‖y‖ ≤ 1`. -/
theorem norm_ext_le (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) {y : E}
    (hy : ‖y‖ ≤ 1) : ‖ext k y‖ ≤ 1 := by
  rw [ext_of_norm_le k hy]
  exact mem_closedBall_zero_iff.1 (k ⟨y, by simpa using hy⟩).2

/-- The extension of a composite is the composite of the extensions. -/
theorem ext_comp {k k' : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
    (hk' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k' x = x) (y : E) :
    ext (k ∘ k') y = ext k (ext k' y) := by
  rcases le_or_gt ‖y‖ 1 with hy | hy
  · rw [ext_of_norm_le _ hy, ext_of_norm_le k (norm_ext_le k' hy)]
    simp only [Function.comp_apply]
    congr 2
    exact Subtype.ext (ext_of_norm_le k' hy).symm
  · have hcomp : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → (k ∘ k') x = x := by
      intro x hx
      simp only [Function.comp_apply]
      rw [hk' x hx, hk x hx]
    rw [ext_of_one_le hcomp hy.le, ext_of_one_le hk' hy.le, ext_of_one_le hk hy.le]

/-- The extension of the identity is the identity. -/
theorem ext_id (y : E) : ext (id : closedBall (0 : E) 1 → closedBall (0 : E) 1) y = y := by
  unfold ext disp
  simp

/-- The Alexander family of a self-map `k` of the ball: `(t, x) ↦ x + t • d (t⁻¹ • x)`, where `d`
is the displacement of `k`.  For `t ≠ 0` this is `t • k̃ (t⁻¹ • x)`, with `k̃` the extension of
`k` by the identity, and for `t = 0` it is the identity. -/
noncomputable def family (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (p : ℝ × E) : E :=
  p.2 + p.1 • disp k (p.1⁻¹ • p.2)

/-- At time `0` the Alexander family is the identity. -/
theorem family_zero (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (x : E) :
    family k (0, x) = x := by
  simp [family]

/-- For `t ≠ 0` the Alexander family is the conjugate of the extension by the homothety of
ratio `t`. -/
theorem family_of_ne_zero (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) {t : ℝ} (ht : t ≠ 0)
    (x : E) : family k (t, x) = t • ext k (t⁻¹ • x) := by
  simp only [family, ext, smul_add]
  rw [smul_smul, mul_inv_cancel₀ ht, one_smul]

/-- At time `1` the Alexander family is the extension of `k`. -/
theorem family_one (k : closedBall (0 : E) 1 → closedBall (0 : E) 1) (x : E) :
    family k (1, x) = ext k x := by
  rw [family_of_ne_zero k one_ne_zero, inv_one, one_smul, one_smul]

/-- The Alexander family is jointly continuous. -/
theorem continuous_family {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : Continuous k) : Continuous (family k) := by
  unfold family
  refine continuous_snd.add ?_
  rw [continuous_iff_continuousAt]
  rintro ⟨t₀, x₀⟩
  rcases eq_or_ne t₀ 0 with rfl | ht
  · -- at time zero the term tends to zero because the displacement is bounded
    have h0 : (0 : ℝ) • disp k ((0 : ℝ)⁻¹ • x₀) = 0 := zero_smul _ _
    show Tendsto (fun p : ℝ × E => p.1 • disp k (p.1⁻¹ • p.2)) (𝓝 (0, x₀))
      (𝓝 ((0 : ℝ) • disp k ((0 : ℝ)⁻¹ • x₀)))
    rw [h0]
    refine Filter.Tendsto.zero_smul_isBoundedUnder_le (continuous_fst.tendsto' _ _ rfl) ?_
    exact isBoundedUnder_of ⟨2, fun p => norm_disp_le k _⟩
  · have hc : ContinuousAt (fun p : ℝ × E => p.1⁻¹) (t₀, x₀) :=
      (continuousAt_inv₀ ht).comp continuousAt_fst
    exact continuousAt_fst.smul
      ((continuous_disp hk).continuousAt.comp (hc.smul continuousAt_snd))

/-- The Alexander families of two maps fixing the sphere compose to the family of the
composite. -/
theorem family_comp {k k' : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
    (hk' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k' x = x) (t : ℝ) (x : E) :
    family k (t, family k' (t, x)) = family (k ∘ k') (t, x) := by
  rcases eq_or_ne t 0 with rfl | ht
  · simp [family_zero]
  · rw [family_of_ne_zero k ht, family_of_ne_zero k' ht, family_of_ne_zero _ ht,
      smul_smul, inv_mul_cancel₀ ht, one_smul, ext_comp hk hk']

/-- For `0 ≤ t ≤ 1` the Alexander family maps the closed unit ball into itself. -/
theorem norm_family_le {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {x : E} (hx : ‖x‖ ≤ 1) : ‖family k (t, x)‖ ≤ 1 := by
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · rwa [family_zero]
  · rw [family_of_ne_zero k ht.ne']
    rcases le_or_gt ‖t⁻¹ • x‖ 1 with hy | hy
    · rw [norm_smul, Real.norm_of_nonneg ht0]
      calc t * ‖ext k (t⁻¹ • x)‖ ≤ 1 * 1 :=
            mul_le_mul ht1 (norm_ext_le k hy) (norm_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · rw [ext_of_one_le hk hy.le, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
      exact hx

/-- For `0 ≤ t ≤ 1` the Alexander family of a map fixing the sphere fixes the unit sphere
pointwise. -/
theorem family_of_norm_eq_one {k : closedBall (0 : E) 1 → closedBall (0 : E) 1}
    (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) {t : ℝ} (ht0 : 0 ≤ t)
    (ht1 : t ≤ 1) {x : E} (hx : ‖x‖ = 1) : family k (t, x) = x := by
  rcases eq_or_lt_of_le ht0 with rfl | ht
  · rw [family_zero]
  · have hy : 1 ≤ ‖t⁻¹ • x‖ := by
      rw [norm_smul, hx, mul_one, norm_inv, Real.norm_of_nonneg ht0]
      exact (one_le_inv₀ ht).2 ht1
    rw [family_of_ne_zero k ht.ne', ext_of_one_le hk hy, smul_smul, mul_inv_cancel₀ ht.ne',
      one_smul]

end AlexanderTrick

namespace Homeomorph

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

open AlexanderTrick

/-- **The Alexander trick**, with the isotopy made explicit.  For a homeomorphism `h` of the
closed unit ball of a real normed space that fixes every point of the unit sphere there is a
continuous family `F` of homeomorphisms of the ball, from the identity to `h`, each of which
fixes every point of the unit sphere. -/
theorem exists_isotopy_of_forall_norm_eq_one
    (h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h x = x) :
    ∃ F : C(unitInterval × closedBall (0 : E) 1, closedBall (0 : E) 1),
      (∀ x, F (0, x) = x) ∧ (∀ x, F (1, x) = h x) ∧
      (∀ t : unitInterval, IsHomeomorph fun x => F (t, x)) ∧
      ∀ (t : unitInterval) (x : closedBall (0 : E) 1), ‖(x : E)‖ = 1 → F (t, x) = x := by
  have hfix' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h.symm x = x := by
    intro x hx
    rw [Homeomorph.symm_apply_eq, hfix x hx]
  have hmem : ∀ (k : closedBall (0 : E) 1 → closedBall (0 : E) 1),
      (∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) →
      ∀ (t : unitInterval) (x : closedBall (0 : E) 1),
        family k ((t : ℝ), (x : E)) ∈ closedBall (0 : E) 1 := by
    intro k hk t x
    have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    exact mem_closedBall_zero_iff.2 (norm_family_le hk t.2.1 t.2.2 hx)
  -- the family of a map fixing the sphere, as a map of the ball
  let A : ∀ (k : closedBall (0 : E) 1 → closedBall (0 : E) 1),
      (∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x) →
      unitInterval × closedBall (0 : E) 1 → closedBall (0 : E) 1 :=
    fun k hk p => ⟨family k ((p.1 : ℝ), (p.2 : E)), hmem k hk p.1 p.2⟩
  have hA : ∀ (k : closedBall (0 : E) 1 → closedBall (0 : E) 1)
      (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x),
      Continuous k → Continuous (A k hk) := by
    intro k hk hkc
    refine Continuous.subtype_mk ((continuous_family hkc).comp ?_) _
    fun_prop
  have hinv : ∀ (k k' : closedBall (0 : E) 1 → closedBall (0 : E) 1)
      (hk : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k x = x)
      (hk' : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → k' x = x),
      k ∘ k' = id → ∀ t x, A k hk (t, A k' hk' (t, x)) = x := by
    intro k k' hk hk' hkk t x
    apply Subtype.ext
    show family k ((t : ℝ), family k' ((t : ℝ), (x : E))) = x
    rw [family_comp hk hk', hkk]
    rcases eq_or_ne (t : ℝ) 0 with h0 | h0
    · rw [h0, family_zero]
    · rw [family_of_ne_zero _ h0, ext_id, smul_smul, mul_inv_cancel₀ h0, one_smul]
  refine ⟨⟨A h hfix, hA h hfix h.continuous⟩, ?_, ?_, ?_, ?_⟩
  · intro x
    apply Subtype.ext
    show family h ((0 : ℝ), (x : E)) = x
    rw [family_zero]
  · intro x
    apply Subtype.ext
    show family h ((1 : ℝ), (x : E)) = h x
    have hx : ‖(x : E)‖ ≤ 1 := mem_closedBall_zero_iff.1 x.2
    rw [family_one, ext_of_norm_le h hx]
  · intro t
    let e : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1 :=
      { toFun := fun x => A h hfix (t, x)
        invFun := fun x => A h.symm hfix' (t, x)
        left_inv := fun x => hinv h.symm h hfix' hfix (by ext x; simp) t x
        right_inv := fun x => hinv h h.symm hfix hfix' (by ext x; simp) t x
        continuous_toFun := (hA h hfix h.continuous).comp (by fun_prop)
        continuous_invFun := (hA h.symm hfix' h.symm.continuous).comp (by fun_prop) }
    exact e.isHomeomorph
  · intro t x hx
    apply Subtype.ext
    show family h ((t : ℝ), (x : E)) = x
    exact family_of_norm_eq_one hfix t.2.1 t.2.2 hx

/-- **The Alexander trick.**  A homeomorphism of the closed unit ball of a real normed space
that fixes every point of the unit sphere is isotopic to the identity. -/
theorem isotopic_refl_of_forall_norm_eq_one
    (h : closedBall (0 : E) 1 ≃ₜ closedBall (0 : E) 1)
    (hfix : ∀ x : closedBall (0 : E) 1, ‖(x : E)‖ = 1 → h x = x) :
    (Homeomorph.refl (closedBall (0 : E) 1)).IsotopicB h := by
  obtain ⟨F, h0, h1, hF, -⟩ := exists_isotopy_of_forall_norm_eq_one h hfix
  exact isotopic_iff.2 ⟨F, h0, h1, hF⟩

end Homeomorph
