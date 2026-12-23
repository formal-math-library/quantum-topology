import Canon.Lemmas.Manifold3.SeifertFibred.Model
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Topology.Maps.Proper.CompactlyGenerated

/-!
# The open fibred solid torus and its space of fibres

On `ℂ × S¹` the circle acts by `θ • (z, w) = (θ ^ p * z, θ ^ q * w)`. For coprime `p` and `q`
with `q ≠ 0` the map `(z, w) ↦ z ^ q * w ^ (-p)` to `ℂ` is an open proper surjection whose point
inverses are the orbits: the space of orbits is a plane, the only orbit over `0` being the core.

* `Manifold3.tubeAct`: the action.
* `Manifold3.tubeProj`: the projection to the space of orbits.
* `Manifold3.tubeProj_eq_iff`: its point inverses are the orbits.
-/

open Set Topology

namespace Manifold3

/-- The action of the circle on the open solid torus `ℂ × S¹` whose orbits are the fibres of type
`(p, q)`. -/
noncomputable def tubeAct (p : ℤ) (q : ℕ) (θ : Circle) (a : ℂ × Circle) : ℂ × Circle :=
  (((θ ^ p : Circle) : ℂ) * a.1, θ ^ q * a.2)

/-- The projection of the open solid torus of type `(p, q)` to its space of orbits. -/
noncomputable def tubeProj (p : ℤ) (q : ℕ) (a : ℂ × Circle) : ℂ :=
  a.1 ^ q * ((a.2 ^ (-p) : Circle) : ℂ)

variable {p : ℤ} {q : ℕ}

/-- The neutral element acts trivially. -/
theorem tubeAct_one (a : ℂ × Circle) : tubeAct p q 1 a = a := by simp [tubeAct]

/-- The action is multiplicative. -/
theorem tubeAct_mul (θ η : Circle) (a : ℂ × Circle) :
    tubeAct p q (θ * η) a = tubeAct p q θ (tubeAct p q η a) := by
  simp [tubeAct, mul_zpow, mul_pow, mul_assoc]

/-- The action is continuous. -/
theorem continuous_tubeAct :
    Continuous fun b : Circle × (ℂ × Circle) => tubeAct p q b.1 b.2 :=
  ((continuous_circleCoe.comp ((continuous_zpow p).comp continuous_fst)).mul
    (continuous_fst.comp continuous_snd)).prodMk
    (((continuous_pow q).comp continuous_fst).mul (continuous_snd.comp continuous_snd))

/-- The map `(z, η) ↦ η • (z, w₀)` is open, for `q ≠ 0`. -/
theorem isOpenMap_tubeAct_slice (hq : q ≠ 0) (w₀ : Circle) :
    IsOpenMap fun b : ℂ × Circle => tubeAct p q b.2 (b.1, w₀) := by
  let Φ : ℂ × Circle ≃ₜ ℂ × Circle :=
    { toFun := fun b => (((b.2 ^ p : Circle) : ℂ) * b.1, b.2)
      invFun := fun b => (((b.2 ^ (-p) : Circle) : ℂ) * b.1, b.2)
      left_inv := fun b => Prod.ext (by
        simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, neg_add_cancel, zpow_zero,
          Circle.coe_one, one_mul]) rfl
      right_inv := fun b => Prod.ext (by
        simp only [← mul_assoc, ← Circle.coe_mul, ← zpow_add, add_neg_cancel, zpow_zero,
          Circle.coe_one, one_mul]) rfl
      continuous_toFun := ((continuous_circleCoe.comp
        ((continuous_zpow p).comp continuous_snd)).mul continuous_fst).prodMk continuous_snd
      continuous_invFun := ((continuous_circleCoe.comp
        ((continuous_zpow (-p)).comp continuous_snd)).mul continuous_fst).prodMk continuous_snd }
  have h2 : IsOpenMap (Prod.map (id : ℂ → ℂ) fun η : Circle => η ^ q * w₀) := by
    refine IsOpenMap.id.prodMap ((Homeomorph.mulRight w₀).isOpenMap.comp ?_)
    simpa using isOpenMap_circle_zpow (Int.natCast_ne_zero.mpr hq)
  exact h2.comp Φ.isOpenMap

/-- The projection is constant on orbits. -/
theorem tubeProj_tubeAct (θ : Circle) (a : ℂ × Circle) :
    tubeProj p q (tubeAct p q θ a) = tubeProj p q a := by
  have h : (θ ^ p : Circle) ^ q * (θ ^ q * a.2) ^ (-p) = a.2 ^ (-p) := by
    rw [mul_zpow, ← mul_assoc, ← zpow_natCast (θ ^ p) q, ← zpow_natCast θ q, ← zpow_mul,
      ← zpow_mul, ← zpow_add]
    simp [mul_comm p]
  simp only [tubeProj, tubeAct]
  rw [mul_pow, mul_comm (((θ ^ p : Circle) : ℂ) ^ q), mul_assoc, ← Circle.coe_pow,
    ← Circle.coe_mul, h]

/-- The projection vanishes exactly on the core. -/
theorem tubeProj_eq_zero_iff (hq : q ≠ 0) {a : ℂ × Circle} : tubeProj p q a = 0 ↔ a.1 = 0 := by
  rw [tubeProj, mul_eq_zero, pow_eq_zero_iff hq, or_iff_left (Circle.coe_ne_zero _)]

/-- The norm of the projection. -/
theorem norm_tubeProj (a : ℂ × Circle) : ‖tubeProj p q a‖ = ‖a.1‖ ^ q := by
  rw [tubeProj, norm_mul, Circle.norm_coe, norm_pow, mul_one]

/-- For coprime `p` and `q` two points have one image exactly when they lie on one orbit. -/
theorem tubeProj_eq_iff (hpq : IsCoprime p q) (hq : q ≠ 0) {a b : ℂ × Circle} :
    tubeProj p q a = tubeProj p q b ↔ ∃ θ, b = tubeAct p q θ a := by
  refine ⟨fun h => ?_, fun ⟨θ, hθ⟩ => by rw [hθ, tubeProj_tubeAct]⟩
  obtain ⟨θ, hθ⟩ := exists_zpow_eq (Int.natCast_ne_zero.mpr hq) (b.2 / a.2)
  rw [zpow_natCast] at hθ
  have h2 : θ ^ q * a.2 = b.2 := by rw [hθ, div_mul_cancel]
  by_cases ha : a.1 = 0
  · have hb : b.1 = 0 := by
      rw [← tubeProj_eq_zero_iff (p := p) hq, ← h, tubeProj_eq_zero_iff hq, ha]
    exact ⟨θ, Prod.ext (by simp [tubeAct, ha, hb]) h2.symm⟩
  · -- after `θ` the two points differ by a `q`-th root of unity of the plane
    set a' := tubeAct p q θ a with ha'
    have ha'2 : a'.2 = b.2 := h2
    have ha'1 : a'.1 ≠ 0 := mul_ne_zero (Circle.coe_ne_zero _) ha
    have hpow : b.1 ^ q = a'.1 ^ q := by
      have h3 : tubeProj p q b = tubeProj p q a' := by rw [ha', tubeProj_tubeAct, h]
      simp only [tubeProj, ha'2] at h3
      exact mul_right_cancel₀ (Circle.coe_ne_zero _) h3
    have hζq : (b.1 / a'.1) ^ q = 1 := by rw [div_pow, hpow, div_self (pow_ne_zero q ha'1)]
    obtain ⟨ζ, hζv⟩ : ∃ ζ : Circle, (ζ : ℂ) = b.1 / a'.1 :=
      ⟨⟨b.1 / a'.1, mem_sphere_zero_iff_norm.mpr
        ((pow_eq_one_iff_of_nonneg (norm_nonneg _) hq).mp (by rw [← norm_pow, hζq, norm_one]))⟩,
        rfl⟩
    have hζ : ζ ^ q = 1 := Circle.coe_injective (by rw [Circle.coe_pow, Circle.coe_one, hζv, hζq])
    obtain ⟨s, t, hst⟩ := hpq
    have hζs : (ζ ^ s) ^ q = 1 := by
      rw [← zpow_natCast, ← zpow_mul, mul_comm, zpow_mul, zpow_natCast, hζ, one_zpow]
    have hζp : (ζ ^ s) ^ p = ζ := by
      have e : s * p = 1 + (q : ℤ) * (-t) := by linear_combination hst
      rw [← zpow_mul, e, zpow_add, zpow_one, zpow_mul, zpow_natCast, hζ, one_zpow, mul_one]
    refine ⟨ζ ^ s * θ, Prod.ext ?_ ?_⟩
    · simp only [tubeAct, mul_zpow, hζp, Circle.coe_mul, mul_assoc]
      rw [hζv]
      exact (div_mul_cancel₀ _ ha'1).symm
    · simp only [tubeAct, mul_pow, hζs, one_mul, h2]

/-- The projection is continuous. -/
theorem continuous_tubeProj : Continuous (tubeProj p q) :=
  (continuous_fst.pow q).mul (continuous_circleCoe.comp
    ((continuous_zpow (-p)).comp (continuous_snd : Continuous fun a : ℂ × Circle => a.2)))

/-- Every point of the plane is the image of a point of the disc `ℂ × {1}`. -/
theorem tubeProj_surjective (hq : q ≠ 0) : Function.Surjective (tubeProj p q) := fun v => by
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq v (Nat.pos_of_ne_zero hq)
  exact ⟨(z, 1), by simp [tubeProj, hz]⟩

/-- Powers of the plane are open maps. -/
theorem isOpenMap_complex_pow (hq : q ≠ 0) : IsOpenMap fun z : ℂ => z ^ q := by
  rcases (analyticOnNhd_id.pow q : AnalyticOnNhd ℂ (fun z : ℂ => z ^ q) univ)
    |>.is_constant_or_isOpenMap with ⟨w, hw⟩ | h
  · have h01 := (hw 0).trans (hw 1).symm
    simp [zero_pow hq] at h01
  · exact h

/-- The projection is open. -/
theorem isOpenMap_tubeProj (hq : q ≠ 0) : IsOpenMap (tubeProj p q) := by
  intro U hU
  have h : tubeProj p q '' U =
      ⋃ w : Circle, (fun z : ℂ => z * ((w ^ (-p) : Circle) : ℂ)) ''
        ((fun z : ℂ => z ^ q) '' {z | (z, w) ∈ U}) := by
    ext v
    simp only [mem_iUnion, mem_image, mem_ofPred_eq]
    constructor
    · rintro ⟨⟨z, w⟩, ha, rfl⟩
      exact ⟨w, z ^ q, ⟨z, ha, rfl⟩, rfl⟩
    · rintro ⟨w, _, ⟨z, hz, rfl⟩, rfl⟩
      exact ⟨(z, w), hz, rfl⟩
  rw [h]
  refine isOpen_iUnion fun w => ?_
  refine (Homeomorph.mulRight₀ ((w ^ (-p) : Circle) : ℂ) (Circle.coe_ne_zero _)).isOpenMap _ ?_
  refine isOpenMap_complex_pow hq _ ?_
  exact hU.preimage (Continuous.prodMk_left w)

/-- The projection is proper. -/
theorem isProperMap_tubeProj (hq : q ≠ 0) : IsProperMap (tubeProj p q) := by
  refine isProperMap_iff_isCompact_preimage.mpr ⟨continuous_tubeProj, fun K hK => ?_⟩
  obtain ⟨R, hR⟩ := hK.isBounded.exists_norm_le
  refine ((isCompact_closedBall (0 : ℂ) (max 1 R)).prod
    (isCompact_univ (X := Circle))).of_isClosed_subset
    (hK.isClosed.preimage continuous_tubeProj) fun a ha => ⟨mem_closedBall_zero_iff.mpr ?_, mem_univ _⟩
  by_cases h : ‖a.1‖ ≤ 1
  · exact h.trans (le_max_left _ _)
  · exact ((le_self_pow₀ (not_le.mp h).le hq).trans (norm_tubeProj a ▸ hR _ ha)).trans
      (le_max_right _ _)

/-- The homeomorphism `z ↦ c + r z / √(1 + ‖z‖²)` of the plane onto the disc of centre `c` and
radius `r`. -/
noncomputable def discMap (c : ℂ) (r : ℝ) (z : ℂ) : ℂ :=
  c + (r * (√(1 + ‖z‖ ^ 2))⁻¹ : ℝ) * z

/-- The centre of the disc is the image of the origin. -/
theorem discMap_zero (c : ℂ) (r : ℝ) : discMap c r 0 = c := by simp [discMap]

/-- A rotation that fixes the centre commutes with the disc map. -/
theorem discMap_mul {c : ℂ} {r : ℝ} {u : Circle} (hc : (u : ℂ) * c = c) (z : ℂ) :
    discMap c r ((u : ℂ) * z) = (u : ℂ) * discMap c r z := by
  simp only [discMap, norm_mul, Circle.norm_coe, one_mul, mul_add, hc]
  ring

/-- The disc map is the standard homeomorphism of a normed space onto a ball. -/
theorem discMap_eq_univBall (c : ℂ) {r : ℝ} (hr : 0 < r) :
    discMap c r = OpenPartialHomeomorph.univBall c r := by
  funext z
  simp [OpenPartialHomeomorph.univBall, hr, OpenPartialHomeomorph.trans',
    OpenPartialHomeomorph.unitBallBall, OpenPartialHomeomorph.univUnitBall_apply, discMap,
    Complex.real_smul, add_comm]
  ring

/-- The disc map is an open embedding. -/
theorem isOpenEmbedding_discMap (c : ℂ) {r : ℝ} (hr : 0 < r) :
    IsOpenEmbedding (discMap c r) := by
  rw [discMap_eq_univBall c hr]
  exact OpenPartialHomeomorph.isOpenEmbedding _ (OpenPartialHomeomorph.univBall_source c r)

/-- The values of the disc map lie in the disc. -/
theorem discMap_mem_ball (c : ℂ) {r : ℝ} (hr : 0 < r) (z : ℂ) :
    discMap c r z ∈ Metric.ball c r := by
  rw [discMap_eq_univBall c hr, ← OpenPartialHomeomorph.univBall_target c hr]
  exact OpenPartialHomeomorph.map_source _ (by simp)

end Manifold3
