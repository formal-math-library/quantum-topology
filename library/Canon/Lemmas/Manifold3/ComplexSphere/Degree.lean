/-
The degree of a self-map of the three-sphere of `ℂ²`.
-/
import Canon.Lemmas.HomotopyGroup.SphereGroup
import Canon.Lemmas.Manifold3.ComplexSphere.Homology
import Canon.Lemmas.Manifold3.ComplexSphere.PowerMap
import Canon.Lemmas.Manifold3.ComplexSphere.Quaternion
import Canon.Lemmas.Manifold3.LensSpace.Homeomorph

/-!
# The degree of a self-map of the three-sphere

Read through `Manifold3.ComplexSphere.toQuaternion`, every map of the unit sphere of `ℂ²` to
itself is homotopic to exactly one pointwise power of the identity in the group of unit
quaternions.  The exponent is the degree.  Homotopic maps are those of equal degree, the degree
is multiplicative for compositions and additive for pointwise products, and the power map
`(z, w) ↦ (z, ‖w‖ (w / ‖w‖) ^ n)` has degree `n`.

The last fact is the loop trick: in the circle the identity is homotopic to a map that is `1` on
one half and to one that is `1` on the other half, so that pointwise products of power maps are
power maps.

## Main definitions and results

* `Manifold3.ComplexSphere.degree`: the degree.
* `Manifold3.ComplexSphere.homotopic_iff_degree_eq`, `Manifold3.ComplexSphere.degree_comp`,
  `Manifold3.ComplexSphere.degree_eq_one_of_homotopic_id`.
* `Manifold3.ComplexSphere.degree_powerMap`, `Manifold3.ComplexSphere.degree_rot`.
-/

open Metric Real
open scoped unitInterval Quaternion

namespace Manifold3.ComplexSphere

/-- The unit sphere of `ℂ²`. -/
private abbrev S : Type := sphere (0 : EuclideanSpace ℂ (Fin 2)) 1

/-- The group of unit quaternions. -/
private abbrev G : Type := sphere (0 : ℍ[ℝ]) 1

/-- Every map of the sphere into the unit quaternions is homotopic to a pointwise power of
`toQuaternion`. -/
theorem exists_homotopic_toQuaternion_zpow (F : C(S, G)) :
    ∃ n : ℤ, F.Homotopic ((toQuaternion : C(S, G)) ^ n) := by
  have := pathConnectedSpace_unitQuaternion
  obtain ⟨e₀⟩ := nonempty_homeomorph_real_sphere
  exact SphereCollapse.exists_homotopic_zpow (k := 3) (by norm_num) e₀.symm toQuaternion F

/-- The pointwise powers of `toQuaternion` are pairwise not homotopic. -/
theorem eq_of_homotopic_toQuaternion_zpow {m n : ℤ}
    (h : ((toQuaternion : C(S, G)) ^ m).Homotopic ((toQuaternion : C(S, G)) ^ n)) : m = n := by
  obtain ⟨e₀⟩ := nonempty_homeomorph_real_sphere
  exact SphereCollapse.eq_of_homotopic_zpow (k := 3) (by norm_num) e₀.symm toQuaternion h

/-- The exponent of a map of the sphere into the unit quaternions. -/
noncomputable def exponent (F : C(S, G)) : ℤ :=
  (exists_homotopic_toQuaternion_zpow F).choose

/-- A map is homotopic to the power of its exponent, and to no other. -/
theorem exponent_eq_iff {F : C(S, G)} {n : ℤ} :
    exponent F = n ↔ F.Homotopic ((toQuaternion : C(S, G)) ^ n) := by
  refine ⟨fun h => h ▸ (exists_homotopic_toQuaternion_zpow F).choose_spec, fun h => ?_⟩
  exact eq_of_homotopic_toQuaternion_zpow
    ((exists_homotopic_toQuaternion_zpow F).choose_spec.symm.trans h)

/-- A map is homotopic to the power of its exponent. -/
theorem homotopic_zpow_exponent (F : C(S, G)) :
    F.Homotopic ((toQuaternion : C(S, G)) ^ exponent F) :=
  exponent_eq_iff.1 rfl

/-- Maps into the unit quaternions are homotopic exactly when their exponents are equal. -/
theorem homotopic_iff_exponent_eq {F F' : C(S, G)} :
    F.Homotopic F' ↔ exponent F = exponent F' :=
  ⟨fun h => exponent_eq_iff.2 (h.trans (homotopic_zpow_exponent F')),
    fun h => (homotopic_zpow_exponent F).trans (h ▸ (homotopic_zpow_exponent F').symm)⟩

/-- The exponent of a pointwise product is the sum of the exponents. -/
theorem exponent_mul (F F' : C(S, G)) : exponent (F * F') = exponent F + exponent F' := by
  rw [exponent_eq_iff, zpow_add]
  exact (homotopic_zpow_exponent F).mul (homotopic_zpow_exponent F')

/-- The exponent of the constant map `1` is zero. -/
theorem exponent_one : exponent (1 : C(S, G)) = 0 :=
  exponent_eq_iff.2 (by rw [zpow_zero])

/-- The exponent of a constant map is zero. -/
theorem exponent_const (c : G) : exponent (ContinuousMap.const S c) = 0 := by
  have := pathConnectedSpace_unitQuaternion
  exact exponent_eq_iff.2 (by rw [zpow_zero]; exact ContinuousMap.homotopic_const_one c)

/-- **The degree** of a self-map of the unit sphere of `ℂ²`: the exponent `n` for which the map
is homotopic to the pointwise `n`-th power of the identity in the unit quaternions. -/
noncomputable def degree (f : C(S, S)) : ℤ :=
  exponent ((toQuaternion : C(S, G)).comp f)

/-- The degree is characterised by the homotopy to a pointwise power. -/
theorem degree_eq_iff {f : C(S, S)} {n : ℤ} :
    degree f = n ↔
      ((toQuaternion : C(S, G)).comp f).Homotopic ((toQuaternion : C(S, G)) ^ n) :=
  exponent_eq_iff

/-- Self-maps of the sphere are homotopic exactly when their degrees are equal. -/
theorem homotopic_iff_degree_eq {f g : C(S, S)} : f.Homotopic g ↔ degree f = degree g := by
  rw [degree, degree, ← homotopic_iff_exponent_eq]
  refine ⟨fun h => (ContinuousMap.Homotopic.refl _).comp h, fun h => ?_⟩
  have h' := (ContinuousMap.Homotopic.refl (toQuaternion.symm : C(G, S))).comp h
  have e : ∀ k : C(S, S),
      (toQuaternion.symm : C(G, S)).comp ((toQuaternion : C(S, G)).comp k) = k :=
    fun k => ContinuousMap.ext fun x => toQuaternion.symm_apply_apply _
  rwa [e, e] at h'

/-- The identity has degree one. -/
@[simp]
theorem degree_id : degree (ContinuousMap.id S) = 1 :=
  degree_eq_iff.2 (by rw [zpow_one, ContinuousMap.comp_id])

/-- The degree of a composition is the product of the degrees. -/
theorem degree_comp (f g : C(S, S)) : degree (f.comp g) = degree f * degree g := by
  rw [degree_eq_iff, ← ContinuousMap.comp_assoc]
  refine ((homotopic_zpow_exponent _).comp (ContinuousMap.Homotopic.refl g)).trans ?_
  have e : ∀ (F : C(S, G)) (n : ℤ), (F ^ n).comp g = F.comp g ^ n :=
    fun F n => ContinuousMap.ext fun x => by simp
  rw [e, mul_comm, zpow_mul]
  exact (homotopic_zpow_exponent _).zpow _

/-- A self-map homotopic to the identity has degree one. -/
theorem degree_eq_one_of_homotopic_id {f : C(S, S)} (h : f.Homotopic (ContinuousMap.id S)) :
    degree f = 1 :=
  (homotopic_iff_degree_eq.1 h).trans degree_id

/-- A homeomorphism of the sphere has degree `1` or `-1`. -/
theorem degree_homeomorph (e : S ≃ₜ S) :
    degree (e : C(S, S)) = 1 ∨ degree (e : C(S, S)) = -1 := by
  refine Int.eq_one_or_neg_one_of_mul_eq_one (v := degree (e.symm : C(S, S))) ?_
  rw [← degree_comp, show (e : C(S, S)).comp (e.symm : C(S, S)) = ContinuousMap.id S from
    ContinuousMap.ext e.apply_symm_apply, degree_id]

/-- The rotations have degree one. -/
@[simp]
theorem degree_rot (a b : Circle) : degree ((rot a b : S ≃ₜ S) : C(S, S)) = 1 :=
  degree_eq_one_of_homotopic_id (rot_homotopic_id a b)

/-! ### The power maps -/

/-- The direction of a complex number, with the value `1` at `0`. -/
noncomputable def unitDirection (w : ℂ) : Circle :=
  Circle.exp (Complex.arg w)

/-- The direction of a complex number, times its norm, is the number. -/
theorem norm_mul_unitDirection (w : ℂ) : (‖w‖ : ℂ) * unitDirection w = w := by
  rw [unitDirection, Circle.coe_exp]
  exact Complex.norm_mul_exp_arg_mul_I w

/-- The direction is continuous off the origin. -/
theorem continuousAt_unitDirection {w : ℂ} (hw : w ≠ 0) : ContinuousAt unitDirection w := by
  have h1 : ContinuousAt (fun v : ℂ => v / (‖v‖ : ℂ)) w :=
    continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
      (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hw))
  refine (Topology.IsInducing.induced ((↑) : Circle → ℂ)).continuousAt_iff.2 (h1.congr ?_)
  filter_upwards [isOpen_ne.mem_nhds hw] with v hv
  have hn : (‖v‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hv)
  show v / (‖v‖ : ℂ) = (unitDirection v : ℂ)
  rw [div_eq_iff hn, mul_comm]
  exact (norm_mul_unitDirection v).symm

/-- The map `(z, w) ↦ (z, ‖w‖ T (w / ‖w‖))` of the sphere, for a path of maps `T` of the
circle. -/
noncomputable def radialHomotopy (T : C(I × Circle, Circle)) : C(I × S, S) where
  toFun p := mk ((p.2 : EuclideanSpace ℂ (Fin 2)) 0)
    ((‖(p.2 : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) *
      T (p.1, unitDirection ((p.2 : EuclideanSpace ℂ (Fin 2)) 1)))
    (by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
      exact norm_sq_add p.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
    fin_cases i
    · exact (continuous_coord 0).comp continuous_snd
    · have h : Continuous fun p : I × ℂ => (‖p.2‖ : ℂ) * (T (p.1, unitDirection p.2) : ℂ) := by
        rw [continuous_iff_continuousAt]
        rintro ⟨s, w⟩
        rcases eq_or_ne w 0 with rfl | hw
        · rw [ContinuousAt]
          simp only [norm_zero, Complex.ofReal_zero, zero_mul]
          rw [tendsto_zero_iff_norm_tendsto_zero]
          simp only [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, norm_norm]
          exact (continuous_norm.comp continuous_snd).tendsto' _ _ norm_zero
        · exact ((Complex.continuous_ofReal.comp
            (continuous_norm.comp continuous_snd)).continuousAt).mul
            (continuous_subtype_val.continuousAt.comp (T.continuous.continuousAt.comp
              (continuousAt_fst.prodMk (ContinuousAt.comp (g := unitDirection) (f := Prod.snd)
                (x := (s, w)) (continuousAt_unitDirection hw) continuousAt_snd))))
      exact h.comp (continuous_fst.prodMk ((continuous_coord 1).comp continuous_snd))

/-- The map `(z, w) ↦ (z, ‖w‖ T (w / ‖w‖))` of the sphere, for a map `T` of the circle. -/
noncomputable def radialMap (T : C(Circle, Circle)) : C(S, S) :=
  (radialHomotopy (T.comp ⟨Prod.snd, continuous_snd⟩)).comp
    ((ContinuousMap.const S (0 : I)).prodMk (ContinuousMap.id S))

/-- The first coordinate of a radial map is the first coordinate. -/
@[simp]
theorem radialMap_zero (T : C(Circle, Circle)) (x : S) :
    (radialMap T x : EuclideanSpace ℂ (Fin 2)) 0 = (x : EuclideanSpace ℂ (Fin 2)) 0 := rfl

/-- The second coordinate of a radial map. -/
theorem radialMap_one (T : C(Circle, Circle)) (x : S) :
    (radialMap T x : EuclideanSpace ℂ (Fin 2)) 1 =
      (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) *
        T (unitDirection ((x : EuclideanSpace ℂ (Fin 2)) 1)) := rfl

/-- Homotopic maps of the circle give homotopic radial maps. -/
theorem radialMap_homotopic {T T' : C(Circle, Circle)} (h : T.Homotopic T') :
    (radialMap T).Homotopic (radialMap T') := by
  obtain ⟨H⟩ := h
  refine ⟨{ toContinuousMap := radialHomotopy H.toContinuousMap,
            map_zero_left := fun x => ?_, map_one_left := fun x => ?_ }⟩ <;>
  · apply ext
    · rfl
    · show (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) * (H (_, _) : Circle) = _
      simp [radialMap_one]

/-- The radial map of a power of the identity is the power map. -/
theorem radialMap_zpow (n : ℤ) :
    radialMap ((ContinuousMap.id Circle) ^ n) = powerMap n := by
  refine ContinuousMap.ext fun x => ext rfl ?_
  rw [radialMap_one, powerMap_one, powC]
  rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 1) 0 with h | h
  · simp [h]
  · have hn : (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h)
    have e : (x : EuclideanSpace ℂ (Fin 2)) 1 / (‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ : ℂ) =
        unitDirection ((x : EuclideanSpace ℂ (Fin 2)) 1) := by
      rw [div_eq_iff hn, mul_comm]
      exact (norm_mul_unitDirection _).symm
    rw [e]
    simp

/-- The map `(z, w) ↦ (z, ‖w‖)` of the sphere is null-homotopic. -/
theorem exponent_powerMap_zero : exponent ((toQuaternion : C(S, G)).comp (powerMap 0)) = 0 := by
  have hn : ∀ (s : I) (x : S), (s : ℝ) ^ 2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 ≤ 1 := by
    intro s x
    have h1 := norm_sq_add x
    have h2 : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 ≤ 1 := by
      nlinarith [sq_nonneg ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖]
    exact mul_le_one₀ (pow_le_one₀ s.2.1 s.2.2) (sq_nonneg _) h2
  let H : C(I × S, S) :=
    ⟨fun p => mk ((p.1 : ℝ) * (p.2 : EuclideanSpace ℂ (Fin 2)) 0)
        (√(1 - (p.1 : ℝ) ^ 2 * ‖(p.2 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) : ℝ)
        (by
          simp only [norm_mul, Complex.norm_real, Real.norm_eq_abs]
          rw [abs_of_nonneg (Real.sqrt_nonneg _), Real.sq_sqrt (sub_nonneg.2 (hn p.1 p.2)),
            mul_pow, sq_abs]
          ring), by
      refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
      fin_cases i
      · exact (Complex.continuous_ofReal.comp (continuous_subtype_val.comp continuous_fst)).mul
          ((continuous_coord 0).comp continuous_snd)
      · exact Complex.continuous_ofReal.comp (Real.continuous_sqrt.comp (continuous_const.sub
          (((continuous_subtype_val.comp continuous_fst).pow 2).mul
            ((continuous_norm.comp ((continuous_coord 0).comp continuous_snd)).pow 2))))⟩
  have hz : ∀ p : I × S, (H p : EuclideanSpace ℂ (Fin 2)) 0 =
      (p.1 : ℝ) * (p.2 : EuclideanSpace ℂ (Fin 2)) 0 := fun p => rfl
  have hw : ∀ p : I × S, (H p : EuclideanSpace ℂ (Fin 2)) 1 =
      (√(1 - (p.1 : ℝ) ^ 2 * ‖(p.2 : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2) : ℝ) := fun p => rfl
  have h0 : ∀ x, H (0, x) = mk 0 1 (by simp) := fun x => ext (by simp [hz]) (by simp [hw])
  have h1 : ∀ x, H (1, x) = powerMap 0 x := by
    intro x
    refine ext (by simp [hz]) ?_
    have h := norm_sq_add x
    have e : 1 - ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 =
        ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 := by linarith
    simp [hw, powC, e, Real.sqrt_sq (norm_nonneg _)]
  have hH : (ContinuousMap.const S (mk 0 1 (by simp) : S)).Homotopic (powerMap 0) :=
    ⟨{ toContinuousMap := H, map_zero_left := h0, map_one_left := h1 }⟩
  rw [← homotopic_iff_exponent_eq.1 ((ContinuousMap.Homotopic.refl _).comp hH)]
  exact exponent_const (toQuaternion (mk 0 1 (by simp)))

/-- The radial map of a circle map, translated to be `1` where the circle map is `1`. -/
noncomputable def radialQuotient (T : C(Circle, Circle)) : C(S, G) :=
  (toQuaternion : C(S, G)).comp (radialMap T) *
    ((toQuaternion : C(S, G)).comp (powerMap 0))⁻¹

/-- The exponent of the translated radial map of a power is the degree of the power map. -/
theorem exponent_radialQuotient_zpow (n : ℤ) :
    exponent (radialQuotient ((ContinuousMap.id Circle) ^ n)) = degree (powerMap n) := by
  have hinv : exponent (((toQuaternion : C(S, G)).comp (powerMap 0))⁻¹) = 0 := by
    have h := exponent_mul ((toQuaternion : C(S, G)).comp (powerMap 0))
      ((toQuaternion : C(S, G)).comp (powerMap 0))⁻¹
    rw [mul_inv_cancel, exponent_one, exponent_powerMap_zero] at h
    omega
  rw [radialQuotient, exponent_mul, hinv, add_zero, radialMap_zpow, degree]

/-- Where one of two circle maps is `1`, the translated radial maps multiply. -/
theorem radialQuotient_mul {T T' : C(Circle, Circle)} (h : ∀ u, T u = 1 ∨ T' u = 1) :
    radialQuotient T * radialQuotient T' = radialQuotient (T * T') := by
  refine ContinuousMap.ext fun x => ?_
  have key : ∀ {A : C(Circle, Circle)},
      A (unitDirection ((x : EuclideanSpace ℂ (Fin 2)) 1)) = 1 → radialMap A x = powerMap 0 x :=
    fun hA => ext rfl (by simp [radialMap_one, hA, powC])
  have key' : ∀ {A B : C(Circle, Circle)},
      A (unitDirection ((x : EuclideanSpace ℂ (Fin 2)) 1)) =
        B (unitDirection ((x : EuclideanSpace ℂ (Fin 2)) 1)) → radialMap A x = radialMap B x :=
    fun hA => ext rfl (by simp [radialMap_one, hA])
  rcases h (unitDirection ((x : EuclideanSpace ℂ (Fin 2)) 1)) with h1 | h1
  · simp [radialQuotient, key h1, key' (A := T * T') (B := T') (by simp [h1])]
  · simp [radialQuotient, key h1, key' (A := T * T') (B := T) (by simp [h1])]

/-- The degree of a power map with exponent a sum is the sum of the degrees. -/
theorem degree_powerMap_add (m n : ℤ) :
    degree (powerMap (m + n)) = degree (powerMap m) + degree (powerMap n) := by
  -- the angle in `[0, π]` of a point of the circle
  let θ : C(Circle, ℝ) := ⟨fun u => Real.arccos (u : ℂ).re,
    Real.continuous_arccos.comp (Complex.continuous_re.comp continuous_subtype_val)⟩
  let a : C(I × Circle, Circle) := ⟨fun p => p.2 * Circle.exp ((p.1 : ℝ) * θ p.2),
    continuous_snd.mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul (θ.continuous.comp continuous_snd)))⟩
  let b : C(I × Circle, Circle) := ⟨fun p => p.2 * (Circle.exp ((p.1 : ℝ) * θ p.2))⁻¹,
    continuous_snd.mul (Circle.exp.continuous.comp
      ((continuous_subtype_val.comp continuous_fst).mul
        (θ.continuous.comp continuous_snd))).inv⟩
  have hcases : ∀ u, b (1, u) = 1 ∨ a (1, u) = 1 := by
    intro u
    have h1 := Circle.normSq_coe u
    rw [Complex.normSq_apply] at h1
    have hs : Real.sin (θ u) = |(u : ℂ).im| := by
      simp only [θ, ContinuousMap.coe_mk, Real.sin_arccos]
      rw [← Real.sqrt_sq_eq_abs]
      congr 1
      nlinarith
    have hc : Real.cos (θ u) = (u : ℂ).re :=
      Real.cos_arccos (by nlinarith [mul_self_nonneg (u : ℂ).im])
        (by nlinarith [mul_self_nonneg (u : ℂ).im])
    rcases le_total 0 (u : ℂ).im with hi | hi
    · have hu : Circle.exp (θ u) = u := by
        apply Circle.ext
        apply Complex.ext <;>
          simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs,
            abs_of_nonneg hi]
      exact Or.inl (by simp [b, hu])
    · have hu : Circle.exp (θ u) = u⁻¹ := by
        apply Circle.ext
        rw [Circle.coe_inv_eq_conj]
        apply Complex.ext <;>
          simp [Circle.coe_exp, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im, hc, hs,
            abs_of_nonpos hi]
      exact Or.inr (by simp [a, hu])
  -- the maps at the end of the two deformations
  let am : C(Circle, Circle) := ⟨fun u => a (1, u) ^ m,
    (a.continuous.comp (continuous_const.prodMk continuous_id)).zpow m⟩
  let bn : C(Circle, Circle) := ⟨fun u => b (1, u) ^ n,
    (b.continuous.comp (continuous_const.prodMk continuous_id)).zpow n⟩
  have hm : ((ContinuousMap.id Circle) ^ m).Homotopic am :=
    ⟨{ toFun := fun p => a p ^ m
       continuous_toFun := a.continuous.zpow m
       map_zero_left := fun u => by simp [a]
       map_one_left := fun u => rfl }⟩
  have hn : ((ContinuousMap.id Circle) ^ n).Homotopic bn :=
    ⟨{ toFun := fun p => b p ^ n
       continuous_toFun := b.continuous.zpow n
       map_zero_left := fun u => by simp [b]
       map_one_left := fun u => rfl }⟩
  have hmn : ((ContinuousMap.id Circle) ^ (m + n)).Homotopic (am * bn) :=
    ⟨{ toFun := fun p => a p ^ m * b p ^ n
       continuous_toFun := (a.continuous.zpow m).mul (b.continuous.zpow n)
       map_zero_left := fun u => by simp [a, b, zpow_add]
       map_one_left := fun u => rfl }⟩
  have hq : ∀ {T T' : C(Circle, Circle)}, T.Homotopic T' →
      exponent (radialQuotient T) = exponent (radialQuotient T') := fun h =>
    homotopic_iff_exponent_eq.1 (((ContinuousMap.Homotopic.refl _).comp
      (radialMap_homotopic h)).mul (ContinuousMap.Homotopic.refl _))
  have hab : ∀ u, am u = 1 ∨ bn u = 1 := fun u => (hcases u).symm.imp
    (fun h => show a (1, u) ^ m = 1 by rw [h, one_zpow])
    (fun h => show b (1, u) ^ n = 1 by rw [h, one_zpow])
  rw [← exponent_radialQuotient_zpow, ← exponent_radialQuotient_zpow m,
    ← exponent_radialQuotient_zpow n, hq hm, hq hn, hq hmn, ← exponent_mul,
    radialQuotient_mul hab]

/-- The power map of exponent one is the identity. -/
theorem powerMap_one_eq_id : powerMap 1 = ContinuousMap.id S := by
  refine ContinuousMap.ext fun x => ext rfl ?_
  rw [powerMap_one, powC, zpow_one]
  rcases eq_or_ne ((x : EuclideanSpace ℂ (Fin 2)) 1) 0 with h | h
  · simp [h]
  · rw [mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 h))]
    rfl

/-- **The power map `(z, w) ↦ (z, ‖w‖ (w / ‖w‖) ^ n)` has degree `n`.** -/
@[simp]
theorem degree_powerMap (n : ℤ) : degree (powerMap n) = n := by
  let φ : ℤ →+ ℤ := AddMonoidHom.mk' (fun n => degree (powerMap n)) degree_powerMap_add
  have h : φ = AddMonoidHom.id ℤ := AddMonoidHom.ext_int (by
    show degree (powerMap 1) = 1
    rw [powerMap_one_eq_id, degree_id])
  exact congrArg (fun f : ℤ →+ ℤ => f n) h

/-- The power map in the first coordinate, `(z, w) ↦ (‖z‖ (z / ‖z‖) ^ n, w)`. -/
noncomputable def powerMapFst (n : ℤ) : C(S, S) :=
  (swap : C(S, S)).comp ((powerMap n).comp (swap : C(S, S)))

/-- The first coordinate of `powerMapFst`. -/
@[simp]
theorem powerMapFst_zero (n : ℤ) (x : S) :
    (powerMapFst n x : EuclideanSpace ℂ (Fin 2)) 0 = powC n ((x : EuclideanSpace ℂ (Fin 2)) 0) :=
  rfl

/-- The second coordinate of `powerMapFst`. -/
@[simp]
theorem powerMapFst_one (n : ℤ) (x : S) :
    (powerMapFst n x : EuclideanSpace ℂ (Fin 2)) 1 = (x : EuclideanSpace ℂ (Fin 2)) 1 :=
  rfl

/-- **The power map in the first coordinate has degree `n`.** -/
@[simp]
theorem degree_powerMapFst (n : ℤ) : degree (powerMapFst n) = n := by
  rw [powerMapFst, degree_comp, degree_comp, degree_powerMap]
  rcases degree_homeomorph swap with h | h <;> rw [h] <;> ring

end Manifold3.ComplexSphere
