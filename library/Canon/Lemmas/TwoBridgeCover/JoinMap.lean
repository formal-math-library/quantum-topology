/-
Maps of the three-sphere that keep the two solid tori over the two hemispheres.
-/
import Canon.Lemmas.TwoBridgeCover.LensCover
import Canon.Lemmas.Manifold3.ComplexSphere.PowerMap

/-!
# Maps of the sphere that keep the two halves

The sphere of `ℂ²` is the join of two circles, and a map `φ` of the torus into the 2-sphere gives
the map `(z, w) ↦ (2 ‖z‖ ‖w‖ φ (z / ‖z‖, w / ‖w‖), ‖w‖² - ‖z‖²)` into the 3-sphere.  A map that
carries the two solid tori into the two hemispheres is homotopic to the map given by its values
on the torus.  The pillowcase map absorbs the shears of the torus up to homotopy, so the covering
maps of the lens spaces `L(n, m)` over the plats are homotopic for one `n`.

## Main results

* `Knot.TwoBridgeCover.homotopic_join_of_mapsTo`
* `Knot.TwoBridgeCover.homotopic_pillow_shear`
-/

open Metric Set Topology Function Filter
open scoped ComplexConjugate Real

noncomputable section

namespace Knot.TwoBridgeCover

/-- The unit sphere of `ℂ²`. -/
private abbrev 𝕊 : Type := ↥(sphere (0 : EuclideanSpace ℂ (Fin 2)) 1)

/-- The unit sphere of `ℝ³`. -/
private abbrev 𝕊₂ : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 3)) 1)

/-- The unit sphere of `ℝ⁴`. -/
private abbrev 𝕊₃ : Type := ↥(sphere (0 : EuclideanSpace ℝ (Fin 4)) 1)

/-- Two maps into a unit sphere that are nowhere antipodal are homotopic. -/
theorem homotopic_of_forall_ne_neg {X E : Type*} [TopologicalSpace X] [NormedAddCommGroup E]
    [NormedSpace ℝ E] (f g : C(X, sphere (0 : E) 1)) (h : ∀ x, (f x : E) ≠ -(g x : E)) :
    f.Homotopic g := by
  have hne : ∀ p : unitInterval × X,
      (1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E) ≠ 0 := fun p h0 => by
    have hn := congrArg (fun v : E => ‖v‖) (eq_neg_of_add_eq_zero_left h0)
    simp only [norm_neg, norm_smul, mem_sphere_zero_iff_norm.1 (f p.2).2,
      mem_sphere_zero_iff_norm.1 (g p.2).2, mul_one, Real.norm_of_nonneg p.1.2.1,
      Real.norm_of_nonneg (sub_nonneg.2 p.1.2.2)] at hn
    have ht : (p.1 : ℝ) = 1 / 2 := by linarith
    rw [ht, show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num, ← smul_add] at h0
    exact h p.2 (eq_neg_of_add_eq_zero_left ((smul_eq_zero.1 h0).resolve_left (by norm_num)))
  have hc : Continuous fun p : unitInterval × X =>
      (1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E) := by fun_prop
  exact ⟨{
    toFun := fun p => ⟨‖(1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E)‖⁻¹ •
        ((1 - (p.1 : ℝ)) • (f p.2 : E) + (p.1 : ℝ) • (g p.2 : E)), by
      rw [mem_sphere_zero_iff_norm, norm_smul, norm_inv, norm_norm,
        inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne p))]⟩
    continuous_toFun := continuous_induced_rng.2
      ((hc.norm.inv₀ fun p => norm_ne_zero_iff.2 (hne p)).smul hc)
    map_zero_left := fun x => Subtype.ext (by simp [mem_sphere_zero_iff_norm.1 (f x).2])
    map_one_left := fun x => Subtype.ext (by simp [mem_sphere_zero_iff_norm.1 (g x).2]) }⟩

/-- The direction of a complex number, with the value `1` at zero. -/
def dir (z : ℂ) : Circle :=
  if h : z = 0 then 1 else ⟨z / (‖z‖ : ℂ), show z / (‖z‖ : ℂ) ∈ Submonoid.unitSphere ℂ from
    mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 h)])⟩

/-- The direction, as a complex number. -/
theorem coe_dir {z : ℂ} (hz : z ≠ 0) : (dir z : ℂ) = z / (‖z‖ : ℂ) := by
  exact congrArg Subtype.val (dif_neg hz)

/-- A complex number is its length times its direction. -/
theorem norm_mul_dir (z : ℂ) : (‖z‖ : ℂ) * dir z = z := by
  rcases eq_or_ne z 0 with rfl | hz
  · simp
  · rw [coe_dir hz, mul_div_cancel₀ _ (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))]

/-- The direction is continuous off zero. -/
theorem continuousAt_dir {z : ℂ} (hz : z ≠ 0) : ContinuousAt dir z := by
  have hi : IsInducing fun c : Circle => (c : ℂ) := IsInducing.subtypeVal
  rw [hi.continuousAt_iff]
  exact ((continuousAt_id.div (Complex.continuous_ofReal.comp continuous_norm).continuousAt
    (Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 hz))).congr
      ((eventually_ne_nhds hz).mono fun w hw => (coe_dir hw).symm) :)

/-- The factor of the torus coordinate. -/
def joinRadius (x : 𝕊) : ℝ :=
  2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖

/-- The height over the torus. -/
def joinHeight (x : 𝕊) : ℝ :=
  ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 - ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2

/-- The torus coordinates of a point. -/
def torusDir (x : 𝕊) : Circle × Circle :=
  (dir ((x : EuclideanSpace ℂ (Fin 2)) 0), dir ((x : EuclideanSpace ℂ (Fin 2)) 1))

/-- The map of the sphere given by a map of the torus into the 2-sphere. -/
def join (φ : Circle × Circle → 𝕊₂) (x : 𝕊) : 𝕊₃ :=
  ⟨!₂[joinRadius x * (φ (torusDir x)).1 0, joinRadius x * (φ (torusDir x)).1 1, joinHeight x,
      joinRadius x * (φ (torusDir x)).1 2], mem_sphere_four (by
    have h := Manifold3.ComplexSphere.norm_sq_add x
    have hq := norm_sq_eq (φ (torusDir x)).1
    rw [mem_sphere_zero_iff_norm.1 (φ (torusDir x)).2, one_pow] at hq
    simp only [joinRadius, joinHeight]
    linear_combination (‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ^ 2 +
      ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ^ 2 + 1) * h -
      (2 * ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ * ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖) ^ 2 * hq)⟩

/-- The height of the join is the third coordinate. -/
theorem join_apply_two (φ : Circle × Circle → 𝕊₂) (x : 𝕊) : (join φ x).1 2 = joinHeight x := rfl

/-- The joins of a family of maps form a continuous family. -/
theorem continuous_join {T : Type*} [TopologicalSpace T] {φ : T → Circle × Circle → 𝕊₂}
    (hφ : Continuous (uncurry φ)) : Continuous fun p : T × 𝕊 => join (φ p.1) p.2 := by
  have hx : ∀ i : Fin 2, Continuous fun p : T × 𝕊 => (p.2 : EuclideanSpace ℂ (Fin 2)) i :=
    fun i => (continuous_coord_apply i).comp continuous_snd
  have hr : Continuous fun p : T × 𝕊 => joinRadius p.2 :=
    ((continuous_const.mul (hx 0).norm).mul (hx 1).norm)
  have hh : Continuous fun p : T × 𝕊 => joinHeight p.2 :=
    ((hx 1).norm.pow 2).sub ((hx 0).norm.pow 2)
  have key : ∀ i : Fin 3, Continuous fun p : T × 𝕊 =>
      joinRadius p.2 * (φ p.1 (torusDir p.2)).1 i := fun i => by
    refine continuous_iff_continuousAt.2 fun p => ?_
    by_cases h0 : joinRadius p.2 = 0
    · have hb : ∀ q : T × 𝕊, ‖joinRadius q.2 * (φ q.1 (torusDir q.2)).1 i‖ ≤ ‖joinRadius q.2‖ := by
        intro q
        rw [norm_mul]
        refine mul_le_of_le_one_right (norm_nonneg _) ?_
        exact (PiLp.norm_apply_le _ i).trans (mem_sphere_zero_iff_norm.1 (φ _ _).2).le
      have ht := hr.norm.tendsto p
      rw [ContinuousAt, h0, zero_mul]
      rw [h0, norm_zero] at ht
      exact squeeze_zero_norm hb ht
    · simp only [joinRadius, mul_eq_zero, OfNat.ofNat_ne_zero, norm_eq_zero, false_or,
        not_or] at h0
      have hd : ContinuousAt (fun q : T × 𝕊 => (q.1, torusDir q.2)) p :=
        continuousAt_fst.prodMk
          ((ContinuousAt.comp (x := p) (g := dir) (continuousAt_dir h0.1)
            (hx 0).continuousAt).prodMk
            (ContinuousAt.comp (x := p) (g := dir) (continuousAt_dir h0.2) (hx 1).continuousAt))
      exact hr.continuousAt.mul (((PiLp.continuous_apply 2 (fun _ : Fin 3 => ℝ) i).comp
        (continuous_subtype_val.comp hφ)).continuousAt.comp hd)
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i
  · exact key 0
  · exact key 1
  · exact hh
  · exact key 2

/-- The join as a continuous map. -/
def joinMap (φ : C(Circle × Circle, 𝕊₂)) : C(𝕊, 𝕊₃) :=
  ⟨join φ, Continuous.comp (g := fun p : Unit × 𝕊 => join φ p.2)
    (f := fun x : 𝕊 => ((), x)) (continuous_join (φ := fun _ : Unit => ⇑φ)
      (φ.continuous.comp continuous_snd)) (continuous_const.prodMk continuous_id)⟩

/-- Homotopic maps of the torus have homotopic joins. -/
theorem homotopic_joinMap {φ ψ : C(Circle × Circle, 𝕊₂)} (h : φ.Homotopic ψ) :
    (joinMap φ).Homotopic (joinMap ψ) := by
  obtain ⟨H⟩ := h
  exact ⟨{
    toFun := fun p => join (fun q => H (p.1, q)) p.2
    continuous_toFun := continuous_join (φ := fun t q => H (t, q)) H.continuous
    map_zero_left := fun x => by simp [joinMap, join]
    map_one_left := fun x => by simp [joinMap, join] }⟩

/-- A map of the sphere that carries the two solid tori into the two hemispheres is homotopic to
the join of its values on the torus. -/
theorem homotopic_join_of_mapsTo (f : C(𝕊, 𝕊₃)) (φ : C(Circle × Circle, 𝕊₂))
    (hu : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
      0 ≤ (f x).1 2)
    (hl : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ ≤ ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ →
      (f x).1 2 ≤ 0)
    (ht : ∀ x : 𝕊, ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ →
      f x = equator (φ (torusDir x))) : f.Homotopic (joinMap φ) := by
  refine homotopic_of_forall_ne_neg f (joinMap φ) fun x h => ?_
  have h2 : (f x).1 2 = -joinHeight x :=
    (congrArg (fun v : EuclideanSpace ℝ (Fin 4) => v 2) h).trans
    (by simp [joinMap, join_apply_two])
  have hsq : ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ = ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ := by
    rcases le_total ‖(x : EuclideanSpace ℂ (Fin 2)) 0‖ ‖(x : EuclideanSpace ℂ (Fin 2)) 1‖ with
      hle | hle
    · have := hu x hle
      rw [h2, joinHeight] at this
      nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 0)]
    · have := hl x hle
      rw [h2, joinHeight] at this
      nlinarith [norm_nonneg ((x : EuclideanSpace ℂ (Fin 2)) 1)]
  have hr : joinRadius x = 1 := by
    have := Manifold3.ComplexSphere.norm_sq_add x
    rw [hsq] at this
    rw [joinRadius, hsq]
    linarith
  have hh : joinHeight x = 0 := by rw [joinHeight, hsq, sub_self]
  have he : joinMap φ x = equator (φ (torusDir x)) := by
    refine Subtype.ext ?_
    ext i
    fin_cases i <;> simp [joinMap, join, equator, hr, hh]
  rw [ht x hsq, he] at h
  have h1 := mem_sphere_zero_iff_norm.1 (equator (φ (torusDir x))).2
  rw [(smul_eq_zero.1 ((two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left two_ne_zero,
    norm_zero] at h1
  exact zero_ne_one h1

/-! ### The shears of the torus -/

/-- The pillowcase map of the torus, precomposed. -/
def pillowMap (T : C(Circle × Circle, Circle × Circle)) : C(Circle × Circle, 𝕊₂) :=
  (⟨pillow, continuous_pillow⟩ : C(Circle × Circle, 𝕊₂)).comp T

/-- The degree one map of the circle that is `1` away from an arc around `1`. -/
def arcLoop (n : ℕ) (u : Circle) : Circle :=
  if Real.cos (π / (2 * n)) ≤ (u : ℂ).re then Circle.exp π * u ^ (2 * n) else 1

/-- A point of the circle with a given argument in a half turn has its cosine as real part. -/
theorem exists_exp_eq_and_abs_le (u : Circle) :
    ∃ θ : ℝ, Circle.exp θ = u ∧ |θ| ≤ π ∧ (u : ℂ).re = Real.cos θ :=
  ⟨Complex.arg u, Circle.exp_arg u, Complex.abs_arg_le_pi _, by
    conv_lhs => rw [← Circle.exp_arg u, Circle.coe_exp, Complex.exp_ofReal_mul_I_re]⟩

/-- The loop is continuous. -/
theorem continuous_arcLoop {n : ℕ} (hn : 0 < n) : Continuous (arcLoop n) := by
  refine Continuous.if_le (by fun_prop) continuous_const continuous_const (by fun_prop)
    fun u hu => ?_
  obtain ⟨θ, rfl, hθ, hre⟩ := exists_exp_eq_and_abs_le u
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : π / (2 * n) ≤ π := div_le_self Real.pi_pos.le (by linarith)
  have habs : |θ| = π / (2 * n) := Real.injOn_cos ⟨abs_nonneg _, hθ⟩ ⟨by positivity, h2⟩
    (by rw [Real.cos_abs, ← hre, ← hu])
  rw [← Circle.exp_nsmul, ← Circle.exp_add, nsmul_eq_mul]
  refine Circle.exp_eq_one.2 ?_
  rcases abs_eq (by positivity : (0 : ℝ) ≤ π / (2 * n)) |>.1 habs with h | h <;> rw [h]
  · exact ⟨1, by push_cast; field_simp; ring⟩
  · exact ⟨0, by push_cast; field_simp; ring⟩

/-- The loop is nowhere the identity. -/
theorem arcLoop_ne {n : ℕ} (hn : 0 < n) (u : Circle) : arcLoop n u ≠ u := by
  obtain ⟨θ, rfl, hθ, hre⟩ := exists_exp_eq_and_abs_le u
  have hn' : (1 : ℝ) ≤ n := by exact_mod_cast hn
  have h2 : π / (2 * n) ≤ π := div_le_self Real.pi_pos.le (by linarith)
  rw [arcLoop]
  split_ifs with h
  · have habs : |θ| ≤ π / (2 * n) := by
      rw [hre, ← Real.cos_abs θ] at h
      by_contra hc
      exact (Real.cos_lt_cos_of_nonneg_of_le_pi (by positivity) hθ (not_le.1 hc)).not_ge h
    intro he
    rw [← Circle.exp_nsmul, ← Circle.exp_add, nsmul_eq_mul] at he
    obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 he
    have hb : |(2 * (n : ℝ) - 1) * θ| < π := by
      rw [abs_mul, abs_of_nonneg (by linarith : (0 : ℝ) ≤ 2 * n - 1)]
      calc (2 * (n : ℝ) - 1) * |θ| ≤ (2 * n - 1) * (π / (2 * n)) := by gcongr; linarith
        _ < 2 * n * (π / (2 * n)) := by gcongr; linarith
        _ = π := by field_simp
    have hm' : (2 * (n : ℝ) - 1) * θ = (2 * (m : ℝ) - 1) * π := by
      push_cast at hm
      linarith
    rw [hm', abs_mul, abs_of_pos Real.pi_pos, mul_lt_iff_lt_one_left Real.pi_pos] at hb
    rcases le_or_gt m 0 with hm0 | hm0
    · have : (m : ℝ) ≤ 0 := by exact_mod_cast hm0
      linarith [neg_le_abs (2 * (m : ℝ) - 1)]
    · have : (1 : ℝ) ≤ m := by exact_mod_cast hm0
      linarith [le_abs_self (2 * (m : ℝ) - 1)]
  · intro he
    refine h ((Real.cos_le_one _).trans (le_of_eq ?_))
    rw [← he, Circle.coe_one, Complex.one_re]

/-- Translations of the torus do not change the homotopy class of a map out of it. -/
theorem homotopic_translate (φ : C(Circle × Circle, 𝕊₂)) (s s' : Circle)
    (T : C(Circle × Circle, Circle × Circle)) :
    (φ.comp T).Homotopic (φ.comp ⟨fun x => (s * (T x).1, s' * (T x).2), by fun_prop⟩) := by
  obtain ⟨α, rfl⟩ := Circle.exp_surjective s
  obtain ⟨β, rfl⟩ := Circle.exp_surjective s'
  exact ⟨{
    toFun := fun p => φ (Circle.exp ((p.1 : ℝ) * α) * (T p.2).1,
      Circle.exp ((p.1 : ℝ) * β) * (T p.2).2)
    continuous_toFun := by fun_prop
    map_zero_left := fun x => by simp
    map_one_left := fun x => by simp }⟩

/-- The loop of the circle is homotopic to the identity. -/
theorem exists_homotopy_arcLoop {n : ℕ} (hn : 0 < n) :
    ∃ H : unitInterval × Circle → Circle,
      Continuous H ∧ (∀ u, H (0, u) = u) ∧ ∀ u, H (1, u) = arcLoop n u := by
  let f : C(Circle, sphere (0 : ℂ) 1) :=
    ⟨fun u => ⟨(arcLoop n u : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩,
      (continuous_subtype_val.comp (continuous_arcLoop hn)).subtype_mk _⟩
  let g : C(Circle, sphere (0 : ℂ) 1) :=
    ⟨fun u => ⟨((Circle.exp π * u : Circle) : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩,
      (continuous_subtype_val.comp (continuous_const.mul continuous_id)).subtype_mk _⟩
  let g₀ : C(Circle, sphere (0 : ℂ) 1) :=
    ⟨fun u => ⟨(u : ℂ), mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩,
      continuous_subtype_val.subtype_mk _⟩
  have hfg : f.Homotopic g := homotopic_of_forall_ne_neg f g fun u h => by
    refine arcLoop_ne hn u (Circle.ext (h.trans ?_))
    simp [g, Circle.coe_exp, Complex.exp_pi_mul_I]
  have hg : g₀.Homotopic g := ⟨{
    toFun := fun p => ⟨((Circle.exp ((p.1 : ℝ) * π) * p.2 : Circle) : ℂ),
      mem_sphere_zero_iff_norm.2 (Circle.norm_coe _)⟩
    continuous_toFun := (continuous_subtype_val.comp (by fun_prop)).subtype_mk _
    map_zero_left := fun u => Subtype.ext (by simp; rfl)
    map_one_left := fun u => Subtype.ext (by simp [g]) }⟩
  obtain ⟨H⟩ := hg.trans hfg.symm
  exact ⟨fun p => ⟨(H p : ℂ), (H p).2⟩, (continuous_subtype_val.comp H.continuous).subtype_mk _,
    fun u => Circle.ext (congrArg Subtype.val (H.apply_zero u)),
    fun u => Circle.ext (congrArg Subtype.val (H.apply_one u))⟩

/-- The torus map `(v, u) ↦ (v u ^ a, u ^ n)`. -/
def shearPower (n : ℕ) (a : ℤ) : C(Circle × Circle, Circle × Circle) :=
  ⟨fun x => (x.1 * x.2 ^ a, x.2 ^ n), (continuous_fst.mul (continuous_snd.zpow a)).prodMk
    (continuous_snd.pow n)⟩

/-- The pillowcase map absorbs a shear up to homotopy. -/
theorem homotopic_pillow_shear {n : ℕ} (hn : 0 < n) (a : ℤ) :
    (pillowMap (shearPower n a)).Homotopic (pillowMap (shearPower n 0)) := by
  obtain ⟨H, hH, h0, h1⟩ := exists_homotopy_arcLoop hn
  let m : C(Circle × Circle, 𝕊₂) :=
    ⟨fun x => pillow (x.1 * arcLoop n x.2 ^ a, x.2 ^ n), continuous_pillow.comp
      ((continuous_fst.mul (((continuous_arcLoop hn).comp continuous_snd).zpow a)).prodMk
        (continuous_snd.pow n))⟩
  refine ContinuousMap.Homotopic.trans (g := m) ⟨{
    toFun := fun p => pillow (p.2.1 * H (p.1, p.2.2) ^ a, p.2.2 ^ n)
    continuous_toFun := continuous_pillow.comp
      (((continuous_fst.comp continuous_snd).mul ((hH.comp (continuous_fst.prodMk
        (continuous_snd.comp continuous_snd))).zpow a)).prodMk
          ((continuous_snd.comp continuous_snd).pow n))
    map_zero_left := fun x => by simp [pillowMap, shearPower, h0]
    map_one_left := fun x => by simp [m, h1] }⟩ (homotopic_of_forall_ne_neg _ _ fun x h => ?_)
  -- the second pillowcase coordinate separates the two maps
  have hc := congrArg (fun v : EuclideanSpace ℝ (Fin 3) => v 1) h
  simp only [m, pillowMap, shearPower, ContinuousMap.coe_mk, ContinuousMap.comp_apply,
    zpow_zero, mul_one, coe_pillow, PiLp.smul_apply, PiLp.neg_apply, pillowVec, vec_apply_one,
    smul_eq_mul] at hc
  rw [← neg_mul, ← sub_eq_zero, ← sub_mul, sub_neg_eq_add, mul_eq_zero] at hc
  rcases hc with hc | hc
  · exact ((add_pos (inv_pos.2 (norm_pos_iff.2 (pillowVec_ne_zero _ _)))
      (inv_pos.2 (norm_pos_iff.2 (pillowVec_ne_zero _ _)))).ne') hc
  · have hu : arcLoop n x.2 = 1 := by
      rw [arcLoop]
      split_ifs
      · have hb := circle_re_sq_add_im_sq (x.2 ^ n)
        rw [hc] at hb
        refine Circle.ext ?_
        rw [mul_comm 2 n, pow_mul, Circle.coe_mul, Circle.coe_pow, Circle.coe_exp,
          Complex.exp_pi_mul_I, Circle.coe_one]
        apply Complex.ext <;> simp only [sq, Complex.mul_re, Complex.mul_im, hc, Complex.neg_re,
          Complex.neg_im, Complex.one_re, Complex.one_im] <;> ring_nf at hb ⊢
        linarith
      · rfl
    have hmeq : m x = pillowMap (shearPower n 0) x := by
      simp [m, pillowMap, shearPower, hu]
    rw [hmeq] at h
    have h1' := mem_sphere_zero_iff_norm.1 (pillowMap (shearPower n 0) x).2
    rw [(smul_eq_zero.1 ((two_smul ℝ _).trans (eq_neg_iff_add_eq_zero.1 h))).resolve_left
      two_ne_zero, norm_zero] at h1'
    exact zero_ne_one h1'

end Knot.TwoBridgeCover

end
