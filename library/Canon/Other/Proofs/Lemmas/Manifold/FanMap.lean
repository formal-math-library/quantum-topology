import Canon.Other.Proofs.Manifold.SurfaceOrientation
import Mathlib.Analysis.SpecialFunctions.Complex.Arg

/-!
# Fan maps of the plane

For two cyclically ordered systems of rays from the origin there is an orientation-preserving
homeomorphism of the plane which carries one system to the other. It keeps the distance to the
origin and moves the angle by an increasing map of degree one.

Maps which are isotopic to the identity through injective maps preserve orientation at every
point.
-/

noncomputable section

open Complex Function Set Topology
open scoped Real

namespace Canon

/-- A map of the plane which is joined to the identity by a jointly continuous family of injective
maps preserves orientation at every point. -/
theorem isPlaneOrientationPreservingAt_of_isotopy {f : ℂ → ℂ} (H : ℝ → ℂ → ℂ)
    (hH : Continuous (uncurry H)) (hinj : ∀ t ∈ Icc (0 : ℝ) 1, Injective (H t))
    (h₀ : H 0 = id) (h₁ : H 1 = f) (p : ℂ) : IsPlaneOrientationPreservingAt f p := by
  set e := Complex.orthonormalBasisOneI.repr with he
  refine eventually_nhdsWithin_of_forall fun r hr => ?_
  have hr : (0 : ℝ) < r := hr
  let D : ℝ → Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1 → EuclideanSpace ℝ (Fin 2) :=
    fun t u => e (H t (e.symm (e p + r • (u : EuclideanSpace ℝ (Fin 2))))) - e (H t p)
  have hD : Continuous (uncurry D) := by
    refine Continuous.sub (e.continuous.comp (hH.comp (continuous_fst.prodMk
      (e.symm.continuous.comp (continuous_const.add
        ((continuous_subtype_val.comp continuous_snd).const_smul r))))))
      (e.continuous.comp (hH.comp (continuous_fst.prodMk continuous_const)))
  have hne : ∀ t ∈ Icc (0 : ℝ) 1, ∀ u, D t u ≠ 0 := by
    intro t ht u hu
    have := e.injective.eq_iff.1 (sub_eq_zero.1 hu)
    have := congrArg e (hinj t ht this)
    rw [LinearIsometryEquiv.apply_symm_apply, add_eq_left, smul_eq_zero] at this
    rcases this with h | h
    · exact hr.ne' h
    · exact Metric.ne_of_mem_sphere u.2 one_ne_zero h
  have hD₀ : ∀ u, D 0 u = r • (u : EuclideanSpace ℝ (Fin 2)) := fun u => by
    simp only [D, h₀, id, LinearIsometryEquiv.apply_symm_apply, add_sub_cancel_left]
  let F : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
    ⟨fun u => ⟨D 1 u, hne 1 (by simp) u⟩,
      (hD.comp (continuous_const.prodMk continuous_id)).subtype_mk _⟩
  refine ⟨F, fun u => ?_, ?_⟩
  · simp [F, D, h₁, he]
  let M : C(Metric.sphere (0 : EuclideanSpace ℝ (Fin 2)) 1,
      {v : EuclideanSpace ℝ (Fin 2) // v ≠ 0}) :=
    ⟨fun u => ⟨r • (u : EuclideanSpace ℝ (Fin 2)),
        smul_ne_zero hr.ne' (Metric.ne_of_mem_sphere u.2 one_ne_zero)⟩,
      (continuous_subtype_val.const_smul r).subtype_mk _⟩
  have h : F.Homotopic M := by
    refine ⟨⟨⟨fun x => ⟨D (1 - x.1) x.2, hne _ ⟨by linarith [x.1.2.2], by linarith [x.1.2.1]⟩ _⟩,
      ?_⟩, fun u => ?_, fun u => ?_⟩⟩
    · exact (hD.comp ((continuous_const.sub (continuous_subtype_val.comp continuous_fst)).prodMk
        continuous_snd)).subtype_mk _
    · apply Subtype.ext
      simp [F]
      rfl
    · apply Subtype.ext
      simp [M, hD₀]
  have h' : M.Homotopic (sphereToPunctured 2) := by
    refine ⟨⟨⟨fun x => ⟨((1 - (x.1 : ℝ)) * r + x.1) • (x.2 : EuclideanSpace ℝ (Fin 2)),
      smul_ne_zero ?_ (Metric.ne_of_mem_sphere x.2.2 one_ne_zero)⟩, ?_⟩, fun u => ?_, fun u => ?_⟩⟩
    · rcases eq_or_lt_of_le x.1.2.1 with hx | hx
      · rw [← hx]; simpa using hr.ne'
      · have : (0 : ℝ) ≤ (1 - (x.1 : ℝ)) * r := mul_nonneg (by linarith [x.1.2.2]) hr.le
        linarith
    · fun_prop
    · simp [M]
    · apply Subtype.ext
      simp [sphereToPunctured]
  exact h.trans h'

namespace FanMap

/-- An increasing bijection of the reals of degree one commutes with every translation by a
multiple of the period. -/
theorem map_add_int_mul_two_pi {φ : ℝ → ℝ} (hφ : ∀ θ, φ (θ + 2 * π) = φ θ + 2 * π) (θ : ℝ)
    (k : ℤ) : φ (θ + k * (2 * π)) = φ θ + k * (2 * π) := by
  have h : Periodic (fun t => φ t - t) (2 * π) := fun t => by simp only [hφ]; ring
  have := h.int_mul k θ
  linarith

/-- The displacement of the angle by a map of degree one, as a function on the circle of
angles. -/
def angleShift (φ : ℝ → ℝ) (hφ : ∀ θ, φ (θ + 2 * π) = φ θ + 2 * π) : Real.Angle → ℝ :=
  Periodic.lift (f := fun θ => φ θ - θ) (c := 2 * π) fun θ => by simp only [hφ]; ring

/-- On representatives the displacement is the difference of the new and the old angle. -/
@[simp]
theorem angleShift_coe (φ : ℝ → ℝ) (hφ : ∀ θ, φ (θ + 2 * π) = φ θ + 2 * π) (θ : ℝ) :
    angleShift φ hφ θ = φ θ - θ :=
  rfl

/-- The displacement of a continuous map of degree one is continuous. -/
theorem continuous_angleShift {φ : ℝ → ℝ} (hφ : ∀ θ, φ (θ + 2 * π) = φ θ + 2 * π)
    (hc : Continuous φ) : Continuous (angleShift φ hφ) :=
  (hc.sub continuous_id).quotient_liftOn' _

/-- The rotation of each point by `s` times the displacement of its angle. -/
def angleMove (g : Real.Angle → ℝ) (s : ℝ) (z : ℂ) : ℂ :=
  z * exp ((s * g (arg z) : ℝ) * I)

/-- A rotation by a displacement keeps the absolute value. -/
@[simp]
theorem norm_angleMove (g : Real.Angle → ℝ) (s : ℝ) (z : ℂ) : ‖angleMove g s z‖ = ‖z‖ := by
  rw [angleMove, norm_mul, norm_exp_ofReal_mul_I, mul_one]

/-- A point with polar coordinates `(r, θ)` is rotated by the displacement at `θ`. -/
theorem angleMove_polar (g : Real.Angle → ℝ) (s : ℝ) {r : ℝ} (hr : 0 ≤ r) (θ : ℝ) :
    angleMove g s (r * exp (θ * I)) = r * exp ((θ + s * g θ : ℝ) * I) := by
  rcases eq_or_lt_of_le hr with rfl | hr
  · simp [angleMove]
  rw [angleMove, arg_real_mul _ hr, arg_exp_mul_I, Real.Angle.coe_toIocMod, mul_assoc,
    ← Complex.exp_add]
  push_cast
  ring_nf

/-- The rotations by a continuous displacement depend continuously on the parameter and the
point, also at the origin. -/
theorem continuous_angleMove {g : Real.Angle → ℝ} (hg : Continuous g) :
    Continuous (uncurry (angleMove g)) := by
  refine continuous_iff_continuousAt.2 fun ⟨s, z⟩ => ?_
  by_cases hz : z = 0
  · subst hz
    have h0 : uncurry (angleMove g) (s, 0) = 0 := by simp [uncurry, angleMove]
    rw [ContinuousAt, h0, tendsto_zero_iff_norm_tendsto_zero]
    have : Filter.Tendsto (fun x : ℝ × ℂ => ‖x.2‖) (𝓝 (s, 0)) (𝓝 0) :=
      continuous_snd.norm.tendsto' _ _ (by simp)
    simpa [uncurry] using this
  · have h : ContinuousAt (fun x : ℝ × ℂ => g (arg x.2 : Real.Angle)) (s, z) :=
      hg.continuousAt.comp' (ContinuousAt.comp' (f := Prod.snd)
        (g := fun w : ℂ => (arg w : Real.Angle)) (continuousAt_arg_coe_angle hz) continuousAt_snd)
    exact continuousAt_snd.mul (continuous_exp.continuousAt.comp
      ((continuous_ofReal.continuousAt.comp (continuousAt_fst.mul h)).mul continuousAt_const))

/-- For `0 ≤ s ≤ 1` the rotation by `s` times the displacement of an increasing map of degree one
is injective. -/
theorem injective_angleMove {φ : ℝ → ℝ} (hφ : ∀ θ, φ (θ + 2 * π) = φ θ + 2 * π)
    (hmono : StrictMono φ) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) :
    Injective (angleMove (angleShift φ hφ) s) := by
  have hmix : StrictMono fun t : ℝ => t + s * (φ t - t) := fun a b hab => by
    have := hmono hab
    rcases eq_or_lt_of_le hs.1 with h | h
    · simp [← h, hab]
    · nlinarith [mul_le_mul_of_nonneg_right hs.2 (sub_nonneg.2 hab.le)]
  intro z w hzw
  have hn : ‖z‖ = ‖w‖ := by simpa using congrArg norm hzw
  by_cases hz : z = 0
  · subst hz
    exact (norm_eq_zero.1 (hn.symm.trans norm_zero)).symm
  have hzn : (‖z‖ : ℂ) ≠ 0 := by simpa using hz
  rw [← norm_mul_exp_arg_mul_I z, ← norm_mul_exp_arg_mul_I w,
    angleMove_polar _ _ (norm_nonneg z), angleMove_polar _ _ (norm_nonneg w), ← hn] at hzw
  obtain ⟨k, hk⟩ := exp_eq_exp_iff_exists_int.1 (mul_left_cancel₀ hzn hzw)
  simp only [angleShift_coe] at hk
  have hk' : arg z + s * (φ (arg z) - arg z) =
      arg w + s * (φ (arg w) - arg w) + k * (2 * π) := by
    have := congrArg Complex.im hk
    simpa using this
  have harg : arg z = arg w + k * (2 * π) := hmix.injective (by
    simp only [map_add_int_mul_two_pi hφ, hk']
    ring)
  have hk0 : k = 0 := by
    rcases lt_trichotomy k 0 with h | h | h
    · have : (k : ℝ) ≤ -1 := by exact_mod_cast Int.le_sub_one_of_lt h
      nlinarith [neg_pi_lt_arg z, arg_le_pi w, Real.pi_pos]
    · exact h
    · have : (1 : ℝ) ≤ k := by exact_mod_cast h
      nlinarith [neg_pi_lt_arg w, arg_le_pi z, Real.pi_pos]
  exact ext_norm_arg hn (by simpa [hk0] using harg)

/-- An increasing bijection of degree one of the angles induces an orientation-preserving
homeomorphism of the plane: it keeps the distance to the origin and sends the point of angle `θ`
to the one of angle `φ θ`. -/
theorem exists_homeomorph_of_angleMap (φ : ℝ ≃o ℝ)
    (hφ : ∀ θ, φ (θ + 2 * π) = φ θ + 2 * π) :
    ∃ f : ℂ ≃ₜ ℂ, (∀ z, ‖f z‖ = ‖z‖) ∧
      (∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ, f (r * exp (θ * I)) = r * exp (φ θ * I)) ∧
      ∀ p, IsPlaneOrientationPreservingAt f p := by
  have hψ : ∀ θ, φ.symm (θ + 2 * π) = φ.symm θ + 2 * π := fun θ =>
    φ.injective (by simp [hφ])
  let a := angleMove (angleShift φ hφ) 1
  let b := angleMove (angleShift φ.symm hψ) 1
  have ha : Continuous a := (continuous_angleMove (continuous_angleShift hφ φ.continuous)).comp
    (continuous_const.prodMk continuous_id)
  have hb : Continuous b :=
    (continuous_angleMove (continuous_angleShift hψ φ.symm.continuous)).comp
      (continuous_const.prodMk continuous_id)
  have happ : ∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ, a (r * exp (θ * I)) = r * exp (φ θ * I) :=
    fun r hr θ => by simp [a, angleMove_polar _ _ hr]
  have hbpp : ∀ r : ℝ, 0 ≤ r → ∀ θ : ℝ, b (r * exp (θ * I)) = r * exp (φ.symm θ * I) :=
    fun r hr θ => by simp [b, angleMove_polar _ _ hr]
  refine ⟨⟨⟨a, b, fun z => ?_, fun z => ?_⟩, ha, hb⟩, fun z => norm_angleMove _ _ _, happ,
    fun p => isPlaneOrientationPreservingAt_of_isotopy (angleMove (angleShift φ hφ))
      (continuous_angleMove (continuous_angleShift hφ φ.continuous))
      (fun t ht => injective_angleMove hφ φ.strictMono ht) ?_ rfl p⟩
  · rw [← norm_mul_exp_arg_mul_I z, happ _ (norm_nonneg z), hbpp _ (norm_nonneg z),
      φ.symm_apply_apply]
  · rw [← norm_mul_exp_arg_mul_I z, hbpp _ (norm_nonneg z), happ _ (norm_nonneg z),
      φ.apply_symm_apply]
  · ext z
    simp [angleMove]

/-- The ramp of the `i`-th gap of an increasing finite sequence: `0` up to its left end, `1` from
its right end on, and linear between them. -/
def gapRamp {n : ℕ} (A : Fin (n + 1) → ℝ) (i : Fin n) (t : ℝ) : ℝ :=
  max 0 (min 1 ((t - A i.castSucc) / (A i.succ - A i.castSucc)))

/-- The piecewise linear map taking `A j` to `B j - B 0`. -/
def interpolation {n : ℕ} (A B : Fin (n + 1) → ℝ) (t : ℝ) : ℝ :=
  ∑ i : Fin n, (B i.succ - B i.castSucc) * gapRamp A i t

/-- The interpolation of an increasing sequence vanishes at its first node. -/
theorem interpolation_zero {n : ℕ} {A : Fin (n + 1) → ℝ} (hA : StrictMono A)
    (B : Fin (n + 1) → ℝ) : interpolation A B (A 0) = 0 := by
  refine Finset.sum_eq_zero fun i _ => mul_eq_zero_of_right _ (max_eq_left (min_le_of_right_le ?_))
  exact div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 (hA.monotone (Fin.zero_le _)))
    (sub_nonneg.2 (hA Fin.castSucc_lt_succ).le)

/-- The interpolation takes the prescribed values at the nodes. -/
theorem interpolation_node {n : ℕ} {A : Fin (n + 1) → ℝ} (hA : StrictMono A)
    (B : Fin (n + 1) → ℝ) (j : Fin (n + 1)) : interpolation A B (A j) = B j - B 0 := by
  induction j using Fin.induction with
  | zero => simp [interpolation_zero hA]
  | succ j ih =>
    have hw : ∀ i : Fin n, 0 < A i.succ - A i.castSucc := fun i =>
      sub_pos.2 (hA Fin.castSucc_lt_succ)
    have key : interpolation A B (A j.succ) - interpolation A B (A j.castSucc) =
        B j.succ - B j.castSucc := by
      rw [interpolation, interpolation, ← Finset.sum_sub_distrib,
        Finset.sum_eq_single_of_mem j (Finset.mem_univ j)]
      · simp [gapRamp, div_self (hw j).ne']
      · intro i _ hij
        rw [← mul_sub]
        refine mul_eq_zero_of_right _ (sub_eq_zero.2 ?_)
        rcases lt_or_gt_of_ne hij with h | h
        · have h1 := hA.monotone (show i.succ ≤ j.castSucc from h)
          have h2 := hA.monotone (show i.succ ≤ j.succ from Fin.succ_le_succ_iff.2 h.le)
          rw [gapRamp, gapRamp, min_eq_left, min_eq_left] <;>
            rw [one_le_div₀ (hw i)] <;> linarith
        · have h1 := hA.monotone (show j.succ ≤ i.castSucc from h)
          have h2 := hA.monotone (show j.castSucc ≤ i.castSucc from h.le)
          rw [gapRamp, gapRamp, max_eq_left, max_eq_left] <;>
            exact min_le_of_right_le (div_nonpos_of_nonpos_of_nonneg (by linarith) (hw i).le)
    linarith

/-- Between the first and the last node the interpolation is strictly increasing. -/
theorem interpolation_lt {n : ℕ} {A B : Fin (n + 1) → ℝ} (hA : StrictMono A) (hB : StrictMono B)
    {s t : ℝ} (h₀ : A 0 ≤ s) (hst : s < t) (h₁ : t ≤ A (Fin.last n)) :
    interpolation A B s < interpolation A B t := by
  have hw : ∀ i : Fin n, 0 < A i.succ - A i.castSucc := fun i =>
    sub_pos.2 (hA Fin.castSucc_lt_succ)
  refine Finset.sum_lt_sum (fun i _ => mul_le_mul_of_nonneg_left ?_
    (sub_nonneg.2 (hB Fin.castSucc_lt_succ).le)) ?_
  · exact max_le_max le_rfl (min_le_min le_rfl
      (div_le_div_of_nonneg_right (by linarith) (hw i).le))
  · obtain ⟨k, hk, hmax⟩ := (Finset.univ.filter fun j => A j ≤ s).exists_max_image id
      ⟨0, by simpa using h₀⟩
    rw [Finset.mem_filter] at hk
    have hkl : k ≠ Fin.last n := by
      rintro rfl
      linarith [hk.2]
    obtain ⟨i, rfl⟩ := Fin.exists_castSucc_eq.2 hkl
    have hi : s < A i.succ := lt_of_not_ge fun h =>
      absurd (hmax i.succ (by simpa using h)) (not_le.2 Fin.castSucc_lt_succ)
    refine ⟨i, Finset.mem_univ _, mul_lt_mul_of_pos_left ?_ (sub_pos.2 (hB Fin.castSucc_lt_succ))⟩
    have hs0 : 0 ≤ (s - A i.castSucc) / (A i.succ - A i.castSucc) :=
      div_nonneg (sub_nonneg.2 hk.2) (hw i).le
    have hs1 : (s - A i.castSucc) / (A i.succ - A i.castSucc) < 1 :=
      (div_lt_one (hw i)).2 (by linarith)
    rw [gapRamp, gapRamp, min_eq_right hs1.le, max_eq_right hs0]
    exact lt_max_of_lt_right (lt_min hs1 (div_lt_div_of_pos_right (by linarith) (hw i)))

/-- Two sequences of angles which increase inside one turn are related by an increasing bijection
of the reals of degree one. -/
theorem exists_angleMap {n : ℕ} (α β : Fin n → ℝ) (hα : StrictMono α)
    (hα' : ∀ i j, α i < α j + 2 * π) (hβ : StrictMono β) (hβ' : ∀ i j, β i < β j + 2 * π) :
    ∃ φ : ℝ ≃o ℝ, (∀ θ, φ (θ + 2 * π) = φ θ + 2 * π) ∧ ∀ i, φ (α i) = β i := by
  cases n with
  | zero => exact ⟨OrderIso.refl ℝ, fun _ => rfl, fun i => i.elim0⟩
  | succ n =>
    set A : Fin (n + 2) → ℝ := Fin.snoc α (α 0 + 2 * π)
    set B : Fin (n + 2) → ℝ := Fin.snoc β (β 0 + 2 * π)
    have snoc_mono : ∀ {γ : Fin (n + 1) → ℝ}, StrictMono γ → (∀ i j, γ i < γ j + 2 * π) →
        StrictMono (Fin.snoc γ (γ 0 + 2 * π) : Fin (n + 2) → ℝ) := fun hγ hγ' =>
      Fin.strictMono_iff_lt_succ.2 <| Fin.lastCases (by simpa using hγ' _ 0) fun i => by
        rw [Fin.succ_castSucc, Fin.snoc_castSucc, Fin.snoc_castSucc]
        exact hγ Fin.castSucc_lt_succ
    have hA : StrictMono A := snoc_mono hα hα'
    have hB : StrictMono B := snoc_mono hβ hβ'
    have hAi : ∀ i, A i.castSucc = α i := fun i => Fin.snoc_castSucc ..
    have hBi : ∀ i, B i.castSucc = β i := fun i => Fin.snoc_castSucc ..
    have hA0 : A 0 = α 0 := hAi 0
    have hB0 : B 0 = β 0 := hBi 0
    have hAl : A (Fin.last _) = α 0 + 2 * π := Fin.snoc_last ..
    have hBl : B (Fin.last _) = β 0 + 2 * π := Fin.snoc_last ..
    have hP0 : interpolation A B (α 0) = 0 := hA0 ▸ interpolation_zero hA B
    have hPl : interpolation A B (α 0 + 2 * π) = 2 * π := by
      rw [← hAl, interpolation_node hA, hBl, hB0]
      ring
    let f : ℝ → ℝ := fun θ => β 0 + toIcoDiv Real.two_pi_pos (α 0) θ * (2 * π) +
      interpolation A B (toIcoMod Real.two_pi_pos (α 0) θ)
    have hper : ∀ θ, f (θ + 2 * π) = f θ + 2 * π := fun θ => by
      simp only [f, toIcoDiv_add_right, toIcoMod_add_right]
      push_cast
      ring
    have hPbound : ∀ t ∈ Ico (α 0) (α 0 + 2 * π),
        0 ≤ interpolation A B t ∧ interpolation A B t < 2 * π := by
      intro t ht
      refine ⟨?_, hPl ▸ interpolation_lt hA hB (hA0.trans_le ht.1) ht.2 hAl.ge⟩
      rcases eq_or_lt_of_le ht.1 with h | h
      · rw [← h, hP0]
      · exact hP0 ▸ (interpolation_lt hA hB hA0.le h (hAl ▸ ht.2.le)).le
    have hmono : StrictMono f := by
      intro x y hxy
      have hx := toIcoMod_mem_Ico Real.two_pi_pos (α 0) x
      have hy := toIcoMod_mem_Ico Real.two_pi_pos (α 0) y
      have ex := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (α 0) x
      have ey := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos (α 0) y
      simp only [zsmul_eq_mul] at ex ey
      rcases lt_trichotomy (toIcoDiv Real.two_pi_pos (α 0) x)
        (toIcoDiv Real.two_pi_pos (α 0) y) with h | h | h
      · have : (toIcoDiv Real.two_pi_pos (α 0) x : ℝ) + 1 ≤ toIcoDiv Real.two_pi_pos (α 0) y := by
          exact_mod_cast h
        simp only [f]
        nlinarith [hPbound _ hx, hPbound _ hy, Real.pi_pos]
      · simp only [f, h, add_lt_add_iff_left]
        exact interpolation_lt hA hB (hA0.trans_le hx.1) (by rw [h] at ex; linarith)
          (hAl ▸ hy.2.le)
      · have : (toIcoDiv Real.two_pi_pos (α 0) y : ℝ) + 1 ≤ toIcoDiv Real.two_pi_pos (α 0) x := by
          exact_mod_cast h
        nlinarith [hx.1, hy.2, Real.pi_pos]
    have hsurj : Surjective f := by
      intro y
      have hc : Continuous (interpolation A B) := by
        unfold interpolation gapRamp
        fun_prop
      have hy := toIcoMod_mem_Ico Real.two_pi_pos (0 : ℝ) (y - β 0)
      rw [zero_add] at hy
      obtain ⟨t, ht, htP⟩ := intermediate_value_Ico (by linarith [Real.pi_pos])
        hc.continuousOn (show toIcoMod Real.two_pi_pos 0 (y - β 0) ∈
          Ico (interpolation A B (α 0)) (interpolation A B (α 0 + 2 * π)) by
            rwa [hP0, hPl])
      refine ⟨t + toIcoDiv Real.two_pi_pos 0 (y - β 0) * (2 * π), ?_⟩
      rw [map_add_int_mul_two_pi hper]
      have hd : toIcoDiv Real.two_pi_pos (α 0) t = 0 :=
        toIcoDiv_eq_of_sub_zsmul_mem_Ico _ (by simpa using ht)
      have e := toIcoMod_add_toIcoDiv_zsmul Real.two_pi_pos 0 (y - β 0)
      rw [zsmul_eq_mul] at e
      simp only [f, hd, (toIcoMod_eq_self _).2 ht, htP]
      push_cast
      linarith
    refine ⟨hmono.orderIsoOfSurjective f hsurj, hper, fun i => ?_⟩
    have hi : α i ∈ Ico (α 0) (α 0 + 2 * π) := ⟨hα.monotone (Fin.zero_le _), hα' i 0⟩
    have hd : toIcoDiv Real.two_pi_pos (α 0) (α i) = 0 :=
      toIcoDiv_eq_of_sub_zsmul_mem_Ico _ (by simpa using hi)
    show f (α i) = β i
    simp only [f, hd, (toIcoMod_eq_self _).2 hi]
    rw [← hAi i, interpolation_node hA, hBi, hB0]
    simp

end FanMap

open FanMap in
/-- Fan map: given two systems of rays from the origin, each listed by angles that increase
inside one turn, an orientation-preserving homeomorphism of the plane fixing the origin carries
each ray of the first system to the ray of the same index in the second and keeps the distance
to the origin. -/
theorem exists_fanMap {n : ℕ} (α β : Fin n → ℝ) (hα : StrictMono α)
    (hα' : ∀ i j, α i < α j + 2 * π) (hβ : StrictMono β) (hβ' : ∀ i j, β i < β j + 2 * π) :
    ∃ f : ℂ ≃ₜ ℂ, f 0 = 0 ∧ (∀ z, ‖f z‖ = ‖z‖) ∧
      (∀ i, ∀ r : ℝ, 0 ≤ r → f (r * exp (α i * I)) = r * exp (β i * I)) ∧
      ∀ p, IsPlaneOrientationPreservingAt f p := by
  obtain ⟨φ, hφ, hφα⟩ := exists_angleMap α β hα hα' hβ hβ'
  obtain ⟨f, hn, hf, ho⟩ := exists_homeomorph_of_angleMap φ hφ
  exact ⟨f, norm_eq_zero.1 ((hn 0).trans norm_zero), hn,
    fun i r hr => by rw [hf r hr, hφα], ho⟩

end Canon
