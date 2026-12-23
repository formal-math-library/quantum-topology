/-
The ball with tunnels and the thickened disc with holes.
-/
import Canon.Bridge.Proofs.Manifold3.HeegaardSplitting
import Canon.Topology.ThreeManifold.HeegaardSplitting
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ApproximatesLinearOn

/-!
# The two standard handlebodies agree

The standard handlebody of genus `g` is the unit ball without `g` vertical tunnels in
`standardHandlebody g`, and the product of a disc with `g` holes and an interval in
`Canon.standardHandlebody g`. A homeomorphism of the ambient spaces carries the one onto the other:
the cylinder over the unit disc becomes the ball by a homeomorphism that keeps vertical lines near
the holes, and the unit disc becomes the larger disc by one that fixes the holes.

## Main results

* `SharedLemmasB.exists_homeomorph_ball_cylinder`: the ball and the cylinder.
* `SharedLemmasB.exists_homeomorph_standardHandlebody`: the handlebodies.
-/

noncomputable section

open Set Bridge.HolesHomeomorph

namespace SharedLemmasB

/-- The outer radius of a horizontal slice of the ball after its vertical lines near the axis have
been stretched to one length. -/
def sliceRadius (b t : ℝ) : ℝ := √(1 - (1 - b ^ 2) * min (t ^ 2) 1)

/-- The height by which the vertical lines are stretched. -/
def lineHeight (b r : ℝ) : ℝ := √(1 - min r b ^ 2)

variable {a b : ℝ}

/-- The quantity under the root in `sliceRadius` is at least `b ^ 2`. -/
theorem sq_le_sliceRadius_sq (hb : 0 < b) (hb1 : b < 1) (t : ℝ) :
    b ^ 2 ≤ 1 - (1 - b ^ 2) * min (t ^ 2) 1 := by
  have h := mul_nonneg (sub_nonneg.2 (pow_le_one₀ (n := 2) hb.le hb1.le))
    (sub_nonneg.2 (min_le_right (t ^ 2) 1))
  linarith

/-- The slices have at least the radius `b`. -/
theorem le_sliceRadius (hb : 0 < b) (hb1 : b < 1) (t : ℝ) : b ≤ sliceRadius b t :=
  Real.le_sqrt_of_sq_le (sq_le_sliceRadius_sq hb hb1 t)

/-- The radii at which the heights are read lie below one. -/
theorem min_sq_lt_one (hb : 0 < b) (hb1 : b < 1) {r : ℝ} (hr : 0 ≤ r) : min r b ^ 2 < 1 :=
  pow_lt_one₀ (le_min hr hb.le) ((min_le_right _ _).trans_lt hb1) two_ne_zero

/-- The heights are positive. -/
theorem lineHeight_pos (hb : 0 < b) (hb1 : b < 1) {r : ℝ} (hr : 0 ≤ r) : 0 < lineHeight b r :=
  Real.sqrt_pos.2 (sub_pos.2 (min_sq_lt_one hb hb1 hr))

/-- A point lies in the stretched ball exactly when its image lies in the ball. -/
theorem sq_add_sq_le_one_iff (hb : 0 < b) (hb1 : b < 1) {r : ℝ} (hr : 0 ≤ r) (t : ℝ) :
    r ^ 2 + (lineHeight b r * t) ^ 2 ≤ 1 ↔ r ≤ sliceRadius b t ∧ |t| ≤ 1 := by
  have h0 := min_sq_lt_one hb hb1 hr
  rw [mul_pow, lineHeight, Real.sq_sqrt (sub_pos.2 h0).le, ← sq_le_one_iff_abs_le_one]
  rcases le_or_gt r b with h | h
  · rw [min_eq_left h] at h0 ⊢
    rw [and_iff_right (h.trans (le_sliceRadius hb hb1 t)),
      ← mul_le_iff_le_one_right (b := t ^ 2) (sub_pos.2 h0), ← le_sub_iff_add_le']
  · rw [min_eq_right h.le] at h0 ⊢
    have e : t ^ 2 ≤ 1 → (r ≤ sliceRadius b t ↔ r ^ 2 + (1 - b ^ 2) * t ^ 2 ≤ 1) := fun ht => by
      rw [sliceRadius, Real.le_sqrt' (hb.trans h), min_eq_left ht, le_sub_iff_add_le]
    refine ⟨fun h1 => ?_, fun h1 => (e h1.2).1 h1.1⟩
    have ht : t ^ 2 ≤ 1 := (mul_le_iff_le_one_right (sub_pos.2 h0)).1 (by
      have := pow_le_pow_left₀ hb.le h.le 2
      linarith)
    exact ⟨(e ht).2 h1, ht⟩

/-- A radial map whose outer corners vary is continuous in all variables. -/
theorem continuous_radial_of_corners {X : Type*} [TopologicalSpace X] {β β' : X → ℝ} {f : X → ℂ}
    (ha : 0 < a) (hβ : Continuous β) (hβ' : Continuous β') (hf : Continuous f)
    (h : ∀ x, a < β x) : Continuous fun x => radial a a (β x) (β' x) 0 (f x) := by
  have hm : Continuous fun x => max ‖f x - 0‖ a := by fun_prop
  have hp : Continuous fun x => profile a a (β x) (β' x) (max ‖f x - 0‖ a) :=
    (continuous_const.add (((hβ'.sub continuous_const).div (hβ.sub continuous_const) fun x =>
      (sub_pos.2 (h x)).ne').mul ((hm.min hβ).sub continuous_const))).add ((hm.max hβ).sub hβ)
  exact continuous_const.add ((Complex.continuous_ofReal.comp (hp.div hm fun x =>
    (lt_max_of_lt_right ha).ne')).mul (hf.sub continuous_const))

/-- **The ball and the cylinder.** A homeomorphism of space carries the cylinder over the unit disc
onto the unit ball and keeps the vertical lines over the smaller disc of radius `a`. -/
theorem exists_homeomorph_ball_cylinder (ha : 0 < a) (ha1 : a < 1) :
    ∃ G : ℂ × ℝ ≃ₜ ℂ × ℝ,
      (∀ p, ‖(G p).1‖ ^ 2 + (G p).2 ^ 2 ≤ 1 ↔ ‖p.1‖ ≤ 1 ∧ |p.2| ≤ 1) ∧
      (∀ p, ‖p.1‖ ≤ a → (G p).1 = p.1) ∧ ∀ p, a ≤ ‖p.1‖ → a ≤ ‖(G p).1‖ := by
  obtain ⟨b, hab, hb1⟩ := exists_between ha1
  have hb : 0 < b := ha.trans hab
  have hR := fun t => hab.trans_le (le_sliceRadius hb hb1 t)
  have hRc : Continuous fun p : ℂ × ℝ => sliceRadius b p.2 := by
    unfold sliceRadius
    fun_prop
  let H : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun p => (radial a a 1 (sliceRadius b p.2) 0 p.1, p.2)
      invFun := fun p => (radial a a (sliceRadius b p.2) 1 0 p.1, p.2)
      left_inv := fun p => Prod.ext (radial_radial ha ha ha1 (hR _) 0 p.1) rfl
      right_inv := fun p => Prod.ext (radial_radial ha ha (hR _) ha1 0 p.1) rfl
      continuous_toFun := (continuous_radial_of_corners ha continuous_const hRc continuous_fst
        fun _ => ha1).prodMk continuous_snd
      continuous_invFun := (continuous_radial_of_corners ha hRc continuous_const continuous_fst
        fun p => hR p.2).prodMk continuous_snd }
  let V : ℂ × ℝ ≃ₜ ℂ × ℝ :=
    { toFun := fun p => (p.1, lineHeight b ‖p.1‖ * p.2)
      invFun := fun p => (p.1, (lineHeight b ‖p.1‖)⁻¹ * p.2)
      left_inv := fun p => Prod.ext rfl
        (inv_mul_cancel_left₀ (lineHeight_pos hb hb1 (norm_nonneg p.1)).ne' p.2)
      right_inv := fun p => Prod.ext rfl
        (mul_inv_cancel_left₀ (lineHeight_pos hb hb1 (norm_nonneg p.1)).ne' p.2)
      continuous_toFun := by
        unfold lineHeight
        fun_prop
      continuous_invFun := by
        have h : ∀ p : ℂ × ℝ, lineHeight b ‖p.1‖ ≠ 0 := fun p =>
          (lineHeight_pos hb hb1 (norm_nonneg p.1)).ne'
        have hc : Continuous fun p : ℂ × ℝ => lineHeight b ‖p.1‖ := by
          unfold lineHeight
          fun_prop
        exact continuous_fst.prodMk ((hc.inv₀ h).mul continuous_snd) }
  refine ⟨H.trans V, fun p => ?_, fun p hp => ?_, fun p hp => ?_⟩
  · refine (sq_add_sq_le_one_iff hb hb1 (norm_nonneg _) p.2).trans (and_congr_left fun _ => ?_)
    have h := norm_radial_le_iff ha ha ha1 (hR p.2) 0 p.1
    rwa [sub_zero, sub_zero] at h
  · change radial a a 1 (sliceRadius b p.2) 0 p.1 = p.1
    rw [radial, sub_zero, (factor_mul_cases ha ha1 (hR p.2)).2 hp, div_self ha.ne']
    simp
  · have h := le_norm_radial_iff ha ha ha1 (hR p.2) 0 p.1
    rw [sub_zero, sub_zero] at h
    exact h.2 hp

/-- A homeomorphism of the plane moves a disc onto a disc of the same radius about another point and
fixes a smaller disc that lies inside both. -/
theorem exists_homeomorph_move_disc (p q : ℂ) {c : ℝ} (h : a + ‖q - p‖ < c) :
    ∃ F : ℂ ≃ₜ ℂ, (∀ x, ‖x - p‖ ≤ a → F x = x) ∧ ∀ x, ‖F x - q‖ ≤ c ↔ ‖x - p‖ ≤ c := by
  have hac : 0 < c - a := by linarith [norm_nonneg (q - p)]
  let τ : ℂ → ℝ := fun x => max 0 (min 1 ((‖x - p‖ - a) / (c - a)))
  have hτ : ∀ x y, |τ x - τ y| ≤ (c - a)⁻¹ * ‖x - y‖ := fun x y => by
    refine (abs_max_sub_max_le_max _ _ _ _).trans (max_le (by simpa using by positivity) ?_)
    refine (abs_min_sub_min_le_max _ _ _ _).trans (max_le (by simpa using by positivity) ?_)
    rw [div_sub_div_same, sub_sub_sub_cancel_right, abs_div, abs_of_pos hac, div_eq_inv_mul]
    refine mul_le_mul_of_nonneg_left ?_ (inv_pos.2 hac).le
    simpa using abs_norm_sub_norm_le (x - p) (y - p)
  let f : ℂ → ℂ := fun x => x + (τ x : ℂ) * (q - p)
  have hk : 0 ≤ (c - a)⁻¹ * ‖q - p‖ := by positivity
  have hf : ApproximatesLinearOn f ((ContinuousLinearEquiv.refl ℝ ℂ : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ)
      univ ⟨_, hk⟩ := fun x _ y _ => by
    have e : f x - f y - (x - y) = ((τ x - τ y : ℝ) : ℂ) * (q - p) := by
      simp only [f]
      push_cast
      ring
    change ‖f x - f y - (x - y)‖ ≤ (c - a)⁻¹ * ‖q - p‖ * ‖x - y‖
    rw [e, norm_mul, Complex.norm_real, Real.norm_eq_abs]
    calc |τ x - τ y| * ‖q - p‖ ≤ (c - a)⁻¹ * ‖x - y‖ * ‖q - p‖ :=
          mul_le_mul_of_nonneg_right (hτ x y) (norm_nonneg _)
      _ = (c - a)⁻¹ * ‖q - p‖ * ‖x - y‖ := by ring
  refine ⟨hf.toHomeomorph f (Or.inr ?_), fun x hx => ?_, fun x => ?_⟩
  · have h1 : ‖((ContinuousLinearEquiv.refl ℝ ℂ).symm : ℂ →L[ℝ] ℂ)‖₊ = 1 :=
      NNReal.eq ContinuousLinearMap.norm_id
    rw [h1, inv_one]
    exact NNReal.coe_lt_coe.1 (((inv_mul_lt_iff₀ hac).2 (by linarith) :
      (c - a)⁻¹ * ‖q - p‖ < 1))
  · change x + (τ x : ℂ) * (q - p) = x
    have : τ x = 0 := max_eq_left ((min_le_right _ _).trans
      (div_nonpos_of_nonpos_of_nonneg (sub_nonpos.2 hx) hac.le))
    simp [this]
  · change ‖x + (τ x : ℂ) * (q - p) - q‖ ≤ c ↔ _
    rcases le_or_gt c ‖x - p‖ with hc | hc
    · have : τ x = 1 := by
        have h1 : 1 ≤ (‖x - p‖ - a) / (c - a) := (one_le_div hac).2 (by linarith)
        simp [τ, min_eq_left h1]
      rw [this, show x + ((1 : ℝ) : ℂ) * (q - p) - q = x - p by push_cast; ring]
    · refine iff_of_true ?_ hc.le
      have h0 : 0 ≤ 1 - τ x := sub_nonneg.2 (max_le zero_le_one (min_le_left _ _))
      have h1 : (1 - τ x) * (c - a) ≤ c - ‖x - p‖ := by
        have h2 : (‖x - p‖ - a) / (c - a) ≤ τ x := by
          refine le_trans (le_min ?_ le_rfl) (le_max_right _ _)
          exact (div_le_one hac).2 (by linarith)
        have := (div_le_iff₀ hac).1 h2
        linarith
      calc ‖x + (τ x : ℂ) * (q - p) - q‖ = ‖(x - p) - ((1 - τ x : ℝ) : ℂ) * (q - p)‖ := by
            push_cast
            ring_nf
        _ ≤ ‖x - p‖ + (1 - τ x) * ‖q - p‖ := by
            refine (norm_sub_le _ _).trans_eq ?_
            rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg h0]
        _ ≤ ‖x - p‖ + (1 - τ x) * (c - a) := by gcongr; linarith
        _ ≤ c := by linarith

/-- A homeomorphism of the plane carries the unit disc without `g` discs in a row onto the disc with
`g` holes. -/
theorem exists_homeomorph_unitDisc (g : ℕ) :
    ∃ F : ℂ ≃ₜ ℂ, ∀ z, F z ∈ Manifold3.discWithHoles g ↔
      ‖z‖ ≤ 1 ∧ ∀ k : Fin g, 1 / (2 * g : ℝ) ≤ ‖z - (((2 * k + 1) / g - 1 : ℝ) : ℂ)‖ := by
  rcases Nat.eq_zero_or_pos g with rfl | hg
  · exact ⟨Homeomorph.refl ℂ, fun z => by simp [Manifold3.discWithHoles]⟩
  have hg1 : (1 : ℝ) ≤ g := by exact_mod_cast hg
  have hg0 : (g : ℝ) ≠ 0 := by positivity
  set m : ℂ := (((g - 1) / 2 : ℝ) : ℂ) with hm
  have hmn : ‖m‖ = (g - 1) / 2 := by
    rw [hm, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
  have ha : (0 : ℝ) < g / 2 - 1 / 4 := by linarith
  let A : ℂ ≃ₜ ℂ := (Homeomorph.mulLeft₀ (((g / 2 : ℝ)) : ℂ) (by
    exact_mod_cast (by positivity : (g / 2 : ℝ) ≠ 0))).trans (Homeomorph.addRight m)
  let R : ℂ ≃ₜ ℂ := radialHomeomorph ha ha (b := g / 2) (b' := g + 1) (by linarith) (by linarith) m
  obtain ⟨T, hT, hT'⟩ := exists_homeomorph_move_disc (a := g / 2 - 1 / 4) (c := g + 1) m 0 (by
    rw [zero_sub, norm_neg, hmn]
    linarith)
  have hR : ∀ w, ‖w - m‖ ≤ g / 2 - 1 / 4 → T (R w) = w := fun w hw => by
    have : R w = w := by
      change radial _ _ _ _ m w = w
      rw [radial, (factor_mul_cases ha (by linarith) (by linarith)).2 hw, div_self ha.ne']
      simp
    rw [this, hT w hw]
  have hA : ∀ z, A z - m = ((g / 2 : ℝ) : ℂ) * z := fun z => add_sub_cancel_right _ _
  refine ⟨(A.trans R).trans T, fun z => and_congr ?_ ?_⟩
  · have h1 := hT' (R (A z))
    have h2 := norm_radial_le_iff ha ha (b := g / 2) (b' := g + 1) (by linarith) (by linarith) m
      (A z)
    rw [sub_zero] at h1
    refine (h1.trans h2).trans ?_
    rw [hA, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
      mul_le_iff_le_one_right (by positivity)]
  · have hk : ∀ k : ℕ, k < g → (1 / 4 ≤ ‖T (R (A z)) - k‖ ↔
        1 / (2 * g : ℝ) ≤ ‖z - (((2 * k + 1) / g - 1 : ℝ) : ℂ)‖) := fun k hkg => by
      have hkg' : (k : ℝ) + 1 ≤ g := by exact_mod_cast hkg
      have hkm : ‖(k : ℂ) - m‖ ≤ (g - 1) / 2 := by
        rw [hm, ← Complex.ofReal_natCast, ← Complex.ofReal_sub, Complex.norm_real,
          Real.norm_eq_abs, abs_le]
        constructor <;> linarith [k.cast_nonneg (α := ℝ)]
      have hin : ∀ w : ℂ, ‖w - k‖ < 1 / 4 → T (R w) = w := fun w hw => hR w (by
        linarith [norm_sub_le_norm_sub_add_norm_sub w (k : ℂ) m])
      have e : A z - k = ((g / 2 : ℝ) : ℂ) * (z - (((2 * k + 1) / g - 1 : ℝ) : ℂ)) := by
        rw [← sub_add_sub_cancel (A z) m k, hA, hm]
        have : (g : ℂ) ≠ 0 := by exact_mod_cast hg0
        push_cast
        field_simp
        ring
      have h1 : ‖T (R (A z)) - k‖ < 1 / 4 ↔ ‖A z - k‖ < 1 / 4 := by
        refine ⟨fun h => ?_, fun h => by rwa [hin _ h]⟩
        have h2 := R.injective (T.injective (hin _ h))
        rwa [h2] at h
      rw [← not_lt, h1, not_lt, e, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity),
        ← div_le_iff₀' (by positivity), show (1 / 4 : ℝ) / (g / 2) = 1 / (2 * g) by
          field_simp
          norm_num]
    exact ⟨fun h k => (hk k k.2).1 (h k k.2), fun h k hkg => (hk k hkg).2 (h ⟨k, hkg⟩)⟩

/-- The coordinates of space, the first two as a complex number. -/
def spaceHomeomorph : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ where
  toFun x := ((x 0 : ℂ) + (x 1 : ℂ) * Complex.I, x 2)
  invFun p := !₂[p.1.re, p.1.im, p.2]
  left_inv x := by
    ext i
    fin_cases i <;> simp
  right_inv p := Prod.ext (by simp [Complex.re_add_im]) rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by
    refine (PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)
    fin_cases i <;> simp <;> fun_prop

/-- The ball without tunnels in the complex coordinate. -/
theorem mem_standardHandlebody_iff (g : ℕ) (x : EuclideanSpace ℝ (Fin 3)) :
    x ∈ standardHandlebody g ↔
      ‖(spaceHomeomorph x).1‖ ^ 2 + (spaceHomeomorph x).2 ^ 2 ≤ 1 ∧
        ∀ k : Fin g, 1 / (2 * g : ℝ) ≤
          ‖(spaceHomeomorph x).1 - (((2 * k + 1) / g - 1 : ℝ) : ℂ)‖ := by
  have h (c : ℝ) : ‖(spaceHomeomorph x).1 - (c : ℂ)‖ ^ 2 = (x 0 - c) ^ 2 + x 1 ^ 2 := by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    simp [spaceHomeomorph]
    ring
  have h0 := h 0
  rw [Complex.ofReal_zero, sub_zero, sub_zero] at h0
  refine and_congr ?_ (forall_congr' fun k => ?_)
  · rw [h0, ← sq_le_one_iff₀ (norm_nonneg x), EuclideanSpace.norm_sq_eq, Fin.sum_univ_three]
    simp [spaceHomeomorph]
  · rw [← h, sq_le_sq₀ (by positivity) (norm_nonneg _)]

/-- **The two standard handlebodies agree.** A homeomorphism of the ambient spaces carries the ball
without `g` tunnels onto the product of the disc with `g` holes and the unit interval, hence the
boundary surface of the one onto that of the other. -/
theorem exists_homeomorph_standardHandlebody (g : ℕ) :
    ∃ Θ : EuclideanSpace ℝ (Fin 3) ≃ₜ ℂ × ℝ,
      ∀ x, Θ x ∈ Canon.standardHandlebody g ↔ x ∈ standardHandlebody g := by
  obtain ⟨a, ha, ha1, hg⟩ : ∃ a : ℝ, 0 < a ∧ a < 1 ∧ ∀ k : Fin g,
      |((2 * k + 1) / g - 1 : ℝ)| + 1 / (2 * g : ℝ) ≤ a := by
    rcases Nat.eq_zero_or_pos g with rfl | hg
    · exact ⟨1 / 2, by norm_num, by norm_num, fun k => k.elim0⟩
    have hg0 : (0 : ℝ) < g := by exact_mod_cast hg
    have hu : (0 : ℝ) < (g : ℝ)⁻¹ := inv_pos.2 hg0
    have hu1 : (g : ℝ)⁻¹ ≤ 1 := inv_le_one_of_one_le₀ (by exact_mod_cast hg)
    refine ⟨1 - (g : ℝ)⁻¹ / 2, by linarith, by linarith, fun k => ?_⟩
    have h1 : ((k : ℕ) + 1 : ℝ) * (g : ℝ)⁻¹ ≤ 1 := by
      rw [← div_eq_mul_inv, div_le_one hg0]
      exact_mod_cast k.2
    have h2 : 0 ≤ ((k : ℕ) : ℝ) * (g : ℝ)⁻¹ := by positivity
    have h3 : |((2 * k + 1) / g - 1 : ℝ)| ≤ 1 - (g : ℝ)⁻¹ := by
      rw [div_eq_mul_inv, abs_le]
      constructor <;> linarith
    have h4 : 1 / (2 * g : ℝ) = (g : ℝ)⁻¹ / 2 := by
      field_simp
    linarith
  obtain ⟨G, hG, hGa, hGa'⟩ := exists_homeomorph_ball_cylinder ha ha1
  obtain ⟨F, hF⟩ := exists_homeomorph_unitDisc g
  obtain ⟨F', hF'⟩ := Bridge.exists_planeHomeomorph_discWithHoles g
  let I : ℝ ≃ₜ ℝ := (Homeomorph.addRight 1).trans (Homeomorph.mulLeft₀ (1 / 2) (by norm_num))
  refine ⟨(spaceHomeomorph.trans G.symm).trans ((F.trans F').prodCongr I), fun x => ?_⟩
  obtain ⟨p, hp⟩ := G.surjective (spaceHomeomorph x)
  have hx : (spaceHomeomorph.trans G.symm) x = p := by simp [← hp]
  have hI : I p.2 ∈ Icc (0 : ℝ) 1 ↔ |p.2| ≤ 1 := by
    change 1 / 2 * (p.2 + 1) ∈ Icc (0 : ℝ) 1 ↔ _
    rw [mem_Icc, abs_le]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  rw [Homeomorph.trans_apply, hx, mem_standardHandlebody_iff, ← hp, hG]
  change F' (F p.1) ∈ Canon.discWithHoles g ∧ I p.2 ∈ Icc (0 : ℝ) 1 ↔ _
  rw [hF', hF, hI, and_right_comm]
  refine and_congr_right fun _ => forall_congr' fun k => ?_
  have hin : ∀ z : ℂ, ‖z - (((2 * k + 1) / g - 1 : ℝ) : ℂ)‖ < 1 / (2 * g : ℝ) → ‖z‖ < a :=
    fun z hz => by
      have h1 := norm_le_norm_add_norm_sub' z (((2 * k + 1) / g - 1 : ℝ) : ℂ)
      rw [Complex.norm_real, Real.norm_eq_abs] at h1
      linarith [hg k]
  rw [← not_lt, ← not_lt, not_iff_not]
  refine ⟨fun h => by rwa [hGa _ (hin _ h).le], fun h => ?_⟩
  have h1 : ‖p.1‖ < a := lt_of_not_ge fun h1 => (hin _ h).not_ge (hGa' _ h1)
  rwa [hGa _ h1.le] at h

end SharedLemmasB
