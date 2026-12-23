/-
The gauge of the vectors of the end models.
-/
import Canon.Lemmas.Skein.RogerYang.Classical.LogFamily
import Canon.Lemmas.Teichmuller.FrameEntry

/-!
# The gauge of an end

Read in the coordinate of the cusp of an end, the chord end of a straight segment of the
logarithmic coordinate that runs deep into the puncture has a nonzero lower right entry, whose
sign times the chart sign of the inward direction is one constant.  A change of the sign of the
vector of the end makes it positive.  Going around half a rectangle, the lower left entry of the
segments that run out from deep points is then positive times the chart sign of the outward
direction.

## Main definitions

* `Skein.RogerYang.Classical.EndModel.neg`: the model with the opposite vector.
* `Skein.RogerYang.Classical.EndModel.IsGaugeCoord`: the gauged coordinates.

## Main statements

* `Skein.RogerYang.Classical.EndModel.exists_isGaugeCoord_or_neg`: one of the two models is
  gauged.
* `Skein.RogerYang.Classical.EndModel.IsGaugeCoord.exists_outward`: the outward segments.
-/

open scoped Manifold ContDiff MatrixGroups
open UpperHalfPlane Set Topology Filter Teichmuller FundamentalGroup Skein.FrameSign
open Manifold Manifold.PuncturedTangentBundle

noncomputable section

namespace Skein.RogerYang.Classical

/-- The product of an exponential and a complex number in polar coordinates, with an angle that
is continuous while the second factor stays in the closed upper half-plane. -/
theorem exp_mul_eq_polar (w q : ℂ) :
    Complex.exp w * q = ((Real.exp w.re * ‖q‖ : ℝ) : ℂ) *
      Complex.exp (((w.im + (Real.pi / 2 + Complex.arg (-Complex.I * q)) : ℝ) : ℂ) *
        Complex.I) := by
  have h := Complex.norm_mul_exp_arg_mul_I (-Complex.I * q)
  rw [norm_mul, norm_neg, Complex.norm_I, one_mul] at h
  conv_lhs => rw [← Complex.re_add_im w, Complex.exp_add]
  push_cast
  rw [add_mul, add_mul, Complex.exp_add, Complex.exp_add, Complex.exp_pi_div_two_mul_I]
  linear_combination (Complex.exp (w.re : ℂ) * Complex.exp ((w.im : ℂ) * Complex.I)) *
    (-Complex.I * h + q * Complex.I_sq)

/-- A point of a segment below a bound. -/
theorem convex_lt {a b x L : ℝ} (ha : a < L) (hb : b < L) (hx : x ∈ Icc (0 : ℝ) 1) :
    (1 - x) * a + x * b < L :=
  convex_Iio L ha hb (sub_nonneg.2 hx.2) hx.1 (by ring)

/-- The angle is continuous at a nonzero number of the closed upper half-plane. -/
theorem mem_slitPlane_neg_I_mul {q : ℂ} (hq : q ≠ 0) (hi : 0 ≤ q.im) :
    -Complex.I * q ∈ Complex.slitPlane := by
  rcases hi.lt_or_eq with h | h
  · exact Complex.mem_slitPlane_iff.2 (Or.inl (by simpa using h))
  · refine Complex.mem_slitPlane_iff.2 (Or.inr ?_)
    simpa using fun h' : q.re = 0 => hq (Complex.ext h' h.symm)

variable {Sbar : Type*} [TopologicalSpace Sbar] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) Sbar]
  {S : Type*} {ι : S → Sbar} {j N : Sbar → EuclideanSpace ℝ (Fin 3)} {p : ℍ → S}
  {Γ : Subgroup SL(2, ℝ)} {v : Puncture ι} {h : ℝ}

namespace EndModel

/-- The model with the opposite vector. -/
def neg (E : EndModel ι j N p Γ v h) : EndModel ι j N p Γ v h where
  coord := E.coord
  radius := E.radius
  lift := E.lift
  turn := E.turn
  vec := -E.vec
  radius_pos := E.radius_pos
  ball_subset_target := E.ball_subset_target
  continuous_lift := E.continuous_lift
  proj_lift := E.proj_lift
  turn_mem := E.turn_mem
  lift_add := E.lift_add
  coord_pos := E.coord_pos
  exists_coord := by
    obtain ⟨g, hg, hv, ht, hl⟩ := E.exists_coord
    have hinv : (-g)⁻¹ = -g⁻¹ := inv_eq_of_mul_eq_one_right (by simp)
    refine ⟨-g, ?_, ?_, ?_, ?_⟩
    · simpa only [IsCuspCoordinate, neg_smul_eq] using hg
    · rw [hv]
      simp only [cuspVec, mobVec, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        Prod.neg_mk, Prod.mk.injEq]
      constructor <;> ring
    · rw [ht, hinv]
      simp [mul_neg, neg_mul]
    · simpa only [hinv, neg_smul_eq] using hl

/-- Deep in the disc the lift is high in the coordinate of the cusp. -/
theorem exists_lt_im (E : EndModel ι j N p Γ v h) {g : SL(2, ℝ)}
    (hg : Tendsto (fun w => g⁻¹ • E.lift w) (comap Complex.re atBot) atImInfty) (B : ℝ) :
    ∃ R : ℝ, ∀ w : ℂ, w.re < R → B < (g⁻¹ • E.lift w).im := by
  have h1 : ∀ᶠ w in comap Complex.re atBot, B < (g⁻¹ • E.lift w).im :=
    hg.eventually ((tendsto_comap (f := UpperHalfPlane.im)).eventually (eventually_gt_atTop B))
  rw [eventually_comap, eventually_atBot] at h1
  obtain ⟨R, hR⟩ := h1
  exact ⟨R, fun w hw => hR w.re hw.le w rfl⟩

/-- The height over a vertical line of the disc is bounded. -/
theorem exists_im_le (E : EndModel ι j N p Γ v h) {g : SL(2, ℝ)}
    (hg : E.turn = g * -Teichmuller.trans 1 * g⁻¹) (c : ℝ) :
    ∃ B : ℝ, ∀ w : ℂ, w.re = c → (g⁻¹ • E.lift w).im ≤ B := by
  have hcont : Continuous fun w => g⁻¹ • E.lift w :=
    (continuous_const_smul g⁻¹).comp E.continuous_lift
  obtain ⟨B, hB⟩ := ((isCompact_Icc (a := (0 : ℝ)) (b := 2 * Real.pi)).image
    (f := fun y : ℝ => (c : ℂ) + y * Complex.I) (by fun_prop)).bddAbove_image
    (UpperHalfPlane.continuous_im.comp hcont).continuousOn
  refine ⟨B, fun w hw => ?_⟩
  set k : ℤ := ⌊w.im / (2 * Real.pi)⌋
  have hpi := Real.two_pi_pos
  have h1 : (k : ℝ) ≤ w.im / (2 * Real.pi) := Int.floor_le _
  have h2 : w.im / (2 * Real.pi) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ hpi] at h1
  rw [div_lt_iff₀ hpi] at h2
  have hk : w = ((c : ℂ) + ((w.im - k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I) +
      (k : ℂ) * (2 * Real.pi * Complex.I) := by
    conv_lhs => rw [← Complex.re_add_im w, hw]
    push_cast
    ring
  have e := congrArg Complex.im (E.coord_lift_add_int hg k
    ((c : ℂ) + ((w.im - k * (2 * Real.pi) : ℝ) : ℂ) * Complex.I))
  rw [← hk] at e
  simp only [UpperHalfPlane.coe_im, Complex.add_im, Complex.intCast_im, add_zero] at e
  rw [e]
  exact hB ⟨_, ⟨w.im - k * (2 * Real.pi), ⟨by linarith, by linarith⟩, rfl⟩, rfl⟩

variable [IsManifold (𝓡 2) ∞ Sbar] {D : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → ℂ}
  {Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ}
  {Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)}

/-- The coordinate `g` of the cusp of the model is gauged: the lower right entry, read in it, of
the chord ends of the segments that run deep into the puncture is positive times the chart sign
of the inward direction. -/
structure IsGaugeCoord (E : EndModel ι j N p Γ v h)
    (Φ : ℍ → PuncturedTangentBundle (𝓡 2) Sbar → (ℝ → Sbar) → ℝ → ℝ → ℂ)
    (Ψ : ℍ × PuncturedTangentBundle (𝓡 2) Sbar → SL(2, ℝ)) (g : SL(2, ℝ)) : Prop where
  /-- The vector is the vector of the coordinate. -/
  vec_eq : E.vec = cuspVec g h
  /-- One turn is minus the shear. -/
  turn_eq : E.turn = g * -Teichmuller.trans 1 * g⁻¹
  /-- The lift rises to infinity. -/
  tendsto : Tendsto (fun w => g⁻¹ • E.lift w) (comap Complex.re atBot) atImInfty
  /-- The sign of the inward segments. -/
  inward : ∀ w : ℂ, w.re < Real.log E.radius → ∀ᶠ τ : ℝ in atTop, ∀ V M,
    E.IsLogVec w (-τ) V → IsChordEnd ι p Φ Ψ (fun u => E.lift (w + u * -τ)) V M →
      0 < ((chartSign j N v.1 E.coord (Complex.exp w) (w.im + Real.pi) : ℤˣ) : ℤ) *
        (g⁻¹ * M) 1 1

/-- A straight segment of the logarithmic coordinate has a chord end. -/
theorem exists_rayEnd (E : EndModel ι j N p Γ v h) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) {w q : ℂ}
    (hw : w.re < Real.log E.radius) (hwq : (w + q).re < Real.log E.radius) (hq : q ≠ 0) :
    ∃ V M, E.IsLogVec w q V ∧ IsChordEnd ι p Φ Ψ (fun u => E.lift (w + u * q)) V M := by
  have hpolar := exp_mul_eq_polar w q
  obtain ⟨M, -, H⟩ := E.exists_logFamily hΨ hΦ hF (le_refl (0 : ℝ))
    (W := fun _ u => w + u * q) (W' := fun _ _ => q) (by fun_prop) continuousOn_const
    (fun x _ u _ => by simpa using (Complex.ofRealCLM.hasDerivAt.mul_const q).const_add w)
    (fun x _ u hu => by
      simp only [Complex.add_re, Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hwq ⊢
      linarith [convex_lt hw hwq hu])
    (fun x _ u hu e => hq (by simpa [hu.1.ne'] using e))
    (fun _ _ => hq) (θ := fun _ => w.im + (Real.pi / 2 + Complex.arg (-Complex.I * q)))
    continuousOn_const (fun _ _ => ⟨Real.exp w.re * ‖q‖, by positivity, by simpa using hpolar⟩)
  obtain ⟨-, V, hV, hM⟩ := H 0 (left_mem_Icc.2 le_rfl)
  exact ⟨V, _, by simpa using hV, hM⟩

/-- Inward segments along a path of bases and lengths have entries of one sign. -/
theorem inward_mul_pos (E : EndModel ι j N p Γ v h) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) {g : SL(2, ℝ)}
    {w₀ w₁ : ℂ} (hw₀ : w₀.re < Real.log E.radius) (hw₁ : w₁.re < Real.log E.radius)
    {τ₀ τ₁ : ℝ} (hτ₀ : 0 < τ₀) (hτ₁ : 0 < τ₁)
    (hhigh : ∀ x ∈ Icc (0 : ℝ) 1, (g⁻¹ • E.lift ((1 - x) * w₀ + x * w₁)).im <
      (g⁻¹ • E.lift ((1 - x) * w₀ + x * w₁ - ((1 - x) * τ₀ + x * τ₁))).im)
    {V₀ V₁ : PuncturedTangentBundle (𝓡 2) Sbar} {M₀ M₁ : SL(2, ℝ)}
    (hV₀ : E.IsLogVec w₀ (-τ₀) V₀) (hV₁ : E.IsLogVec w₁ (-τ₁) V₁)
    (hM₀ : IsChordEnd ι p Φ Ψ (fun u => E.lift (w₀ + u * -τ₀)) V₀ M₀)
    (hM₁ : IsChordEnd ι p Φ Ψ (fun u => E.lift (w₁ + u * -τ₁)) V₁ M₁) :
    0 < (((chartSign j N v.1 E.coord (Complex.exp w₀) (w₀.im + Real.pi) : ℤˣ) : ℤ) *
        (g⁻¹ * M₀) 1 1) *
      (((chartSign j N v.1 E.coord (Complex.exp w₁) (w₁.im + Real.pi) : ℤˣ) : ℤ) *
        (g⁻¹ * M₁) 1 1) := by
  let wx : ℝ → ℂ := fun x => (1 - x) * w₀ + x * w₁
  let τx : ℝ → ℝ := fun x => (1 - x) * τ₀ + x * τ₁
  have hτ : ∀ x ∈ Icc (0 : ℝ) 1, 0 < τx x := fun x hx => by
    rcases hx.1.eq_or_lt with rfl | h0
    · simpa [τx] using hτ₀
    · nlinarith [mul_pos h0 hτ₁, mul_nonneg (sub_nonneg.2 hx.2) hτ₀.le]
  have key := E.entry_mul_pos hΨ hΦ hF zero_le_one (W := fun x u => wx x + u * -(τx x : ℂ))
    (W' := fun x _ => -(τx x : ℂ)) (by fun_prop) (by fun_prop)
    (fun x _ u _ => by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (-(τx x : ℂ))).const_add (wx x))
    (fun x hx u hu => by
      have h1 := mul_nonneg hu.1 (hτ x hx).le
      simp only [wx, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, Complex.neg_re,
        Complex.neg_im]
      nlinarith [convex_lt hw₀ hw₁ hx])
    (fun x hx u hu e => by
      have : (u : ℂ) * -(τx x : ℂ) = 0 := by simpa using e
      simp [hu.1.ne', (hτ x hx).ne'] at this)
    (fun x hx => neg_ne_zero.2 (Complex.ofReal_ne_zero.2 (hτ x hx).ne'))
    (θ := fun x => (wx x).im + Real.pi) (by fun_prop)
    (fun x hx => ⟨Real.exp (wx x).re * τx x, mul_pos (Real.exp_pos _) (hτ x hx), by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      conv_lhs => rw [← Complex.re_add_im (wx x), Complex.exp_add]
      push_cast
      rw [add_mul, Complex.exp_add, Complex.exp_pi_mul_I]
      ring⟩)
    g⁻¹ (i := 1) (fun x hx M hM => (hM.mul (carriesFrame_secantDir g⁻¹ _ _)).secant_ne_zero_of_lt_im
      (by simpa [wx, τx, sub_eq_add_neg] using hhigh x hx))
    (Va := V₀) (Vb := V₁) (by simpa [wx, τx] using hV₀) (by simpa [wx, τx] using hV₁)
    (fun u _ => by simp [wx, τx]) (fun u _ => by simp [wx, τx]) hM₀ hM₁
  simpa [wx] using key

/-- **One of the two models is gauged.** -/
theorem exists_isGaugeCoord_or_neg (E : EndModel ι j N p Γ v h) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) :
    ∃ g, E.IsGaugeCoord Φ Ψ g ∨ E.neg.IsGaugeCoord Φ Ψ g := by
  obtain ⟨g, -, hv, ht, hl⟩ := E.exists_coord
  have hcont : Continuous fun w => (g⁻¹ • E.lift w).im :=
    UpperHalfPlane.continuous_im.comp ((continuous_const_smul g⁻¹).comp E.continuous_lift)
  -- long segments from the points of a segment end higher
  have hT : ∀ w₀ w₁ : ℂ, ∃ T : ℝ, 0 < T ∧ ∀ τ₀ τ₁, T ≤ τ₀ → T ≤ τ₁ → ∀ x ∈ Icc (0 : ℝ) 1,
      (g⁻¹ • E.lift ((1 - x) * w₀ + x * w₁)).im <
        (g⁻¹ • E.lift ((1 - x) * w₀ + x * w₁ - ((1 - x) * τ₀ + x * τ₁))).im := by
    intro w₀ w₁
    obtain ⟨B, hB⟩ := (isCompact_Icc (a := (0 : ℝ)) (b := 1)).bddAbove_image
      (f := fun x : ℝ => (g⁻¹ • E.lift ((1 - x) * w₀ + x * w₁)).im)
      (hcont.comp (by fun_prop)).continuousOn
    obtain ⟨R, hR⟩ := E.exists_lt_im hl B
    refine ⟨max 1 (max w₀.re w₁.re - R + 1), lt_max_of_lt_left one_pos,
      fun τ₀ τ₁ h₀ h₁ x hx => (hB ⟨x, hx, rfl⟩).trans_lt (hR _ ?_)⟩
    have e0 := le_trans (le_max_right _ _) h₀
    have e1 := le_trans (le_max_right _ _) h₁
    have f0 := le_max_left w₀.re w₁.re
    have f1 := le_max_right w₀.re w₁.re
    simp only [Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.sub_im, Complex.one_re,
      Complex.one_im, Complex.ofReal_re, Complex.ofReal_im]
    nlinarith [hx.1, hx.2]
  set w₀ : ℂ := ((Real.log E.radius - 1 : ℝ) : ℂ)
  have hw₀ : w₀.re < Real.log E.radius := by simp [w₀]
  obtain ⟨T₀, hT₀, hhigh₀⟩ := hT w₀ w₀
  obtain ⟨V₀, M₀, hV₀, hM₀⟩ := E.exists_rayEnd hΨ hΦ hF (w := w₀) (q := -(T₀ : ℂ)) hw₀
    (by simp; linarith) (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hT₀.ne'))
  set A : ℝ := ((chartSign j N v.1 E.coord (Complex.exp w₀) (w₀.im + Real.pi) : ℤˣ) : ℤ) *
    (g⁻¹ * M₀) 1 1 with hA
  have hmain : ∀ w : ℂ, w.re < Real.log E.radius → ∀ᶠ τ : ℝ in atTop, ∀ V M,
      E.IsLogVec w (-τ) V → IsChordEnd ι p Φ Ψ (fun u => E.lift (w + u * -τ)) V M →
        0 < A * (((chartSign j N v.1 E.coord (Complex.exp w) (w.im + Real.pi) : ℤˣ) : ℤ) *
          (g⁻¹ * M) 1 1) := by
    intro w hw
    obtain ⟨T₁, hT₁, hhigh₁⟩ := hT w₀ w
    filter_upwards [eventually_ge_atTop (max T₀ T₁)] with τ hτ V M hV hM
    have hτ0 : 0 < τ := hT₀.trans_le ((le_max_left _ _).trans hτ)
    obtain ⟨V', M', hV', hM'⟩ := E.exists_rayEnd hΨ hΦ hF (w := w₀) (q := -(τ : ℂ)) hw₀
      (by simp; linarith) (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ0.ne'))
    have p₁ := E.inward_mul_pos hΨ hΦ hF (g := g) hw₀ hw₀ hT₀ hτ0
      (hhigh₀ T₀ τ le_rfl ((le_max_left _ _).trans hτ)) hV₀ hV' hM₀ hM'
    have p₂ := E.inward_mul_pos hΨ hΦ hF (g := g) hw₀ hw hτ0 hτ0
      (hhigh₁ τ τ ((le_max_right _ _).trans hτ) ((le_max_right _ _).trans hτ)) hV' hV hM' hM
    rw [← hA] at p₁
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos p₁ with ⟨a₁, b₁⟩ | ⟨a₁, b₁⟩ <;>
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos p₂ with ⟨a₂, b₂⟩ | ⟨a₂, b₂⟩
    · exact mul_pos a₁ b₂
    · linarith
    · linarith
    · exact mul_pos_of_neg_of_neg a₁ b₂
  rcases lt_trichotomy A 0 with h0 | h0 | h0
  · refine ⟨-g, Or.inr ⟨?_, ?_, ?_, fun w hw => ?_⟩⟩
    · show -E.vec = cuspVec (-g) h
      rw [hv]
      simp only [cuspVec, mobVec, Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply,
        Prod.neg_mk, Prod.mk.injEq]
      constructor <;> ring
    · show E.turn = _
      rw [ht, show (-g)⁻¹ = -g⁻¹ from inv_eq_of_mul_eq_one_right (by simp)]
      simp [mul_neg, neg_mul]
    · show Tendsto (fun w => (-g)⁻¹ • E.lift w) _ _
      simpa only [show (-g)⁻¹ = -g⁻¹ from inv_eq_of_mul_eq_one_right (by simp), neg_smul_eq]
        using hl
    · filter_upwards [hmain w hw] with τ hτ V M hV hM
      have := hτ V M hV hM
      show 0 < ((chartSign j N v.1 E.coord (Complex.exp w) (w.im + Real.pi) : ℤˣ) : ℤ) *
        ((-g)⁻¹ * M) 1 1
      rw [show (-g)⁻¹ = -g⁻¹ from inv_eq_of_mul_eq_one_right (by simp), neg_mul,
        Matrix.SpecialLinearGroup.coe_neg, Matrix.neg_apply]
      nlinarith
  · exfalso
    obtain ⟨τ, hτ, hτ0⟩ := ((hmain w₀ hw₀).and (eventually_gt_atTop 0)).exists
    obtain ⟨V', M', hV', hM'⟩ := E.exists_rayEnd hΨ hΦ hF (w := w₀) (q := -(τ : ℂ)) hw₀
      (by simp; linarith) (neg_ne_zero.2 (Complex.ofReal_ne_zero.2 hτ0.ne'))
    simpa [h0] using hτ V' M' hV' hM'
  · exact ⟨g, Or.inl ⟨hv, ht, hl, fun w hw => (hmain w hw).mono fun τ hτ V M hV hM =>
      pos_of_mul_pos_right (hτ V M hV hM) h0.le⟩⟩

/-- Segments from one point to a path of points keep the sign of an entry that cannot vanish. -/
theorem ray_mul_pos (E : EndModel ι j N p Γ v h) (hΨ : IsSpinor ι j N p D Ψ)
    (hΦ : IsChordField ι p D Φ) (hF : Continuous (vectorFrame j N)) {g : SL(2, ℝ)} {i : Fin 2}
    {w : ℂ} (hw : w.re < Real.log E.radius) {q₀ q₁ : ℂ}
    (hqi : ∀ x ∈ Icc (0 : ℝ) 1, 0 ≤ ((1 - x) * q₀ + x * q₁).im)
    (hq : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x) * q₀ + x * q₁ ≠ 0)
    (hre₀ : (w + q₀).re < Real.log E.radius) (hre₁ : (w + q₁).re < Real.log E.radius)
    (hnz : ∀ x ∈ Icc (0 : ℝ) 1, ∀ M, CarriesFrame M UpperHalfPlane.I Complex.I
      (g⁻¹ • E.lift w) (secantDir (g⁻¹ • E.lift w)
        (g⁻¹ • E.lift (w + ((1 - x) * q₀ + x * q₁)))) → M 1 i ≠ 0)
    {V₀ V₁ : PuncturedTangentBundle (𝓡 2) Sbar} {M₀ M₁ : SL(2, ℝ)}
    (hV₀ : E.IsLogVec w q₀ V₀) (hV₁ : E.IsLogVec w q₁ V₁)
    (hM₀ : IsChordEnd ι p Φ Ψ (fun u => E.lift (w + u * q₀)) V₀ M₀)
    (hM₁ : IsChordEnd ι p Φ Ψ (fun u => E.lift (w + u * q₁)) V₁ M₁) :
    0 < (((chartSign j N v.1 E.coord (Complex.exp w)
          (w.im + (Real.pi / 2 + Complex.arg (-Complex.I * q₀))) : ℤˣ) : ℤ) * (g⁻¹ * M₀) 1 i) *
      (((chartSign j N v.1 E.coord (Complex.exp w)
          (w.im + (Real.pi / 2 + Complex.arg (-Complex.I * q₁))) : ℤˣ) : ℤ) *
        (g⁻¹ * M₁) 1 i) := by
  let qx : ℝ → ℂ := fun x => (1 - x) * q₀ + x * q₁
  have key := E.entry_mul_pos hΨ hΦ hF zero_le_one (W := fun x u => w + u * qx x)
    (W' := fun x _ => qx x) (by fun_prop) (by fun_prop)
    (fun x _ u _ => by
      simpa using (Complex.ofRealCLM.hasDerivAt.mul_const (qx x)).const_add w)
    (fun x hx u hu => by
      simp only [qx, Complex.add_re, Complex.mul_re, Complex.sub_re, Complex.one_re,
        Complex.sub_im, Complex.one_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul,
        sub_zero] at hre₀ hre₁ ⊢
      linarith [convex_lt hw (convex_lt hre₀ hre₁ hx) hu])
    (fun x hx u hu e => hq x hx (by simpa [hu.1.ne'] using e)) (fun x hx => hq x hx)
    (θ := fun x => w.im + (Real.pi / 2 + Complex.arg (-Complex.I * qx x)))
    (continuousOn_const.add (continuousOn_const.add fun x hx =>
      ((Complex.continuousAt_arg (mem_slitPlane_neg_I_mul (hq x hx) (hqi x hx))).comp
        (f := fun x : ℝ => -Complex.I * qx x) (by fun_prop)).continuousWithinAt))
    (fun x hx => ⟨Real.exp w.re * ‖qx x‖, mul_pos (Real.exp_pos _) (norm_pos_iff.2 (hq x hx)), by
      simp only [Complex.ofReal_zero, zero_mul, add_zero]
      exact_mod_cast exp_mul_eq_polar w (qx x)⟩)
    g⁻¹ (i := i)
    (fun x hx M hM => hnz x hx _
      (by simpa [qx] using hM.mul (carriesFrame_secantDir g⁻¹ _ _)))
    (Va := V₀) (Vb := V₁) (by simpa [qx] using hV₀) (by simpa [qx] using hV₁)
    (fun u _ => by simp [qx]) (fun u _ => by simp [qx]) hM₀ hM₁
  simpa [qx] using key

/-- **The outward segments.**  From deep points the segments to a given vertical line have lower
left entries positive times the chart sign of the outward direction. -/
theorem IsGaugeCoord.exists_outward {E : EndModel ι j N p Γ v h} {g : SL(2, ℝ)}
    (hE : E.IsGaugeCoord Φ Ψ g) (hΨ : IsSpinor ι j N p D Ψ) (hΦ : IsChordField ι p D Φ)
    (hF : Continuous (vectorFrame j N)) {c : ℝ} (hc : c < Real.log E.radius) :
    ∃ R : ℝ, R ≤ c ∧ ∀ w : ℂ, w.re < R → ∀ V M, E.IsLogVec w ((c - w.re : ℝ) : ℂ) V →
      IsChordEnd ι p Φ Ψ (fun u => E.lift (w + u * ((c - w.re : ℝ) : ℂ))) V M →
        0 < ((chartSign j N v.1 E.coord (Complex.exp w) w.im : ℤˣ) : ℤ) * (g⁻¹ * M) 1 0 := by
  obtain ⟨B, hB⟩ := E.exists_im_le hE.turn_eq c
  obtain ⟨R, hR⟩ := E.exists_lt_im hE.tendsto B
  refine ⟨min R c, min_le_right _ _, fun w hw V M hV hM => ?_⟩
  have hwR : w.re < R := hw.trans_le (min_le_left _ _)
  have hwc : w.re < c := hw.trans_le (min_le_right _ _)
  have hwr : w.re < Real.log E.radius := hwc.trans hc
  obtain ⟨R', hR'⟩ := E.exists_lt_im hE.tendsto (g⁻¹ • E.lift w).im
  obtain ⟨τ, hin, hτ⟩ :=
    ((hE.inward w hwr).and (eventually_gt_atTop (max 0 (w.re - R')))).exists
  have hτ0 : 0 < τ := (le_max_left _ _).trans_lt hτ
  have hτR : w.re - τ < R' := by linarith [(le_max_right (0 : ℝ) (w.re - R')).trans_lt hτ]
  have hcont : Continuous fun u : ℂ => (g⁻¹ • E.lift u).re :=
    UpperHalfPlane.continuous_re.comp ((continuous_const_smul g⁻¹).comp E.continuous_lift)
  obtain ⟨L, hL⟩ := (isCompact_Icc (a := -τ) (b := c - w.re)).bddBelow_image
    (f := fun x : ℝ => (g⁻¹ • E.lift (w + x)).re) (hcont.comp (by fun_prop)).continuousOn
  obtain ⟨K, hK⟩ := exists_nat_gt (max 0 ((g⁻¹ • E.lift w).re - L))
  have hK0 : (0 : ℝ) < K := (le_max_left _ _).trans_lt hK
  have hKL : (g⁻¹ • E.lift w).re < L + K := by
    linarith [(le_max_right 0 ((g⁻¹ • E.lift w).re - L)).trans_lt hK]
  set d : ℝ := K * (2 * Real.pi)
  have hd : 0 < d := by positivity
  set r : ℝ := c - w.re
  have hr : 0 < r := sub_pos.2 hwc
  set q₁ : ℂ := (r : ℂ) + (d : ℂ) * Complex.I
  set q₂ : ℂ := ((-τ : ℝ) : ℂ) + (d : ℂ) * Complex.I
  set q₃ : ℂ := ((-τ : ℝ) : ℂ)
  have hq₁ : q₁ ≠ 0 := fun e => hr.ne' (by simpa [q₁] using congrArg Complex.re e)
  have hq₂ : q₂ ≠ 0 := fun e => hd.ne' (by simpa [q₂] using congrArg Complex.im e)
  have hre₁ : (w + q₁).re < Real.log E.radius := by simp [q₁, r]; linarith
  have hre₂ : (w + q₂).re < Real.log E.radius := by simp [q₂]; linarith
  obtain ⟨V₁, M₁, hV₁, hM₁⟩ := E.exists_rayEnd hΨ hΦ hF hwr hre₁ hq₁
  obtain ⟨V₂, M₂, hV₂, hM₂⟩ := E.exists_rayEnd hΨ hΦ hF hwr hre₂ hq₂
  obtain ⟨V₃, M₃, hV₃, hM₃⟩ := E.exists_rayEnd hΨ hΦ hF (q := q₃) hwr
    (by simp [q₃]; linarith) (Complex.ofReal_ne_zero.2 (by linarith))
  -- the side `re = c`
  have p₀ := E.ray_mul_pos hΨ hΦ hF (g := g) (i := 0) hwr (q₀ := (r : ℂ)) (q₁ := q₁)
    (fun x hx => by simpa [q₁] using mul_nonneg hx.1 hd.le)
    (fun x _ e => hr.ne' (by
      have := congrArg Complex.re e
      simp [q₁] at this
      linarith))
    (by simp [r]; linarith) hre₁
    (fun x _ M hM => hM.secant_ne_zero_of_im_lt
      ((hB _ (by simp [q₁, r]; ring)).trans_lt (hR w hwR)))
    hV hV₁ hM hM₁
  -- the top
  have htop : ∀ x : ℝ, x ∈ Icc (-τ) r → ∀ M, CarriesFrame M UpperHalfPlane.I Complex.I
      (g⁻¹ • E.lift w) (secantDir (g⁻¹ • E.lift w)
        (g⁻¹ • E.lift (w + ((x : ℂ) + (d : ℂ) * Complex.I)))) → 0 < M 1 0 * M 1 1 := by
    intro x hx M hM
    refine hM.secant_mul_pos_of_re_lt ?_
    have e := congrArg Complex.re (E.coord_lift_add_int hE.turn_eq (K : ℤ) (w + x))
    rw [show w + x + ((K : ℤ) : ℂ) * (2 * Real.pi * Complex.I) =
      w + ((x : ℂ) + (d : ℂ) * Complex.I) by simp only [d]; push_cast; ring] at e
    simp only [UpperHalfPlane.coe_re, Complex.add_re, Int.cast_natCast, Complex.natCast_re] at e
    rw [e]
    linarith [hL ⟨x, hx, rfl⟩]
  have hmem : ∀ x ∈ Icc (0 : ℝ) 1, (1 - x) * r + x * -τ ∈ Icc (-τ) r := fun x hx =>
    ⟨by nlinarith [hx.1, hx.2], by nlinarith [hx.1, hx.2]⟩
  have p₁ := E.ray_mul_pos hΨ hΦ hF (g := g) (i := 1) hwr (q₀ := q₁) (q₁ := q₂)
    (fun x _ => by simp [q₁, q₂]; nlinarith)
    (fun x _ e => hd.ne' (by
      have := congrArg Complex.im e
      simp [q₁, q₂] at this
      linarith))
    hre₁ hre₂
    (fun x hx M hM => by
      refine right_ne_zero_of_mul (htop _ (hmem x hx) M ?_).ne'
      rwa [show ((((1 - x) * r + x * -τ : ℝ)) : ℂ) + (d : ℂ) * Complex.I =
        (1 - x) * q₁ + x * q₂ by simp only [q₁, q₂]; push_cast; ring])
    hV₁ hV₂ hM₁ hM₂
  have hc₁ : 0 < (g⁻¹ * M₁) 1 0 * (g⁻¹ * M₁) 1 1 :=
    htop r ⟨by linarith, le_rfl⟩ _
      (by simpa [q₁] using hM₁.carries.mul (carriesFrame_secantDir g⁻¹ _ _))
  -- the side deep in the puncture
  have p₂ := E.ray_mul_pos hΨ hΦ hF (g := g) (i := 1) hwr (q₀ := q₂) (q₁ := q₃)
    (fun x hx => by simpa [q₂, q₃] using mul_nonneg (sub_nonneg.2 hx.2) hd.le)
    (fun x _ e => hτ0.ne' (by
      have := congrArg Complex.re e
      simp [q₂, q₃] at this
      linarith))
    hre₂ (by simp [q₃]; linarith)
    (fun x _ M hM => hM.secant_ne_zero_of_lt_im (hR' _ (by simp [q₂, q₃]; linarith)))
    hV₂ hV₃ hM₂ hM₃
  have p₃ := hin V₃ M₃ (by simpa [q₃] using hV₃) (by simpa [q₃] using hM₃)
  have ar : Real.pi / 2 + Complex.arg (-Complex.I * (r : ℂ)) = 0 := by
    rw [show -Complex.I * (r : ℂ) = (r : ℂ) * -Complex.I by ring, Complex.arg_real_mul _ hr,
      Complex.arg_neg_I]
    ring
  have a3 : Real.pi / 2 + Complex.arg (-Complex.I * q₃) = Real.pi := by
    rw [show -Complex.I * q₃ = (τ : ℂ) * Complex.I by simp [q₃]; ring,
      Complex.arg_real_mul _ hτ0, Complex.arg_I]
    ring
  rw [ar, add_zero] at p₀
  rw [a3] at p₂
  -- the signs propagate from the last corner
  set s₁ : ℝ := (((chartSign j N v.1 E.coord (Complex.exp w)
    (w.im + (Real.pi / 2 + Complex.arg (-Complex.I * q₁))) : ℤˣ) : ℤ) : ℝ)
  have e2 := pos_of_mul_pos_left p₂ p₃.le
  have e1 := pos_of_mul_pos_left p₁ e2.le
  have e1' : 0 < s₁ * (g⁻¹ * M₁) 1 0 := by
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hc₁ with ⟨a, b⟩ | ⟨a, b⟩
    · exact mul_pos (pos_of_mul_pos_left e1 b.le) a
    · exact mul_pos_of_neg_of_neg (neg_of_mul_pos_left e1 b.le) a
  exact pos_of_mul_pos_left p₀ e1'.le

end EndModel

end Skein.RogerYang.Classical
