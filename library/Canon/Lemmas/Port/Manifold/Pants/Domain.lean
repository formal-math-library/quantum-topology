import Canon.Lemmas.Port.Manifold.Planar.Domain
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv

/-!
# The pair of pants as a planar domain

The set `{z | e⁻¹ ≤ ‖z² - 1‖ ≤ e}` is a band around the lemniscate `‖z² - 1‖ = 1`. It is bounded by
two ovals around `±1` and by one curve around both. Its collars come from the square root: near
the oval around `1` the points are `√(1 + ρ u)`, near the outer curve `q √(1 + q⁻²)`.
-/

open scoped Manifold Topology ContDiff ComplexConjugate
open Function Set Topology Complex

noncomputable section

namespace Port.Manifold.PantsDomain

/-- The principal square root of `1 + w`. -/
def rootOneAdd (w : ℂ) : ℂ :=
  exp (log (1 + w) / 2)

theorem rootOneAdd_ne_zero (w : ℂ) : rootOneAdd w ≠ 0 :=
  exp_ne_zero _

theorem rootOneAdd_sq {w : ℂ} (h : 1 + w ≠ 0) : rootOneAdd w ^ 2 = 1 + w := by
  rw [rootOneAdd, ← exp_nat_mul]
  norm_num
  rw [mul_div_cancel₀ _ (two_ne_zero' ℂ), exp_log h]

theorem re_rootOneAdd_pos {w : ℂ} (h : 1 + w ∈ slitPlane) : 0 < (rootOneAdd w).re := by
  rw [rootOneAdd, exp_re]
  refine mul_pos (Real.exp_pos _) (Real.cos_pos_of_mem_Ioo ?_)
  rw [div_ofNat_im, log_im]
  obtain ⟨hne, -⟩ := mem_slitPlane_iff_arg.1 h
  constructor
  · linarith [neg_pi_lt_arg (1 + w)]
  · linarith [(arg_le_pi (1 + w)).lt_of_ne hne]

theorem rootOneAdd_sq_sub_one {z : ℂ} (h : 0 < z.re) : rootOneAdd (z ^ 2 - 1) = z := by
  have hz : z ^ 2 ∈ slitPlane := by
    rw [mem_slitPlane_iff]
    rcases eq_or_ne z.im 0 with h0 | h0
    · exact Or.inl (by simp [sq, h0, h])
    · exact Or.inr (by simp [sq, two_mul, h.ne', h0, mul_comm z.im z.re])
  have hs : rootOneAdd (z ^ 2 - 1) ^ 2 = z ^ 2 := by
    rw [rootOneAdd_sq (by simpa using slitPlane_ne_zero hz)]
    ring
  refine (sq_eq_sq_iff_eq_or_eq_neg.1 hs).resolve_right fun hneg ↦ ?_
  have h' := re_rootOneAdd_pos (w := z ^ 2 - 1) (by simpa using hz)
  rw [hneg, neg_re] at h'
  linarith

theorem contDiffAt_rootOneAdd {w : ℂ} (h : 1 + w ∈ slitPlane) :
    ContDiffAt ℝ ∞ rootOneAdd w := by
  refine ContDiffAt.restrict_scalars ℝ (𝕜' := ℂ) ?_
  exact contDiff_exp.contDiffAt.comp w
    (((contDiffAt_log h).comp w (contDiffAt_const.add contDiffAt_id)).div_const 2)

theorem norm_smul_circle {r : ℝ} (hr : 0 < r) (u : Circle) : ‖(r : ℂ) * u‖ = r := by
  rw [norm_mul, Circle.norm_coe, mul_one, norm_real, Real.norm_of_nonneg hr.le]

theorem direction_smul_circle {r : ℝ} (hr : 0 < r) (u : Circle) :
    CollaredDisc.direction ((r : ℂ) * u) = u := by
  refine Circle.ext ?_
  rw [CollaredDisc.coe_direction (mul_ne_zero (by exact_mod_cast hr.ne') (Circle.coe_ne_zero u)),
    norm_smul_circle hr, real_smul, ← mul_assoc, ofReal_inv,
    inv_mul_cancel₀ (by exact_mod_cast hr.ne'), one_mul]

theorem norm_mul_coe_direction {z : ℂ} (h : z ≠ 0) :
    (‖z‖ : ℂ) * CollaredDisc.direction z = z := by
  rw [CollaredDisc.coe_direction h, real_smul, ← mul_assoc, ofReal_inv,
    mul_inv_cancel₀ (by exact_mod_cast norm_ne_zero_iff.2 h), one_mul]

/-! ### The collar of the oval around `1` -/

/-- The radius of the collar of an oval, as seen by `z ↦ z² - 1`. -/
def innerRadius (t : ℝ) : ℝ :=
  Real.exp (collarProfile t - 1)

theorem innerRadius_pos (t : ℝ) : 0 < innerRadius t :=
  Real.exp_pos _

theorem innerRadius_lt (t : ℝ) : innerRadius t < Real.exp (-1 / 2) :=
  Real.exp_lt_exp.2 (by linarith [collarProfile_lt_half t])

theorem exp_neg_half_lt_one : Real.exp (-1 / 2) < 1 :=
  Real.exp_lt_one_iff.2 (by norm_num)

theorem mem_slitPlane_inner (p : Circle × ℝ) :
    1 + (innerRadius p.2 : ℂ) * p.1 ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one <| by
    rw [norm_smul_circle (innerRadius_pos _)]
    exact (innerRadius_lt _).trans exp_neg_half_lt_one

/-- The extended collar of the oval around `1`. -/
def rightCollar (p : Circle × ℝ) : ℂ :=
  rootOneAdd ((innerRadius p.2 : ℂ) * p.1)

theorem rightCollar_sq (p : Circle × ℝ) :
    rightCollar p ^ 2 - 1 = (innerRadius p.2 : ℂ) * p.1 := by
  rw [rightCollar, rootOneAdd_sq (slitPlane_ne_zero (mem_slitPlane_inner p))]
  ring

theorem re_rightCollar_pos (p : Circle × ℝ) : 0 < (rightCollar p).re :=
  re_rootOneAdd_pos (mem_slitPlane_inner p)

theorem norm_rightCollar_sq (p : Circle × ℝ) : ‖rightCollar p ^ 2 - 1‖ = innerRadius p.2 := by
  rw [rightCollar_sq, norm_smul_circle (innerRadius_pos _)]

theorem contMDiff_coe_circle : ContMDiff (𝓡 1) 𝓘(ℝ, ℂ) ∞ fun u : Circle ↦ (u : ℂ) := by
  have : Fact (Module.finrank ℝ ℂ = 1 + 1) := finrank_real_complex_fact'
  exact contMDiff_coe_sphere

theorem contMDiff_radius_mul {r : ℝ → ℝ} (hr : ContDiff ℝ ∞ r) :
    ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ fun p : Circle × ℝ ↦ (r p.2 : ℂ) * p.1 :=
  contDiff_mul.contMDiff.comp
    (((ofRealCLM.contDiff.comp hr).contMDiff.comp contMDiff_snd).prodMk_space
      (contMDiff_coe_circle.comp contMDiff_fst))

theorem continuous_norm_sq_sub_one : Continuous fun z : ℂ ↦ ‖z ^ 2 - 1‖ :=
  continuous_norm.comp ((continuous_pow 2).sub continuous_const)

theorem contMDiff_rightCollar : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ rightCollar := fun p ↦
  (contDiffAt_rootOneAdd (mem_slitPlane_inner p)).contMDiffAt.comp p
    (contMDiff_radius_mul ((contDiff_collarProfile.sub contDiff_const).exp) p)

theorem isLocalDiffeomorph_rightCollar :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ rightCollar := fun p ↦
  ⟨{ toFun := rightCollar
     invFun := fun z ↦ (CollaredDisc.direction (z ^ 2 - 1),
       collarProfileInv (1 + Real.log ‖z ^ 2 - 1‖))
     source := univ
     target := {z | 0 < z.re ∧ z ^ 2 - 1 ≠ 0 ∧ ‖z ^ 2 - 1‖ < Real.exp (-1 / 2)}
     map_source' := fun q _ ↦ ⟨re_rightCollar_pos q, norm_pos_iff.1 <| by
       rw [norm_rightCollar_sq]; exact innerRadius_pos _, by
       rw [norm_rightCollar_sq]; exact innerRadius_lt _⟩
     map_target' := fun _ _ ↦ mem_univ _
     left_inv' := fun q _ ↦ by
       refine Prod.ext ?_ ?_
       · dsimp only
         rw [rightCollar_sq, direction_smul_circle (innerRadius_pos _)]
       · dsimp only
         rw [norm_rightCollar_sq, innerRadius, Real.log_exp, add_sub_cancel,
           collarProfileInv_profile]
     right_inv' := fun z ⟨h₁, h₂, h₃⟩ ↦ by
       have hp : 0 < ‖z ^ 2 - 1‖ := norm_pos_iff.2 h₂
       have hlt : 1 + Real.log ‖z ^ 2 - 1‖ < 1 / 2 := by
         linarith [(Real.log_lt_iff_lt_exp hp).2 h₃]
       rw [rightCollar, innerRadius, collarProfile_profileInv hlt, add_sub_cancel_left,
         Real.exp_log hp, norm_mul_coe_direction h₂, rootOneAdd_sq_sub_one h₁]
     open_source := isOpen_univ
     open_target := (isOpen_lt continuous_const continuous_re).inter
       ((isOpen_ne_fun (by fun_prop) continuous_const).inter
         (isOpen_lt continuous_norm_sq_sub_one continuous_const))
     contMDiffOn_toFun := contMDiff_rightCollar.contMDiffOn
     contMDiffOn_invFun := by
       have hw : ContDiff ℝ ∞ fun z : ℂ ↦ z ^ 2 - 1 := by fun_prop
       refine (CollaredDisc.contMDiffOn_direction.comp hw.contMDiff.contMDiffOn
         fun z hz ↦ hz.2.1).prodMk ?_
       refine (contDiffOn_collarProfileInv.comp ?_ fun z hz ↦ ?_).contMDiffOn
       · exact contDiffOn_const.add fun z hz ↦
           (((contDiffAt_norm ℝ hz.2.1).comp z hw.contDiffAt).log
             (norm_ne_zero_iff.2 hz.2.1)).contDiffWithinAt
       · show 1 + Real.log ‖z ^ 2 - 1‖ < 1 / 2
         linarith [(Real.log_lt_iff_lt_exp (norm_pos_iff.2 hz.2.1)).2 hz.2.2] },
    mem_univ p, fun _ _ ↦ rfl⟩

theorem injective_rightCollar : Injective rightCollar := fun p q h ↦ by
  have hn : innerRadius p.2 = innerRadius q.2 := by
    rw [← norm_rightCollar_sq, h, norm_rightCollar_sq]
  have h₂ : p.2 = q.2 :=
    strictMono_collarProfile.injective (by simpa [innerRadius] using Real.exp_injective hn)
  refine Prod.ext ?_ h₂
  rw [← direction_smul_circle (innerRadius_pos p.2) p.1, ← rightCollar_sq, h, rightCollar_sq,
    direction_smul_circle (innerRadius_pos _)]

/-- The extended collar of the oval around `-1`. -/
def leftCollar (p : Circle × ℝ) : ℂ :=
  -rightCollar p

theorem isLocalDiffeomorph_leftCollar :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ leftCollar := fun p ↦
  (isLocalDiffeomorph_rightCollar p).comp _ _
    ((ContinuousLinearEquiv.neg ℝ (M := ℂ)).toDiffeomorph.isLocalDiffeomorph _)

theorem norm_leftCollar_sq (p : Circle × ℝ) : ‖leftCollar p ^ 2 - 1‖ = innerRadius p.2 := by
  rw [leftCollar, neg_sq, norm_rightCollar_sq]

/-! ### The collar of the outer curve -/

/-- The square root of the radius of the collar of the outer curve. -/
def outerRadius (t : ℝ) : ℝ :=
  Real.exp ((1 - collarProfile t) / 2)

theorem outerRadius_pos (t : ℝ) : 0 < outerRadius t :=
  Real.exp_pos _

theorem exp_quarter_lt_outerRadius (t : ℝ) : Real.exp (1 / 4) < outerRadius t :=
  Real.exp_lt_exp.2 (by linarith [collarProfile_lt_half t])

/-- The extended collar of the outer curve. -/
def outerCollar (p : Circle × ℝ) : ℂ :=
  (outerRadius p.2 : ℂ) * p.1 * rootOneAdd (((outerRadius p.2 : ℂ) * p.1) ^ 2)⁻¹

theorem mem_slitPlane_outer (p : Circle × ℝ) :
    1 + (((outerRadius p.2 : ℂ) * p.1) ^ 2)⁻¹ ∈ slitPlane :=
  mem_slitPlane_of_norm_lt_one <| by
    rw [norm_inv, norm_pow, norm_smul_circle (outerRadius_pos _)]
    exact inv_lt_one_of_one_lt₀ (one_lt_pow₀
      ((Real.one_lt_exp_iff.2 (by norm_num)).trans (exp_quarter_lt_outerRadius _)) two_ne_zero)

theorem outerRadius_mul_ne_zero (p : Circle × ℝ) : (outerRadius p.2 : ℂ) * p.1 ≠ 0 :=
  mul_ne_zero (by exact_mod_cast (outerRadius_pos _).ne') (Circle.coe_ne_zero _)

theorem outerCollar_sq (p : Circle × ℝ) :
    outerCollar p ^ 2 - 1 = ((outerRadius p.2 : ℂ) * p.1) ^ 2 := by
  have h := outerRadius_mul_ne_zero p
  rw [outerCollar, mul_pow, rootOneAdd_sq (slitPlane_ne_zero (mem_slitPlane_outer p))]
  rw [mul_add, mul_inv_cancel₀ (pow_ne_zero 2 h), mul_one, add_sub_cancel_right]

theorem norm_outerCollar_sq (p : Circle × ℝ) :
    ‖outerCollar p ^ 2 - 1‖ = Real.exp (1 - collarProfile p.2) := by
  rw [outerCollar_sq, norm_pow, norm_smul_circle (outerRadius_pos _), outerRadius,
    ← Real.exp_nat_mul]
  ring_nf

theorem contMDiff_outerCollar : ContMDiff ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ outerCollar := fun p ↦ by
  have hq := contMDiff_radius_mul (r := outerRadius)
    (((contDiff_const.sub contDiff_collarProfile).div_const 2).exp)
  have hr : ContMDiffAt ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      (fun q : Circle × ℝ ↦ rootOneAdd (((outerRadius q.2 : ℂ) * q.1) ^ 2)⁻¹) p := by
    refine ContMDiffAt.comp p (g := rootOneAdd)
      (contDiffAt_rootOneAdd (mem_slitPlane_outer p)).contMDiffAt ?_
    exact ContMDiffAt.comp p (g := fun w : ℂ ↦ (w ^ 2)⁻¹)
      ((contDiffAt_id.pow 2).inv (pow_ne_zero 2 (outerRadius_mul_ne_zero p))).contMDiffAt (hq p)
  exact contDiff_mul.contMDiff.contMDiffAt.comp p ((hq p).prodMk_space hr)

/-- The point `q` of which `z` is the image `q √(1 + q⁻²)`. -/
def outerBase (z : ℂ) : ℂ :=
  z / rootOneAdd (z ^ 2 - 1)⁻¹

theorem outerBase_outerCollar (p : Circle × ℝ) :
    outerBase (outerCollar p) = (outerRadius p.2 : ℂ) * p.1 := by
  rw [outerBase, outerCollar_sq, outerCollar, mul_div_assoc, div_self (rootOneAdd_ne_zero _),
    mul_one]

theorem outerBase_sq {z : ℂ} (h : 1 < ‖z ^ 2 - 1‖) : outerBase z ^ 2 = z ^ 2 - 1 := by
  have hw : z ^ 2 - 1 ≠ 0 := fun h0 ↦ by norm_num [h0] at h
  have hz : z ≠ 0 := fun h0 ↦ by norm_num [h0] at h
  have hs : 1 + (z ^ 2 - 1)⁻¹ ∈ slitPlane :=
    mem_slitPlane_of_norm_lt_one (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ h)
  rw [outerBase, div_pow, rootOneAdd_sq (slitPlane_ne_zero hs)]
  rw [div_eq_iff (slitPlane_ne_zero hs), mul_add, mul_one, mul_inv_cancel₀ hw, sub_add_cancel]

theorem isLocalDiffeomorph_outerCollar :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ outerCollar := fun p ↦ by
  have hbig {z : ℂ} (hz : Real.exp (1 / 2) < ‖z ^ 2 - 1‖) : 1 < ‖z ^ 2 - 1‖ :=
    (Real.one_lt_exp_iff.2 (by norm_num)).trans hz
  have hbase {z : ℂ} (hz : Real.exp (1 / 2) < ‖z ^ 2 - 1‖) : outerBase z ≠ 0 := fun h0 ↦ by
    have := outerBase_sq (hbig hz)
    rw [h0, zero_pow two_ne_zero] at this
    have hb := hbig hz
    rw [← this] at hb
    norm_num at hb
  have hlt {z : ℂ} (hz : Real.exp (1 / 2) < ‖z ^ 2 - 1‖) :
      1 - 2 * Real.log ‖outerBase z‖ < 1 / 2 := by
    rw [← outerBase_sq (hbig hz), norm_pow] at hz
    have := Real.log_lt_log (Real.exp_pos _) hz
    rw [Real.log_exp, Real.log_pow] at this
    push_cast at this
    linarith
  exact ⟨{ toFun := outerCollar
           invFun := fun z ↦ (CollaredDisc.direction (outerBase z),
             collarProfileInv (1 - 2 * Real.log ‖outerBase z‖))
           source := univ
           target := {z | Real.exp (1 / 2) < ‖z ^ 2 - 1‖}
           map_source' := fun q _ ↦ by
             rw [mem_ofPred_eq, norm_outerCollar_sq]
             exact Real.exp_lt_exp.2 (by linarith [collarProfile_lt_half q.2])
           map_target' := fun _ _ ↦ mem_univ _
           left_inv' := fun q _ ↦ by
             refine Prod.ext ?_ ?_
             · dsimp only
               rw [outerBase_outerCollar, direction_smul_circle (outerRadius_pos _)]
             · dsimp only
               rw [outerBase_outerCollar, norm_smul_circle (outerRadius_pos _), outerRadius,
                 Real.log_exp, mul_div_cancel₀ _ (two_ne_zero' ℝ), sub_sub_cancel,
                 collarProfileInv_profile]
           right_inv' := fun z hz ↦ by
             have hn : 0 < ‖outerBase z‖ := norm_pos_iff.2 (hbase hz)
             rw [outerCollar, outerRadius, collarProfile_profileInv (hlt hz), sub_sub_cancel,
               mul_div_cancel_left₀ _ (two_ne_zero' ℝ), Real.exp_log hn,
               norm_mul_coe_direction (hbase hz), outerBase_sq (hbig hz), outerBase,
               div_mul_cancel₀ _ (rootOneAdd_ne_zero _)]
           open_source := isOpen_univ
           open_target := isOpen_lt continuous_const continuous_norm_sq_sub_one
           contMDiffOn_toFun := contMDiff_outerCollar.contMDiffOn
           contMDiffOn_invFun := by
             have hw : ContDiff ℝ ∞ fun z : ℂ ↦ z ^ 2 - 1 := by fun_prop
             have hb : ContDiffOn ℝ ∞ outerBase {z | Real.exp (1 / 2) < ‖z ^ 2 - 1‖} :=
               fun z hz ↦ by
                 have h0 : z ^ 2 - 1 ≠ 0 := norm_pos_iff.1 (zero_lt_one.trans (hbig hz))
                 have hr : ContDiffAt ℝ ∞ (fun y : ℂ ↦ rootOneAdd (y ^ 2 - 1)⁻¹) z :=
                   (contDiffAt_rootOneAdd (mem_slitPlane_of_norm_lt_one
                     (by rw [norm_inv]; exact inv_lt_one_of_one_lt₀ (hbig hz)))).comp z
                       (hw.contDiffAt.inv h0)
                 rw [show outerBase = fun y ↦ y * (rootOneAdd (y ^ 2 - 1)⁻¹)⁻¹ from
                   funext fun y ↦ div_eq_mul_inv _ _]
                 exact (contDiffAt_id.mul (hr.inv (rootOneAdd_ne_zero _))).contDiffWithinAt
             refine (CollaredDisc.contMDiffOn_direction.comp hb.contMDiffOn
               fun z hz ↦ hbase hz).prodMk ?_
             refine (contDiffOn_collarProfileInv.comp ?_ fun z hz ↦ hlt hz).contMDiffOn
             exact contDiffOn_const.sub (contDiffOn_const.mul fun z hz ↦
               (((contDiffAt_norm ℝ (hbase hz)).comp_contDiffWithinAt z (hb z hz)).log
                 (norm_ne_zero_iff.2 (hbase hz)))) },
    mem_univ p, fun _ _ ↦ rfl⟩

theorem injective_outerCollar : Injective outerCollar := fun p q h ↦ by
  have hb : (outerRadius p.2 : ℂ) * p.1 = (outerRadius q.2 : ℂ) * q.1 := by
    rw [← outerBase_outerCollar, h, outerBase_outerCollar]
  have hn : outerRadius p.2 = outerRadius q.2 := by
    rw [← norm_smul_circle (outerRadius_pos p.2) p.1, hb, norm_smul_circle (outerRadius_pos _)]
  have h₂ : p.2 = q.2 :=
    strictMono_collarProfile.injective (by
      have := Real.exp_injective hn
      linarith)
  refine Prod.ext ?_ h₂
  rw [← direction_smul_circle (outerRadius_pos p.2) p.1, hb,
    direction_smul_circle (outerRadius_pos _)]

/-! ### The domain -/

/-- The band `e⁻¹ ≤ ‖z² - 1‖ ≤ e`. -/
def band : Set ℂ :=
  {z | Real.exp (-1) ≤ ‖z ^ 2 - 1‖ ∧ ‖z ^ 2 - 1‖ ≤ Real.exp 1}

/-- The three extended collars, those of the ovals around `1` and `-1` first. -/
def collars (p : ((Circle ⊕ Circle) ⊕ Circle) × ℝ) : ℂ :=
  Sum.elim (Sum.elim (fun u ↦ rightCollar (u, p.2)) fun u ↦ leftCollar (u, p.2))
    (fun u ↦ outerCollar (u, p.2)) p.1

theorem injective_collars : Injective collars := by
  have hsmall : ∀ p : Circle × ℝ, ‖rightCollar p ^ 2 - 1‖ < 1 := fun p ↦ by
    rw [norm_rightCollar_sq]
    exact (innerRadius_lt _).trans exp_neg_half_lt_one
  have hbig : ∀ p : Circle × ℝ, 1 < ‖outerCollar p ^ 2 - 1‖ := fun p ↦ by
    rw [norm_outerCollar_sq, Real.one_lt_exp_iff]
    linarith [collarProfile_lt_half p.2]
  have hne : ∀ p q : Circle × ℝ, rightCollar p ≠ leftCollar q := fun p q h ↦ by
    have h' := congrArg re h
    rw [leftCollar, neg_re] at h'
    linarith [re_rightCollar_pos p, re_rightCollar_pos q]
  have hne' : ∀ p q : Circle × ℝ, outerCollar p ≠ rightCollar q ∧ outerCollar p ≠ leftCollar q :=
    fun p q ↦ ⟨fun h ↦ ((hbig p).trans_le (h ▸ (hsmall q).le)).false,
      fun h ↦ ((hbig p).trans_le (by rw [h, leftCollar, neg_sq]; exact (hsmall q).le)).false⟩
  rintro ⟨(u | u) | u, s⟩ ⟨(v | v) | v, t⟩ h <;> simp only [collars, Sum.elim_inl,
    Sum.elim_inr] at h
  · cases injective_rightCollar h; rfl
  · exact (hne _ _ h).elim
  · exact ((hne' _ _).1 h.symm).elim
  · exact (hne _ _ h.symm).elim
  · cases injective_rightCollar (neg_injective h); rfl
  · exact ((hne' _ _).2 h.symm).elim
  · exact ((hne' _ _).1 h).elim
  · exact ((hne' _ _).2 h).elim
  · cases injective_outerCollar h; rfl

theorem isLocalDiffeomorph_fold {X : Type} [TopologicalSpace X]
    [ChartedSpace ℂ X] (x : X ⊕ X) :
    IsLocalDiffeomorphAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) ∞ (Sum.elim id id : X ⊕ X → X) x := by
  rcases x with x | x
  · exact (isLocalDiffeomorph_inl x).of_comp_localInverse ((Diffeomorph.refl _ X ∞).isLocalDiffeomorph x)
  · exact (isLocalDiffeomorph_inr x).of_comp_localInverse ((Diffeomorph.refl _ X ∞).isLocalDiffeomorph x)

theorem isLocalDiffeomorph_elim {A B : Type} [TopologicalSpace A]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) A] [IsManifold (𝓡 1) ∞ A] [TopologicalSpace B]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) B] [IsManifold (𝓡 1) ∞ B] {f : A × ℝ → ℂ}
    {g : B × ℝ → ℂ} (hf : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ f)
    (hg : IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ g) :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞
      fun p : (A ⊕ B) × ℝ ↦ Sum.elim (fun a ↦ f (a, p.2)) (fun b ↦ g (b, p.2)) p.1 := fun p ↦ by
  refine ((isLocalDiffeomorph_sumProdMap hf hg p).comp _ _
    (isLocalDiffeomorph_fold _)).congr_of_eventuallyEq (.of_forall fun q ↦ ?_)
  rcases q with ⟨a | b, t⟩ <;> rfl

theorem isLocalDiffeomorph_collars :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ collars :=
  isLocalDiffeomorph_elim
    (isLocalDiffeomorph_elim isLocalDiffeomorph_rightCollar isLocalDiffeomorph_leftCollar)
    isLocalDiffeomorph_outerCollar

theorem innerRadius_mem_iff (t : ℝ) :
    Real.exp (-1) ≤ innerRadius t ∧ innerRadius t ≤ Real.exp 1 ↔ 0 ≤ t := by
  rw [innerRadius, Real.exp_le_exp, Real.exp_le_exp]
  refine ⟨fun h ↦ strictMono_collarProfile.le_iff_le.1 (by rw [collarProfile_zero]; linarith),
    fun h ↦ ⟨?_, by linarith [collarProfile_lt_half t]⟩⟩
  linarith [collarProfile_nonneg h]

theorem collars_mem_band_iff (p : ((Circle ⊕ Circle) ⊕ Circle) × ℝ) :
    collars p ∈ band ↔ 0 ≤ p.2 := by
  rcases p with ⟨(u | u) | u, t⟩ <;> simp only [collars, Sum.elim_inl, Sum.elim_inr, band,
    mem_ofPred_eq]
  · rw [norm_rightCollar_sq]; exact innerRadius_mem_iff t
  · rw [norm_leftCollar_sq]; exact innerRadius_mem_iff t
  · rw [norm_outerCollar_sq, Real.exp_le_exp, Real.exp_le_exp]
    refine ⟨fun h ↦ strictMono_collarProfile.le_iff_le.1 (by rw [collarProfile_zero]; linarith),
      fun h ↦ ⟨by linarith [collarProfile_lt_half t], by linarith [collarProfile_nonneg h]⟩⟩

theorem exists_rightCollar_eq {z : ℂ} (hz : ‖z ^ 2 - 1‖ = Real.exp (-1)) (hre : 0 < z.re) :
    ∃ u, rightCollar (u, 0) = z := by
  refine ⟨CollaredDisc.direction (z ^ 2 - 1), ?_⟩
  rw [rightCollar, innerRadius, collarProfile_zero, zero_sub, ← hz,
    norm_mul_coe_direction (norm_pos_iff.1 (hz ▸ Real.exp_pos _)), rootOneAdd_sq_sub_one hre]

theorem exists_outerCollar_eq {z : ℂ} (hz : ‖z ^ 2 - 1‖ = Real.exp 1) :
    ∃ u, outerCollar (u, 0) = z := by
  have h1 : 1 < ‖z ^ 2 - 1‖ := hz ▸ Real.one_lt_exp_iff.2 one_pos
  have hb := outerBase_sq h1
  have hne : outerBase z ≠ 0 := fun h0 ↦ by
    rw [h0, zero_pow two_ne_zero] at hb
    norm_num [← hb] at h1
  have hn : ‖outerBase z‖ = outerRadius 0 := by
    rw [← hb, norm_pow] at hz
    rw [outerRadius, collarProfile_zero, sub_zero, ← Real.exp_log (norm_pos_iff.2 hne)]
    have := congrArg Real.log hz
    rw [Real.log_pow, Real.log_exp] at this
    congr 1
    push_cast at this
    linarith
  refine ⟨CollaredDisc.direction (outerBase z), ?_⟩
  rw [outerCollar, ← hn, norm_mul_coe_direction hne, hb, outerBase,
    div_mul_cancel₀ _ (rootOneAdd_ne_zero _)]

theorem collars_image_zero :
    collars '' {p | p.2 = 0} =
      {z | ‖z ^ 2 - 1‖ = Real.exp (-1) ∨ ‖z ^ 2 - 1‖ = Real.exp 1} := by
  ext z
  constructor
  · rintro ⟨⟨(u | u) | u, t⟩, rfl : t = 0, rfl⟩
    · left; show ‖rightCollar (u, 0) ^ 2 - 1‖ = _
      rw [norm_rightCollar_sq, innerRadius, collarProfile_zero, zero_sub]
    · left; show ‖leftCollar (u, 0) ^ 2 - 1‖ = _
      rw [norm_leftCollar_sq, innerRadius, collarProfile_zero, zero_sub]
    · right; show ‖outerCollar (u, 0) ^ 2 - 1‖ = _
      rw [norm_outerCollar_sq, collarProfile_zero, sub_zero]
  · rintro (hz | hz)
    · rcases lt_trichotomy z.re 0 with h | h | h
      · obtain ⟨u, hu⟩ := exists_rightCollar_eq (z := -z) (by rwa [neg_sq]) (by simpa using h)
        exact ⟨(.inl (.inr u), 0), rfl, by simp [collars, leftCollar, hu]⟩
      · have hre : (z ^ 2 - 1).re = -z.im ^ 2 - 1 := by simp [sq, h]
        have := (abs_le.1 ((z ^ 2 - 1).abs_re_le_norm)).1
        rw [hre, hz] at this
        have := Real.exp_lt_one_iff.2 (show (-1 : ℝ) < 0 by norm_num)
        nlinarith [sq_nonneg z.im]
      · obtain ⟨u, hu⟩ := exists_rightCollar_eq hz h
        exact ⟨(.inl (.inl u), 0), rfl, hu⟩
    · obtain ⟨u, hu⟩ := exists_outerCollar_eq hz
      exact ⟨(.inr u, 0), rfl, hu⟩

theorem band_diff : band \ collars '' {p | p.2 = 0} =
    {z | Real.exp (-1) < ‖z ^ 2 - 1‖ ∧ ‖z ^ 2 - 1‖ < Real.exp 1} := by
  rw [collars_image_zero]
  ext z
  simp only [band, mem_sdiff, mem_ofPred_eq, not_or]
  exact ⟨fun ⟨⟨h₁, h₂⟩, h₃, h₄⟩ ↦ ⟨h₁.lt_of_ne (Ne.symm h₃), h₂.lt_of_ne h₄⟩,
    fun ⟨h₁, h₂⟩ ↦ ⟨⟨h₁.le, h₂.le⟩, h₁.ne', h₂.ne⟩⟩

theorem isCompact_band : IsCompact band := by
  refine (isCompact_closedBall (0 : ℂ) 3).of_isClosed_subset
    ((isClosed_le continuous_const continuous_norm_sq_sub_one).inter
      (isClosed_le continuous_norm_sq_sub_one continuous_const))
    fun z hz ↦ mem_closedBall_zero_iff.2 ?_
  have h := norm_sub_norm_le (z ^ 2) 1
  rw [norm_pow, norm_one] at h
  nlinarith [hz.2, Real.exp_one_lt_d9, norm_nonneg z]

/-- The band as a planar domain with three collars. -/
def domain : PlanarDomain ((Circle ⊕ Circle) ⊕ Circle) :=
  ⟨(band, collars), isCompact_band, injective_collars, isLocalDiffeomorph_collars,
    collars_mem_band_iff, band_diff ▸
      (isOpen_lt continuous_const continuous_norm_sq_sub_one).inter
        (isOpen_lt continuous_norm_sq_sub_one continuous_const)⟩

/-- The band is connected: moving away from the real axis leads from each point to the outer
curve. -/
theorem isConnected_band : IsConnected band := by
  have hcirc : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
  set O := range fun u ↦ outerCollar (u, 0)
  have hOsub : O ⊆ band := by
    rintro _ ⟨u, rfl⟩
    exact (collars_mem_band_iff (.inr u, 0)).2 le_rfl
  have hO : IsPreconnected O :=
    isPreconnected_range (contMDiff_outerCollar.continuous.comp
      (continuous_id.prodMk continuous_const))
  set z₀ := outerCollar (1, 0)
  refine ⟨⟨z₀, hOsub ⟨1, rfl⟩⟩, isPreconnected_of_forall z₀ fun z hz ↦ ?_⟩
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |z.im| = z.im := by
    rcases le_total 0 z.im with h | h
    · exact ⟨1, by norm_num, by rw [one_mul, abs_of_nonneg h]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  set γ : ℝ → ℂ := fun s ↦ (z.re : ℂ) + (σ * s : ℝ) * I
  set φ : ℝ → ℝ := fun s ↦ ‖γ s ^ 2 - 1‖ ^ 2
  have hφ : ∀ s, φ s = (z.re ^ 2 + s ^ 2) ^ 2 + 2 * s ^ 2 + 1 - 2 * z.re ^ 2 := fun s ↦ by
    have h2 : σ * s * (σ * s) = s * s := by linear_combination (s * s) * hσ
    show ‖γ s ^ 2 - 1‖ ^ 2 = _
    rw [← normSq_eq_norm_sq, normSq_apply]
    simp only [γ, sq, sub_re, sub_im, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
      I_im, one_re, one_im]
    rw [← h2]
    ring
  have hγz : γ |z.im| = z := by
    show (z.re : ℂ) + ((σ * |z.im| : ℝ) : ℂ) * I = z
    rw [hσz, re_add_im]
  have hγc : Continuous γ := by fun_prop
  have hE : Real.exp 1 < 3 := Real.exp_one_lt_three
  obtain ⟨b, ⟨hb₁, -⟩, hb⟩ : Real.exp 1 ^ 2 ∈ φ '' Icc |z.im| (|z.im| + 3) := by
    refine intermediate_value_Icc (by linarith) (by fun_prop) ⟨?_, ?_⟩
    · show ‖γ |z.im| ^ 2 - 1‖ ^ 2 ≤ _
      rw [hγz]
      exact pow_le_pow_left₀ (norm_nonneg _) hz.2 2
    · rw [hφ]
      nlinarith [sq_nonneg (z.re ^ 2 + (|z.im| + 3) ^ 2 - 4), abs_nonneg z.im, Real.exp_pos 1]
  refine ⟨γ '' Icc |z.im| b ∪ O, union_subset ?_ hOsub, Or.inr ⟨1, rfl⟩,
    Or.inl ⟨|z.im|, left_mem_Icc.2 hb₁, hγz⟩, ?_⟩
  · rintro _ ⟨s, ⟨hs₁, hs₂⟩, rfl⟩
    have hmono : ∀ s t : ℝ, 0 ≤ s → s ≤ t → φ s ≤ φ t := fun s t hs hst ↦ by
      have h := pow_le_pow_left₀ hs hst 2
      rw [hφ, hφ]
      nlinarith [sq_nonneg z.re, sq_nonneg s, sq_nonneg t]
    have h0 := abs_nonneg z.im
    constructor
    · refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
      refine le_trans ?_ (hmono _ s h0 hs₁)
      show _ ≤ ‖γ |z.im| ^ 2 - 1‖ ^ 2
      rw [hγz]
      exact pow_le_pow_left₀ (Real.exp_pos _).le hz.1 2
    · exact le_of_pow_le_pow_left₀ two_ne_zero (Real.exp_pos _).le
        ((hmono s b (h0.trans hs₁) hs₂).trans_eq hb)
  · obtain ⟨u, hu⟩ := exists_outerCollar_eq (z := γ b)
      (pow_left_inj₀ (norm_nonneg _) (Real.exp_pos 1).le two_ne_zero |>.1 hb)
    exact IsPreconnected.union (γ b) ⟨b, right_mem_Icc.2 hb₁, rfl⟩ ⟨u, hu⟩
      (isPreconnected_Icc.image γ hγc.continuousOn) hO

end Port.Manifold.PantsDomain
