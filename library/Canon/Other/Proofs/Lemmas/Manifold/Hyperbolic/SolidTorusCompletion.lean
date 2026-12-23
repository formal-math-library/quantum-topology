import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.BentCusp
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Quotient

/-!
# Completion of the bent cusp by the open solid torus

With `c = 2 π` the meridian of the bent cusp has complex length `2 π i`, and the completion is the
open solid torus `S¹ × ℂ`, the quotient of hyperbolic space by a translation along an axis.
-/

noncomputable section

namespace Canon.LatticeCusp

open Canon UpperHalfSpace3 Topology
open scoped ComplexConjugate MatrixGroups unitInterval

/-- The parameter whose completion fills the meridian. -/
def fillParam : ℂ := ((2 * Real.pi : ℝ) : ℂ)

lemma fillParam_ne_zero : fillParam ≠ 0 := Complex.ofReal_ne_zero.2 Real.two_pi_pos.ne'

/-- The translations along the axis by multiples of `2 π`. -/
def axisHom : Multiplicative ℤ →* (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) :=
  MonoidHom.mk' (fun n => bendIso fillParam (n.toAdd : ℂ)) fun a b => by
    rw [← bendIso_add]; push_cast [toAdd_mul]; rfl

/-- The group of these translations. -/
def axisGroup : Subgroup (UpperHalfSpace3 ≃ᵢ UpperHalfSpace3) := axisHom.range

lemma bendBase_fillParam (z : ℂ) :
    bendBase fillParam z + fillParam⁻¹ = Complex.exp (fillParam * z) / fillParam := by
  rw [eq_div_iff fillParam_ne_zero, add_mul, inv_mul_cancel₀ fillParam_ne_zero, mul_comm,
    mul_bendBase, sub_add_cancel]

/-- Coordinates about the axis: logarithmic distance from its finite end, and the ratio of
horizontal to vertical displacement. -/
def axisChart : UpperHalfSpace3 ≃ₜ ℝ × ℂ where
  toFun p := (Real.log (Complex.normSq (p.base + fillParam⁻¹) + p.height ^ 2) / 2,
    (p.base + fillParam⁻¹) / (p.height : ℂ))
  invFun x := ⟨x.2 * ((Real.exp x.1 / √(1 + Complex.normSq x.2) : ℝ) : ℂ) - fillParam⁻¹,
    Real.exp x.1 / √(1 + Complex.normSq x.2),
    div_pos (Real.exp_pos _) (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos
      (Complex.normSq_nonneg _)))⟩
  left_inv p := by
    have hh := p.height_pos
    have hn := Complex.normSq_nonneg (p.base + fillParam⁻¹)
    have hN : 0 < Complex.normSq (p.base + fillParam⁻¹) + p.height ^ 2 := by positivity
    have key : Real.exp (Real.log (Complex.normSq (p.base + fillParam⁻¹) + p.height ^ 2) / 2) /
        √(1 + Complex.normSq ((p.base + fillParam⁻¹) / (p.height : ℂ))) = p.height := by
      rw [Complex.normSq_div, Complex.normSq_ofReal, Real.exp_half, Real.exp_log hN,
        ← Real.sqrt_div hN.le, Real.sqrt_eq_iff_eq_sq (by positivity) hh.le,
        div_eq_iff (ne_of_gt (by positivity))]
      field_simp
      ring
    have hc : (p.height : ℂ) ≠ 0 := by exact_mod_cast hh.ne'
    ext1
    · simp only [key]
      field_simp
      ring
    · exact key
  right_inv x := by
    have hn := Complex.normSq_nonneg x.2
    have hs : 0 < √(1 + Complex.normSq x.2) := Real.sqrt_pos.2 (by linarith)
    have hsq := Real.sq_sqrt (show 0 ≤ 1 + Complex.normSq x.2 by linarith)
    have hc : ((Real.exp x.1 / √(1 + Complex.normSq x.2) : ℝ) : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.2 (div_pos (Real.exp_pos _) hs).ne'
    refine Prod.ext ?_ (by simp only [sub_add_cancel]; exact mul_div_cancel_right₀ _ hc)
    have hN : Complex.normSq (x.2 * ((Real.exp x.1 / √(1 + Complex.normSq x.2) : ℝ) : ℂ)) +
        (Real.exp x.1 / √(1 + Complex.normSq x.2)) ^ 2 = Real.exp x.1 ^ 2 := by
      rw [Complex.normSq_mul, Complex.normSq_ofReal]
      field_simp
      rw [hsq]
      ring
    simp only [sub_add_cancel, hN]
    rw [← Real.exp_nat_mul, Real.log_exp]
    push_cast
    ring
  continuous_toFun := by
    have hb := continuous_base
    have ht := continuous_height
    have h0 : ∀ p : UpperHalfSpace3, Complex.normSq (p.base + fillParam⁻¹) + p.height ^ 2 ≠ 0 :=
      fun p => (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _)
        (pow_pos p.height_pos 2)).ne'
    have h1 : ∀ p : UpperHalfSpace3, (p.height : ℂ) ≠ 0 := fun p =>
      Complex.ofReal_ne_zero.2 p.height_pos.ne'
    fun_prop (disch := assumption)
  continuous_invFun := by
    have h0 : ∀ x : ℝ × ℂ, √(1 + Complex.normSq x.2) ≠ 0 := fun x =>
      (Real.sqrt_pos.2 (add_pos_of_pos_of_nonneg one_pos (Complex.normSq_nonneg _))).ne'
    refine continuous_of_coordinates ?_ ?_ <;> simp only <;> fun_prop (disch := assumption)

lemma axisChart_bendIso (n : ℤ) (p : UpperHalfSpace3) :
    axisChart (bendIso fillParam n p) =
      ((axisChart p).1 + 2 * Real.pi * n, (axisChart p).2) := by
  obtain ⟨hb, hh⟩ := bendIso_apply fillParam n p
  have he : Complex.exp (fillParam * n) = (Real.exp (2 * Real.pi * n) : ℂ) := by
    rw [fillParam, Complex.ofReal_exp]; push_cast; ring_nf
  have hre : (fillParam * n).re = 2 * Real.pi * n := by simp [fillParam]
  have hb' : (bendIso fillParam n p).base + fillParam⁻¹ =
      (Real.exp (2 * Real.pi * n) : ℂ) * (p.base + fillParam⁻¹) := by
    rw [hb, add_assoc, bendBase_fillParam, mul_add, div_eq_mul_inv, he]
  have hp := p.height_pos
  have hE := Real.exp_pos (2 * Real.pi * n)
  have hN : Complex.normSq (p.base + fillParam⁻¹) + p.height ^ 2 ≠ 0 :=
    (add_pos_of_nonneg_of_pos (Complex.normSq_nonneg _) (pow_pos hp 2)).ne'
  refine Prod.ext ?_ ?_ <;> simp only [axisChart, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk]
  · rw [hb', hh, hre, Complex.normSq_mul, Complex.normSq_ofReal, mul_pow, ← sq, ← mul_add,
      Real.log_mul (by positivity) hN, Real.log_pow, Real.log_exp]
    push_cast
    ring
  · rw [hb', hh, hre]
    push_cast
    rw [mul_div_mul_left]
    exact Complex.exp_ne_zero _

/-- The covering of the open solid torus. -/
def fillProject (p : UpperHalfSpace3) : Circle × ℂ :=
  (Circle.exp (axisChart p).1, (axisChart p).2)

lemma fillProject_eq_iff (p q : UpperHalfSpace3) :
    fillProject p = fillProject q ↔ ∃ γ : axisGroup, γ • q = p := by
  constructor
  · intro h
    obtain ⟨n, hn⟩ := Circle.exp_eq_exp.1 (congrArg Prod.fst h)
    refine ⟨⟨_, Multiplicative.ofAdd n, rfl⟩, axisChart.injective ?_⟩
    refine (axisChart_bendIso n q).trans (Prod.ext ?_ (congrArg Prod.snd h).symm)
    simp only [hn]; ring
  · rintro ⟨⟨γ, n, rfl⟩, rfl⟩
    show fillProject (bendIso fillParam (n.toAdd : ℂ) q) = _
    rw [fillProject, axisChart_bendIso]
    refine Prod.ext (Circle.exp_eq_exp.2 ⟨n.toAdd, ?_⟩) rfl
    ring

lemma continuous_fillProject : Continuous fillProject := by
  have := axisChart.continuous
  exact ((Circle.exp.continuous.comp continuous_fst).prodMk continuous_snd).comp this

/-- The open solid torus is the quotient by the translations along the axis. -/
def fillStructure : Circle × ℂ ≃ₜ MulAction.orbitRel.Quotient axisGroup UpperHalfSpace3 :=
  let f : MulAction.orbitRel.Quotient axisGroup UpperHalfSpace3 → Circle × ℂ :=
    Quotient.lift fillProject fun p q (h : p ∈ MulAction.orbit axisGroup q) =>
      (fillProject_eq_iff p q).2 h
  have hb : Function.Bijective f :=
    ⟨fun a b => Quotient.inductionOn₂ a b fun p q h =>
      Quotient.sound ((fillProject_eq_iff p q).1 h),
      fun x => by
        obtain ⟨t, ht⟩ := Circle.exp_surjective x.1
        exact ⟨Quotient.mk _ (axisChart.symm (t, x.2)), Prod.ext
          (by show Circle.exp _ = _; rw [axisChart.apply_symm_apply]; exact ht)
          (by show (axisChart _).2 = _; rw [axisChart.apply_symm_apply])⟩⟩
  (Equiv.toHomeomorphOfContinuousOpen (Equiv.ofBijective f hb)
    (continuous_fillProject.quotient_lift _) fun V hV => by
      have hopen : IsOpenMap fillProject :=
        (Circle.isCoveringMap_exp.isLocalHomeomorph.isOpenMap.prodMap IsOpenMap.id).comp
          axisChart.isOpenMap
      convert hopen _ (hV.preimage continuous_quotient_mk') using 1
      ext x
      constructor
      · rintro ⟨a, ha, rfl⟩
        obtain ⟨p, rfl⟩ := Quotient.mk_surjective a
        exact ⟨p, ha, rfl⟩
      · rintro ⟨p, hp, rfl⟩
        exact ⟨Quotient.mk _ p, hp, rfl⟩).symm

lemma fillStructure_symm_mk (p : UpperHalfSpace3) :
    fillStructure.symm (Quotient.mk (MulAction.orbitRel axisGroup UpperHalfSpace3) p) =
      fillProject p := rfl

/-- The translations along the axis form a uniformizing group of the open solid torus. -/
theorem isUniformizingGroup_axisGroup : IsUniformizingGroup axisGroup (Circle × ℂ) where
  properlyDiscontinuous := by
    refine ⟨fun {K L} hK hL => ?_⟩
    have hpi := Real.two_pi_pos
    obtain ⟨A, hA⟩ := (hK.union hL).exists_bound_of_continuousOn
      (continuous_fst.comp axisChart.continuous).continuousOn
    obtain ⟨N, hN⟩ : ∃ N : ℤ, A / Real.pi ≤ N := ⟨⌈A / Real.pi⌉, Int.le_ceil _⟩
    refine ((Set.finite_Icc (-N) N).image
      (fun n => (⟨_, Multiplicative.ofAdd n, rfl⟩ : axisGroup))).subset ?_
    rintro ⟨γ, n, rfl⟩ hne
    simp only [Set.mem_ofPred_eq, ← Set.nonempty_iff_ne_empty] at hne
    obtain ⟨x, ⟨p, hp, rfl⟩, hx⟩ := hne
    refine ⟨n.toAdd, ?_, rfl⟩
    have h1 := hA p (Or.inl hp)
    have h2 := hA _ (Or.inr hx)
    change ‖(axisChart (bendIso fillParam (n.toAdd : ℂ) p)).1‖ ≤ A at h2
    simp only [Function.comp_apply, Real.norm_eq_abs] at h1
    rw [axisChart_bendIso, Real.norm_eq_abs, abs_le] at h2
    rw [abs_le] at h1
    rw [div_le_iff₀ Real.pi_pos] at hN
    constructor
    · have : (-(N : ℝ)) ≤ n.toAdd := by nlinarith
      exact_mod_cast this
    · have : (n.toAdd : ℝ) ≤ N := by nlinarith
      exact_mod_cast this
  eq_one_of_smul_eq := by
    rintro ⟨γ, n, rfl⟩ p h
    change bendIso fillParam (n.toAdd : ℂ) p = p at h
    have h1 := congrArg (fun q => (axisChart q).1) h
    simp only [axisChart_bendIso] at h1
    have hn : (n.toAdd : ℝ) = 0 := by nlinarith [Real.two_pi_pos]
    have hn' : n = 1 := toAdd_eq_zero.1 (by exact_mod_cast hn)
    subst hn'
    exact Subtype.ext (map_one axisHom)
  nonempty_homeomorph := ⟨fillStructure⟩

lemma manifoldInterior_solidTorus : manifoldInterior 3 (Circle × ℂ) = Set.univ :=
  isUniformizingGroup_axisGroup.manifoldInterior_eq_univ

/-- The open solid torus as its own interior. -/
def interiorHomeomorph : manifoldInterior 3 (Circle × ℂ) ≃ₜ Circle × ℂ :=
  (Homeomorph.setCongr manifoldInterior_solidTorus).trans (Homeomorph.Set.univ _)

/-- The height over the cusp that corresponds to a level of `CuspModel`. -/
def level (s : ℝ) : ℝ := 1 / s - 1

lemma level_pos (x : inner) : 0 < level x.1.2 := by
  have := x.1.2.2.2
  have hx : 0 < (x.1.2 : ℝ) := x.2
  rw [level, sub_pos, lt_div_iff₀ hx]
  linarith

/-- The bent cusp inside its completion. -/
def completionMap (x : inner) : Circle × ℂ :=
  (x.1.1.1 * Circle.exp (Real.log (1 / (2 * Real.pi) ^ 2 + level x.1.2 ^ 2) / 2),
    (x.1.1.2 : ℂ) / ((2 * Real.pi * level x.1.2 : ℝ) : ℂ))

lemma completionMap_project (p : UpperHalfSpace3) :
    completionMap (project p) = fillProject (bend fillParam p) := by
  have hpi := Real.two_pi_pos
  have hp := p.height_pos
  have hl : level (1 / (1 + p.height)) = p.height := by rw [level, one_div_one_div]; ring
  have hre : (fillParam * p.base).re = 2 * Real.pi * p.base.re := by simp [fillParam]
  have he : Complex.exp (fillParam * p.base) =
      (Real.exp (2 * Real.pi * p.base.re) : ℂ) * (Circle.exp (2 * Real.pi * p.base.im) : ℂ) := by
    rw [Circle.coe_exp, Complex.ofReal_exp, ← Complex.exp_add]
    congr 1
    apply Complex.ext <;> simp [fillParam]
  have hE := Real.exp_pos (2 * Real.pi * p.base.re)
  have hN : (0 : ℝ) < 1 / (2 * Real.pi) ^ 2 + p.height ^ 2 := by positivity
  refine Prod.ext ?_ ?_ <;>
    simp only [completionMap, project, fillProject, axisChart, bend, Homeomorph.homeomorph_mk_coe,
      Equiv.coe_fn_mk, hl, hre, bendBase_fillParam, he]
  · rw [← Circle.exp_add]
    congr 1
    rw [Complex.normSq_div, Complex.normSq_mul, Complex.normSq_ofReal, Complex.normSq_eq_norm_sq
      (Circle.exp _ : ℂ), Circle.norm_coe, mul_pow]
    rw [show Complex.normSq fillParam = (2 * Real.pi) ^ 2 by
      rw [fillParam, Complex.normSq_ofReal, sq]]
    rw [show Real.exp (2 * Real.pi * p.base.re) * Real.exp (2 * Real.pi * p.base.re) * 1 ^ 2 /
        (2 * Real.pi) ^ 2 + (Real.exp (2 * Real.pi * p.base.re) * p.height) ^ 2 =
      Real.exp (2 * Real.pi * p.base.re) ^ 2 * (1 / (2 * Real.pi) ^ 2 + p.height ^ 2) by ring,
      Real.log_mul (by positivity) hN.ne', Real.log_pow, Real.log_exp]
    push_cast
    ring
  · have h1 : (Real.exp (2 * Real.pi * p.base.re) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hE.ne'
    have h2 : (p.height : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hp.ne'
    have h3 := fillParam_ne_zero
    rw [show fillParam = ((2 * Real.pi : ℝ) : ℂ) from rfl] at h3 ⊢
    push_cast at h1 h3 ⊢
    field_simp

/-- The completion map identifies the interior of the cusp with the complement of the core. -/
def completionHomeomorph : inner ≃ₜ {y : Circle × ℂ // y.2 ≠ 0} where
  toFun x := ⟨completionMap x, div_ne_zero (Circle.coe_ne_zero _)
    (Complex.ofReal_ne_zero.2 (mul_pos Real.two_pi_pos (level_pos x)).ne')⟩
  invFun y :=
    ⟨((y.1.1 * (Circle.exp (Real.log (1 / (2 * Real.pi) ^ 2 +
          (1 / (2 * Real.pi * ‖y.1.2‖)) ^ 2) / 2))⁻¹,
        ⟨y.1.2 / (‖y.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
          rw [norm_div, Complex.norm_real, norm_norm, div_self (norm_ne_zero_iff.2 y.2)])⟩),
      ⟨1 / (1 + 1 / (2 * Real.pi * ‖y.1.2‖)), by
        have := norm_pos_iff.2 y.2; positivity, by
        have := norm_pos_iff.2 y.2
        rw [div_lt_one (by positivity)]
        linarith [show 0 < 1 / (2 * Real.pi * ‖y.1.2‖) by positivity]⟩),
      show (0 : ℝ) < 1 / (1 + 1 / (2 * Real.pi * ‖y.1.2‖)) by
        have := norm_pos_iff.2 y.2; positivity⟩
  left_inv x := by
    have hl := level_pos x
    have hpi := Real.two_pi_pos
    have hx : 0 < (x.1.2 : ℝ) := x.2
    have hn : ‖(completionMap x).2‖ = 1 / (2 * Real.pi * level x.1.2) := by
      simp only [completionMap, norm_div, Circle.norm_coe, Complex.norm_real, Real.norm_eq_abs]
      rw [abs_of_pos (by positivity)]
    have hl' : 1 / (2 * Real.pi * ‖(completionMap x).2‖) = level x.1.2 := by
      rw [hn]; field_simp
    refine Subtype.ext (Prod.ext (Prod.ext ?_ (Subtype.ext ?_)) (Subtype.ext ?_))
    · show (completionMap x).1 * _ = _
      rw [hl', completionMap, mul_inv_cancel_right]
    · show (completionMap x).2 / _ = _
      rw [hn, completionMap]
      push_cast
      have : (level x.1.2 : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hl.ne'
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
    · show 1 / (1 + 1 / (2 * Real.pi * ‖(completionMap x).2‖)) = _
      rw [hl', level, add_sub_cancel, one_div_one_div]
  right_inv y := by
    have hy := norm_pos_iff.2 y.2
    have hpi := Real.two_pi_pos
    have hl : level (1 / (1 + 1 / (2 * Real.pi * ‖y.1.2‖))) = 1 / (2 * Real.pi * ‖y.1.2‖) := by
      rw [level, one_div_one_div, add_sub_cancel_left]
    refine Subtype.ext (Prod.ext ?_ ?_)
    · simp only [completionMap, hl, inv_mul_cancel_right]
    · simp only [completionMap, hl]
      push_cast
      have : (‖y.1.2‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hy.ne'
      have : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 Real.pi_ne_zero
      field_simp
  continuous_toFun := by
    have h0 : ∀ x : inner, (x.1.2 : ℝ) ≠ 0 := fun x => ne_of_gt x.2
    have h1 : ∀ x : inner, (1 / (2 * Real.pi) ^ 2 + (1 / (x.1.2 : ℝ) - 1) ^ 2) ≠ 0 := fun x =>
      (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne'
    have h2 : ∀ x : inner, (((2 * Real.pi * (1 / (x.1.2 : ℝ) - 1)) : ℝ) : ℂ) ≠ 0 := fun x =>
      Complex.ofReal_ne_zero.2 (mul_pos Real.two_pi_pos (level_pos x)).ne'
    unfold completionMap level
    fun_prop (disch := assumption)
  continuous_invFun := by
    have h0 : ∀ y : {y : Circle × ℂ // y.2 ≠ 0}, (2 * Real.pi * ‖y.1.2‖) ≠ 0 := fun y =>
      mul_ne_zero Real.two_pi_pos.ne' (norm_ne_zero_iff.2 y.2)
    have h1 : ∀ y : {y : Circle × ℂ // y.2 ≠ 0}, (‖y.1.2‖ : ℂ) ≠ 0 := fun y =>
      Complex.ofReal_ne_zero.2 (norm_ne_zero_iff.2 y.2)
    have h2 : ∀ y : {y : Circle × ℂ // y.2 ≠ 0},
        (1 + 1 / (2 * Real.pi * ‖y.1.2‖)) ≠ 0 := fun y => by
      have := norm_pos_iff.2 y.2; positivity
    have h3 : ∀ y : {y : Circle × ℂ // y.2 ≠ 0},
        (1 / (2 * Real.pi) ^ 2 + (1 / (2 * Real.pi * ‖y.1.2‖)) ^ 2) ≠ 0 := fun y =>
      (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne'
    fun_prop (disch := assumption)

/-- The cusp model as the part of the solid torus outside the unit tube. -/
def exteriorMap (x : CuspModel) : Circle × ℂ :=
  (x.1.1, (x.1.2 : ℂ) * ((1 / (1 - (x.2 : ℝ)) : ℝ) : ℂ))

lemma norm_exteriorMap (x : CuspModel) : ‖(exteriorMap x).2‖ = 1 / (1 - (x.2 : ℝ)) := by
  have := x.2.2.2
  simp only [exteriorMap, norm_mul, Circle.norm_coe, one_mul, Complex.norm_real, Real.norm_eq_abs]
  exact abs_of_pos (by have : 0 < 1 - (x.2 : ℝ) := by linarith
                       positivity)

lemma one_le_norm_exteriorMap (x : CuspModel) : 1 ≤ ‖(exteriorMap x).2‖ := by
  rw [norm_exteriorMap, le_div_iff₀ (by linarith [x.2.2.2])]
  linarith [x.2.2.1]

/-- The exterior of the unit tube. -/
def exteriorHomeomorph : CuspModel ≃ₜ {y : Circle × ℂ // 1 ≤ ‖y.2‖} where
  toFun x := ⟨exteriorMap x, one_le_norm_exteriorMap x⟩
  invFun y := ((y.1.1, ⟨y.1.2 / (‖y.1.2‖ : ℂ), mem_sphere_zero_iff_norm.2 (by
      rw [norm_div, Complex.norm_real, norm_norm, div_self (by linarith [y.2] : ‖y.1.2‖ ≠ 0)])⟩),
    ⟨1 - 1 / ‖y.1.2‖, by
      rw [sub_nonneg, div_le_one (by linarith [y.2])]; exact y.2, by
      have : 0 < ‖y.1.2‖ := by linarith [y.2]
      linarith [show 0 < 1 / ‖y.1.2‖ by positivity]⟩)
  left_inv x := by
    have := x.2.2.2
    have h : (1 : ℝ) - x.2 ≠ 0 := by linarith
    refine Prod.ext (Prod.ext rfl (Subtype.ext ?_)) (Subtype.ext ?_)
    · show (exteriorMap x).2 / _ = _
      rw [norm_exteriorMap, exteriorMap, mul_div_assoc, div_self, mul_one]
      exact Complex.ofReal_ne_zero.2 (one_div_ne_zero h)
    · show 1 - 1 / ‖(exteriorMap x).2‖ = _
      rw [norm_exteriorMap, one_div_one_div, sub_sub_cancel]
  right_inv y := by
    have hy : 0 < ‖y.1.2‖ := by linarith [y.2]
    refine Subtype.ext (Prod.ext rfl ?_)
    simp only [exteriorMap, sub_sub_cancel, one_div_one_div]
    rw [div_mul_cancel₀]
    exact Complex.ofReal_ne_zero.2 hy.ne'
  continuous_toFun := by
    have h0 : ∀ x : CuspModel, 1 - (x.2 : ℝ) ≠ 0 := fun x => by linarith [x.2.2.2]
    unfold exteriorMap
    fun_prop (disch := assumption)
  continuous_invFun := by
    have h0 : ∀ y : {y : Circle × ℂ // 1 ≤ ‖y.2‖}, ‖y.1.2‖ ≠ 0 := fun y => by linarith [y.2]
    have h1 : ∀ y : {y : Circle × ℂ // 1 ≤ ‖y.2‖}, (‖y.1.2‖ : ℂ) ≠ 0 := fun y =>
      Complex.ofReal_ne_zero.2 (h0 y)
    fun_prop (disch := assumption)

/-- The unit tube. -/
def tubeMap (x : SolidTorus) : Circle × ℂ := (x.1, x.2.1)

/-- The core of the filling tube is the axis of the translation. -/
lemma core_eq_axis : tubeMap '' Set.range SolidTorus.core = Subtype.val ''
    (interiorHomeomorph.trans fillStructure ⁻¹'
      (Quotient.mk (MulAction.orbitRel axisGroup UpperHalfSpace3) ''
        Set.range fun t : ℝ => translationMatrix (-fillParam⁻¹) • axisCoordinates 0 (t : ℂ))) := by
  have key : ∀ t : ℝ, fillProject (translationMatrix (-fillParam⁻¹) • axisCoordinates 0 (t : ℂ)) =
      (Circle.exp t, 0) := fun t => by
    simp [fillProject, axisChart, axisCoordinates, translationMatrix_smul_base,
      translationMatrix_smul_height]
  ext y
  constructor
  · rintro ⟨_, ⟨z, rfl⟩, rfl⟩
    obtain ⟨t, rfl⟩ := Circle.exp_surjective z
    refine ⟨interiorHomeomorph.symm (Circle.exp t, 0), ⟨_, ⟨t, rfl⟩, ?_⟩, rfl⟩
    show _ = fillStructure (interiorHomeomorph (interiorHomeomorph.symm _))
    rw [interiorHomeomorph.apply_symm_apply, ← key, ← fillStructure_symm_mk,
      fillStructure.apply_symm_apply]
  · rintro ⟨x, ⟨_, ⟨t, rfl⟩, ht⟩, rfl⟩
    refine ⟨_, ⟨Circle.exp t, rfl⟩, ?_⟩
    have h1 := congrArg fillStructure.symm ht
    rw [fillStructure_symm_mk, key, Homeomorph.trans_apply, Homeomorph.symm_apply_apply] at h1
    exact h1

/-- The straight-line homotopy from the exterior of the tube to the completion map. -/
def completionHomotopy (y : inner × I) : Circle × ℂ :=
  (y.1.1.1.1 * Circle.exp ((y.2 : ℝ) *
      (Real.log (1 / (2 * Real.pi) ^ 2 + level y.1.1.2 ^ 2) / 2)),
    (y.1.1.1.2 : ℂ) * (((1 - (y.2 : ℝ)) * (1 / (1 - (y.1.1.2 : ℝ))) +
      (y.2 : ℝ) * (1 / (2 * Real.pi * level y.1.1.2)) : ℝ) : ℂ))

lemma continuous_completionHomotopy : Continuous completionHomotopy := by
  have h0 : ∀ y : inner × I, (y.1.1.2 : ℝ) ≠ 0 := fun y => ne_of_gt y.1.2
  have h1 : ∀ y : inner × I, (1 / (2 * Real.pi) ^ 2 + (1 / (y.1.1.2 : ℝ) - 1) ^ 2) ≠ 0 := fun y =>
    (add_pos_of_pos_of_nonneg (by positivity) (sq_nonneg _)).ne'
  have h2 : ∀ y : inner × I, 2 * Real.pi * (1 / (y.1.1.2 : ℝ) - 1) ≠ 0 := fun y =>
    (mul_pos Real.two_pi_pos (level_pos y.1)).ne'
  have h3 : ∀ y : inner × I, 1 - (y.1.1.2 : ℝ) ≠ 0 := fun y => by linarith [y.1.1.2.2.2]
  unfold completionHomotopy level
  fun_prop (disch := assumption)

lemma completionHomotopy_snd_ne_zero (y : inner × I) : (completionHomotopy y).2 ≠ 0 := by
  have hl := mul_pos Real.two_pi_pos (level_pos y.1)
  have hs : 0 < 1 - (y.1.1.2 : ℝ) := by linarith [y.1.1.2.2.2]
  refine mul_ne_zero (Circle.coe_ne_zero _) (Complex.ofReal_ne_zero.2 (ne_of_gt ?_))
  rcases eq_or_lt_of_le y.2.2.1 with h | h
  · rw [← h]; simpa using one_div_pos.2 hs
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (by linarith [y.2.2.2]) (one_div_pos.2 hs).le)
      (mul_pos h (one_div_pos.2 hl))

end Canon.LatticeCusp

end
