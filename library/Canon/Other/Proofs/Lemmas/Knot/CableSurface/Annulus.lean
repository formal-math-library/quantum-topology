import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Band
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Straight
import Canon.Other.Proofs.Lemmas.Knot.CableSurface.Tube
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Examples

/-!
# The cabling annulus

Over the band of arcs round the centre of the orbit space lies a band of annuli of fibres in the
cable space. The middle one is a straight surface of slope `p q` in the exterior of the cable,
with two boundary circles and Euler characteristic zero, both circles on the torus about the
cable.
-/

noncomputable section

open Set Real Topology

namespace Canon.CableSurface

/-- The root that is continuous off the ray from the origin through `1`. -/
def branchRoot (q : ℕ) (ζ : ℂ) : ℂ := Circle.exp (π / q) * root q (-ζ)

/-- It is a root. -/
theorem branchRoot_pow {q : ℕ} (hq : 1 ≤ q) (ζ : ℂ) : branchRoot q ζ ^ q = ζ := by
  have h : Circle.exp (π / q) ^ q = Circle.exp π := by
    rw [← Circle.exp_natCast_mul]; congr 1; field_simp
  rw [branchRoot, mul_pow, root_pow q hq, ← Circle.coe_pow, h, Circle.coe_exp,
    Complex.exp_pi_mul_I]
  ring

/-- Above the real axis it is the principal root. -/
theorem branchRoot_of_im_pos {q : ℕ} {ζ : ℂ} (h : 0 < ζ.im) : branchRoot q ζ = root q ζ := by
  have h0 : ζ ≠ 0 := fun e => by simp [e] at h
  rw [branchRoot, root, root, Complex.cpow_def_of_ne_zero h0,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.2 h0), Circle.coe_exp, ← Complex.exp_add]
  congr 1
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_sub_pi_of_im_pos h]
  push_cast
  ring

/-- Below the real axis it is the next root. -/
theorem branchRoot_of_im_neg {q : ℕ} {ζ : ℂ} (h : ζ.im < 0) :
    branchRoot q ζ = Circle.exp (2 * π / q) * root q ζ := by
  have h0 : ζ ≠ 0 := fun e => by simp [e] at h
  rw [branchRoot, root, root, Complex.cpow_def_of_ne_zero h0,
    Complex.cpow_def_of_ne_zero (neg_ne_zero.2 h0), Circle.coe_exp, Circle.coe_exp,
    ← Complex.exp_add, ← Complex.exp_add]
  congr 1
  rw [Complex.log, Complex.log, norm_neg, Complex.arg_neg_eq_arg_add_pi_of_im_neg h]
  push_cast
  ring

/-- It is continuous off the ray. -/
theorem continuousOn_branchRoot {q : ℕ} :
    ContinuousOn (branchRoot q) {ζ | -ζ ∈ Complex.slitPlane} :=
  continuousOn_const.mul (continuousOn_id.neg.cpow continuousOn_const fun _ hζ => hζ)

variable (p : ℤ) (q : ℕ)

/-- The point over `ζ` with the parameter `s` on its fibre. -/
def fibrePoint (s : Circle) (ζ : ℂ) : Circle × ℂ :=
  (s ^ (q : ℤ), ((s ^ p : Circle) : ℂ) * branchRoot q ζ / 2)

/-- The point lies over `ζ`. -/
theorem orbitCoord_fibrePoint (hq : 1 ≤ q) (s : Circle) (ζ : ℂ) :
    orbitCoord p q (fibrePoint p q s ζ) = ζ := by
  rw [orbitCoord, fibrePoint, mul_div_cancel₀ _ (two_ne_zero' ℂ), mul_pow, branchRoot_pow hq,
    mul_comm, ← mul_assoc, ← Circle.coe_pow, ← Circle.coe_mul, ← zpow_natCast, ← zpow_mul,
    ← zpow_mul, ← zpow_add]
  rw [show (q : ℤ) * -p + p * (q : ℤ) = 0 by ring, zpow_zero, Circle.coe_one, one_mul]

/-- The parameter on a fibre is unique. -/
theorem fibrePoint_injective (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) {ζ : ℂ} (hζ : ζ ≠ 0) :
    Function.Injective fun s => fibrePoint p q s ζ := by
  intro s s' h
  obtain ⟨m, n, hmn⟩ := hpq
  have hr : branchRoot q ζ ≠ 0 := fun e => hζ (by
    rw [← branchRoot_pow hq ζ, e, zero_pow (by omega)])
  simp only [fibrePoint, Prod.mk.injEq] at h
  obtain ⟨h1, h2⟩ := h
  have h3 : s ^ p = s' ^ p :=
    Circle.coe_injective (mul_right_cancel₀ hr ((div_left_inj' (two_ne_zero' ℂ)).1 h2))
  rw [← zpow_one s, ← zpow_one s', ← hmn, zpow_add, zpow_add, mul_comm m, mul_comm n, zpow_mul,
    zpow_mul, zpow_mul, zpow_mul, h3, h1]

/-- Every point off the core has a parameter on its fibre. -/
theorem exists_fibrePoint_eq (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) {y : Circle × ℂ}
    (hy : orbitCoord p q y ≠ 0) : ∃ s, fibrePoint p q s (orbitCoord p q y) = y := by
  obtain ⟨m, n, hmn⟩ := hpq
  set ζ := orbitCoord p q y with hζ
  have hr : branchRoot q ζ ≠ 0 := fun e => hy (by
    rw [← branchRoot_pow hq ζ, e, zero_pow (by omega)])
  set e := 2 * y.2 / branchRoot q ζ with he_def
  have he : e ^ q = ((y.1 ^ p : Circle) : ℂ) := by
    rw [he_def, div_pow, branchRoot_pow hq]
    rw [div_eq_iff hy, hζ, orbitCoord, zpow_neg, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]
  have hn : ‖e‖ = 1 := (pow_eq_one_iff_of_nonneg (norm_nonneg _) (by omega : q ≠ 0)).1 (by
    rw [← norm_pow, he, Circle.norm_coe])
  let c : Circle := ⟨e, mem_sphere_zero_iff_norm.2 hn⟩
  have hc : c ^ (q : ℤ) = y.1 ^ p := Circle.ext (by rw [zpow_natCast, Circle.coe_pow]; exact he)
  refine ⟨c ^ m * y.1 ^ n, Prod.ext ?_ ?_⟩
  · show (c ^ m * y.1 ^ n) ^ (q : ℤ) = y.1
    rw [mul_zpow, ← zpow_mul, mul_comm m, zpow_mul, hc, ← zpow_mul, ← zpow_mul, ← zpow_add,
      mul_comm p, hmn, zpow_one]
  · show (((c ^ m * y.1 ^ n) ^ p : Circle) : ℂ) * branchRoot q ζ / 2 = y.2
    rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm n, zpow_mul y.1, ← hc, ← zpow_mul, ← zpow_add,
      mul_comm (q : ℤ), hmn, zpow_one]
    show e * branchRoot q ζ / 2 = y.2
    rw [he_def]; field_simp

/-- The annuli over the band. -/
def annulusPoint (z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) : Circle × ℂ :=
  fibrePoint p q z.1.1 (bandPoint z.1.2 z.2)

/-- The annuli vary continuously. -/
theorem continuous_annulusPoint : Continuous (annulusPoint p q) := by
  have hb : Continuous fun z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1 =>
      bandPoint z.1.2 z.2 :=
    continuous_bandPoint.comp (f := fun z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1 =>
      ((z.1.2 : ℝ), (z.2 : ℝ))) (by fun_prop)
  have hr := continuousOn_branchRoot (q := q) |>.comp_continuous hb
    (fun z => neg_bandPoint_mem_slitPlane z.1.2.2 z.2.2)
  exact (continuous_fst.fst.zpow _).prodMk
    (((continuous_fst.fst.zpow p : Continuous fun z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1 =>
      z.1.1 ^ p).subtype_val.mul hr).div_const 2)

variable {p q}

/-- Over the disc of radius `3` the solid torus is open. -/
theorem norm_lt_one_of_orbitCoord (hq : 2 ≤ q) {y : Circle × ℂ}
    (h : ‖orbitCoord p q y‖ < 3) : ‖y.2‖ < 1 := by
  by_contra hy
  rw [norm_orbitCoord] at h
  have : (2 : ℝ) ^ 2 ≤ (2 * ‖y.2‖) ^ q :=
    (pow_le_pow_right₀ (by norm_num) hq).trans (pow_le_pow_left₀ (by norm_num)
      (by linarith [not_lt.1 hy]) q)
  linarith

/-- The part of the cable space over the band. -/
def bandRegion (p : ℤ) (q : ℕ) : Set (Circle × ℂ) :=
  {y | ‖y.2‖ < 1 ∧ orbitCoord p q y ≠ 1 ∧ bandLevel (orbitCoord p q y) ∈ Ioo 0 π}

/-- The band is open. -/
theorem isOpen_bandRegion : IsOpen (bandRegion p q) := by
  have h : IsOpen {ζ : ℂ | ζ ≠ 1 ∧ bandLevel ζ ∈ Ioo 0 π} :=
    continuousOn_bandLevel.isOpen_inter_preimage isOpen_ne isOpen_Ioo
  exact (isOpen_lt continuous_snd.norm continuous_const).inter
    (h.preimage (continuous_orbitCoord p q))

/-- The annuli lie in the cable space over the band. -/
theorem annulusPoint_mem (hq : 2 ≤ q) (z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) :
    annulusPoint p q z ∈ bandRegion p q ∩ space p q := by
  obtain ⟨⟨s, σ⟩, t⟩ := z
  have hoc := orbitCoord_fibrePoint p q (by omega) s (bandPoint σ t)
  have hlev := bandLevel_bandPoint σ.2 t.2
  have h1 : ‖(annulusPoint p q ((s, σ), t)).2‖ < 1 := norm_lt_one_of_orbitCoord hq (by
    rw [annulusPoint, hoc]
    exact norm_lt_of_bandLevel_lt (hlev ▸ (bandTime_mem t.2).2))
  refine ⟨⟨h1, ?_, ?_⟩, h1.le, ?_⟩ <;> rw [annulusPoint, hoc]
  · exact bandPoint_ne_one σ.2 t.2
  · rw [hlev]; exact bandTime_mem t.2
  · rw [norm_sub_rev, norm_one_sub_bandPoint σ.2 t.2]
    exact (bandR_mem σ.2 t.2).1

/-- The level on an annulus. -/
theorem bandLevel_annulusPoint (hq : 1 ≤ q) (z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) :
    bandLevel (orbitCoord p q (annulusPoint p q z)) = bandTime z.2 := by
  rw [annulusPoint, orbitCoord_fibrePoint p q hq, bandLevel_bandPoint z.1.2.2 z.2.2]

/-- The annuli are embedded and disjoint. -/
theorem annulusPoint_injective (hq : 1 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    Function.Injective (annulusPoint p q) := by
  rintro ⟨⟨s, σ⟩, t⟩ ⟨⟨s', σ'⟩, t'⟩ h
  have hb := congrArg (orbitCoord p q) h
  rw [annulusPoint, annulusPoint, orbitCoord_fibrePoint p q hq,
    orbitCoord_fibrePoint p q hq] at hb
  obtain ⟨e1, e2⟩ := bandPoint_injective σ.2 σ'.2 t.2 t'.2 hb
  obtain rfl := Subtype.ext e1
  obtain rfl := Subtype.ext e2
  have h0 : bandPoint σ t ≠ 0 := fun e => Complex.zero_notMem_slitPlane
    (by simpa [e] using neg_bandPoint_mem_slitPlane σ.2 t.2)
  exact Prod.ext (Prod.ext (fibrePoint_injective p q hq hpq h0 h) rfl) rfl

/-- The band is the product of the middle annulus and an interval. -/
theorem exists_bandHomeomorph (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ)) :
    ∃ e : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1 ≃ₜ ↥(bandRegion p q ∩ space p q),
      ∀ z, (e z : Circle × ℂ) = annulusPoint p q z := by
  let g : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1 → ↥(bandRegion p q ∩ space p q) :=
    fun z => ⟨annulusPoint p q z, annulusPoint_mem hq z⟩
  have hg : Continuous g := (continuous_annulusPoint p q).subtype_mk _
  have hsurj : Function.Surjective g := by
    rintro ⟨y, ⟨-, h1, hl⟩, -, hs⟩
    obtain ⟨σ, hσ, t, ht, e⟩ := exists_bandPoint_eq (by rwa [norm_sub_rev]) hl
    have h0 : orbitCoord p q y ≠ 0 := fun h => Complex.zero_notMem_slitPlane (by
      simpa [e, h] using neg_bandPoint_mem_slitPlane hσ ht)
    obtain ⟨s, hs'⟩ := exists_fibrePoint_eq p q (by omega) hpq h0
    exact ⟨((s, ⟨σ, hσ⟩), ⟨t, ht⟩), Subtype.ext (by
      show fibrePoint p q s (bandPoint σ t) = y
      rw [e, hs'])⟩
  let h : ↥(bandRegion p q ∩ space p q) → Ioo (-1 : ℝ) 1 := fun y =>
    ⟨2 * bandLevel (orbitCoord p q y) / π - 1, by
      have := y.2.1.2.2
      have a : 0 < 2 * bandLevel (orbitCoord p q y) / π := div_pos (by linarith [this.1]) pi_pos
      have b : 2 * bandLevel (orbitCoord p q y) / π < 2 :=
        (div_lt_iff₀ pi_pos).2 (by linarith [this.2])
      exact ⟨by linarith, by linarith⟩⟩
  have hh : Continuous h := by
    refine ((continuous_const.mul (continuousOn_bandLevel.comp_continuous
      ((continuous_orbitCoord p q).comp continuous_subtype_val) fun y => ?_)).div_const π
      |>.sub continuous_const).subtype_mk _
    exact y.2.1.2.1
  have hcomp : h ∘ g = Prod.snd := funext fun z => Subtype.ext (by
    show 2 * bandLevel (orbitCoord p q (annulusPoint p q z)) / π - 1 = z.2
    rw [bandLevel_annulusPoint (by omega), bandTime]
    field_simp
    ring)
  have hp : IsProperMap g :=
    isProperMap_of_comp_of_t2 hg hh (hcomp ▸ isProperMap_snd_of_compactSpace)
  have he : IsClosedEmbedding g := IsClosedEmbedding.of_continuous_injective_isClosedMap hg
    (fun a b e => annulusPoint_injective (by omega) hpq (congrArg Subtype.val e)) hp.isClosedMap
  exact ⟨he.isEmbedding.toHomeomorphOfSurjective hsurj, fun z => rfl⟩

section
variable {X : Type} [TopologicalSpace X] {τ : SolidTorus → X} {f : Circle × ℂ → X}
  (hf : IsOpenEmbedding f) (hfτ : ∀ x : SolidTorus, τ x = f (x.1, x.2))
  (hq : 2 ≤ q) (hpq : IsCoprime p (q : ℤ))

/-- The annuli in the exterior of the cable. -/
def annulusWidth (z : (Circle × Icc (-1 : ℝ) 1) × Ioo (-1 : ℝ) 1) :
    knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
  ⟨f (annulusPoint p q z), (mem_knotExterior_cableTube_iff _ hf hfτ hpq).2
    (Or.inr ⟨_, (annulusPoint_mem hq z).2, rfl⟩)⟩

/-- The band is open in the exterior of the cable. -/
theorem isOpenEmbedding_annulusWidth : IsOpenEmbedding (annulusWidth hf hfτ hq hpq) := by
  obtain ⟨e, he⟩ := exists_bandHomeomorph hq hpq
  let incl : ↥(bandRegion p q ∩ space p q) →
      f ⁻¹' knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
    fun y => ⟨y, (mem_knotExterior_cableTube_iff _ hf hfτ hpq).2 (Or.inr ⟨y, y.2.2, rfl⟩)⟩
  have hincl : IsOpenEmbedding incl := by
    refine ⟨.of_comp (continuous_subtype_val.subtype_mk _) continuous_subtype_val
      IsEmbedding.subtypeVal, ?_⟩
    have : range incl = Subtype.val ⁻¹' bandRegion p q := by
      refine Subset.antisymm (range_subset_iff.2 fun y => y.2.1) fun y hy => ⟨⟨y.1, hy, ?_⟩, rfl⟩
      rcases (mem_knotExterior_cableTube_iff _ hf hfτ hpq).1 y.2 with h | ⟨w, hw, e⟩
      · exact absurd ((mem_knotExterior_iff hf hfτ _).1 h) (not_le.2 hy.1)
      · exact hf.injective e ▸ hw
    rw [this]
    exact isOpen_bandRegion.preimage continuous_subtype_val
  have := (hf.restrictPreimage (knotExterior (cableTube τ p q (one_le_two.trans hq)))).comp
    (hincl.comp e.isOpenEmbedding)
  convert this using 1
  exact funext fun z => Subtype.ext (congrArg f (he z).symm)

/-- The middle annulus. -/
def annulusMap (z : Circle × Icc (-1 : ℝ) 1) :
    knotExterior (cableTube τ p q (one_le_two.trans hq)) :=
  annulusWidth hf hfτ hq hpq (z, ⟨0, by simp⟩)

/-- The middle annulus is embedded. -/
theorem isEmbedding_annulusMap : IsEmbedding (annulusMap hf hfτ hq hpq) :=
  (isOpenEmbedding_annulusWidth hf hfτ hq hpq).isEmbedding.comp
    (IsEmbedding.of_comp (continuous_id.prodMk continuous_const) continuous_fst IsEmbedding.id)

/-- The middle annulus is its parameter space. -/
def annulusHomeomorph : Circle × Icc (-1 : ℝ) 1 ≃ₜ range (annulusMap hf hfτ hq hpq) :=
  (isEmbedding_annulusMap hf hfτ hq hpq).toHomeomorph

/-- The side to which a circle of the annulus is pushed. -/
def annulusSide (z : Circle) : ℝ := -(z : ℂ).im

/-- The square roots of minus one in the circle. -/
theorem sq_eq_exp_pi_iff (z : Circle) :
    z ^ 2 = Circle.exp π ↔ z = Circle.exp (π / 2) ∨ z = Circle.exp (-(π / 2)) := by
  refine ⟨fun h => ?_, ?_⟩
  · have h' : (z : ℂ) ^ 2 = Complex.I ^ 2 := by
      rw [← Circle.coe_pow, h, Circle.coe_exp, Complex.exp_pi_mul_I, Complex.I_sq]
    rcases sq_eq_sq_iff_eq_or_eq_neg.1 h' with e | e
    · exact Or.inl (Circle.ext (by rw [e, Circle.coe_exp]; simp [Complex.exp_pi_div_two_mul_I]))
    · refine Or.inr (Circle.ext ?_)
      rw [e, Circle.coe_exp]
      push_cast
      rw [neg_mul, Complex.exp_neg, Complex.exp_pi_div_two_mul_I, Complex.inv_I]
  · rintro (rfl | rfl) <;> rw [pow_two, ← Circle.exp_add]
    · rw [add_halves]
    · exact (Circle.exp_eq_exp.2 ⟨-1, by ring⟩)

/-- The radius of a point of the collar of the cable in the orbit space. -/
def collarRadius (r : Ico (0 : ℝ) 1) : ℝ :=
  (1 + (r : ℝ) / 2) / √(3 + (1 + (r : ℝ) / 2) ^ 2)

/-- The collar stays where the arcs are radial. -/
theorem collarRadius_mem (r : Ico (0 : ℝ) 1) : collarRadius r ∈ Icc (1 / 2) (7 / 10) := by
  obtain ⟨c, hc⟩ : ∃ c, c = 1 + (r : ℝ) / 2 := ⟨_, rfl⟩
  have h1 : 1 ≤ c := by linarith [r.2.1]
  have h2 : c < 3 / 2 := by linarith [r.2.2]
  have hs : 0 < √(3 + c ^ 2) := by positivity
  rw [collarRadius, ← hc]
  constructor
  · rw [le_div_iff₀ hs]
    have : √(3 + c ^ 2) ≤ 2 * c := by
      rw [sqrt_le_left (by linarith)]; nlinarith
    linarith
  · rw [div_le_iff₀ hs]
    have : 10 / 7 * c ≤ √(3 + c ^ 2) := le_sqrt_of_sq_le (by nlinarith)
    linarith

/-- The collar in the orbit space. -/
theorem orbitCoord_collarPoint (hq : 1 ≤ q) (x : Torus) (r : Ico (0 : ℝ) 1) :
    orbitCoord p q (collarPoint (p := p) (q := q) (x, r)) =
      1 + (collarRadius r : ℂ) * lineAngle (p * q) x := by
  rw [collarPoint, framedPatternMap, orbitCoord_tubeMap p q hq, squeeze, norm_shear,
    norm_collar_arg]
  simp only [shear, Homeomorph.homeomorph_mk_coe, Equiv.coe_fn_mk, lineAngle,
    ContinuousMap.coe_mk, Circle.coe_mul, collarRadius]
  push_cast
  ring

/-- The collar as the principal root over the orbit space. -/
theorem collarPoint_eq (x : Torus) (r : Ico (0 : ℝ) 1) (hq : 1 ≤ q) :
    collarPoint (p := p) (q := q) (x, r) = (x.1 ^ (q : ℤ), ((x.1 ^ p : Circle) : ℂ) *
      root q (orbitCoord p q (collarPoint (p := p) (q := q) (x, r))) / 2) := by
  conv_rhs => rw [collarPoint, framedPatternMap, orbitCoord_tubeMap p q hq]
  rfl

/-- The step between the two roots on a fibre. -/
theorem exists_twist (hpq : IsCoprime p (q : ℤ)) (hq : 1 ≤ q) :
    ∃ ε : Circle, ε ^ (q : ℤ) = 1 ∧ ε ^ p = Circle.exp (2 * π / q) := by
  obtain ⟨m, n, hmn⟩ := hpq
  have hq0 : (q : ℝ) ≠ 0 := by positivity
  have hw : Circle.exp (2 * π / q) ^ (q : ℤ) = 1 := by
    rw [← Circle.exp_intCast_mul]
    push_cast
    rw [show (q : ℝ) * (2 * π / q) = 2 * π by field_simp, Circle.exp_two_pi]
  refine ⟨Circle.exp (2 * π / q) ^ m, ?_, ?_⟩
  · rw [← zpow_mul, mul_comm m, zpow_mul, hw, one_zpow]
  · rw [← zpow_mul, show m * p = 1 + (q : ℤ) * -n by linarith, zpow_add, zpow_one, zpow_mul, hw,
      one_zpow, mul_one]

include hq hpq in
/-- Where the middle annulus is moved near the cable it is moved along the collar. -/
theorem exists_annulusPoint_eq_collar (x : Torus) (r : Ico (0 : ℝ) 1)
    (hx : lineAngle (p * q) x ^ 2 = Circle.exp π) :
    ∃ z : Circle × Icc (-1 : ℝ) 1, ∀ t : Ioo (-1 : ℝ) 1, annulusPoint p q (z, t) =
      collarPoint (p := p) (q := q)
        ((x.1, x.2 * Circle.exp (π / 2 * annulusSide (lineAngle (p * q) x) * t)), r) := by
  obtain ⟨R, hR⟩ : ∃ R, R = collarRadius r := ⟨_, rfl⟩
  have hR' := collarRadius_mem r
  rw [← hR] at hR'
  obtain ⟨σ, hσ⟩ : ∃ σ, σ = 1 - (R - 1 / 2) / 2 := ⟨_, rfl⟩
  have hσ' : 1 / 2 ≤ σ ∧ σ ≤ 1 := ⟨by linarith [hR'.2], by linarith [hR'.1]⟩
  have hB : ∀ σ' : ℝ, |σ'| = σ → ∀ t, bandPoint σ' t =
      1 - (R : ℂ) * Circle.exp (-(arcAngle σ' * bandTime t)) := fun σ' hab t => by
    have : bandR σ' t = R := by
      rw [bandR, arcRadius_of_ge (by rw [hab]; exact hσ'.1), hab, hσ,
        show 1 / 2 + 2 * (1 - (1 - (R - 1 / 2) / 2)) = R by ring, bandRadius_of_le _ hR'.2]
    rw [bandPoint, this]
  have hneg : ∀ a : ℝ, -((Circle.exp a : Circle) : ℂ) = (Circle.exp (a + π) : Circle) := fun a => by
    rw [Circle.exp_add, Circle.coe_mul, Circle.coe_exp π, Complex.exp_pi_mul_I]; ring
  have hmove : ∀ c : Circle, orbitCoord p q (collarPoint (p := p) (q := q) ((x.1, x.2 * c), r)) =
      1 + (R : ℂ) * ((lineAngle (p * q) x * c : Circle) : ℂ) := fun c => by
    rw [orbitCoord_collarPoint (by omega), hR]
    simp [lineAngle, mul_assoc]
  rcases (sq_eq_exp_pi_iff _).1 hx with hu | hd
  · refine ⟨(x.1, ⟨σ, by linarith [hσ'.1], hσ'.2⟩), fun t => ?_⟩
    have hs : annulusSide (lineAngle (p * q) x) = -1 := by
      rw [hu, annulusSide, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_pi_div_two]
    have hcoord : bandPoint σ t = 1 + (R : ℂ) * Circle.exp (π / 2 + π / 2 * -1 * (t : ℝ)) := by
      rw [hB σ (abs_of_pos (by linarith [hσ'.1])), arcAngle_of_ge hσ'.1, one_mul, sub_eq_add_neg,
        ← mul_neg, hneg]
      congr 4
      rw [bandTime]; ring
    have him : 0 < (bandPoint σ t).im := by
      rw [hcoord]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      refine mul_pos (by linarith [hR'.1]) (sin_pos_of_pos_of_lt_pi ?_ ?_) <;>
        nlinarith [t.2.1, t.2.2, pi_pos]
    rw [collarPoint_eq _ _ (by omega), hmove, hs, hu, ← Circle.exp_add, ← hcoord, annulusPoint,
      fibrePoint, branchRoot_of_im_pos him]
  · obtain ⟨ε, hε, hεp⟩ := exists_twist hpq (by omega)
    refine ⟨(x.1 * ε⁻¹, ⟨-σ, by linarith [hσ'.2], by linarith [hσ'.1]⟩), fun t => ?_⟩
    have hs : annulusSide (lineAngle (p * q) x) = 1 := by
      rw [hd, annulusSide, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, sin_neg, sin_pi_div_two,
        neg_neg]
    have hcoord : bandPoint (-σ) t =
        1 + (R : ℂ) * Circle.exp (-(π / 2) + π / 2 * 1 * (t : ℝ)) := by
      rw [hB (-σ) (by rw [abs_neg, abs_of_pos (by linarith [hσ'.1])]),
        arcAngle_of_le_neg (by linarith [hσ'.1]), sub_eq_add_neg, ← mul_neg, hneg]
      congr 2
      refine congrArg Subtype.val (Circle.exp_eq_exp.2 ⟨1, ?_⟩)
      rw [bandTime]; push_cast; ring
    have him : (bandPoint (-σ) t).im < 0 := by
      rw [hcoord]
      simp only [Complex.add_im, Complex.one_im, zero_add, Complex.im_ofReal_mul,
        Circle.coe_exp, Complex.exp_ofReal_mul_I_im]
      refine mul_neg_of_pos_of_neg (by linarith [hR'.1]) (sin_neg_of_neg_of_neg_pi_lt ?_ ?_) <;>
        nlinarith [t.2.1, t.2.2, pi_pos]
    rw [collarPoint_eq _ _ (by omega), hmove, hs, hd, ← Circle.exp_add, ← hcoord, annulusPoint,
      fibrePoint, branchRoot_of_im_neg him]
    refine Prod.ext (by rw [mul_zpow, inv_zpow, hε, inv_one, mul_one]) ?_
    show (((x.1 * ε⁻¹) ^ p : Circle) : ℂ) * (Circle.exp (2 * π / q) * root q _) / 2 = _
    rw [mul_zpow, inv_zpow, hεp, Circle.coe_mul, Circle.coe_inv]
    field_simp [Circle.coe_ne_zero]

include hq hpq in
/-- The middle annulus meets the collar of the cable in two families of lines. -/
theorem cableCollar_mem_range_iff (x : Torus) (r : Ico (0 : ℝ) 1) :
    cableCollar (one_le_two.trans hq) hf hfτ hpq (x, r) ∈ range (annulusMap hf hfτ hq hpq) ↔
      lineAngle (p * q) x ^ 2 = Circle.exp π := by
  constructor
  · rintro ⟨z, hz⟩
    have h := congrArg (fun y => bandLevel (orbitCoord p q y))
      (hf.injective (congrArg Subtype.val hz))
    simp only [bandLevel_annulusPoint (show 1 ≤ q by omega), orbitCoord_collarPoint
      (show 1 ≤ q by omega), bandTime_zero] at h
    have hR := collarRadius_mem r
    obtain ⟨θ, hθ⟩ : ∃ θ, θ = lineAngle (p * q) x := ⟨_, rfl⟩
    rw [← hθ] at h ⊢
    rw [bandLevel, show (1 : ℂ) - (1 + (collarRadius r : ℂ) * θ) = -((collarRadius r : ℂ) * θ) by
      ring, norm_neg, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
      Real.norm_of_nonneg (by linarith [hR.1]), Complex.neg_re, Complex.re_ofReal_mul,
      neg_div, mul_div_cancel_left₀ _ (by linarith [hR.1] : collarRadius r ≠ 0)] at h
    rcases max_choice (arccos (-(θ : ℂ).re)) (π * (collarRadius r - 1)) with e | e <;> rw [e] at h
    · have hre : (θ : ℂ).re = 0 := by
        have hn := (abs_le.1 ((Complex.abs_re_le_norm (θ : ℂ)).trans (Circle.norm_coe θ).le))
        have := congrArg cos h.symm
        rw [cos_arccos (by linarith [hn.2]) (by linarith [hn.1]), cos_pi_div_two] at this
        linarith
      refine Circle.ext ?_
      rw [Circle.coe_pow, Circle.coe_exp, Complex.exp_pi_mul_I]
      have hsq : (θ : ℂ).im * (θ : ℂ).im = 1 := by
        have := Circle.normSq_coe θ
        rw [Complex.normSq_apply, hre] at this
        linarith
      apply Complex.ext <;> simp [pow_two, hre, hsq]
    · nlinarith [pi_pos, hR.2]
  · intro hx
    obtain ⟨z, hz⟩ := exists_annulusPoint_eq_collar hq hpq x r hx
    refine ⟨z, Subtype.ext (congrArg f ?_)⟩
    rw [hz ⟨0, by simp⟩]
    simp

/-- The cabling annulus, a straight surface of slope `p q` in the exterior of the cable. -/
def cablingAnnulus [T2Space X] :
    StraightSurface (isTube_cableTube (one_le_two.trans hq) hf hfτ hpq) (p * q) where
  carrier := range (annulusMap hf hfτ hq hpq)
  numCircles := 2
  numCircles_pos := two_pos
  numCircles_le := le_rfl
  value := Circle.exp π
  collar := cableCollar (one_le_two.trans hq) hf hfτ hpq
  isOpenEmbedding_collar := isOpenEmbedding_cableCollar _ hf hfτ hpq
  collar_zero x := by
    refine Subtype.ext ?_
    show f _ = cableTube τ p q (one_le_two.trans hq) _
    rw [cableTube_apply (one_le_two.trans hq) hfτ, collarPoint]
    simp [SolidTorus.boundaryMap]
  collar_mem_iff := cableCollar_mem_range_iff hf hfτ hq hpq
  width z := annulusWidth hf hfτ hq hpq ((annulusHomeomorph hf hfτ hq hpq).symm z.1, z.2)
  isOpenEmbedding_width := (isOpenEmbedding_annulusWidth hf hfτ hq hpq).comp
    ((annulusHomeomorph hf hfτ hq hpq).symm.prodCongr (Homeomorph.refl _)).isOpenEmbedding
  width_zero z := congrArg Subtype.val ((annulusHomeomorph hf hfτ hq hpq).apply_symm_apply z)
  side := annulusSide
  side_eq z hz := by
    rcases (sq_eq_exp_pi_iff z).1 hz with rfl | rfl <;>
      simp [annulusSide, Circle.coe_exp]
  side_ne z z' hz hz' hne := by
    rcases (sq_eq_exp_pi_iff z).1 hz with rfl | rfl <;>
      rcases (sq_eq_exp_pi_iff z').1 hz' with rfl | rfl <;>
      first
        | exact absurd rfl hne
        | simp [annulusSide, Circle.coe_exp]
  drift := 0
  width_collar x r t h := by
    obtain ⟨z, hz⟩ := exists_annulusPoint_eq_collar hq hpq x r h
    have hz0 : annulusHomeomorph hf hfτ hq hpq z = ⟨cableCollar _ hf hfτ hpq (x, r),
        (cableCollar_mem_range_iff hf hfτ hq hpq x r).2 h⟩ := by
      refine Subtype.ext (Subtype.ext (congrArg f ?_))
      rw [hz ⟨0, by simp⟩]
      simp
    rw [← hz0, Homeomorph.symm_apply_apply]
    refine Subtype.ext (congrArg f ?_)
    rw [hz t]
    simp [mul_assoc]
  isClosed_carrier :=
    (isCompact_range (isEmbedding_annulusMap hf hfτ hq hpq).continuous).isClosed
  isConnected_carrier := by
    have : ConnectedSpace Circle := Circle.exp_surjective.connectedSpace Circle.exp.continuous
    have : ConnectedSpace (Icc (-1 : ℝ) 1) :=
      Subtype.connectedSpace (isConnected_Icc (by norm_num))
    exact isConnected_range (isEmbedding_annulusMap hf hfτ hq hpq).continuous
  isSurface := Annulus.manifold.of_homeomorph
    (((Homeomorph.refl Circle).prodCongr (iccHomeoI (-1 : ℝ) 1 (by norm_num)).symm).trans
      (annulusHomeomorph hf hfτ hq hpq))
  euler := 0
  hasEulerChar := by
    have : ContractibleSpace (Icc (-1 : ℝ) 1) :=
      (convex_Icc (-1 : ℝ) 1).contractibleSpace ⟨0, by norm_num⟩
    refine HasEulerChar.of_homeomorph ?_ (annulusHomeomorph hf hfτ hq hpq)
    exact hasEulerChar_circle.of_homotopyEquiv
      ((Homeomorph.prodUnique Circle Unit).symm.toHomotopyEquiv.trans
        ((ContinuousMap.HomotopyEquiv.refl Circle).prodCongr
          (ContractibleSpace.hequiv_unit (Icc (-1 : ℝ) 1)).some.symm))

end

end Canon.CableSurface
