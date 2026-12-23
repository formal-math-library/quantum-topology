import Canon.Other.Proofs.Knot.Families.TorusKnot
import Canon.Other.Proofs.Knot.Sphere.KnotGroup
import Canon.Other.Proofs.Lemmas.Analysis.ConjPow
import Canon.Other.Proofs.Lemmas.Knot.ExteriorGroup.CentralLoop
import Canon.Other.Proofs.Lemmas.Knot.Dilation
import Canon.Other.Proofs.Lemmas.Manifold.Sphere.SeifertFibration

/-!
# The group of a torus knot has a central element outside the commutator subgroup

Scaled by `1/√3`, the standard torus goes to a torus of constant `|z|` in the sphere in `ℂ²`, and
an automorphism of the disc in the direction of `w` makes the torus knot an orbit of a circle
action of weights `(p, q)`. The orbit of a point off the knot is central, and `w^p - z^q` winds
`pq` times along it.
-/

noncomputable section

open Complex Real Topology Set

namespace Canon

/-- The map `w ↦ ‖w‖ (w + ρ ‖w‖) / (‖w‖ + ρ w)`, on each circle about the origin an automorphism
of the disc. -/
def circleTwist (ρ : ℝ) (w : ℂ) : ℂ := ‖w‖ * (w + ρ * ‖w‖) / (‖w‖ + ρ * w)

lemma circleTwist_denom_ne {ρ : ℝ} (hρ : |ρ| < 1) {w : ℂ} (hw : w ≠ 0) :
    (‖w‖ : ℂ) + ρ * w ≠ 0 := fun h => by
  have h' : ‖w‖ = |ρ| * ‖w‖ := by
    have := congrArg norm (eq_neg_of_add_eq_zero_left h)
    simpa [Complex.norm_real] using this
  nlinarith [norm_pos_iff.2 hw]

lemma normSq_circleTwist {ρ : ℝ} (hρ : |ρ| < 1) (w : ℂ) :
    normSq (circleTwist ρ w) = normSq w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [circleTwist]
  have h : normSq (w + ρ * ‖w‖) = normSq ((‖w‖ : ℂ) + ρ * w) := by
    have hs : ‖w‖ * ‖w‖ = w.re * w.re + w.im * w.im :=
      (Complex.norm_mul_self_eq_normSq w).trans (normSq_apply w)
    simp [normSq_apply]
    linear_combination (ρ ^ 2 - 1) * hs
  have hne : normSq ((‖w‖ : ℂ) + ρ * w) ≠ 0 := mt normSq_eq_zero.1 (circleTwist_denom_ne hρ hw)
  rw [circleTwist, map_div₀, map_mul, h, mul_div_cancel_right₀ _ hne, normSq_ofReal,
    Complex.norm_mul_self_eq_normSq]

lemma norm_circleTwist {ρ : ℝ} (hρ : |ρ| < 1) (w : ℂ) : ‖circleTwist ρ w‖ = ‖w‖ := by
  rw [Complex.norm_def, normSq_circleTwist hρ, ← Complex.norm_def]

lemma circleTwist_neg {ρ : ℝ} (hρ : |ρ| < 1) (w : ℂ) :
    circleTwist (-ρ) (circleTwist ρ w) = w := by
  rcases eq_or_ne w 0 with rfl | hw
  · simp [circleTwist]
  have h1 := circleTwist_denom_ne hρ hw
  rw [circleTwist, norm_circleTwist hρ, circleTwist]
  have hn : (‖w‖ : ℂ) ≠ 0 := by simpa using hw
  have h2 : (1 : ℂ) - (ρ : ℂ) ^ 2 ≠ 0 := by
    intro h
    have : (1 - ρ ^ 2 : ℝ) = 0 := by exact_mod_cast h
    nlinarith [sq_abs ρ, abs_nonneg ρ]
  have e1 : (‖w‖ : ℂ) * (w + ρ * ‖w‖) / (‖w‖ + ρ * w) + ((-ρ : ℝ) : ℂ) * ‖w‖ =
      ‖w‖ * w * (1 - (ρ : ℂ) ^ 2) / (‖w‖ + ρ * w) := by
    rw [div_add' _ _ _ h1]
    congr 1
    push_cast
    ring
  have e2 : (‖w‖ : ℂ) + ((-ρ : ℝ) : ℂ) * (‖w‖ * (w + ρ * ‖w‖) / (‖w‖ + ρ * w)) =
      ‖w‖ * ‖w‖ * (1 - (ρ : ℂ) ^ 2) / (‖w‖ + ρ * w) := by
    rw [mul_div_assoc', add_div' _ _ _ h1]
    congr 1
    push_cast
    ring
  rw [e1, e2, mul_div_assoc', div_div_div_cancel_right₀ h1]
  field_simp

lemma continuous_circleTwist {ρ : ℝ} (hρ : |ρ| < 1) : Continuous (circleTwist ρ) := by
  refine continuous_iff_continuousAt.2 fun w => ?_
  rcases eq_or_ne w 0 with rfl | hw
  · rw [ContinuousAt, show circleTwist ρ 0 = 0 by simp [circleTwist]]
    exact squeeze_zero_norm (fun u => (norm_circleTwist hρ u).le)
      (by simpa using (continuous_norm (E := ℂ)).tendsto 0)
  · exact ContinuousAt.div (by fun_prop) (by fun_prop) (circleTwist_denom_ne hρ hw)

namespace SphereThree

lemma abs_sqrt_three_sub_two_lt_one : |√3 - 2| < 1 := by
  rw [abs_lt]
  constructor <;> nlinarith [Real.sq_sqrt (show (3 : ℝ) ≥ 0 by norm_num), Real.sqrt_nonneg 3]

lemma continuous_ofCoords {X : Type*} [TopologicalSpace X] {f g : X → ℂ} (hf : Continuous f)
    (hg : Continuous g) (h : ∀ x, normSq (f x) + normSq (g x) = 1) :
    Continuous fun x => ofCoords (f x) (g x) (h x) := by
  refine Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_)) _
  fin_cases i <;> simp <;> fun_prop

/-- The rotation of `w` by `-i` followed by the twist, in the second coordinate. -/
def torusTwistMap (x : SphereThree) : SphereThree :=
  ofCoords (firstCoord x) (circleTwist (√3 - 2) (-I * secondCoord x)) (by
    rw [normSq_circleTwist abs_sqrt_three_sub_two_lt_one, normSq_mul, normSq_neg, normSq_I,
      one_mul]
    exact normSq_firstCoord_add x)

/-- In these coordinates the standard torus, scaled by `1/√3`, has constant `|z|` and linear
angles. -/
def torusTwist : SphereThree ≃ₜ SphereThree where
  toFun := torusTwistMap
  invFun x := ofCoords (firstCoord x) (I * circleTwist (-(√3 - 2)) (secondCoord x)) (by
    rw [normSq_mul, normSq_I, one_mul,
      normSq_circleTwist (by rw [abs_neg]; exact abs_sqrt_three_sub_two_lt_one)]
    exact normSq_firstCoord_add x)
  left_inv x := ext_coord (by simp [torusTwistMap]) (by
    simp [torusTwistMap, -neg_sub, circleTwist_neg abs_sqrt_three_sub_two_lt_one, ← mul_assoc])
  right_inv x := ext_coord (by simp [torusTwistMap]) (by
    have h := circleTwist_neg (ρ := -(√3 - 2))
      (by rw [abs_neg]; exact abs_sqrt_three_sub_two_lt_one) (secondCoord x)
    rw [neg_neg] at h
    simp [torusTwistMap, -neg_sub, ← mul_assoc, h])
  continuous_toFun := continuous_ofCoords continuous_firstCoord
    ((continuous_circleTwist abs_sqrt_three_sub_two_lt_one).comp
      (continuous_secondCoord.const_mul (-I))) _
  continuous_invFun := continuous_ofCoords continuous_firstCoord
    (((continuous_circleTwist (by rw [abs_neg]; exact abs_sqrt_three_sub_two_lt_one)).comp
      continuous_secondCoord).const_mul I) fun x => by
        rw [normSq_mul, normSq_I, one_mul]
        exact (congrArg _ (normSq_circleTwist (by
          rw [abs_neg]; exact abs_sqrt_three_sub_two_lt_one) _)).trans (normSq_firstCoord_add x)

lemma coords_torusPoint (θ φ : ℝ) :
    firstCoord (torusTwist (toSphereThree ((1 / √3) • torusPoint θ φ))) =
        (√3 / 2 : ℝ) * Circle.exp θ ∧
      secondCoord (torusTwist (toSphereThree ((1 / √3) • torusPoint θ φ))) =
        (1 / 2 : ℝ) * Circle.exp φ := by
  set x := toSphereThree ((1 / √3) • torusPoint θ φ)
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : √3 ≠ 0 := by positivity
  have hr : 0 < 2 + Real.cos φ := by linarith [Real.neg_one_le_cos φ]
  have hs : sqLength ((1 / √3) • torusPoint θ φ) + 1 = 4 * (2 + Real.cos φ) / 3 := by
    simp [sqLength, torusPoint]
    field_simp
    linear_combination (2 + Real.cos φ) ^ 2 * Real.sin_sq_add_cos_sq θ * 3 +
      Real.sin_sq_add_cos_sq φ * 3 - (4 * (2 + Real.cos φ) - 3) * h3
  have hx : x.1 = !₂[√3 / 2 * Real.cos θ, √3 / 2 * Real.sin θ,
      -(√3 * Real.sin φ) / (2 * (2 + Real.cos φ)), (1 + 2 * Real.cos φ) / (2 * (2 + Real.cos φ))] := by
    ext i
    simp only [x, toSphereThree, SphereThree.mk', hs,
      show sqLength ((1 / √3) • torusPoint θ φ) - 1 = (4 * (2 + Real.cos φ) - 6) / 3 by linarith]
    fin_cases i <;> simp [torusPoint] <;> field_simp <;> (try rw [h3]) <;> ring
  have hz : firstCoord x = (√3 / 2 : ℝ) * Circle.exp θ := by
    rw [Circle.coe_exp]
    apply Complex.ext <;>
      simp [firstCoord, hx, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have hw : secondCoord x = I * circleTwist (-(√3 - 2)) ((1 / 2 : ℝ) * Circle.exp φ) := by
    have hn : ‖((1 / 2 : ℝ) : ℂ) * Circle.exp φ‖ = 1 / 2 := by
      rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real]
      norm_num
    have hd := circleTwist_denom_ne (ρ := -(√3 - 2))
      (by rw [abs_neg]; exact abs_sqrt_three_sub_two_lt_one)
      (w := ((1 / 2 : ℝ) : ℂ) * Circle.exp φ) (mul_ne_zero (by norm_num) (by simp))
    rw [hn] at hd
    rw [circleTwist, hn, mul_div_assoc', eq_div_iff hd, Circle.coe_exp]
    apply Complex.ext <;>
      simp [secondCoord, hx, Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im] <;>
      field_simp
    · linear_combination (norm := ring_nf) Real.sin φ * Real.cos φ * h3
    · linear_combination (norm := ring_nf) (1 - Real.cos φ ^ 2) * h3 +
        (√3 ^ 2 - 2 * √3) * Real.sin_sq_add_cos_sq φ
  refine ⟨by simp [torusTwist, torusTwistMap, hz], ?_⟩
  show secondCoord (torusTwistMap x) = _
  rw [torusTwistMap, secondCoord_ofCoords, hw, ← mul_assoc, neg_mul, I_mul_I, neg_neg, one_mul]
  simpa using circleTwist_neg (ρ := -(√3 - 2))
    (by rw [abs_neg]; exact abs_sqrt_three_sub_two_lt_one) (((1 / 2 : ℝ) : ℂ) * Circle.exp φ)

end SphereThree

/-- The function `(2w)^p - (2z/√3)^q` on the sphere, with conjugates for negative `q`. -/
def torusKnotEquation (p : ℕ) (q : ℤ) (x : SphereThree) : ℂ :=
  ((2 : ℝ) * SphereThree.secondCoord x) ^ p -
    conjPow q ((2 / √3 : ℝ) * SphereThree.firstCoord x)

lemma continuous_torusKnotEquation (p : ℕ) (q : ℤ) : Continuous (torusKnotEquation p q) :=
  ((SphereThree.continuous_secondCoord.const_mul _).pow p).sub
    ((continuous_conjPow q).comp (SphereThree.continuous_firstCoord.const_mul _))

lemma torusKnotEquation_weightedRotation (p : ℕ) (q : ℤ) (u : Circle) (x : SphereThree) :
    torusKnotEquation p q (SphereThree.weightedRotation q p u x) =
      ((u ^ ((p : ℤ) * q) : Circle) : ℂ) * torusKnotEquation p q x := by
  have h1 : (((u ^ q : Circle) : ℂ)) ^ p = ((u ^ ((p : ℤ) * q) : Circle) : ℂ) := by
    rw [← Circle.coe_pow, ← zpow_natCast, ← zpow_mul, mul_comm]
  have h2 : conjPow q ((u ^ p : Circle) : ℂ) = ((u ^ ((p : ℤ) * q) : Circle) : ℂ) := by
    rw [conjPow_circle, ← zpow_natCast u p, ← zpow_mul]
  simp only [torusKnotEquation, SphereThree.weightedRotation, SphereThree.secondCoord_ofCoords,
    SphereThree.firstCoord_ofCoords]
  rw [mul_left_comm, mul_pow, h1, mul_left_comm, conjPow_mul, h2]
  ring

/-- The zeros of the equation are the orbit `(√3/2 ζ^p, 1/2 ζ^q)`. -/
theorem torusKnotEquation_eq_zero_iff {p : ℕ} (hp : 0 < p) {q : ℤ} (hpq : IsCoprime (p : ℤ) q)
    (x : SphereThree) : torusKnotEquation p q x = 0 ↔
      ∃ ζ : Circle, SphereThree.firstCoord x = (√3 / 2 : ℝ) * ((ζ ^ p : Circle) : ℂ) ∧
        SphereThree.secondCoord x = (1 / 2 : ℝ) * ((ζ ^ q : Circle) : ℂ) := by
  have h3 : √3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
  have h3' : (0 : ℝ) < √3 := by positivity
  set z := SphereThree.firstCoord x
  set w := SphereThree.secondCoord x
  constructor
  · intro h
    set A := ‖((2 / √3 : ℝ) : ℂ) * z‖ with hA
    set B := ‖((2 : ℝ) : ℂ) * w‖ with hB
    have hAB : B ^ p = A ^ q.natAbs := by
      rw [hA, hB, ← norm_pow, ← norm_conjPow]
      exact congrArg _ (sub_eq_zero.1 h)
    have hsum : 3 * A ^ 2 + B ^ 2 = 4 := by
      have := SphereThree.normSq_firstCoord_add x
      rw [Complex.normSq_eq_norm_sq, Complex.normSq_eq_norm_sq] at this
      rw [hA, hB, norm_mul, norm_mul, Complex.norm_real, Complex.norm_real, Real.norm_eq_abs,
        Real.norm_eq_abs, mul_pow, mul_pow, sq_abs, sq_abs, div_pow, h3]
      linear_combination 4 * this
    have hA0 : 0 ≤ A := norm_nonneg _
    have hB0 : 0 ≤ B := norm_nonneg _
    have hA1 : A = 1 := by
      rcases lt_trichotomy A 1 with hlt | heq | hgt
      · have hB1 : 1 < B := by nlinarith
        nlinarith [one_lt_pow₀ hB1 hp.ne', pow_le_one₀ (n := q.natAbs) hA0 hlt.le]
      · exact heq
      · have hB1 : B < 1 := by nlinarith
        nlinarith [pow_lt_one₀ hB0 hB1 hp.ne', one_le_pow₀ (n := q.natAbs) hgt.le]
    have hB1 : B = 1 := by rw [hA1] at hsum; nlinarith
    let u : Circle := ⟨((2 / √3 : ℝ) : ℂ) * z, mem_sphere_zero_iff_norm.2 hA1⟩
    let v : Circle := ⟨((2 : ℝ) : ℂ) * w, mem_sphere_zero_iff_norm.2 hB1⟩
    have huv : v ^ (p : ℤ) = u ^ q := by
      refine Circle.ext ?_
      rw [zpow_natCast, Circle.coe_pow, ← conjPow_circle]
      exact sub_eq_zero.1 h
    obtain ⟨a, b, hab⟩ := hpq
    have hu : u = (u ^ a * v ^ b) ^ p := by
      rw [← zpow_natCast, mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm b, zpow_mul v, huv,
        ← zpow_mul, ← zpow_add, mul_comm q b, hab, zpow_one]
    have hv : v = (u ^ a * v ^ b) ^ q := by
      rw [mul_zpow, ← zpow_mul, ← zpow_mul, mul_comm a, zpow_mul u, ← huv, ← zpow_mul,
        ← zpow_add, mul_comm (p : ℤ) a, hab, zpow_one]
    refine ⟨u ^ a * v ^ b, ?_, ?_⟩
    · rw [← hu]
      show z = _ * (((2 / √3 : ℝ) : ℂ) * z)
      rw [← mul_assoc, ← Complex.ofReal_mul, show √3 / 2 * (2 / √3) = 1 by field_simp]
      simp
    · rw [← hv]
      show w = _ * (((2 : ℝ) : ℂ) * w)
      rw [← mul_assoc, ← Complex.ofReal_mul]
      norm_num
  · rintro ⟨ζ, hz, hw⟩
    show (((2 : ℝ) : ℂ) * w) ^ p - conjPow q (((2 / √3 : ℝ) : ℂ) * z) = 0
    rw [hz, hw, ← mul_assoc, ← Complex.ofReal_mul, ← mul_assoc, ← Complex.ofReal_mul,
      show (2 : ℝ) * (1 / 2) = 1 by norm_num, show 2 / √3 * (√3 / 2) = 1 by field_simp,
      Complex.ofReal_one, one_mul, one_mul, sub_eq_zero, conjPow_circle, ← Circle.coe_pow,
      ← zpow_natCast, ← zpow_natCast, ← zpow_mul, ← zpow_mul, mul_comm]

/-- Isomorphic groups have central elements with no non-trivial power in the commutator subgroup
together. -/
theorem exists_mem_center_zpow_notMem_commutator_of_mulEquiv {G H : Type*} [Group G] [Group H]
    (e : G ≃* H) (h : ∃ z ∈ Subgroup.center G, ∀ n : ℤ, n ≠ 0 → z ^ n ∉ commutator G) :
    ∃ z ∈ Subgroup.center H, ∀ n : ℤ, n ≠ 0 → z ^ n ∉ commutator H := by
  obtain ⟨z, hz, hzc⟩ := h
  refine ⟨e z, Subgroup.mem_center_iff.2 fun b => e.symm.injective ?_, fun n hn hc => hzc n hn ?_⟩
  · simpa using Subgroup.mem_center_iff.1 hz (e.symm b)
  · have := Abelianization.commutator_subset_ker
      ((Abelianization.of (G := G)).comp e.symm.toMonoidHom) hc
    rw [MonoidHom.mem_ker] at this
    rw [← Abelianization.ker_of, MonoidHom.mem_ker]
    simpa using this

/-- Sets with ambient isotopic images have homeomorphic complements. -/
theorem nonempty_compl_homeomorph_of_image {X : Type*} [TopologicalSpace X] {A B : Set X}
    (h : X ≃ₜ X) (hAB : h '' A = B) : Nonempty (↥Aᶜ ≃ₜ ↥Bᶜ) :=
  ⟨h.subtype fun x => by rw [← hAB]; simp⟩

/-- The zero set of the equation is the twisted image of the torus knot. -/
theorem torusTwist_image_torusLink {p : ℕ} (hp : 0 < p) {q : ℤ} (hpq : IsCoprime (p : ℤ) q) :
    SphereThree.torusTwist ''
        (toSphereThree '' ((fun x => (1 / √3) • x) '' (Link.torusLink p q).image)) =
      {x | torusKnotEquation p q x = 0} := by
  have hd : Int.gcd p q = 1 := Int.isCoprime_iff_gcd_eq_one.1 hpq
  have hcurve : ∀ t : ℝ, Link.torusCurve p q 0 t =
      torusPoint (2 * π * (p : ℤ) * t) (2 * π * q * t) := fun t => by
    simp [Link.torusCurve, hd]
  have him : (Link.torusLink p q).image = range (Link.torusCurve p q 0) := by
    refine Subset.antisymm (iUnion_subset fun i => ?_) (subset_iUnion_of_subset ⟨0, by
      show 0 < Int.gcd p q
      rw [hd]; exact Nat.one_pos⟩ subset_rfl)
    have : (i : ℕ) = 0 := Nat.lt_one_iff.1 (lt_of_lt_of_eq i.isLt hd)
    show range (Link.torusCurve p q i) ⊆ _
    rw [this]
  rw [him, ← range_comp, ← range_comp, ← range_comp]
  ext x
  simp only [mem_range, Function.comp_apply, hcurve, mem_ofPred_eq,
    torusKnotEquation_eq_zero_iff hp hpq]
  have hexp : ∀ (n : ℤ) (t : ℝ), Circle.exp (2 * π * n * t) = Circle.exp (2 * π * t) ^ n :=
    fun n t => by rw [← Circle.exp_zsmul, zsmul_eq_mul]; congr 1; ring
  constructor
  · rintro ⟨t, rfl⟩
    obtain ⟨e1, e2⟩ := SphereThree.coords_torusPoint (2 * π * (p : ℤ) * t) (2 * π * q * t)
    exact ⟨Circle.exp (2 * π * t), by rw [e1, hexp, zpow_natCast], by rw [e2, hexp]⟩
  · rintro ⟨ζ, h1, h2⟩
    obtain ⟨s, rfl⟩ := Circle.exp_surjective ζ
    refine ⟨s / (2 * π), ?_⟩
    obtain ⟨e1, e2⟩ := SphereThree.coords_torusPoint (2 * π * (p : ℤ) * (s / (2 * π)))
      (2 * π * q * (s / (2 * π)))
    have hs : 2 * π * (s / (2 * π)) = s := by field_simp
    rw [hexp, hs] at e1 e2
    exact SphereThree.ext_coord (by rw [e1, h1, zpow_natCast]) (by rw [e2, h2])

/-- For `p > 0` and `q ≠ 0` the group of the `(p, q)` torus knot has a central element with no
non-trivial power in the commutator subgroup. -/
theorem exists_mem_center_zpow_notMem_commutator_torusLink {p : ℕ} (hp : 0 < p) {q : ℤ} (hq : q ≠ 0)
    (hpq : IsCoprime (p : ℤ) q) (x : ↥((Link.torusLink p q).sphereImage)ᶜ) :
    ∃ z ∈ Subgroup.center (knotGroup (Link.torusLink p q).sphereImage x),
      ∀ n : ℤ, n ≠ 0 → z ^ n ∉ commutator (knotGroup (Link.torusLink p q).sphereImage x) := by
  obtain ⟨h, -, hh⟩ := areAmbientIsotopic_image_toSphereThree_smul
    (show (0 : ℝ) < 1 / √3 by positivity) (Link.torusLink p q).image
  let Z : Set SphereThree := {y | torusKnotEquation p q y = 0}
  obtain ⟨e⟩ := nonempty_compl_homeomorph_of_image
    (A := (Link.torusLink p q).sphereImage) (B := Z) (h.trans SphereThree.torusTwist)
    ((image_comp SphereThree.torusTwist h _).trans (by
      rw [Link.sphereImage, hh]
      exact torusTwist_image_torusLink hp hpq))
  obtain ⟨φ⟩ := ContinuousMap.HomotopyEquiv.nonempty_fundamentalGroup_mulEquiv e.toHomotopyEquiv x
  refine exists_mem_center_zpow_notMem_commutator_of_mulEquiv φ.symm ?_
  have hne : ∀ y : ↥Zᶜ, torusKnotEquation p q y.1 ≠ 0 := fun y => y.2
  let g₀ : C(↥Zᶜ, Circle) :=
    ⟨fun y => ⟨torusKnotEquation p q y.1 / (‖torusKnotEquation p q y.1‖ : ℂ),
      mem_sphere_zero_iff_norm.2 (by simp [hne y])⟩,
      (((continuous_torusKnotEquation p q).comp continuous_subtype_val).div
        (Complex.continuous_ofReal.comp
          ((continuous_torusKnotEquation p q).comp continuous_subtype_val).norm)
        fun y => by simpa using hne y).subtype_mk _⟩
  let Φ : C(Circle × ↥Zᶜ, ↥Zᶜ) :=
    ⟨fun a => ⟨SphereThree.weightedRotation q p a.1 a.2.1, fun hmem => hne a.2 <| by
        have h0 : torusKnotEquation p q (SphereThree.weightedRotation q p a.1 a.2.1) = 0 := hmem
        rw [torusKnotEquation_weightedRotation] at h0
        exact (mul_eq_zero.1 h0).resolve_left (Circle.coe_ne_zero _)⟩, by
      refine Continuous.subtype_mk (SphereThree.continuous_ofCoords
        (Continuous.mul ?_ (SphereThree.continuous_firstCoord.comp
          (continuous_subtype_val.comp continuous_snd)))
        (Continuous.mul ?_ (SphereThree.continuous_secondCoord.comp
          (continuous_subtype_val.comp continuous_snd))) _) _
      · exact continuous_subtype_val.comp ((continuous_pow (M := Circle) p).comp continuous_fst)
      · exact continuous_subtype_val.comp ((continuous_zpow (G := Circle) q).comp continuous_fst)⟩
  have hΦ : ∀ y, Φ (1, y) = y := fun y =>
    Subtype.ext (SphereThree.ext_coord (by simp [Φ, SphereThree.weightedRotation])
      (by simp [Φ, SphereThree.weightedRotation]))
  let y := e.toHomotopyEquiv x
  have hg : ∀ u : Circle, g₀ (Φ (u, y)) = u ^ ((p : ℤ) * q) * g₀ y := fun u => by
    refine Circle.ext ?_
    rw [Circle.coe_mul]
    show torusKnotEquation p q (SphereThree.weightedRotation q p u y.1) /
      (‖torusKnotEquation p q (SphereThree.weightedRotation q p u y.1)‖ : ℂ) = _
    rw [torusKnotEquation_weightedRotation, norm_mul, Circle.norm_coe, one_mul, mul_div_assoc]
    rfl
  exact exists_mem_center_zpow_notMem_commutator Φ hΦ ⟨fun a => g₀ a * (g₀ y)⁻¹, by fun_prop⟩
    (x := y) (mul_inv_cancel _) (k := (p : ℤ) * q)
    (mul_ne_zero (by exact_mod_cast hp.ne') hq) fun u => by
      show g₀ (Φ (u, y)) * (g₀ y)⁻¹ = _
      rw [hg, mul_inv_cancel_right]

end Canon

end
