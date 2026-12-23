/-
The key chain link with three components and the manifolds with Seifert blocks obtained by
surgery on it.
-/
import Canon.Lemmas.Manifold3.OrientedSurgeryExists
import Canon.Lemmas.Manifold3.SeifertBlocks.Basic
import Canon.Lemmas.Manifold3.SeifertBlocks.KeyChainMaps

/-!
# Surgery on the key chain

The key chain consists of the great circle `z₂ = 0` of the 3-sphere and the two circles
`z₁ = 0` and `z₁ = 3/16`.  Off the link the sphere is the pants times the circle in the
coordinates of `Manifold3.KeyChain.sphereCoord`, so every surgery on the link has Seifert blocks.

## Main definitions and results

* `Manifold3.KeyChain.link`, `Manifold3.KeyChain.tube`: the link and its tube.
* `Manifold3.KeyChain.exists_seifertBlocks`: for all data of determinant one there is a closed
  oriented manifold with these Seifert blocks.
-/

open Set Metric Module Function Topology
open scoped Manifold ContDiff
open Manifold3.SeifertBlocks (domain ring outerRadius innerRadius)

noncomputable section

namespace Manifold3.KeyChain

/-- The coordinates describe a point of the sphere once, up to periods. -/
theorem sphereCoord_eq_iff {φ φ' : ℝ} {z z' : ℂ} (hz : ‖z‖ < 4) (hz' : ‖z'‖ < 4) :
    sphereCoord (φ, z) = sphereCoord (φ', z') ↔
      z = z' ∧ ∃ k : ℤ, φ - φ' = k * (2 * Real.pi) := by
  rw [← Subtype.coe_inj, coe_sphereCoord hz, coe_sphereCoord hz']
  constructor
  · intro h
    have h' : ∀ i, coordFun (φ, z) i = coordFun (φ', z') i := fun i => by rw [h]
    have h0 := h' 0
    have h1 := h' 1
    have h2 := h' 2
    have h3 := h' 3
    simp only [coordFun, Matrix.cons_val] at h0 h1 h2 h3
    obtain rfl : z = z' := Complex.ext (by linarith) (by linarith)
    refine ⟨rfl, ?_⟩
    have hr := (Real.sqrt_pos.2 (radicand_pos hz)).ne'
    obtain ⟨k, hk⟩ := Real.Angle.angle_eq_iff_two_pi_dvd_sub.1
      (Real.Angle.cos_sin_inj (mul_left_cancel₀ hr h2) (mul_left_cancel₀ hr h3))
    exact ⟨k, by linarith⟩
  · rintro ⟨rfl, k, hk⟩
    obtain rfl : φ = φ' + k * (2 * Real.pi) := by linarith
    simp [coordFun, Real.cos_add_int_mul_two_pi, Real.sin_add_int_mul_two_pi]

/-- The exchanged coordinates describe a point of the sphere once, up to periods. -/
theorem coSphereCoord_eq_iff {φ φ' : ℝ} {z z' : ℂ} (hz : ‖z‖ < 4) (hz' : ‖z'‖ < 4) :
    coSphereCoord (φ, z) = coSphereCoord (φ', z') ↔
      z = z' ∧ ∃ k : ℤ, φ - φ' = k * (2 * Real.pi) := by
  rw [← sphereCoord_eq_iff hz hz', ← Subtype.coe_inj, ← Subtype.coe_inj, coe_sphereCoord hz,
    coe_sphereCoord hz', coe_coSphereCoord hz, coe_coSphereCoord hz',
    Manifold.swapPairs.injective.eq_iff]

/-- The centres of the discs around the three circles. -/
def centre : Fin 3 → ℂ := ![0, 0, ((3 / 4 : ℝ) : ℂ)]

/-- The factors of the squashing maps of the three tubes. -/
def factor : Fin 3 → ℝ := ![4 * √6, 1 / (2 * √2), 1 / (2 * √2)]

/-- The exponents of the squashing maps of the three tubes. -/
def weight : Fin 3 → ℝ := ![7, 1, 1]

/-- The disc coordinate of the `i`-th tube. -/
def discPoint (i : Fin 3) (x : ℝ × ℂ) : ℝ × ℂ :=
  (x.1, centre i + squash (factor i) (weight i) x.2)

/-- The three tubes of the key chain. -/
def tubeFun (i : Fin 3) (x : ℝ × ℂ) : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1 :=
  ![coSphereCoord, sphereCoord, sphereCoord] i (discPoint i x)

/-- The factors are positive. -/
theorem factor_pos (i : Fin 3) : 0 < factor i := by
  fin_cases i <;> simp [factor]

/-- The exponents are positive. -/
theorem weight_pos (i : Fin 3) : 0 < weight i := by
  fin_cases i <;> simp [weight]

/-- A squashed point around the outer circle has norm below `19/5`, around an inner one below
`3/8`. -/
theorem norm_squash_lt (w : ℂ) : ‖squash (4 * √6) 7 w‖ < 19 / 5 ∧
    ‖squash (1 / (2 * √2)) 1 w‖ < 3 / 8 := by
  have h6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  have h2 : √2 ^ 2 = (2 : ℝ) := Real.sq_sqrt (by norm_num)
  have a := norm_squash_sq_lt (k := 4 * √6) (m := 7) (by positivity) (by norm_num) w
  have b := norm_squash_sq_lt (k := 1 / (2 * √2)) (m := 1) (by positivity) one_pos w
  rw [mul_pow, h6] at a
  rw [div_pow, mul_pow, h2] at b
  constructor <;> nlinarith [norm_nonneg (squash (4 * √6) 7 w),
    norm_nonneg (squash (1 / (2 * √2)) 1 w)]

/-- The disc coordinates lie where the coordinates describe the sphere. -/
theorem norm_discPoint_lt (i : Fin 3) (x : ℝ × ℂ) : ‖(discPoint i x).2‖ < 4 := by
  obtain ⟨h1, h2⟩ := norm_squash_lt x.2
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  revert i
  rw [Fin.forall_fin_succ, Fin.forall_fin_succ, Fin.forall_fin_one]
  simp only [discPoint, centre, factor, weight, Fin.succ_zero_eq_one, Fin.succ_one_eq_two,
    Matrix.cons_val, zero_add]
  refine ⟨by linarith, by linarith, ?_⟩
  have := norm_add_le ((3 / 4 : ℝ) : ℂ) (squash (1 / (2 * √2)) 1 x.2)
  linarith

/-- The disc coordinates are smooth. -/
theorem contDiff_discPoint (i : Fin 3) : ContDiff ℝ ∞ (discPoint i) :=
  contDiff_fst.prodMk
    (contDiff_const.add ((contDiff_squash (weight_pos i).le).comp contDiff_snd))

/-- The tubes are smooth. -/
theorem contMDiff_tubeFun (i : Fin 3) : ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (tubeFun i) := fun x => by
  have h := norm_discPoint_lt i x
  have hs : ∀ j : Fin 3,
      ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (![coSphereCoord, sphereCoord, sphereCoord] j)
        (discPoint i x) := by
    intro j
    fin_cases j
    exacts [contMDiffAt_coSphereCoord h, contMDiffAt_sphereCoord h, contMDiffAt_sphereCoord h]
  exact (hs i).comp x (contDiff_discPoint i).contMDiff.contMDiffAt

/-- The tubes preserve orientation. -/
theorem preserves_tubeFun (i : Fin 3) :
    (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (tubeFun i) := fun x => by
  have h := norm_discPoint_lt i x
  have hs : ∀ j : Fin 3,
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        (Manifold.sphereOrientation 3) (![coSphereCoord, sphereCoord, sphereCoord] j)
        (discPoint i x) ∧
      MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (![coSphereCoord, sphereCoord, sphereCoord] j)
        (discPoint i x) := by
    intro j
    fin_cases j
    exacts [⟨preservesAt_coSphereCoord h,
        (contMDiffAt_coSphereCoord h).mdifferentiableAt (by simp)⟩,
      ⟨preservesAt_sphereCoord h, (contMDiffAt_sphereCoord h).mdifferentiableAt (by simp)⟩,
      ⟨preservesAt_sphereCoord h, (contMDiffAt_sphereCoord h).mdifferentiableAt (by simp)⟩]
  exact (hs i).1.comp (preservesAt_squash (factor_pos i) (weight_pos i).le (centre i) x) (hs i).2
    ((contDiff_discPoint i).differentiable (by simp) x).mdifferentiableAt

/-- The differential of a tube is injective. -/
theorem mfderiv_tubeFun_injective (i : Fin 3) (x : ℝ × ℂ) :
    Injective (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (tubeFun i) x) := by
  obtain ⟨A, hA, -⟩ := preserves_tubeFun i x
  exact fun u v h => A.injective (by rw [hA, hA]; exact h)

/-- A point of the outer tube is no point of an inner one. -/
theorem coSphereCoord_ne {t s : ℝ} {v z : ℂ} (hv : ‖v‖ < 19 / 5) (hz : ‖z‖ < 6 / 5) :
    coSphereCoord (t, v) ≠ sphereCoord (s, z) := by
  intro h
  have h' := congrArg Subtype.val h
  rw [coe_coSphereCoord (show ‖((t, v) : ℝ × ℂ).2‖ < 4 by simp; linarith),
    coe_sphereCoord (show ‖((s, z) : ℝ × ℂ).2‖ < 4 by simp; linarith)] at h'
  have h0 : Manifold.swapPairs (coordFun (t, v)) 0 = coordFun (s, z) 0 := by rw [h']
  have h1 : Manifold.swapPairs (coordFun (t, v)) 1 = coordFun (s, z) 1 := by rw [h']
  simp only [Manifold.swapPairs_apply, coordFun, Matrix.cons_val] at h0 h1
  have hr := Real.sq_sqrt (radicand_pos (show ‖v‖ < 4 by linarith)).le
  have e : ∀ w : ℂ, ‖w‖ ^ 2 = w.re ^ 2 + w.im ^ 2 := fun w => by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
    ring
  have hsum : 1 - (v.re ^ 2 + v.im ^ 2) / 16 = (z.re ^ 2 + z.im ^ 2) / 16 := by
    have hcs := Real.cos_sq_add_sin_sq t
    set r := √(1 - (v.re ^ 2 + v.im ^ 2) / 16)
    rw [← hr]
    linear_combination (r * Real.cos t + z.re / 4) * h0 + (r * Real.sin t + z.im / 4) * h1 -
      r ^ 2 * hcs
  nlinarith [e v, e z, norm_nonneg v, norm_nonneg z]

/-- Two points of the tubes agree only if they agree in one tube up to periods. -/
theorem tubeFun_eq (i j : Fin 3) (s t : ℝ) (w w' : ℂ) (h : tubeFun i (s, w) = tubeFun j (t, w')) :
    i = j ∧ w = w' ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
  obtain ⟨a1, a2⟩ := norm_squash_lt w
  obtain ⟨b1, b2⟩ := norm_squash_lt w'
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ = 3 / 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
  have a3 := norm_add_le ((3 / 4 : ℝ) : ℂ) (squash (1 / (2 * √2)) 1 w)
  have b3 := norm_add_le ((3 / 4 : ℝ) : ℂ) (squash (1 / (2 * √2)) 1 w')
  have hno : ∀ v v' : ℂ, ‖v‖ < 3 / 8 → ‖v'‖ < 3 / 8 → v ≠ ((3 / 4 : ℝ) : ℂ) + v' := by
    intro v v' hv hv' he
    have := norm_sub_norm_le ((3 / 4 : ℝ) : ℂ) (-v')
    rw [sub_neg_eq_add, norm_neg, ← he, h34] at this
    linarith
  have hinj : ∀ l, Injective (squash (factor l) (weight l)) := fun l =>
    squash_injective (factor_pos l).ne' (weight_pos l).le
  obtain rfl : i = j := by
    by_contra hij
    fin_cases i <;> fin_cases j <;>
      simp only [tubeFun, discPoint, centre, factor, weight, Fin.zero_eta, Fin.mk_one,
        Fin.reduceFinMk, Matrix.cons_val, zero_add, not_true_eq_false] at h hij
    · exact coSphereCoord_ne a1 (by linarith) h
    · exact coSphereCoord_ne a1 (by linarith) h
    · exact coSphereCoord_ne b1 (by linarith) h.symm
    · obtain ⟨he, -⟩ := (sphereCoord_eq_iff (by linarith) (by linarith)).1 h
      exact hno _ _ a2 b2 he
    · exact coSphereCoord_ne b1 (by linarith) h.symm
    · obtain ⟨he, -⟩ := (sphereCoord_eq_iff (by linarith) (by linarith)).1 h
      exact hno _ _ b2 a2 he.symm
  have hl := norm_discPoint_lt i (s, w)
  have hl' := norm_discPoint_lt i (t, w')
  have key : centre i + squash (factor i) (weight i) w = centre i + squash (factor i) (weight i) w'
      ∧ ∃ k : ℤ, s - t = k * (2 * Real.pi) := by
    fin_cases i
    · exact (coSphereCoord_eq_iff hl hl').1 h
    · exact (sphereCoord_eq_iff hl hl').1 h
    · exact (sphereCoord_eq_iff hl hl').1 h
  exact ⟨rfl, hinj i (add_left_cancel key.1), key.2⟩

/-- The tubes are periodic. -/
theorem tubeFun_add_two_pi (i : Fin 3) (t : ℝ) (w : ℂ) :
    tubeFun i (t + 2 * Real.pi, w) = tubeFun i (t, w) := by
  have hl := norm_discPoint_lt i (t, w)
  fin_cases i
  · exact (coSphereCoord_eq_iff hl hl).2 ⟨rfl, 1, by simp⟩
  · exact (sphereCoord_eq_iff hl hl).2 ⟨rfl, 1, by simp⟩
  · exact (sphereCoord_eq_iff hl hl).2 ⟨rfl, 1, by simp⟩

/-- The smoothness of the tubes, for the product model of `ℝ × ℂ`. -/
theorem contMDiff_tubeFun_prod (i : Fin 3) :
    ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) ∞ (tubeFun i) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact contMDiff_tubeFun i

/-- The injectivity of the differential of a tube, for the product model of `ℝ × ℂ`. -/
theorem mfderiv_tubeFun_prod_injective (i : Fin 3) (x : ℝ × ℂ) :
    Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 3) (tubeFun i) x) := by
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact mfderiv_tubeFun_injective i x

/-- The key chain with three components. -/
def link : Knot.Link (𝓡 3) (sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) 3 where
  toFun i t := tubeFun i (t, 0)
  contMDiff' i := (contMDiff_tubeFun i).comp (contDiff_id.prodMk contDiff_const).contMDiff
  periodic' i t := tubeFun_add_two_pi i t 0
  mfderiv_ne_zero' i t :=
    Knot.Tube.mfderiv_comp_ne_zero (contMDiff_tubeFun_prod i) (hasDerivAt_id t)
      (hasDerivAt_const t (0 : ℂ)) (Or.inl one_ne_zero) (mfderiv_tubeFun_prod_injective i _)
  injective' i j s t h := ⟨(tubeFun_eq i j s t 0 0 h).1, (tubeFun_eq i j s t 0 0 h).2.2⟩

/-- The tube of the key chain. -/
def tube : Knot.Tube link where
  toFun := tubeFun
  contMDiff' := contMDiff_tubeFun_prod
  periodic' := tubeFun_add_two_pi
  mfderiv_injective' := mfderiv_tubeFun_prod_injective
  injective' := tubeFun_eq
  core' _ _ := rfl

/-- The pants lie in the complement of the link. -/
theorem sphereCoord_mem_complement {φ : ℝ} {z : ℂ} (hz : z ∈ domain) :
    sphereCoord (φ, z) ∈ link.complement := by
  obtain ⟨hz4, hne⟩ := hz
  rw [mem_ball_zero_iff] at hz4
  simp only [mem_insert_iff, mem_singleton_iff, not_or] at hne
  rw [link.mem_complement]
  intro i t h
  have h34 : ‖((3 / 4 : ℝ) : ℂ)‖ < 4 := by
    rw [Complex.norm_real, Real.norm_of_nonneg (by norm_num)]
    norm_num
  change tubeFun i (t, 0) = _ at h
  fin_cases i <;> simp [tubeFun, discPoint, centre, squash_zero] at h
  · have h' := congrArg Subtype.val h
    rw [coe_coSphereCoord (by simp), coe_sphereCoord (show ‖((φ, z) : ℝ × ℂ).2‖ < 4 from hz4)]
      at h'
    have h2 : Manifold.swapPairs (coordFun (t, 0)) 2 = coordFun (φ, z) 2 := by rw [h']
    have h3 : Manifold.swapPairs (coordFun (t, 0)) 3 = coordFun (φ, z) 3 := by rw [h']
    simp [Manifold.swapPairs_apply, coordFun, (Real.sqrt_pos.2 (radicand_pos hz4)).ne'] at h2 h3
    have := Real.cos_sq_add_sin_sq φ
    simp [h2, h3] at this
  · exact hne.1 ((sphereCoord_eq_iff (by simp) hz4).1 h).1.symm
  · exact hne.2 (by push_cast; exact ((sphereCoord_eq_iff (by simpa using h34) hz4).1 h).1.symm)

/-- Every point of the sphere is on the pants or on the link. -/
theorem exists_sphereCoord_eq (x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) :
    (∃ φ, ∃ z ∈ domain, sphereCoord (φ, z) = x) ∨ ∃ i t, link i t = x := by
  set a : ℂ := ⟨x.1 0, x.1 1⟩ with ha
  set b : ℂ := ⟨x.1 2, x.1 3⟩ with hb
  have hx : ‖a‖ ^ 2 + ‖b‖ ^ 2 = 1 := by
    have h := congrArg (· ^ 2) (mem_sphere_zero_iff_norm.1 x.2)
    simp only [one_pow, EuclideanSpace.norm_sq_eq, Fin.sum_univ_four, Real.norm_eq_abs,
      sq_abs] at h
    rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
      Complex.normSq_apply]
    simp only [ha, hb]
    linarith
  by_cases hb0 : b = 0
  · refine Or.inr ⟨0, Complex.arg a, ?_⟩
    have ha1 : ‖a‖ = 1 := by
      rw [hb0] at hx
      simpa [sq_eq_one_iff, (by linarith [norm_nonneg a] : ‖a‖ ≠ -1)] using hx
    have hc := Complex.norm_mul_cos_arg a
    have hs := Complex.norm_mul_sin_arg a
    rw [ha1, one_mul] at hc hs
    have hb' := Complex.ext_iff.1 hb0
    change tubeFun 0 (Complex.arg a, 0) = x
    refine Subtype.ext ?_
    simp [tubeFun, discPoint, centre, squash_zero, coe_coSphereCoord]
    ext i
    fin_cases i <;> simp [Manifold.swapPairs_apply, coordFun, hc, hs]
    · simp [ha]
    · simp [ha]
    · exact hb'.1.symm
    · exact hb'.2.symm
  have hb1 : 0 < ‖b‖ := norm_pos_iff.2 hb0
  have hz : ‖(4 : ℂ) * a‖ < 4 := by
    rw [norm_mul]
    norm_num
    nlinarith [norm_nonneg a]
  have he : sphereCoord (Complex.arg b, 4 * a) = x := by
    refine Subtype.ext ?_
    rw [coe_sphereCoord (show ‖((Complex.arg b, 4 * a) : ℝ × ℂ).2‖ < 4 from hz)]
    have hr : √(1 - (((4 : ℂ) * a).re ^ 2 + ((4 : ℂ) * a).im ^ 2) / 16) = ‖b‖ := by
      rw [← Real.sqrt_sq hb1.le, show ‖b‖ ^ 2 = 1 - ‖a‖ ^ 2 by linarith,
        ← Complex.normSq_eq_norm_sq, Complex.normSq_apply]
      congr 1
      simp
      ring
    have hc := Complex.norm_mul_cos_arg b
    have hs := Complex.norm_mul_sin_arg b
    ext i
    fin_cases i <;> simp only [coordFun, hr, Matrix.cons_val, Fin.zero_eta, Fin.mk_one,
      Fin.reduceFinMk]
    · simp [ha]
    · simp [ha]
    · rw [hc]
    · rw [hs]
  by_cases h0 : a = 0
  · refine Or.inr ⟨1, Complex.arg b, ?_⟩
    change tubeFun 1 (Complex.arg b, 0) = x
    rw [h0, mul_zero] at he
    simpa [tubeFun, discPoint, centre, squash_zero] using he
  by_cases h34 : (4 : ℂ) * a = ((3 / 4 : ℝ) : ℂ)
  · refine Or.inr ⟨2, Complex.arg b, ?_⟩
    change tubeFun 2 (Complex.arg b, 0) = x
    rw [h34] at he
    simpa [tubeFun, discPoint, centre, squash_zero] using he
  exact Or.inl ⟨_, _,
    ⟨mem_ball_zero_iff.2 hz, fun h => h.elim (mul_ne_zero (by norm_num) h0) h34⟩,
    he⟩

/-- The outer tube in the coordinates of the pants. -/
theorem tubeFun_zero_exp (χ u φ : ℝ) :
    tubeFun 0 (χ, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I)) =
      sphereCoord (φ, ring 0 u χ) := by
  have hR := SeifertBlocks.outerRadius_mem u
  have h1 := norm_discPoint_lt 0 (χ, Complex.exp ((u : ℂ) + (φ : ℂ) * Complex.I))
  have hn : ‖ring 0 u χ‖ < 4 := mem_ball_zero_iff.1 (SeifertBlocks.ring_mem_domain 0 u χ).1
  refine Subtype.ext ?_
  simp only [tubeFun, discPoint, centre, factor, weight, Matrix.cons_val, zero_add] at h1 ⊢
  rw [coe_coSphereCoord h1, coe_sphereCoord (show ‖((φ, ring 0 u χ) : ℝ × ℂ).2‖ < 4 from hn),
    squash_exp]
  have hD : 0 < 1 + 7 * Real.exp u ^ 2 := by positivity
  have h6 : √6 ^ 2 = (6 : ℝ) := Real.sq_sqrt (by norm_num)
  set K := 4 * √6 * Real.exp u / √(1 + 7 * Real.exp u ^ 2) with hK
  have hK0 : 0 ≤ K := by positivity
  have hKsq : K ^ 2 = 16 * (6 * Real.exp u ^ 2 / (1 + 7 * Real.exp u ^ 2)) := by
    rw [hK, div_pow, mul_pow, mul_pow, h6, Real.sq_sqrt hD.le]
    ring
  have hRsq : (outerRadius u / 4) ^ 2 = (1 + Real.exp u ^ 2) / (1 + 7 * Real.exp u ^ 2) := by
    rw [outerRadius, mul_div_cancel_left₀ _ four_ne_zero, Real.sq_sqrt (by positivity)]
  have e1 : √(1 - K ^ 2 / 16) = outerRadius u / 4 := by
    rw [← Real.sqrt_sq (show 0 ≤ outerRadius u / 4 by linarith [hR.1]), hKsq, hRsq]
    congr 1
    field_simp
    ring
  have e2 : √(1 - outerRadius u ^ 2 / 16) = K / 4 := by
    rw [← Real.sqrt_sq (show 0 ≤ K / 4 by positivity), div_pow, hKsq,
      show outerRadius u ^ 2 / 16 = (outerRadius u / 4) ^ 2 by ring, hRsq]
    congr 1
    field_simp
    ring
  have e : ∀ (c s : ℝ), ((c : ℂ) * Complex.exp ((s : ℂ) * Complex.I)).re = c * Real.cos s ∧
      ((c : ℂ) * Complex.exp ((s : ℂ) * Complex.I)).im = c * Real.sin s := fun c s => by
    simp [Complex.exp_ofReal_mul_I_re, Complex.exp_ofReal_mul_I_im]
  have q : ∀ (c s : ℝ), (c * Real.cos s) ^ 2 + (c * Real.sin s) ^ 2 = c ^ 2 := fun c s => by
    linear_combination c ^ 2 * Real.cos_sq_add_sin_sq s
  ext i
  fin_cases i <;>
    simp only [Manifold.swapPairs_apply, coordFun, ring, Matrix.cons_val, Fin.zero_eta,
      Fin.mk_one, Fin.reduceFinMk, (e _ _).1, (e _ _).2, q, e1, e2] <;> ring

/-- An inner tube in the coordinates of the pants. -/
theorem tubeFun_exp_of_ne_zero {i : Fin 3} (hi : i ≠ 0) (φ u χ : ℝ) :
    tubeFun i (φ, Complex.exp ((u : ℂ) + ((-χ : ℝ) : ℂ) * Complex.I)) =
      sphereCoord (φ, ring i u χ) := by
  have h : 1 / (2 * √2) * Real.exp u / √(1 + 1 * Real.exp u ^ 2) = innerRadius u := by
    rw [innerRadius, one_mul, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  fin_cases i
  · exact absurd rfl hi
  all_goals
    simp only [tubeFun, discPoint, centre, factor, weight, ring, Fin.mk_one,
      Fin.reduceFinMk, Matrix.cons_val, zero_add, squash_exp, h]
    rw [Complex.ofReal_neg]

/-- **Seifert blocks from surgery on the key chain.**  For all data of determinant one there is a
closed oriented manifold with these Seifert blocks. -/
theorem exists_seifertBlocks (α β a b : Fin 3 → ℤ) (h : ∀ i, α i * b i - β i * a i = 1) :
    ∃ (M : Type) (_ : TopologicalSpace M) (_ : T2Space M) (_ : CompactSpace M)
      (_ : ChartedSpace (EuclideanSpace ℝ (Fin 3)) M) (_ : IsManifold (𝓡 3) ∞ M)
      (o : Manifold.Orientation (𝓡 3) M), Nonempty (SeifertBlocks o α β a b) := by
  let S : Fin 3 → ℤ := ![b 0, -a 1, -a 2]
  let Q : Fin 3 → ℤ := ![β 0, -α 1, -α 2]
  let R : Fin 3 → ℤ := ![a 0, b 1, b 2]
  let P : Fin 3 → ℤ := ![α 0, β 1, β 2]
  have hdet : ∀ i, S i * P i - Q i * R i = 1 := by
    intro i
    have := h i
    fin_cases i <;> simp [S, P, Q, R] at this ⊢ <;> linarith
  have hT : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      (Manifold.sphereOrientation 3) (tube i) := preserves_tubeFun
  set D := surgeryRegluing tube P Q R S hdet
  have hD : D.IsSmooth (𝓡 3) ∞ := isSmooth_surgeryRegluing tube P Q R S hdet
  have hD1 : D.IsSmooth (𝓡 3) 1 :=
    ⟨fun y hU hZ => (hD.1 y hU hZ).of_le (by simp), fun y hU hZ => (hD.2 y hU hZ).of_le (by simp)⟩
  obtain ⟨oM, hoU, hoZ⟩ := Manifold.Regluing.exists_orientation hD1 (Manifold.sphereOrientation 3)
    fun y hU hZ => by
      obtain ⟨i, x, rfl⟩ := (mem_complement_and_mem_tubeOpens_iff tube).1 ⟨hU, hZ⟩
      exact preservesAt_surgeryMap tube hT (fun i => by rw [hdet i]; exact one_pos) i x
  -- the pants, as a map into the complement of the link
  let base : D.U :=
    ⟨_, sphereCoord_mem_complement (φ := 0) (SeifertBlocks.ring_mem_domain 0 0 0)⟩
  classical
  let g : ℝ × ℂ → D.U := fun x => if hx : sphereCoord x ∈ D.U then ⟨_, hx⟩ else base
  have hg : ∀ x : ℝ × ℂ, x.2 ∈ domain → (g x : sphere (0 : EuclideanSpace ℝ (Fin 4)) 1) =
      sphereCoord x := fun x hx => by
    have : sphereCoord x ∈ D.U := sphereCoord_mem_complement (φ := x.1) (z := x.2) hx
    simp only [g, dif_pos this]
  have hnear : ∀ x : ℝ × ℂ, x.2 ∈ domain →
      Subtype.val ∘ g =ᶠ[nhds x] sphereCoord ∧
        (fun x => (⟨sphereCoord x⟩ : D.Space)) =ᶠ[nhds x] D.inU ∘ g := fun x hx => by
    have hn := (SeifertBlocks.isOpen_domain.preimage continuous_snd).mem_nhds hx
    refine ⟨by filter_upwards [hn] with y hy using hg y hy, ?_⟩
    filter_upwards [hn] with y hy
    exact congrArg Manifold.Regluing.Space.mk (hg y hy).symm
  have hgd : ∀ x : ℝ × ℂ, x.2 ∈ domain → ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ g x := by
    intro x hx
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (Subtype.val ∘ g) x :=
      (contMDiffAt_sphereCoord (mem_ball_zero_iff.1 hx.1)).congr_of_eventuallyEq (hnear x hx).1
    have h3 : ContinuousAt g x := Topology.IsInducing.subtypeVal.continuousAt_iff.2 h2.continuousAt
    exact ((Manifold.isLocalDiffeomorph_subtype_val (I := 𝓡 3) (n := ∞) D.U
      (g x)).contMDiffAt_comp_iff_left h3).1 h2
  have hgo : ∀ x : ℝ × ℂ, x.2 ∈ domain →
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
        ((Manifold.sphereOrientation 3).restrictOpens D.U) g x := fun x hx =>
    Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (o'' := Manifold.sphereOrientation 3)
      ((Manifold.sphereOrientation 3).restrictOpens_preserves D.U _)
      ((preservesAt_sphereCoord (mem_ball_zero_iff.1 hx.1)).congr_of_eventuallyEq
        (hnear x hx).1.symm)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((hgd x hx).mdifferentiableAt (by simp))
  -- the solid tori
  let C : Fin 3 → (ℝ × ℂ) →L[ℝ] (ℝ × ℂ) :=
    ![ContinuousLinearMap.id ℝ _,
      (-ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ),
      (-ContinuousLinearMap.id ℝ ℝ).prodMap (Complex.conjCLE : ℂ →L[ℝ] ℂ)]
  have hC : ∀ i x, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).PreservesAt
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex) (C i) x := fun i x => by
    refine Manifold.Orientation.preservesAt_ofModel_of_det_pos _ ?_
    rw [(C i).fderiv]
    change 0 < LinearMap.det (C i : (ℝ × ℂ) →ₗ[ℝ] (ℝ × ℂ))
    rw [det_eq_det_matrix, Matrix.det_fin_three]
    fin_cases i <;> simp [C, realComplexBasis_repr_zero, realComplexBasis_repr_one,
      realComplexBasis_repr_two, realComplexBasis_zero, realComplexBasis_one, realComplexBasis_two]
  have htube : ∀ i, ContMDiff 𝓘(ℝ, ℝ × ℂ) (𝓡 3) ∞ (tubeMap tube i) := contMDiff_tubeMap tube
  have hTZ : ∀ i, (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ × ℂ) stdOrientationRealComplex).Preserves
      ((Manifold.sphereOrientation 3).restrictOpens (tubeOpens tube)) (tubeMap tube i) :=
    fun i x => Manifold.Orientation.PreservesAt.of_comp_left (g := Subtype.val)
      (o'' := Manifold.sphereOrientation 3)
      ((Manifold.sphereOrientation 3).restrictOpens_preserves (tubeOpens tube) _) (hT i x)
      ((contMDiff_subtype_val (n := 1)).mdifferentiableAt one_ne_zero)
      ((htube i).mdifferentiableAt (by simp))
  have hcore : ∀ i t, D.σ (tube i (t, 0)) = link i t := fun i t => by
    rw [← tube.core i t]
    exact surgeryMap_of_forall_ne tube _ _ _ _ fun j x hx =>
      Complex.exp_ne_zero _ (tube.injective hx).2.1.symm
  have hCz : ∀ i t, C i (t, 0) = (if i = 0 then t else -t, 0) := fun i t => by
    fin_cases i <;> simp [C]
  refine ⟨D.Space, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance, oM,
    ⟨{ pants := fun x => ⟨sphereCoord x⟩
       torus := fun i => D.inZ ∘ tubeMap tube i ∘ C i
       det := h
       contMDiffOn_pants := fun x hx =>
         (((Manifold.Regluing.contMDiff_inU hD).contMDiffAt.comp x
           (hgd x hx.2)).congr_of_eventuallyEq (hnear x hx.2).2).contMDiffWithinAt
       preservesAt_pants := fun x hx =>
         ((hoU _).comp (hgo x hx.2)
           ((Manifold.Regluing.contMDiff_inU hD).mdifferentiableAt (by simp))
           ((hgd x hx.2).mdifferentiableAt (by simp))).congr_of_eventuallyEq (hnear x hx.2).2.symm
       pants_eq_iff := fun φ φ' z z' hz hz' =>
         Iff.trans ⟨fun e => congrArg Manifold.Regluing.Space.val e,
           fun e => congrArg Manifold.Regluing.Space.mk e⟩
           (sphereCoord_eq_iff (mem_ball_zero_iff.1 hz.1) (mem_ball_zero_iff.1 hz'.1))
       contMDiff_torus := fun i =>
         ((Manifold.Regluing.contMDiff_inZ hD).comp (htube i)).comp (C i).contDiff.contMDiff
       preserves_torus := fun i x =>
         ((hoZ _).comp (hTZ i (C i x))
           ((Manifold.Regluing.contMDiff_inZ hD).mdifferentiableAt (by simp))
           ((htube i).mdifferentiableAt (by simp))).comp (hC i x)
           (((Manifold.Regluing.contMDiff_inZ hD).comp (htube i)).mdifferentiableAt (by simp))
           (C i).differentiableAt.mdifferentiableAt
       torus_eq_iff := fun i j t t' w w' => ?_
       torus_exp := fun i t u θ => ?_
       torus_zero_ne := fun i t φ z hz => ?_
       cover := fun x => ?_ }⟩⟩
  · simp only [comp_apply]
    refine (D.inZ_injective.eq_iff.trans Subtype.ext_iff).trans ?_
    change tube i (C i (t, w)) = tube j (C j (t', w')) ↔ _
    constructor
    · intro e
      obtain ⟨rfl, e2, k, hk⟩ := tube.injective e
      fin_cases i
      · simp [C] at e2 hk
        exact ⟨rfl, e2, k, hk⟩
      all_goals
        simp [C] at e2 hk
        exact ⟨rfl, (starRingEnd ℂ).injective e2, -k, by push_cast; linarith⟩
    · rintro ⟨rfl, rfl, k, hk⟩
      refine (tube.apply_eq_iff).2 ⟨rfl, ?_, ?_⟩
      · fin_cases i <;> simp [C]
      · fin_cases i
        · exact ⟨k, by simpa [C] using hk⟩
        all_goals exact ⟨-k, by simp [C]; linarith⟩
  · refine congrArg Manifold.Regluing.Space.mk ?_
    have key : ∀ (j : Fin 3) (t' θ' : ℝ),
        C j (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
          expCoord (t', (u : ℂ) + (θ' : ℂ) * Complex.I) →
        surgeryMap tube S Q R P (tube j (C j (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)))) =
          tubeFun j ((Q j : ℝ) * θ' + (S j : ℝ) * t', Complex.exp ((u : ℂ) +
            (((P j : ℝ) * θ' + (R j : ℝ) * t' : ℝ) : ℂ) * Complex.I)) := by
      intro j t' θ' hj
      rw [hj, surgeryMap_apply, expCoord_angleChange]
      rfl
    change surgeryMap tube S Q R P (tube i (C i (t, _))) = _
    by_cases hi : i = 0
    · subst hi
      rw [key 0 t θ (by simp [C, expCoord]), tubeFun_zero_exp]
      simp [S, Q, R, P]
    · have hflip : C i (t, Complex.exp ((u : ℂ) + (θ : ℂ) * Complex.I)) =
          expCoord (-t, (u : ℂ) + ((-θ : ℝ) : ℂ) * Complex.I) := by
        fin_cases i
        · exact absurd rfl hi
        all_goals simp [C, expCoord, ← Complex.exp_conj]
      rw [key i (-t) (-θ) hflip, ← tubeFun_exp_of_ne_zero hi]
      fin_cases i
      · exact absurd rfl hi
      all_goals
        simp [S, Q, R, P]
        (congr 2; ring_nf)
  · simp only [comp_apply]
    intro e
    have e' : D.σ (tube i (C i (t, 0))) = sphereCoord (φ, z) :=
      congrArg Manifold.Regluing.Space.val e
    rw [hCz, hcore] at e'
    exact (link.mem_complement _).1 (sphereCoord_mem_complement hz) _ _ e'
  · obtain ⟨y⟩ := x
    rcases exists_sphereCoord_eq y with ⟨φ, z, hz, rfl⟩ | ⟨i, t, rfl⟩
    · exact Or.inl ⟨φ, z, hz, rfl⟩
    · refine Or.inr ⟨i, if i = 0 then t else -t, congrArg Manifold.Regluing.Space.mk ?_⟩
      change D.σ (tube i (C i (_, 0))) = _
      rw [hCz]
      split <;> simp [hcore]

end Manifold3.KeyChain
