/-
The torus modulo the inversion, and modulo the inversion and a glide.
-/
import Canon.Lemmas.Surface.CrosscapAntipodal
import Canon.Lemmas.Surface.DiscType
import Canon.Lemmas.Surface.TorusType
import Mathlib.Analysis.SpecialFunctions.Complex.Circle

/-!
# The torus modulo involutions with the pillowcase as quotient

With `u = (c, s)` and `v = (d, e)` the direction of `(d, c, s e)` is a map of the torus onto the
sphere whose fibres are the pairs `{a, a⁻¹}`.  The glide `(u, v) ↦ (-u, -v⁻¹)` becomes the
antipodal map.

## Main results

* `Surface.isOfType_sphere_of_inversion`
* `Surface.isNonorientableOfGenus_one_of_inversion_glide`
-/

open Set Metric Topology

noncomputable section

namespace Surface

namespace Pillowcase

/-- The vector `(d, c, s e)` of a point `((c, s), (d, e))` of the torus. -/
private def vec (a : Circle × Circle) : EuclideanSpace ℝ (Fin 3) :=
  !₂[(a.2 : ℂ).re, (a.1 : ℂ).re, (a.1 : ℂ).im * (a.2 : ℂ).im]

/-- A point of the circle has coordinates with squares of sum one. -/
private theorem re_sq_add_im_sq (z : Circle) : (z : ℂ).re ^ 2 + (z : ℂ).im ^ 2 = 1 := by
  have h := Circle.normSq_coe z
  rw [Complex.normSq_apply] at h
  linarith [sq (z : ℂ).re, sq (z : ℂ).im]

/-- The vector is not zero. -/
private theorem vec_ne_zero (a : Circle × Circle) : vec a ≠ 0 := fun h => by
  have h0 : (a.2 : ℂ).re = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have h1 : (a.1 : ℂ).re = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have h2 : (a.1 : ℂ).im * (a.2 : ℂ).im = 0 := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have hu := re_sq_add_im_sq a.1
  have hv := re_sq_add_im_sq a.2
  rw [h1] at hu
  rw [h0] at hv
  rcases mul_eq_zero.1 h2 with h3 | h3
  · rw [h3] at hu; norm_num at hu
  · rw [h3] at hv; norm_num at hv

/-- The vector is unchanged by the inversion. -/
private theorem vec_inv (a : Circle × Circle) : vec a⁻¹ = vec a := by
  simp [vec]

/-- The glide negates the vector. -/
private theorem vec_glide (a : Circle × Circle) : vec (-a.1, -a.2⁻¹) = -vec a := by
  ext i
  fin_cases i <;> simp [vec]

/-- Two points with vectors in one direction are equal or inverse. -/
private theorem eq_or_eq_inv {a b : Circle × Circle} {t : ℝ} (ht : 0 < t)
    (h : vec a = t • vec b) : b = a ∨ b = a⁻¹ := by
  have hd : (a.2 : ℂ).re = t * (b.2 : ℂ).re := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 0) h
  have hc : (a.1 : ℂ).re = t * (b.1 : ℂ).re := congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 1) h
  have hp : (a.1 : ℂ).im * (a.2 : ℂ).im = t * ((b.1 : ℂ).im * (b.2 : ℂ).im) :=
    congrArg (fun x : EuclideanSpace ℝ (Fin 3) => x 2) h
  have ha1 := re_sq_add_im_sq a.1
  have ha2 := re_sq_add_im_sq a.2
  have hb1 := re_sq_add_im_sq b.1
  have hb2 := re_sq_add_im_sq b.2
  have hA : (b.1 : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b.1 : ℂ).im]
  have hB : (b.2 : ℂ).re ^ 2 ≤ 1 := by nlinarith [sq_nonneg (b.2 : ℂ).im]
  have hta : t ^ 2 * (b.1 : ℂ).re ^ 2 ≤ 1 := by
    rw [← mul_pow, ← hc]; nlinarith [sq_nonneg (a.1 : ℂ).im]
  have htb : t ^ 2 * (b.2 : ℂ).re ^ 2 ≤ 1 := by
    rw [← mul_pow, ← hd]; nlinarith [sq_nonneg (a.2 : ℂ).im]
  have key : (1 - t ^ 2) * (1 - t ^ 2 * ((b.1 : ℂ).re ^ 2 * (b.2 : ℂ).re ^ 2)) = 0 := by
    have e1 : (a.1 : ℂ).im ^ 2 * (a.2 : ℂ).im ^ 2 =
        t ^ 2 * ((b.1 : ℂ).im ^ 2 * (b.2 : ℂ).im ^ 2) := by
      rw [← mul_pow, hp]; ring
    rw [eq_sub_of_add_eq' ha1, eq_sub_of_add_eq' ha2, eq_sub_of_add_eq' hb1,
      eq_sub_of_add_eq' hb2, hc, hd] at e1
    linear_combination e1
  have ht1 : t = 1 := by
    have h2 : t ^ 2 = 1 := by
      rcases mul_eq_zero.1 key with h' | h'
      · linarith
      · have h3 : (b.1 : ℂ).re ^ 2 * (b.2 : ℂ).re ^ 2 ≤ 1 :=
          mul_le_one₀ hA (sq_nonneg _) hB
        have h4 := mul_le_one₀ hta (mul_nonneg (sq_nonneg t) (sq_nonneg (b.2 : ℂ).re)) htb
        have h5 := mul_le_mul_of_nonneg_left h3 (sq_nonneg t)
        have h6 : t ^ 2 = t ^ 2 * (b.1 : ℂ).re ^ 2 * (t ^ 2 * (b.2 : ℂ).re ^ 2) := by
          linear_combination t ^ 2 * h'
        linarith
    exact (pow_eq_one_iff_of_nonneg ht.le two_ne_zero).1 h2
  rw [ht1, one_mul] at hc hd hp
  have hi : ∀ {x y : Circle}, (x : ℂ).re = (y : ℂ).re →
      ((x : ℂ).im = (y : ℂ).im → y = x) ∧ ((x : ℂ).im = -(y : ℂ).im → y = x⁻¹) :=
    fun {x y} hr => ⟨fun h' => Circle.ext (Complex.ext hr.symm h'.symm), fun h' =>
      Circle.ext (Complex.ext (by simp [hr])
        (by simp [h']))⟩
  have s1 := sq_eq_sq_iff_eq_or_eq_neg.1 (show (a.1 : ℂ).im ^ 2 = (b.1 : ℂ).im ^ 2 by
    rw [hc] at ha1; linarith)
  have s2 := sq_eq_sq_iff_eq_or_eq_neg.1 (show (a.2 : ℂ).im ^ 2 = (b.2 : ℂ).im ^ 2 by
    rw [hd] at ha2; linarith)
  by_cases h1 : (b.1 : ℂ).im = 0
  · have e : (a.1 : ℂ).im = (b.1 : ℂ).im ∧ (a.1 : ℂ).im = -(b.1 : ℂ).im := by
      rcases s1 with s | s <;> simp [s, h1]
    rcases s2 with s | s
    · exact Or.inl (Prod.ext ((hi hc).1 e.1) ((hi hd).1 s))
    · exact Or.inr (Prod.ext ((hi hc).2 e.2) ((hi hd).2 s))
  rcases s1 with s | s
  · refine Or.inl (Prod.ext ((hi hc).1 s) ((hi hd).1 ?_))
    rw [s] at hp
    exact mul_left_cancel₀ h1 hp
  · refine Or.inr (Prod.ext ((hi hc).2 s) ((hi hd).2 ?_))
    rw [s] at hp
    exact mul_left_cancel₀ h1 (by linarith)

/-- A positive multiple of every unit vector is a vector of the torus. -/
private theorem exists_smul_vec (X : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1) :
    ∃ (r : ℝ) (a : Circle × Circle), 0 < r ∧ r • vec a = X := by
  obtain ⟨x, y, z, hx⟩ : ∃ x y z : ℝ, (X : EuclideanSpace ℝ (Fin 3)) = !₂[x, y, z] :=
    ⟨X.1 0, X.1 1, X.1 2, by ext i; fin_cases i <;> rfl⟩
  have hn : x ^ 2 + y ^ 2 + z ^ 2 = 1 := by
    have h := mem_sphere_zero_iff_norm.1 X.2
    rw [EuclideanSpace.norm_eq, Real.sqrt_eq_one, Fin.sum_univ_three, hx] at h
    simpa using h
  set m := max |x| |y| with hm
  have hm1 : m ≤ 1 := by
    refine max_le ?_ ?_ <;> rw [← sq_le_one_iff_abs_le_one] <;>
      nlinarith [sq_nonneg x, sq_nonneg y, sq_nonneg z]
  obtain ⟨r, hr0, hxr, hyr, hk⟩ : ∃ r : ℝ, 0 < r ∧ |x| ≤ r ∧ |y| ≤ r ∧
      (r ^ 2 - x ^ 2) * (r ^ 2 - y ^ 2) = r ^ 2 * z ^ 2 := by
    have hk1 : (1 - x ^ 2) * (1 - y ^ 2) - z ^ 2 = x ^ 2 * y ^ 2 := by linear_combination -hn
    rcases (le_max_left _ _ |>.trans' (abs_nonneg x) : 0 ≤ m).eq_or_lt with h0 | h0
    · have hx0 : x = 0 := abs_nonpos_iff.1 (h0.symm ▸ le_max_left |x| |y|)
      have hy0 : y = 0 := abs_nonpos_iff.1 (h0.symm ▸ le_max_right |x| |y|)
      refine ⟨1, one_pos, by simp [hx0], by simp [hy0], ?_⟩
      rw [hx0, hy0] at hk1 ⊢
      linarith
    let k : ℝ → ℝ := fun r => (r ^ 2 - x ^ 2) * (r ^ 2 - y ^ 2) - r ^ 2 * z ^ 2
    have hkm : k m ≤ 0 := by
      have e : (m ^ 2 - x ^ 2) * (m ^ 2 - y ^ 2) = 0 := by
        rcases max_choice |x| |y| with h | h <;> rw [hm, h, sq_abs] <;> simp
      simp only [k, e, zero_sub, neg_nonpos]
      positivity
    have hk0 : 0 ≤ k 1 := by
      simp only [k, one_pow, one_mul, hk1]
      positivity
    obtain ⟨r, hr, hkr⟩ := intermediate_value_Icc hm1
      (show ContinuousOn k (Icc m 1) by fun_prop) ⟨hkm, hk0⟩
    exact ⟨r, h0.trans_le hr.1, (le_max_left _ _).trans hr.1, (le_max_right _ _).trans hr.1,
      sub_eq_zero.1 hkr⟩
  have hunit : ∀ w : ℝ, |w| ≤ r → 0 ≤ 1 - (w / r) ^ 2 := fun w hw => by
    rw [sub_nonneg, sq_le_one_iff_abs_le_one, abs_div, abs_of_pos hr0, div_le_one hr0]
    exact hw
  have hmem : ∀ w v : ℝ, w ^ 2 + v ^ 2 = 1 → (⟨w, v⟩ : ℂ) ∈ Submonoid.unitSphere ℂ := fun w v h => by
    rw [Submonoid.unitSphere, Submonoid.mem_mk, Subsemigroup.mem_mk, mem_sphere_zero_iff_norm,
      ← pow_eq_one_iff_of_nonneg (norm_nonneg _) two_ne_zero, Complex.sq_norm, Complex.normSq_mk]
    linarith [sq w, sq v]
  obtain ⟨σ, hσ, hσz⟩ : ∃ σ : ℝ, σ ^ 2 = 1 ∧ σ * |z| = z := by
    rcases le_total 0 z with h | h
    · exact ⟨1, one_pow 2, by rw [abs_of_nonneg h, one_mul]⟩
    · exact ⟨-1, by norm_num, by rw [abs_of_nonpos h]; ring⟩
  let u : Circle := ⟨⟨y / r, √(1 - (y / r) ^ 2)⟩, hmem _ _ (by
    rw [Real.sq_sqrt (hunit y hyr)]; ring)⟩
  let v : Circle := ⟨⟨x / r, σ * √(1 - (x / r) ^ 2)⟩, hmem _ _ (by
    rw [mul_pow, hσ, one_mul, Real.sq_sqrt (hunit x hxr)]; ring)⟩
  refine ⟨r, (u, v), hr0, ?_⟩
  have e : √(1 - (y / r) ^ 2) * (σ * √(1 - (x / r) ^ 2)) = z / r := by
    rw [mul_left_comm, ← Real.sqrt_mul (hunit y hyr)]
    rw [show (1 - (y / r) ^ 2) * (1 - (x / r) ^ 2) = (|z| / r) ^ 2 by
      rw [div_pow, div_pow, div_pow, sq_abs]; field_simp; linear_combination hk]
    rw [Real.sqrt_sq (div_nonneg (abs_nonneg z) hr0.le), ← mul_div_assoc, hσz]
  rw [hx]
  ext i
  fin_cases i <;> simp [vec, u, v, e, mul_div_cancel₀ _ hr0.ne']

/-- A quotient map of the torus onto the sphere with the pairs `{a, a⁻¹}` as fibres, which carries
the glide to the antipodal map. -/
private theorem exists_map :
    ∃ Ψ : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1, IsQuotientMap Ψ ∧
      (∀ a b, Ψ a = Ψ b ↔ b = a ∨ b = a⁻¹) ∧ ∀ a, Ψ (-a.1, -a.2⁻¹) = -Ψ a := by
  let Ψ : Circle × Circle → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun a =>
    ⟨‖vec a‖⁻¹ • vec a, mem_sphere_zero_iff_norm.2 (norm_smul_inv_norm (vec_ne_zero a))⟩
  have hc : Continuous vec := by
    unfold vec
    fun_prop
  have hΨ : Continuous Ψ :=
    ((hc.norm.inv₀ fun a => norm_ne_zero_iff.2 (vec_ne_zero a)).smul hc).subtype_mk _
  refine ⟨Ψ, hΨ.isClosedMap.isQuotientMap hΨ fun X => ?_, fun a b => ⟨fun h => ?_, ?_⟩,
    fun a => ?_⟩
  · obtain ⟨r, a, hr, ha⟩ := exists_smul_vec X
    refine ⟨a, Subtype.ext ?_⟩
    have hn := mem_sphere_zero_iff_norm.1 X.2
    rw [← ha, norm_smul, Real.norm_of_nonneg hr.le] at hn
    rw [← ha, eq_comm, ← inv_eq_of_mul_eq_one_left hn]
  · have h' : ‖vec a‖⁻¹ • vec a = ‖vec b‖⁻¹ • vec b := congrArg Subtype.val h
    have ha : ‖vec a‖ ≠ 0 := norm_ne_zero_iff.2 (vec_ne_zero a)
    refine eq_or_eq_inv (t := ‖vec a‖ * ‖vec b‖⁻¹) ?_ ?_
    · have := norm_pos_iff.2 (vec_ne_zero b)
      positivity
    · rw [mul_smul, ← h', smul_inv_smul₀ ha]
  · rintro (rfl | rfl)
    · rfl
    · exact Subtype.ext (by simp [Ψ, vec_inv])
  · exact Subtype.ext (by simp [Ψ, vec_glide, -Prod.mk.injEq])

end Pillowcase

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] {q : Circle × Circle → Y}

omit [T2Space Y] in
/-- **The sphere.** The torus modulo the inversion is the sphere. -/
theorem isOfType_sphere_of_inversion (hq : IsQuotientMap q)
    (hker : ∀ a b, q a = q b ↔ b = a ∨ b = a⁻¹) : IsOfType Y 0 0 0 := by
  obtain ⟨Ψ, hΨ, hΨk, -⟩ := Pillowcase.exists_map
  have hrel : ∀ a b, q a = q b ↔ Ψ a = Ψ b := fun a b => (hker a b).trans (hΨk a b).symm
  have : CompactSpace Y := hq.surjective.compactSpace hq.continuous
  let f : Y → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 := fun y => Ψ (Function.surjInv hq.surjective y)
  have hf : f ∘ q = Ψ := funext fun a =>
    (hrel _ _).1 (Function.surjInv_eq hq.surjective (q a))
  have hfc : Continuous f := hq.continuous_iff.2 (hf ▸ hΨ.continuous)
  have hfb : Function.Bijective f := by
    refine ⟨fun y z h => ?_, fun x => ?_⟩
    · have h' := (hrel _ _).2 h
      rwa [Function.surjInv_eq hq.surjective, Function.surjInv_eq hq.surjective] at h'
    · obtain ⟨a, rfl⟩ := hΨ.surjective x
      exact ⟨q a, congrFun hf a⟩
  exact (isOfType_of_homeomorph_standard
    (Homeomorph.setCongr standard_zero_eq_sphere.symm)).of_homeomorph
      (hfc.homeoOfEquivCompactToT2 (f := Equiv.ofBijective f hfb)).symm

/-- **The projective plane.** The torus modulo the inversion and the glide has one crosscap. -/
theorem isNonorientableOfGenus_one_of_inversion_glide (hq : IsQuotientMap q)
    (hker : ∀ a b, q a = q b ↔
      b = a ∨ b = a⁻¹ ∨ b = (-a.1, -a.2⁻¹) ∨ b = (-a.1⁻¹, -a.2)) :
    IsNonorientableOfGenus Y 1 := by
  obtain ⟨Ψ, hΨ, hΨk, hΨn⟩ := Pillowcase.exists_map
  let q' : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → Y := fun x => q (Function.surjInv hΨ.surjective x)
  have hkey : ∀ a b, q a = q b ↔ Ψ a = Ψ b ∨ Ψ a = -Ψ b := fun a b => by
    have e : (-a.1⁻¹, -a.2) = (-a.1, -a.2⁻¹)⁻¹ := by
      exact Prod.ext (Circle.ext (by simp [inv_neg])) (Circle.ext (by simp [inv_neg]))
    rw [hker, e]
    constructor
    · rintro (h | h | h | h)
      · exact Or.inl ((hΨk a b).2 (Or.inl h))
      · exact Or.inl ((hΨk a b).2 (Or.inr h))
      · exact Or.inr (by rw [h, hΨn, neg_neg])
      · exact Or.inr (by rw [← (hΨk _ b).2 (Or.inr h), hΨn, neg_neg])
    · rintro (h | h)
      · exact ((hΨk a b).1 h).imp_right Or.inl
      · rw [← neg_eq_iff_eq_neg, ← hΨn] at h
        exact Or.inr (Or.inr ((hΨk _ b).1 h))
  have hq' : q' ∘ Ψ = q := funext fun a =>
    (hkey _ _).2 (Or.inl (Function.surjInv_eq hΨ.surjective (Ψ a)))
  have hc : Continuous q' := hΨ.continuous_iff.2 (hq' ▸ hq.continuous)
  refine isNonorientableOfGenus_one_of_antipodal
    (IsQuotientMap.of_comp hΨ.continuous hc (hq' ▸ hq)) fun x y => ?_
  obtain ⟨a, rfl⟩ := hΨ.surjective x
  obtain ⟨b, rfl⟩ := hΨ.surjective y
  rw [← Function.comp_apply (f := q'), ← Function.comp_apply (f := q'), hq', hkey]

end Surface
