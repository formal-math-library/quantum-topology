/-
Diffeomorphisms of the plane with positive Jacobian determinant fixing two points are smoothly
isotopic to the identity relative to the two points.
-/
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.LinearAlgebra.Complex.Determinant
import Mathlib.LinearAlgebra.Complex.FiniteDimensional
import Canon.Lemmas.Surface.PlaneIsotopy

/-!
# Smooth isotopies of the plane relative to two points

Let `f` be a smooth homeomorphism of the plane `ℂ` with smooth inverse and everywhere positive
Jacobian determinant which fixes two distinct points `p` and `q`.  Then `f` is joined to the
identity by a family `F t`, `t ∈ ℝ`, of homeomorphisms of the same kind fixing `p` and `q`, with
`(t, z) ↦ F t z` smooth:

* an affine map `z ↦ (q - p) * z + p` reduces to `p = 0`, `q = 1`;
* the radial family of `Surface.Plane.exists_radial_family`, divided by its value at `1`, joins
  `f` to the real-linear map `z ↦ (L 1)⁻¹ * L z`, `L` the differential of `f` at the origin,
  through diffeomorphisms fixing `0` and `1` (`Surface.Plane.exists_radial_family_fix_one`);
* the real-linear maps of positive determinant fixing `1` are the maps
  `z ↦ a * z + (1 - a) * conj z` with `2 * re a > 1`, a convex set
  (`Surface.Plane.exists_linear_family_fix_one`).

## Main results

* `Surface.Plane.exists_smooth_isotopy_refl_of_map_pair`: the statement above.  Together with
  the half turn about the midpoint of `p` and `q`, which exchanges them, it says that the
  mapping class group of the plane with two marked points has exactly two elements.
-/

open scoped ContDiff

namespace Surface.Plane

/-- The real-linear map `z ↦ a * z + b * conj z` of the complex plane. -/
noncomputable def linConj (a b : ℂ) : ℂ →L[ℝ] ℂ :=
  ContinuousLinearMap.mul ℝ ℂ a +
    (ContinuousLinearMap.mul ℝ ℂ b).comp (Complex.conjCLE : ℂ →L[ℝ] ℂ)

theorem linConj_apply (a b z : ℂ) : linConj a b z = a * z + b * (starRingEnd ℂ) z := by
  simp [linConj]

/-- The determinant of `z ↦ a * z + b * conj z` is `|a|² - |b|²`. -/
theorem det_linConj (a b : ℂ) :
    LinearMap.det (linConj a b : ℂ →ₗ[ℝ] ℂ) = Complex.normSq a - Complex.normSq b := by
  rw [← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, linConj_apply, Complex.normSq_apply]
  ring

/-- Every real-linear endomorphism of the complex plane is of the form
`z ↦ a * z + b * conj z`. -/
theorem exists_eq_linConj (L : ℂ →L[ℝ] ℂ) : ∃ a b : ℂ, L = linConj a b := by
  refine ⟨(L 1 - Complex.I * L Complex.I) / 2, (L 1 + Complex.I * L Complex.I) / 2, ?_⟩
  apply ContinuousLinearMap.coe_injective
  refine Complex.basisOneI.ext fun i => ?_
  fin_cases i
  · simp [linConj_apply]
    ring
  · simp only [linConj_apply, Fin.mk_one, Fin.isValue, Complex.coe_basisOneI,
      Matrix.cons_val_one, Matrix.cons_val_fin_one, ContinuousLinearMap.coe_coe,
      Complex.conj_I]
    linear_combination (L Complex.I) * Complex.I_mul_I

/-- Multiplication by a nonzero complex number, as a real-linear automorphism of the plane. -/
noncomputable def mulCLE (c : ℂ) (hc : c ≠ 0) : ℂ ≃L[ℝ] ℂ :=
  (linConj c 0).toContinuousLinearEquivOfDetNeZero (by
    change LinearMap.det (linConj c 0 : ℂ →ₗ[ℝ] ℂ) ≠ 0
    rw [det_linConj]
    simpa using hc)

theorem mulCLE_apply (c : ℂ) (hc : c ≠ 0) (z : ℂ) : mulCLE c hc z = c * z := by
  change linConj c 0 z = c * z
  simp [linConj_apply]

/-- Multiplication by a nonzero complex number is a diffeomorphism of the plane with positive
Jacobian determinant. -/
theorem contDiff_det_pos_mulCLE (c : ℂ) (hc : c ≠ 0) :
    ContDiff ℝ ∞ (mulCLE c hc).toHomeomorph ∧ ContDiff ℝ ∞ (mulCLE c hc).toHomeomorph.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ (mulCLE c hc).toHomeomorph x : ℂ →ₗ[ℝ] ℂ) := by
  refine contDiff_det_pos_of_linear _ ?_
  have : ((mulCLE c hc : ℂ ≃L[ℝ] ℂ) : ℂ →L[ℝ] ℂ) = linConj c 0 :=
    ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero _ _
  rw [this, det_linConj]
  simpa using hc

/-- A translation is a diffeomorphism with positive Jacobian determinant. -/
theorem contDiff_det_pos_addRight {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] (c : E) :
    ContDiff ℝ ∞ (Homeomorph.addRight c) ∧ ContDiff ℝ ∞ (Homeomorph.addRight c).symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ (Homeomorph.addRight c) x : E →ₗ[ℝ] E) := by
  refine ⟨?_, ?_, fun x => ?_⟩
  · change ContDiff ℝ ∞ fun x : E => x + c
    exact contDiff_id.add contDiff_const
  · change ContDiff ℝ ∞ fun x : E => x + -c
    exact contDiff_id.add contDiff_const
  · change 0 < LinearMap.det (fderiv ℝ (fun x : E => x + c) x : E →ₗ[ℝ] E)
    rw [fderiv_add_const, fderiv_fun_id]
    simp

/-- A real-linear endomorphism of the plane with positive determinant that fixes `1` is joined
to the identity by a smooth family of such endomorphisms: those maps are
`z ↦ a * z + (1 - a) * conj z` with `a` of real part greater than one half, a convex set. -/
theorem exists_linear_family_fix_one (L : ℂ →L[ℝ] ℂ)
    (hL : 0 < LinearMap.det (L : ℂ →ₗ[ℝ] ℂ)) (h1 : L 1 = 1) :
    ∃ A : ℝ → ℂ →L[ℝ] ℂ, (∀ t, 0 < LinearMap.det (A t : ℂ →ₗ[ℝ] ℂ) ∧ A t 1 = 1) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => A p.1 p.2) ∧ A 0 = L ∧
      A 1 = ContinuousLinearMap.id ℝ ℂ := by
  obtain ⟨a, b, rfl⟩ := exists_eq_linConj L
  have hab : a + b = 1 := by simpa [linConj_apply] using h1
  have hb : b = 1 - a := by linear_combination hab
  subst hb
  have hdet : ∀ c : ℂ, LinearMap.det (linConj c (1 - c) : ℂ →ₗ[ℝ] ℂ) = 2 * c.re - 1 := by
    intro c
    rw [det_linConj]
    simp [Complex.normSq_apply]
    ring
  rw [hdet] at hL
  let c : ℝ → ℂ := fun t => a + (Real.smoothTransition t : ℂ) * (1 - a)
  have hc : ContDiff ℝ ∞ c :=
    contDiff_const.add ((Complex.ofRealCLM.contDiff.comp Real.smoothTransition.contDiff).mul
      contDiff_const)
  refine ⟨fun t => linConj (c t) (1 - c t), fun t => ⟨?_, ?_⟩, ?_, ?_, ?_⟩
  · rw [hdet]
    have h3 : 0 ≤ Real.smoothTransition t := Real.smoothTransition.nonneg t
    have h4 : Real.smoothTransition t ≤ 1 := Real.smoothTransition.le_one t
    have h5 : (c t).re = a.re + Real.smoothTransition t * (1 - a.re) := by
      simp [c]
    rw [h5]
    have h6 : 0 < (1 - Real.smoothTransition t) * (2 * a.re - 1) + Real.smoothTransition t := by
      rcases h3.eq_or_lt with h | h
      · rw [← h]
        simpa using hL
      · have := mul_nonneg (sub_nonneg.2 h4) hL.le
        linarith
    linarith
  · simp [linConj_apply]
  · have h2 : (fun p : ℝ × ℂ => linConj (c p.1) (1 - c p.1) p.2) =
        fun p : ℝ × ℂ => c p.1 * p.2 + (1 - c p.1) * (Complex.conjCLE : ℂ →L[ℝ] ℂ) p.2 := by
      funext p
      rw [linConj_apply]
      rfl
    rw [h2]
    have hc' : ContDiff ℝ ∞ fun p : ℝ × ℂ => c p.1 := hc.comp contDiff_fst
    exact (hc'.mul contDiff_snd).add
      ((contDiff_const.sub hc').mul ((Complex.conjCLE : ℂ →L[ℝ] ℂ).contDiff.comp contDiff_snd))
  · have hc0 : c 0 = a := by simp [c]
    simp only [hc0]
  · have hc1 : c 1 = 1 := by simp [c]
    simp only [hc1]
    ext z
    simp [linConj_apply]

/-- The radial family of a diffeomorphism `f` of the plane fixing `0` and `1`, rescaled so that
every stage fixes `1`: a smooth family of diffeomorphisms `S t`, `t ∈ ℝ`, fixing `0` and `1`,
with `S t z = f (t * z) / f t` for `t ≠ 0`, which at time `1` is `f` and at time `0` is the
real-linear map `z ↦ (L 1)⁻¹ * L z`, `L` the differential of `f` at the origin. -/
theorem exists_radial_family_fix_one {f : ℂ ≃ₜ ℂ}
    (hf : ContDiff ℝ ∞ f ∧ ContDiff ℝ ∞ f.symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ f x : ℂ →ₗ[ℝ] ℂ)) (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    ∃ S : ℝ → ℂ ≃ₜ ℂ,
      (∀ t, (ContDiff ℝ ∞ (S t) ∧ ContDiff ℝ ∞ (S t).symm ∧
        ∀ x, 0 < LinearMap.det (fderiv ℝ (S t) x : ℂ →ₗ[ℝ] ℂ)) ∧ S t 0 = 0 ∧ S t 1 = 1) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => S p.1 p.2) ∧
      fderiv ℝ f 0 1 ≠ 0 ∧ (∀ z, S 0 z = (fderiv ℝ f 0 1)⁻¹ * fderiv ℝ f 0 z) ∧ S 1 = f := by
  obtain ⟨R, hR, hRs, hR0, hR1⟩ := exists_radial_family hf hf0
  have hD : ∀ t, R t 1 ≠ 0 := by
    intro t h
    have := (R t).injective (h.trans (hR t).2.symm)
    exact one_ne_zero this
  have hDs : ContDiff ℝ ∞ fun t : ℝ => R t 1 := hRs.comp (contDiff_id.prodMk contDiff_const)
  have hSapp : ∀ t z, ((R t).trans (mulCLE (R t 1)⁻¹ (inv_ne_zero (hD t))).toHomeomorph) z =
      (R t 1)⁻¹ * R t z := fun t z => mulCLE_apply (R t 1)⁻¹ (inv_ne_zero (hD t)) (R t z)
  refine ⟨fun t => (R t).trans (mulCLE (R t 1)⁻¹ (inv_ne_zero (hD t))).toHomeomorph,
    fun t => ⟨contDiff_det_pos_trans (hR t).1 (contDiff_det_pos_mulCLE _ _), ?_, ?_⟩, ?_, ?_,
    fun z => ?_, ?_⟩
  · rw [hSapp, (hR t).2, mul_zero]
  · rw [hSapp, inv_mul_cancel₀ (hD t)]
  · have : (fun p : ℝ × ℂ =>
        ((R p.1).trans (mulCLE (R p.1 1)⁻¹ (inv_ne_zero (hD p.1))).toHomeomorph) p.2) =
        fun p : ℝ × ℂ => (R p.1 1)⁻¹ * R p.1 p.2 := funext fun p => hSapp _ _
    rw [this]
    exact ((hDs.comp contDiff_fst).inv fun p => hD p.1).mul hRs
  · rw [← hR0]
    exact hD 0
  · rw [hSapp, hR0, hR0]
  · ext z
    rw [hSapp, hR1, hf1, inv_one, one_mul]

/-- A diffeomorphism of the plane with positive Jacobian determinant that fixes the points `0`
and `1` is smoothly isotopic to the identity through such diffeomorphisms. -/
theorem exists_smooth_isotopy_refl_of_map_zero_one (f : ℂ ≃ₜ ℂ) (h1 : ContDiff ℝ ∞ f)
    (h2 : ContDiff ℝ ∞ f.symm) (h3 : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ))
    (hf0 : f 0 = 0) (hf1 : f 1 = 1) :
    ∃ F : ℝ → ℂ ≃ₜ ℂ,
      (∀ t, ContDiff ℝ ∞ (F t) ∧ ContDiff ℝ ∞ (F t).symm ∧
        (∀ z, 0 < LinearMap.det (fderiv ℝ (F t) z : ℂ →ₗ[ℝ] ℂ)) ∧ F t 0 = 0 ∧ F t 1 = 1) ∧
      ContDiff ℝ ∞ (fun p : ℝ × ℂ => F p.1 p.2) ∧ F 0 = f ∧ F 1 = Homeomorph.refl ℂ := by
  obtain ⟨S, hS, hSs, hL1, hSzero, hSone⟩ := exists_radial_family_fix_one ⟨h1, h2, h3⟩ hf0 hf1
  have hS0 : ∀ t, S t 0 = 0 := fun t => (hS t).2.1
  have hS1 : ∀ t, S t 1 = 1 := fun t => (hS t).2.2
  have hSsymm0 : (S 0).symm 0 = 0 := (S 0).symm_apply_eq.2 (hS0 0).symm
  have hSsymm1 : (S 0).symm 1 = 1 := (S 0).symm_apply_eq.2 (hS1 0).symm
  -- the linear part
  let Λ : ℂ →L[ℝ] ℂ := (linConj (fderiv ℝ f 0 1)⁻¹ 0).comp (fderiv ℝ f 0)
  have hΛapp : ∀ z, Λ z = S 0 z := by
    intro z
    rw [hSzero]
    simp [Λ, linConj_apply]
  have hΛdet : 0 < LinearMap.det (Λ : ℂ →ₗ[ℝ] ℂ) := by
    rw [ContinuousLinearMap.toLinearMap_comp, LinearMap.det_comp, det_linConj]
    refine mul_pos ?_ (h3 0)
    simpa using hL1
  have hΛ1 : Λ 1 = 1 := by rw [hΛapp, hS1]
  obtain ⟨A, hA, hAs, hA0, hA1⟩ := exists_linear_family_fix_one Λ hΛdet hΛ1
  have hAe : ∀ t, ∃ Ae : ℂ ≃L[ℝ] ℂ, (∀ z, Ae z = A t z) ∧
      (ContDiff ℝ ∞ Ae.toHomeomorph ∧ ContDiff ℝ ∞ Ae.toHomeomorph.symm ∧
        ∀ x, 0 < LinearMap.det (fderiv ℝ Ae.toHomeomorph x : ℂ →ₗ[ℝ] ℂ)) := by
    intro t
    refine ⟨(A t).toContinuousLinearEquivOfDetNeZero (hA t).1.ne', fun z => rfl,
      contDiff_det_pos_of_linear _ ?_⟩
    rw [ContinuousLinearMap.coe_toContinuousLinearEquivOfDetNeZero]
    exact (hA t).1
  choose Ae hAeapp hAepos using hAe
  refine ⟨fun t => ((S (1 - t)).trans (S 0).symm).trans (Ae t).toHomeomorph,
    fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨h4, h5, h6⟩ := contDiff_det_pos_trans
      (contDiff_det_pos_trans (hS (1 - t)).1 (contDiff_det_pos_symm (hS 0).1)) (hAepos t)
    refine ⟨h4, h5, h6, ?_, ?_⟩
    · change Ae t ((S 0).symm (S (1 - t) 0)) = 0
      rw [hS0, hSsymm0]
      exact map_zero _
    · change Ae t ((S 0).symm (S (1 - t) 1)) = 1
      rw [hS1, hSsymm1, hAeapp]
      exact (hA t).2
  · have h5 : (fun p : ℝ × ℂ => (((S (1 - p.1)).trans (S 0).symm).trans
        (Ae p.1).toHomeomorph) p.2) =
        fun p : ℝ × ℂ => A p.1 ((S 0).symm (S (1 - p.1) p.2)) :=
      funext fun p => hAeapp _ _
    rw [h5]
    have h4 : ContDiff ℝ ∞ fun p : ℝ × ℂ => (S 0).symm (S (1 - p.1) p.2) :=
      (hS 0).1.2.1.comp (hSs.comp ((contDiff_const.sub contDiff_fst).prodMk contDiff_snd))
    exact hAs.comp (contDiff_fst.prodMk h4)
  · ext z
    change Ae 0 ((S 0).symm (S (1 - 0) z)) = f z
    rw [sub_zero, hSone, hAeapp, hA0, hΛapp, (S 0).apply_symm_apply]
  · ext z
    change Ae 1 ((S 0).symm (S (1 - 1) z)) = z
    rw [sub_self, (S 0).symm_apply_apply, hAeapp, hA1]
    rfl

/-- The orientation-preserving affine automorphism `z ↦ (q - p) * z + p` of the plane carrying
`0` to `p` and `1` to `q`. -/
noncomputable def affinePair (p q : ℂ) (hpq : p ≠ q) : ℂ ≃ₜ ℂ :=
  (mulCLE (q - p) (sub_ne_zero.2 hpq.symm)).toHomeomorph.trans (Homeomorph.addRight p)

theorem affinePair_apply (p q : ℂ) (hpq : p ≠ q) (z : ℂ) :
    affinePair p q hpq z = (q - p) * z + p := by
  change mulCLE (q - p) (sub_ne_zero.2 hpq.symm) z + p = _
  rw [mulCLE_apply]

theorem affinePair_zero (p q : ℂ) (hpq : p ≠ q) : affinePair p q hpq 0 = p := by
  rw [affinePair_apply, mul_zero, zero_add]

theorem affinePair_one (p q : ℂ) (hpq : p ≠ q) : affinePair p q hpq 1 = q := by
  rw [affinePair_apply, mul_one, sub_add_cancel]

theorem contDiff_det_pos_affinePair (p q : ℂ) (hpq : p ≠ q) :
    ContDiff ℝ ∞ (affinePair p q hpq) ∧ ContDiff ℝ ∞ (affinePair p q hpq).symm ∧
      ∀ x, 0 < LinearMap.det (fderiv ℝ (affinePair p q hpq) x : ℂ →ₗ[ℝ] ℂ) :=
  contDiff_det_pos_trans (contDiff_det_pos_mulCLE _ _) (contDiff_det_pos_addRight p)

/-- A diffeomorphism of the plane with positive Jacobian determinant that fixes two distinct
points `p` and `q` is smoothly isotopic to the identity through such diffeomorphisms. -/
theorem exists_smooth_isotopy_refl_of_map_pair {p q : ℂ} (hpq : p ≠ q) (f : ℂ ≃ₜ ℂ)
    (h1 : ContDiff ℝ ∞ f) (h2 : ContDiff ℝ ∞ f.symm)
    (h3 : ∀ z, 0 < LinearMap.det (fderiv ℝ f z : ℂ →ₗ[ℝ] ℂ)) (hp : f p = p) (hq : f q = q) :
    ∃ F : ℝ → ℂ ≃ₜ ℂ,
      (∀ t, ContDiff ℝ ∞ (F t) ∧ ContDiff ℝ ∞ (F t).symm ∧
        (∀ z, 0 < LinearMap.det (fderiv ℝ (F t) z : ℂ →ₗ[ℝ] ℂ)) ∧ F t p = p ∧ F t q = q) ∧
      ContDiff ℝ ∞ (fun x : ℝ × ℂ => F x.1 x.2) ∧ F 0 = f ∧ F 1 = Homeomorph.refl ℂ := by
  have hφ := contDiff_det_pos_affinePair p q hpq
  set φ : ℂ ≃ₜ ℂ := affinePair p q hpq with hφdef
  have hφ0 : φ 0 = p := affinePair_zero p q hpq
  have hφ1 : φ 1 = q := affinePair_one p q hpq
  have hφs0 : φ.symm p = 0 := φ.symm_apply_eq.2 hφ0.symm
  have hφs1 : φ.symm q = 1 := φ.symm_apply_eq.2 hφ1.symm
  obtain ⟨g1, g2, g3⟩ := contDiff_det_pos_trans (contDiff_det_pos_trans hφ ⟨h1, h2, h3⟩)
    (contDiff_det_pos_symm hφ)
  obtain ⟨G, hG, hGs, hG0, hG1⟩ := exists_smooth_isotopy_refl_of_map_zero_one
    ((φ.trans f).trans φ.symm) g1 g2 g3
    (by change φ.symm (f (φ 0)) = 0; rw [hφ0, hp, hφs0])
    (by change φ.symm (f (φ 1)) = 1; rw [hφ1, hq, hφs1])
  refine ⟨fun t => (φ.symm.trans (G t)).trans φ, fun t => ?_, ?_, ?_, ?_⟩
  · obtain ⟨k1, k2, k3⟩ := contDiff_det_pos_trans
      (contDiff_det_pos_trans (contDiff_det_pos_symm hφ) ⟨(hG t).1, (hG t).2.1, (hG t).2.2.1⟩) hφ
    refine ⟨k1, k2, k3, ?_, ?_⟩
    · change φ (G t (φ.symm p)) = p
      rw [hφs0, (hG t).2.2.2.1, hφ0]
    · change φ (G t (φ.symm q)) = q
      rw [hφs1, (hG t).2.2.2.2, hφ1]
  · change ContDiff ℝ ∞ fun x : ℝ × ℂ => φ (G x.1 (φ.symm x.2))
    exact hφ.1.comp (hGs.comp (contDiff_fst.prodMk (hφ.2.1.comp contDiff_snd)))
  · ext z
    change φ (G 0 (φ.symm z)) = f z
    rw [hG0]
    change φ (φ.symm (f (φ (φ.symm z)))) = f z
    rw [φ.apply_symm_apply, φ.apply_symm_apply]
  · ext z
    change φ (G 1 (φ.symm z)) = z
    rw [hG1]
    exact φ.apply_symm_apply z

end Surface.Plane
