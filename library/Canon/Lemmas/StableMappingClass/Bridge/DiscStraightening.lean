/-
Isotopies fixing the centre of a disc made to fix the disc, up to an integral swirl.
-/
import Canon.Lemmas.Analysis.SmoothReparam
import Canon.Lemmas.Manifold.CirclePeriod
import Canon.Lemmas.Manifold.InverseFunction
import Canon.Lemmas.StableMappingClass.Bridge.FamilyGerm
import Canon.Lemmas.StableMappingClass.Bridge.PlaneSwirl

/-!
# Straightening isotopies at a disc

A smooth isotopy of a surface from the identity which fixes the centre of an embedded plane and
ends at a diffeomorphism fixing a disc about it can be replaced by an isotopy which fixes the disc
and leads to an integral swirl.

Route: the turning of the differential at the centre is undone by swirls and counts the integer;
what is left can be joined straight to the identity, so the germs are made the identity by
`StableMappingClass.exists_family_eq_germ`, and a shrinking of the plane spreads the small fixed
disc over the given one.

## Main results

* `StableMappingClass.exists_angle_const_ends`: lifts of circle-valued paths constant at the ends.
* `StableMappingClass.exists_planeFamily`: families of the plane implanted in a surface.
* `StableMappingClass.exists_int_smoothIsotopicThrough_fixing`.
-/

open Set Function Filter Metric Topology Manifold FactorizationHomology
open scoped Manifold ContDiff Real

noncomputable section

namespace StableMappingClass

/-- A circle-valued path which is `1` near the ends has an angle, which is `0` near the first end
and an integer near the second. -/
theorem exists_angle_const_ends {γ : ℝ → ℂ} (hγ : ContDiff ℝ ∞ γ) (h1 : ∀ t, ‖γ t‖ = 1)
    {a b : ℝ} (ha : 0 < a) (hb : b < 1) (hfix : ∀ t, t < a ∨ b < t → γ t = 1) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧
      (∀ t, γ t = Complex.exp (2 * π * θ t * Complex.I)) ∧
      (∀ t < a, θ t = 0) ∧ ∀ t > b, θ t = k := by
  obtain ⟨Θ, -, hΘe, hΘi⟩ := Manifold.exists_angle_of_norm_eq_one (hγ.of_le (by simp)) h1
  set c : ℝ → ℝ := fun t => (starRingEnd ℂ (γ t) * deriv γ t).im with hc
  have hcs : ContDiff ℝ ∞ c :=
    Complex.imCLM.contDiff.comp
      ((Complex.conjCLE.toContinuousLinearMap.contDiff.comp hγ).mul
        (contDiff_infty_iff_deriv.1 hγ).2)
  have hcz : ∀ t, t < a ∨ b < t → c t = 0 := fun t ht => by
    have he : γ =ᶠ[𝓝 t] fun _ => 1 := by
      rcases ht with ht | ht
      · filter_upwards [Iio_mem_nhds ht] with u hu using hfix u (Or.inl hu)
      · filter_upwards [Ioi_mem_nhds ht] with u hu using hfix u (Or.inr hu)
    simp [c, he.deriv_eq]
  set θ : ℝ → ℝ := fun t => Θ t - Θ 0 with hθ
  have hθi : ∀ t, θ t = (2 * π)⁻¹ * ∫ s in (0 : ℝ)..t, c s := fun t => hΘi 0 t
  have hθd : ∀ t, HasDerivAt θ ((2 * π)⁻¹ * c t) t := fun t => by
    rw [show θ = fun t => (2 * π)⁻¹ * ∫ s in (0 : ℝ)..t, c s from funext hθi]
    exact ((hcs.continuous.integral_hasStrictDerivAt 0 t).hasDerivAt).const_mul _
  have hθs : ContDiff ℝ ∞ θ := contDiff_infty_iff_deriv.2
    ⟨fun t => (hθd t).differentiableAt, by
      rw [show deriv θ = fun t => (2 * π)⁻¹ * c t from funext fun t => (hθd t).deriv]
      exact contDiff_const.mul hcs⟩
  have h0 : Complex.exp (2 * π * Θ 0 * Complex.I) = 1 :=
    (hΘe 0).symm.trans (hfix 0 (Or.inl ha))
  have hθe : ∀ t, γ t = Complex.exp (2 * π * θ t * Complex.I) := fun t => by
    rw [show (2 * π * (θ t : ℂ) * Complex.I) =
      2 * π * (Θ t : ℂ) * Complex.I - 2 * π * (Θ 0 : ℂ) * Complex.I by
      simp only [θ, Complex.ofReal_sub]
      ring, Complex.exp_sub, h0, div_one, hΘe t]
  obtain ⟨k, hk⟩ := Complex.exp_eq_one_iff.1 ((hθe 1).symm.trans (hfix 1 (Or.inr hb)))
  have hk' : θ 1 = k := by
    have h := congrArg Complex.im hk
    simp at h
    have : (2 * π) * θ 1 = (2 * π) * k := by linarith
    exact mul_left_cancel₀ (by positivity) this
  refine ⟨θ, k, hθs, hθe, fun t ht => ?_, fun t ht => ?_⟩
  · rw [hθi t, intervalIntegral.integral_zero_ae ?_, mul_zero]
    exact Eventually.of_forall fun s hs => hcz s (Or.inl (hs.2.trans_lt (max_lt ha ht)))
  · have h : θ t - θ 1 = 0 := by
      rw [show θ t - θ 1 = Θ t - Θ 1 by simp only [θ]; ring, hΘi 1 t,
        intervalIntegral.integral_zero_ae ?_, mul_zero]
      exact Eventually.of_forall fun s hs => hcz s (Or.inr ((lt_min hb ht).trans hs.1))
    linarith

/-- A linear map of the plane with positive determinant, turned back by the angle of the image of
the first basis vector, can be joined straight to the identity through injective maps. -/
theorem injective_segment_rot {A : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2))} {ρ
    φ : ℝ} (hρ : 0 < ρ)
    (h0 : A !₂[1, 0] 0 = ρ * Real.cos φ) (h1 : A !₂[1, 0] 1 = ρ * Real.sin φ)
    (hdet : 0 < A !₂[1, 0] 0 * A !₂[0, 1] 1 - A !₂[1, 0] 1 * A !₂[0, 1] 0) {u : ℝ}
    (hu : u ∈ Icc (0 : ℝ) 1) :
    Injective fun v => (1 - u) • v + u • PlaneMap.rot (-φ) (A v) := by
  set t' := -Real.sin φ * A !₂[0, 1] 0 + Real.cos φ * A !₂[0, 1] 1 with ht'
  set r' := Real.cos φ * A !₂[0, 1] 0 + Real.sin φ * A !₂[0, 1] 1 with hr'
  have hAv : ∀ v i, A v i = v 0 * A !₂[1, 0] i + v 1 * A !₂[0, 1] i := fun v i => by
    conv_lhs => rw [show v = v 0 • (!₂[1, 0] : (EuclideanSpace ℝ (Fin 2))) + v 1 • !₂[0, 1] by
      ext j
      fin_cases j <;> simp]
    simp
  have hB1 : ∀ v, PlaneMap.rot (-φ) (A v) 1 = v 1 * t' := fun v => by
    simp only [PlaneMap.rot, PiLp.toLp_apply, Matrix.cons_val_one, Matrix.cons_val_fin_one,
      Real.cos_neg, Real.sin_neg]
    rw [hAv v 0, hAv v 1, h0, h1, ht']
    ring
  have hB0 : ∀ v, PlaneMap.rot (-φ) (A v) 0 = v 0 * ρ + v 1 * r' := fun v => by
    simp only [PlaneMap.rot, PiLp.toLp_apply, Matrix.cons_val_zero, Real.cos_neg,
      Real.sin_neg]
    rw [hAv v 0, hAv v 1, h0, h1, hr']
    linear_combination (v 0 * ρ) * Real.sin_sq_add_cos_sq φ
  have ht : 0 < t' := (pos_iff_pos_of_mul_pos (show 0 < ρ * t' by
    refine hdet.trans_le (le_of_eq ?_)
    rw [h0, h1, ht']
    ring)).1 hρ
  have hpos : ∀ c, 0 < c → 0 < (1 - u) + u * c := fun c hc => by
    rcases eq_or_lt_of_le hu.1 with hu0 | hu0
    · rw [← hu0]; norm_num
    · exact add_pos_of_nonneg_of_pos (by linarith [hu.2]) (mul_pos hu0 hc)
  intro v v' h
  have e1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) h
  have e0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hB1, hB0] at e1 e0
  have hy : v 1 = v' 1 := mul_right_cancel₀ (hpos t' ht).ne' (by linear_combination e1)
  have hx : v 0 = v' 0 := mul_right_cancel₀ (hpos ρ hρ).ne' (by
    rw [hy] at e0
    linear_combination e0)
  ext i
  fin_cases i
  · exact hx
  · exact hy

/-- Germs at the centre which are the identity at the ends of a family can be turned by swirls to
germs whose differentials can be joined straight to the identity. -/
theorem exists_turning {g₁ : ℝ × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2))} {W₁ :
    Set (ℝ × (EuclideanSpace ℝ (Fin 2)))} (hW₁ : IsOpen W₁)
    (hg₁ : ContDiffOn ℝ ∞ g₁ W₁) (h0W : ∀ s : ℝ, (s, (0 : (EuclideanSpace ℝ (Fin 2)))) ∈ W₁)
    (hg₁0 : ∀ s, g₁ (s, 0) = 0) (hAinj : ∀ s, Injective (fderiv ℝ (fun z => g₁ (s, z)) 0))
    {R : ℝ} (hR0 : 0 < R)
    (hg₁id : ∀ s z, (s ≤ 1 / 3 ∨ 2 / 3 ≤ s) → ‖z‖ < R → g₁ (s, z) = z) :
    ∃ (θ : ℝ → ℝ) (k : ℤ), ContDiff ℝ ∞ θ ∧ (∀ s < 1 / 3, θ s = 0) ∧ (∀ s > 2 / 3, θ s = k) ∧
      ∀ s, ∀ u ∈ Icc (0 : ℝ) 1, Injective fun v : (EuclideanSpace ℝ (Fin 2)) =>
        (1 - u) • v + u • fderiv ℝ (fun z => planeSwirl (-θ s) (g₁ (s, z))) 0 v := by
  -- the differentials at the centre
  set A : ℝ → (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)) := fun s => fderiv ℝ
      (fun z => g₁ (s, z)) 0 with hAdef
  have hAc : ∀ s v, A s v = fderiv ℝ g₁ (s, 0) (0, v) := fun s v => by
    have h : HasFDerivAt (fun z => g₁ (s, z))
        ((fderiv ℝ g₁ (s, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (EuclideanSpace ℝ (Fin 2)))) 0 :=
      HasFDerivAt.comp (g := g₁) (f := fun z => (s, z)) (0 : (EuclideanSpace ℝ (Fin 2)))
        (((hg₁.contDiffAt (hW₁.mem_nhds (h0W s))).differentiableAt (by simp)).hasFDerivAt)
        (hasFDerivAt_prodMk_right s 0)
    show fderiv ℝ (fun z => g₁ (s, z)) 0 v = _
    rw [h.fderiv]
    rfl
  have hAs : ∀ v, ContDiff ℝ ∞ (fun s => A s v) := fun v => by
    simp only [hAc]
    exact ((hg₁.fderiv_of_isOpen hW₁ (by simp)).comp_contDiff
      (contDiff_id.prodMk contDiff_const) h0W).clm_apply contDiff_const
  set e₁ : (EuclideanSpace ℝ (Fin 2)) := !₂[1, 0] with he₁
  set e₂ : (EuclideanSpace ℝ (Fin 2)) := !₂[0, 1] with he₂
  have hsplit : ∀ v : (EuclideanSpace ℝ (Fin 2)), v = v 0 • e₁ + v 1 • e₂ := fun v => by
    ext i
    fin_cases i <;> simp [e₁, e₂]
  have hA1 : ∀ s, s ≤ 1 / 3 ∨ 2 / 3 ≤ s → A s = ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin
      2)) := fun s hs => by
    refine (Filter.EventuallyEq.fderiv_eq ?_).trans fderiv_id
    filter_upwards [ball_mem_nhds (0 : (EuclideanSpace ℝ (Fin 2))) hR0] with z hz
    exact hg₁id s z hs (mem_ball_zero_iff.1 hz)
  -- the determinant is positive
  set d : ℝ → ℝ := fun s => A s e₁ 0 * A s e₂ 1 - A s e₁ 1 * A s e₂ 0 with hddef
  have hdne : ∀ s, d s ≠ 0 := fun s hd0 => by
    have hz : ∀ x y : ℝ, A s (x • e₁ + y • e₂) = 0 → x = 0 ∧ y = 0 := fun x y h => by
      have h2 := (injective_iff_map_eq_zero _).1 (hAinj s) _ h
      have h0 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h2
      have h1 := congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 1) h2
      simp [e₁, e₂] at h0 h1
      exact ⟨h0, h1⟩
    obtain ⟨-, hq⟩ := hz (A s e₂ 1) (-(A s e₁ 1)) (by
      ext i
      fin_cases i
      · simp; linarith [hd0]
      · simp; ring)
    obtain ⟨-, hp⟩ := hz (A s e₂ 0) (-(A s e₁ 0)) (by
      ext i
      fin_cases i
      · simp; ring
      · simp; linarith [hd0])
    have : A s e₁ = 0 := by
      ext i
      fin_cases i
      · simpa using hp
      · simpa using hq
    have h2 := (injective_iff_map_eq_zero _).1 (hAinj s) _ this
    simpa [e₁] using congrArg (fun v : (EuclideanSpace ℝ (Fin 2)) => v 0) h2
  have hcomp : ∀ v i, Continuous (fun s => A s v i) := fun v i =>
    (EuclideanSpace.proj i).continuous.comp (hAs v).continuous
  have hdpos : ∀ s, 0 < d s := fun s => by
    have hd0 : d 0 = 1 := by simp [d, hA1 0 (Or.inl (by norm_num)), e₁, e₂]
    have hdc : Continuous d :=
      ((hcomp e₁ 0).mul (hcomp e₂ 1)).sub ((hcomp e₁ 1).mul (hcomp e₂ 0))
    by_contra h
    obtain ⟨u, -, hu⟩ := intermediate_value_uIcc (a := 0) (b := s) hdc.continuousOn
      (Set.mem_uIcc.2 (Or.inr ⟨not_lt.1 h, hd0 ▸ zero_le_one⟩))
    exact hdne u hu
  -- the turning
  set w : ℝ → ℂ := fun s => Complex.mk (A s e₁ 0) (A s e₁ 1) with hwdef
  have hw0 : ∀ s, w s ≠ 0 := fun s h => by
    have h0 : A s e₁ 0 = 0 := congrArg Complex.re h
    have h1 : A s e₁ 1 = 0 := congrArg Complex.im h
    exact hdne s (by simp [d, h0, h1])
  have hws : ContDiff ℝ ∞ w := by
    rw [show w = fun s => (A s e₁ 0 : ℂ) + (A s e₁ 1 : ℂ) * Complex.I from
      funext fun s => by apply Complex.ext <;> simp [w]]
    exact (Complex.ofRealCLM.contDiff.comp ((EuclideanSpace.proj 0).contDiff.comp (hAs e₁))).add
      ((Complex.ofRealCLM.contDiff.comp
        ((EuclideanSpace.proj 1).contDiff.comp (hAs e₁))).mul contDiff_const)
  set γ : ℝ → ℂ := fun s => (‖w s‖⁻¹ : ℝ) • w s with hγdef
  obtain ⟨θ, k, hθs, hθe, hθ0, hθk⟩ := exists_angle_const_ends (γ := γ)
    (a := 1 / 3) (b := 2 / 3) (((hws.norm ℂ hw0).inv fun s => norm_ne_zero_iff.2 (hw0 s)).smul hws)
    (fun s => by
      rw [hγdef, norm_smul, norm_inv, norm_norm, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hw0 s))])
    (by norm_num) (by norm_num) (fun s hs => by
      have : w s = 1 := by
        simp only [w, hA1 s (hs.imp le_of_lt le_of_lt)]
        apply Complex.ext <;> simp [e₁]
      simp [γ, this])
  have hpolar : ∀ s, A s e₁ 0 = ‖w s‖ * Real.cos (2 * π * θ s) ∧
      A s e₁ 1 = ‖w s‖ * Real.sin (2 * π * θ s) := fun s => by
    have h : w s = (‖w s‖ : ℂ) * Complex.exp ((2 * π * θ s : ℝ) * Complex.I) := by
      push_cast
      rw [← hθe s]
      show w s = (‖w s‖ : ℂ) * ((‖w s‖⁻¹ : ℝ) • w s)
      rw [Complex.real_smul, ← mul_assoc, ← Complex.ofReal_mul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 (hw0 s)), Complex.ofReal_one, one_mul]
    constructor
    · have := congrArg Complex.re h
      rwa [Complex.re_ofReal_mul, Complex.exp_ofReal_mul_I_re] at this
    · have := congrArg Complex.im h
      rwa [Complex.im_ofReal_mul, Complex.exp_ofReal_mul_I_im] at this
  have hrot : ∀ φ : ℝ, ∃ T : (EuclideanSpace ℝ (Fin 2)) →L[ℝ] (EuclideanSpace ℝ (Fin 2)), ∀ v, T v
      = PlaneMap.rot φ v := fun φ =>
    ⟨LinearMap.toContinuousLinearMap
      { toFun := PlaneMap.rot φ
        map_add' := fun u v => by
          ext i
          fin_cases i <;> simp [PlaneMap.rot] <;> ring
        map_smul' := fun c v => by
          ext i
          fin_cases i <;> simp [PlaneMap.rot] <;> ring }, fun v => rfl⟩
  have hder₂ : ∀ s v, fderiv ℝ (fun z => planeSwirl (-θ s) (g₁ (s, z))) 0 v =
      PlaneMap.rot (2 * π * -θ s) (A s v) := fun s v => by
    obtain ⟨T, hT⟩ := hrot (2 * π * -θ s)
    have hd : DifferentiableAt ℝ (fun z => g₁ (s, z)) 0 :=
      DifferentiableAt.comp (0 : (EuclideanSpace ℝ (Fin 2))) (f := fun z => (s, z)) (g := g₁)
        ((hg₁.contDiffAt (hW₁.mem_nhds (h0W s))).differentiableAt (by simp))
        ((differentiableAt_const s).prodMk differentiableAt_id)
    have he : (fun z => planeSwirl (-θ s) (g₁ (s, z))) =ᶠ[𝓝 0] fun z => T (g₁ (s, z)) := by
      filter_upwards [hd.continuousAt.preimage_mem_nhds
        (by rw [hg₁0 s]; exact closedBall_mem_nhds _ two_pos)] with z hz
      exact (planeSwirl_of_le_two _ (mem_closedBall_zero_iff.1 hz)).trans (hT _).symm
    have h : HasFDerivAt (fun z => T (g₁ (s, z))) (T.comp (A s)) 0 :=
      T.hasFDerivAt.comp (g := T) (0 : (EuclideanSpace ℝ (Fin 2))) hd.hasFDerivAt
    rw [he.fderiv_eq, h.fderiv, ← hT]
    rfl
  refine ⟨θ, k, hθs, hθ0, hθk, fun s u hu => ?_⟩
  simp only [hder₂, mul_neg]
  exact injective_segment_rot (norm_pos_iff.2 (hw0 s)) (hpolar s).1 (hpolar s).2 (hdpos s) hu

variable {X : Type} [TopologicalSpace X] [ChartedSpace (EuclideanSpace ℝ (Fin 2)) X]
  [IsManifold (𝓡 2) ∞ X] [T2Space X] {D : EuclideanSpace ℝ (Fin 2) → X}
  (o : Manifold.Orientation (𝓡 2) X)

/-- A compactly supported family of diffeomorphisms of the plane starting at the identity gives
one of orientation-preserving diffeomorphisms of the surface. -/
theorem exists_planeFamily (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D) (hD : Injective D)
    (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z))
    {Θ Θ' : ℝ → EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)}
    (hΘ : ContDiff ℝ ∞ (uncurry Θ)) (hΘ' : ContDiff ℝ ∞ (uncurry Θ'))
    (hinv : ∀ t z, Θ' t (Θ t z) = z ∧ Θ t (Θ' t z) = z)
    {C : Set (EuclideanSpace ℝ (Fin 2))} (hC : IsCompact C) (hid : ∀ t, ∀ z ∉ C, Θ t z = z)
    (h0 : ∀ z, Θ 0 z = z) :
    ∃ L : ℝ → X ≃ₜ X, (∀ t, L t ∈ Surface.diffeoGroup o (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => L p.1 p.2) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => (L p.1).symm p.2) ∧
      (∀ t z, L t (D z) = D (Θ t z)) ∧ ∀ t, (∀ z, Θ t z = z) → L t = 1 := by
  have : IsManifold (𝓡 2) 1 X := IsManifold.of_le (n := ∞) (by simp)
  have hid' : ∀ t, ∀ z ∉ C, Θ' t z = z := fun t z hz => by
    conv_lhs => rw [← hid t z hz]
    exact (hinv t z).1
  have hloc : ∀ z ∈ (univ : Set (EuclideanSpace ℝ (Fin 2))),
      IsLocalDiffeomorphAt 𝓘(ℝ, EuclideanSpace ℝ (Fin 2)) (𝓡 2) ∞ D z := fun z _ =>
    isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
      (Eventually.of_forall fun y => hDs y) (hDd z)
  set P : ℝ → X → X := fun t => implantOn D univ (Θ t)
  set Q : ℝ → X → X := fun t => implantOn D univ (Θ' t)
  have hP : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => P p.1 p.2) :=
    contMDiff_implantOn isOpen_univ hloc hD.injOn hC (subset_univ _) (h := uncurry Θ) hΘ hid
      fun _ _ _ => mem_univ _
  have hQ : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => Q p.1 p.2) :=
    contMDiff_implantOn isOpen_univ hloc hD.injOn hC (subset_univ _) (h := uncurry Θ') hΘ' hid'
      fun _ _ _ => mem_univ _
  have hcancel : ∀ h h' : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2),
      (∀ z, h' (h z) = z) → ∀ x, implantOn D univ h' (implantOn D univ h x) = x := by
    intro h h' hh x
    by_cases hx : x ∈ D '' univ
    · obtain ⟨z, -, rfl⟩ := hx
      rw [implantOn_apply hD.injOn h (mem_univ z), implantOn_apply hD.injOn h' (mem_univ _), hh z]
    · rw [implantOn_of_notMem h hx, implantOn_of_notMem h' hx]
  have hPs : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (P t) := fun t =>
    ContMDiff.comp (g := fun p : ℝ × X => P p.1 p.2) (f := fun x : X => (t, x)) hP
      (ContMDiff.prodMk contMDiff_const contMDiff_id)
  have hQs : ∀ t, ContMDiff (𝓡 2) (𝓡 2) ∞ (Q t) := fun t =>
    ContMDiff.comp (g := fun p : ℝ × X => Q p.1 p.2) (f := fun x : X => (t, x)) hQ
      (ContMDiff.prodMk contMDiff_const contMDiff_id)
  let L : ℝ → X ≃ₜ X := fun t =>
    { toFun := P t
      invFun := Q t
      left_inv := hcancel _ _ fun z => (hinv t z).1
      right_inv := hcancel _ _ fun z => (hinv t z).2
      continuous_toFun := (hPs t).continuous
      continuous_invFun := (hQs t).continuous }
  refine ⟨L, fun t => ?_, hP, hQ, fun t z => implantOn_apply hD.injOn _ (mem_univ z),
    fun t ht => Homeomorph.ext fun x => ?_⟩
  · refine ⟨⟨⟨hPs t, hQs t, Manifold.Orientation.preserves_of_family o (F := P) hP
      (fun t x => Manifold.bijective_mfderiv_of_inverse (g := Q t)
        ((hPs t).mdifferentiableAt (by simp)) ((hQs t).mdifferentiableAt (by simp))
        (Eventually.of_forall (hcancel _ _ fun z => (hinv t z).1))
        (Eventually.of_forall (hcancel _ _ fun z => (hinv t z).2))) ?_ t⟩,
      fun x hx => ?_⟩, image_empty _⟩
    · rw [show P 0 = id from funext fun x => by
        show implantOn D univ (Θ 0) x = x
        rw [show Θ 0 = fun z => z from funext h0, implantOn_id hD.injOn]]
      exact Manifold.Orientation.Preserves.id o
    · rw [ModelWithCorners.Boundaryless.boundary_eq_empty] at hx
      exact hx.elim
  · show implantOn D univ (Θ t) x = x
    rw [show Θ t = fun z => z from funext ht, implantOn_id hD.injOn]

variable {o}

/-- An isotopy from the identity fixing the centre gives one fixing a small disc about it and
leading to the same diffeomorphism followed by an integral swirl. -/
theorem exists_int_isotopy_fixing_small_disc (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D)
    (hD : Injective D) (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) (K : ℝ → X ≃ₜ X)
    (hK : ∀ t, K t ∈ Surface.diffeoGroup o (∅ : Set X))
    (hKs : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => K p.1 p.2)) (hK0 : K 0 = 1)
    (hKp : ∀ t, K t (D 0) = D 0) {R : ℝ} (hR0 : 0 < R) (hR2 : R ≤ 2)
    (hKR : ∀ z, ‖z‖ < R → K 1 (D z) = D z) :
    ∃ (k : ℤ) (δ : ℝ) (H : ℝ → X ≃ₜ X), 0 < δ ∧ δ ≤ 2 ∧
      (∀ s, H s ∈ Surface.diffeoGroup o (∅ : Set X)) ∧
      ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => H p.1 p.2) ∧ H 0 = 1 ∧
      H 1 = swirlHomeo hDs hD hDd (-(k : ℝ)) * K 1 ∧ ∀ s z, ‖z‖ < δ → H s (D z) = D z := by
  have hemb : IsOpenEmbedding D :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hDs.continuous hD
      (Manifold.isOpenMap_of_bijective_mfderiv (hDs.of_le (by simp)) hDd)
  -- the isotopy, still near its ends, read in the plane
  set σ : ℝ → ℝ := SmoothReparam.step (1 / 3) (2 / 3) with hσdef
  set K' : ℝ → X ≃ₜ X := fun s => K (σ s) with hK'def
  have hK's : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => K' p.1 p.2) :=
    ContMDiff.comp (g := fun p : ℝ × X => K p.1 p.2) (f := fun p : ℝ × X => (σ p.1, p.2)) hKs
      (((SmoothReparam.contDiff_step _ _).contMDiff.comp contMDiff_fst).prodMk contMDiff_snd)
  have hK'1 : ∀ s ≤ (1 / 3 : ℝ), K' s = 1 := fun s hs => by
    show K (σ s) = 1
    rw [hσdef, SmoothReparam.step_of_le (by norm_num) hs, hK0]
  have hK'F : ∀ s ≥ (2 / 3 : ℝ), K' s = K 1 := fun s hs => by
    show K (σ s) = K 1
    rw [hσdef, SmoothReparam.step_of_ge (by norm_num) hs]
  set ψ : X → (EuclideanSpace ℝ (Fin 2)) := invFunOn D univ with hψdef
  have hψ : ∀ z, ψ (D z) = z := fun z => hD.injOn.leftInvOn_invFunOn (mem_univ z)
  have hψ' : ∀ y ∈ range D, D (ψ y) = y := by
    rintro _ ⟨z, rfl⟩
    rw [hψ]
  have hψs : ∀ y ∈ range D, ContMDiffAt (𝓡 2) (𝓡 2) ∞ ψ y := by
    rintro _ ⟨z, rfl⟩
    exact (isLocalDiffeomorphAt_invFunOn isOpen_univ hD.injOn (mem_univ z)
      (isLocalDiffeomorphAt_of_bijective_mfderiv (by simp) BoundarylessManifold.isInteriorPoint
        (Eventually.of_forall fun y => hDs y) (hDd z))).contMDiffAt
  set g₁ : ℝ × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun p => ψ (K' p.1 (D
      p.2)) with hg₁def
  set W₁ : Set (ℝ × (EuclideanSpace ℝ (Fin 2))) := {p | K' p.1 (D p.2) ∈ range D} with hW₁def
  have hin : ContMDiff 𝓘(ℝ, ℝ × (EuclideanSpace ℝ (Fin 2))) (𝓡 2) ∞ (fun p : ℝ × (EuclideanSpace ℝ
      (Fin 2)) => K' p.1 (D p.2)) :=
    ContMDiff.comp (g := fun p : ℝ × X => K' p.1 p.2) (f := fun p : ℝ × (EuclideanSpace ℝ (Fin 2))
        => (p.1, D p.2)) hK's
      (contDiff_fst.contMDiff.prodMk (hDs.comp contDiff_snd.contMDiff))
  have hW₁ : IsOpen W₁ := hemb.isOpen_range.preimage hin.continuous
  have hg₁ : ContDiffOn ℝ ∞ g₁ W₁ := fun p hp =>
    (contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp (g := ψ) p (hψs _ hp) (hin p))).contDiffWithinAt
  have h0W : ∀ s : ℝ, (s, (0 : (EuclideanSpace ℝ (Fin 2)))) ∈ W₁ := fun s => ⟨0, (hKp _).symm⟩
  have hg₁0 : ∀ s, g₁ (s, 0) = 0 := fun s => by
    show ψ (K (σ s) (D 0)) = 0
    rw [hKp, hψ]
  have hg₁id : ∀ s z, (s ≤ 1 / 3 ∨ 2 / 3 ≤ s) → ‖z‖ < R → g₁ (s, z) = z := by
    rintro s z (hs | hs) hz <;> show ψ (K' s (D z)) = z
    · rw [hK'1 s hs, Homeomorph.one_apply, hψ]
    · rw [hK'F s hs, hKR z hz, hψ]
  have hAinj : ∀ s, Injective (fderiv ℝ (fun z => g₁ (s, z)) 0) := fun s => by
    have hmem : K' s ∈ Surface.diffeoGroup o (∅ : Set X) := hK _
    have hn : ∀ F : X ≃ₜ X, F (D 0) = D 0 → ∀ᶠ z in 𝓝 (0 : (EuclideanSpace ℝ (Fin 2))), F (D z) ∈
        range D := fun F hF =>
      (F.continuous.comp hDs.continuous).continuousAt.preimage_mem_nhds
        (hemb.isOpen_range.mem_nhds ⟨0, hF.symm⟩)
    have hs' : (K' s).symm (D 0) = D 0 := by rw [Homeomorph.symm_apply_eq]; exact (hKp _).symm
    have hd : ∀ F : X ≃ₜ X, ContMDiff (𝓡 2) (𝓡 2) ∞ F → F (D 0) = D 0 →
        MDifferentiableAt (𝓡 2) (𝓡 2) (fun z => ψ (F (D z))) 0 := fun F hF hF0 =>
      (((hψs _ ⟨0, hF0.symm⟩)).comp 0 ((hF.comp hDs) 0)).mdifferentiableAt (by simp)
    have h := Manifold.bijective_mfderiv_of_inverse (I := 𝓡 2) (I' := 𝓡 2)
      (f := fun z : (EuclideanSpace ℝ (Fin 2)) => ψ (K' s (D z))) (g := fun z => ψ ((K' s).symm (D
          z))) (x := (0 : (EuclideanSpace ℝ (Fin 2))))
      (hd _ hmem.1.1.1 (hKp _)) (by
        show MDifferentiableAt _ _ _ (ψ (K' s (D 0)))
        rw [show K' s (D 0) = D 0 from hKp _, hψ]
        exact hd _ hmem.1.1.2.1 hs') (by
        filter_upwards [hn (K' s) (hKp _)] with z hz
        show ψ ((K' s).symm (D (ψ (K' s (D z))))) = z
        rw [hψ' _ hz, Homeomorph.symm_apply_apply, hψ]) (by
        rw [show ψ (K' s (D 0)) = 0 from hg₁0 s]
        filter_upwards [hn (K' s).symm hs'] with z hz
        show ψ (K' s (D (ψ ((K' s).symm (D z))))) = z
        rw [hψ' _ hz, Homeomorph.apply_symm_apply, hψ])
    rw [mfderiv_eq_fderiv] at h
    exact h.1
  obtain ⟨θ, k, hθs, hθ0, hθk, hseg⟩ := exists_turning hW₁ hg₁ h0W hg₁0 hAinj hR0 hg₁id
  -- the germs
  set g₂ : ℝ × (EuclideanSpace ℝ (Fin 2)) → (EuclideanSpace ℝ (Fin 2)) := fun p => planeSwirl (-θ
      p.1) (g₁ p) with hg₂def
  have hg₂ : ContDiffOn ℝ ∞ g₂ W₁ :=
    ContDiff.comp_contDiffOn (g := fun q : ℝ × (EuclideanSpace ℝ (Fin 2)) => planeSwirl q.1 q.2)
      (f := fun p : ℝ × (EuclideanSpace ℝ (Fin 2)) => (-θ p.1, g₁ p)) contDiff_planeSwirl
      (((hθs.comp contDiff_fst).neg).contDiffOn.prodMk hg₁)
  obtain ⟨Θ, Θ', δ, C, hδ, hδr, hC, hΘ, hΘ', hinv, hΘid, hΘends, hΘg⟩ :=
    exists_family_eq_germ (a := 1 / 4) (b := 3 / 4) (r := R) hW₁ hg₂ (fun s _ => h0W s)
      (by norm_num) (by norm_num) hR0 (fun s z hs hz _ => by
        show planeSwirl (-θ s) (g₁ (s, z)) = z
        rcases hs with hs | hs
        · rw [hg₁id s z (Or.inl (by linarith)) hz, hθ0 s (by linarith), neg_zero, planeSwirl_zero]
        · rw [hg₁id s z (Or.inr (by linarith)) hz, hθk s (by linarith), ← Int.cast_neg,
            planeSwirl_intCast_of_le_two _ (by linarith)])
      (fun s _ u hu => hseg s u hu)
  obtain ⟨A', B', -, hB', hA', hB0', hAB'⟩ := generalized_tube_lemma
    (isCompact_Icc (a := (0 : ℝ)) (b := 1)) (isCompact_singleton (x := (0 : (EuclideanSpace ℝ (Fin
        2))))) hW₁ (by
      rintro ⟨s, z⟩ ⟨-, hz⟩
      rw [mem_singleton_iff] at hz
      subst hz
      exact h0W s)
  obtain ⟨δ₁, hδ₁, hball⟩ := Metric.mem_nhds_iff.1 (hB'.mem_nhds (hB0' rfl))
  set δ' : ℝ := min δ δ₁ with hδ'def
  have hδ' : 0 < δ' := lt_min hδ hδ₁
  have hΘ'0 : ∀ t, t ∉ Ioo (0 : ℝ) 1 → ∀ z, Θ' t z = z := fun t ht z => by
    conv_lhs => rw [← hΘends t ht z]
    exact (hinv t z).1
  obtain ⟨P, hP, hPs, -, hPD, hP1⟩ := exists_planeFamily o hDs hD hDd hΘ' hΘ
    (fun t z => ⟨(hinv t z).2, (hinv t z).1⟩) hC (fun t z hz => (hΘid t z hz).2)
    (hΘ'0 0 fun h => lt_irrefl _ h.1)
  -- an isotopy from the identity fixing a small disc
  set F := K 1 with hFdef
  set T : ℝ → X ≃ₜ X := swirlHomeo hDs hD hDd with hTdef
  have hTm : ∀ s, T s ∈ Surface.diffeoGroup o (∅ : Set X) := fun s =>
    ⟨(swirlHomeo_mem_diffeoGroup o hDs hD hDd s).1, image_empty _⟩
  set H : ℝ → X ≃ₜ X := fun s => P s * (T (-θ s) * K' s) with hHdef
  have hHm : ∀ s, H s ∈ Surface.diffeoGroup o (∅ : Set X) := fun s =>
    mul_mem (hP s) (mul_mem (hTm _) (hK _))
  have hHs : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => H p.1 p.2) := by
    have h2 : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞
        (fun p : ℝ × X => T (-θ p.1) (K' p.1 p.2)) :=
      ContMDiff.comp (g := fun q : ℝ × X => swirl D q.1 q.2)
        (f := fun p : ℝ × X => (-θ p.1, K' p.1 p.2)) (contMDiff_swirl hDs hD hDd)
        (((hθs.neg).contMDiff.comp contMDiff_fst).prodMk hK's)
    exact ContMDiff.comp (g := fun q : ℝ × X => P q.1 q.2)
      (f := fun p : ℝ × X => (p.1, T (-θ p.1) (K' p.1 p.2))) hPs (contMDiff_fst.prodMk h2)
  have hH0 : H 0 = 1 := by
    show P 0 * (T (-θ 0) * K' 0) = 1
    rw [hP1 0 (hΘ'0 0 fun h => lt_irrefl _ h.1), hK'1 0 (by norm_num), hθ0 0 (by norm_num),
      one_mul, mul_one, neg_zero]
    exact Homeomorph.ext (swirl_zero hD)
  have hH1 : H 1 = T (-(k : ℝ)) * F := by
    show P 1 * (T (-θ 1) * K' 1) = T (-(k : ℝ)) * F
    rw [hP1 1 (hΘ'0 1 fun h => lt_irrefl _ h.2), hK'F 1 (by norm_num), hθk 1 (by norm_num),
      one_mul]
  have hTk : ∀ (m : ℤ) z, ‖z‖ ≤ 2 → T m (D z) = D z := fun m z hz => by
    show swirl D m (D z) = D z
    rw [swirl_apply hD, planeSwirl_intCast_of_le_two m hz]
  have hHδ : ∀ s z, ‖z‖ < δ' → H s (D z) = D z := fun s z hz => by
    have hzδ : ‖z‖ < δ := hz.trans_le (min_le_left _ _)
    show P s (T (-θ s) (K' s (D z))) = D z
    by_cases hs : s ∈ Icc (0 : ℝ) 1
    · have hsz : (s, z) ∈ W₁ :=
        hAB' ⟨hA' hs, hball (mem_ball_zero_iff.2 (hz.trans_le (min_le_right _ _)))⟩
      rw [show K' s (D z) = D (g₁ (s, z)) from (hψ' _ hsz).symm,
        show T (-θ s) (D (g₁ (s, z))) = D (g₂ (s, z)) from swirl_apply hD _ _, hPD,
        ← hΘg s hs z hzδ, (hinv s z).1]
    · rw [hP1 s (hΘ'0 s fun h => hs (Ioo_subset_Icc_self h)), Homeomorph.one_apply]
      rcases not_and_or.1 hs with hs | hs
      · rw [hK'1 s (by linarith [not_le.1 hs]), hθ0 s (by linarith [not_le.1 hs]), neg_zero,
          Homeomorph.one_apply]
        exact swirl_zero hD _
      · rw [hK'F s (by linarith [not_le.1 hs]), hθk s (by linarith [not_le.1 hs]),
          hKR z (hzδ.trans_le hδr), ← Int.cast_neg]
        exact hTk _ z (by linarith [hzδ.trans_le hδr])
  refine ⟨k, δ', H, hδ', (min_le_left _ _).trans (hδr.trans hR2), hHm, hHs, hH0, hH1, hHδ⟩

/-- A diffeomorphism fixing a disc which is the end of an isotopy from the identity fixing a
smaller disc is isotopic to the identity through diffeomorphisms fixing the disc. -/
theorem smoothIsotopicThrough_fixing_one_of_small_disc (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D)
    (hD : Injective D) (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) (H : ℝ → X ≃ₜ X)
    (hHm : ∀ s, H s ∈ Surface.diffeoGroup o (∅ : Set X))
    (hHs : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => H p.1 p.2)) (hH0 : H 0 = 1)
    {δ : ℝ} (hδ : 0 < δ) (hδ2 : δ ≤ 2) (hHδ : ∀ s z, ‖z‖ < δ → H s (D z) = D z) {R : ℝ}
    (hR2 : R ≤ 2) (hF'R : ∀ z, ‖z‖ < R → H 1 (D z) = D z) :
    Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup o (∅ : Set X) ⊓ Homeomorph.fixing (D '' ball 0 R)) (H 1) 1 := by
  -- shrinking the disc
  set l : ℝ := δ / 4 with hldef
  have hl0 : 0 < l := by positivity
  have hl1 : l ≤ 1 := by
    have : δ ≤ 2 := hδ2
    rw [hldef]
    linarith
  have hscale : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * (1 - l) ∧ 1 - t * (1 - l) ≤ 1 := fun t ht =>
    ⟨by nlinarith [ht.1, ht.2], by nlinarith [ht.1, ht.2]⟩
  obtain ⟨S, τ, hS, -, -, hτ0, hτ1, hτI, hag⟩ :=
    Manifold.exists_supportedFamily_extending (K := closedBall (0 : (EuclideanSpace ℝ (Fin 2))) 2)
        (W := univ)
      (O := ball 0 3) (V := ∅) (f := fun t z => (1 - t * (1 - l)) • z) (isCompact_closedBall _ _)
      isOpen_univ (subset_univ _)
      ((((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
        contDiff_snd)).contDiffOn) (fun z _ => by simp) isOpen_ball isOpen_empty
      (fun _ _ h => absurd h.1 (notMem_empty _))
      (fun t ht z _ z' _ h => smul_right_injective (EuclideanSpace ℝ (Fin 2)) (hscale t ht).1.ne' h)
      (fun t ht z _ => by
        have e : HasFDerivAt (fun y : (EuclideanSpace ℝ (Fin 2)) => (1 - t * (1 - l)) • y)
            ((1 - t * (1 - l)) • ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) z :=
          (hasFDerivAt_id z).const_smul (1 - t * (1 - l))
        rw [e.fderiv]
        exact ⟨smul_right_injective (EuclideanSpace ℝ (Fin 2)) (hscale t ht).1.ne',
          fun v => ⟨(1 - t * (1 - l))⁻¹ • v, smul_inv_smul₀ (hscale t ht).1.ne' v⟩⟩)
      (fun t ht z hz => Or.inl (mem_ball_zero_iff.2 (by
        have hz' := mem_closedBall_zero_iff.1 hz
        rw [norm_smul, Real.norm_of_nonneg (hscale t ht).1.le]
        nlinarith [(hscale t ht).2, norm_nonneg z])))
  obtain ⟨hSs, hS0, ⟨S', hS's, hSinv⟩, C', hC', -, hSid⟩ := id hS
  obtain ⟨L, hL, hLs, hLs', hLD, hL1⟩ :=
    exists_planeFamily o hDs hD hDd hSs hS's hSinv hC' hSid hS0
  have hLD' : ∀ t z, ‖z‖ ≤ 2 → L t (D z) = D ((1 - τ t * (1 - l)) • z) := fun t z hz => by
    rw [hLD, hag.self_of_nhdsSet z (mem_closedBall_zero_iff.2 hz) t]
  set G := Surface.diffeoGroup o (∅ : Set X) ⊓ Homeomorph.fixing (D '' ball 0 R)
  set F' := H 1 with hF'def
  have hF'm : F' ∈ Surface.diffeoGroup o (∅ : Set X) := hHm 1
  have hfix : ∀ (Φ : X ≃ₜ X) t, (∀ z, ‖z‖ < R → Φ (D ((1 - τ t * (1 - l)) • z)) =
      D ((1 - τ t * (1 - l)) • z)) → ∀ y ∈ D '' ball 0 R, ((L t)⁻¹ * Φ * L t) y = y := by
    rintro Φ t h _ ⟨z, hz, rfl⟩
    have hz' := mem_ball_zero_iff.1 hz
    show (L t).symm (Φ (L t (D z))) = D z
    rw [Homeomorph.symm_apply_eq, hLD' t z (by linarith), h z hz']
  have hnorm : ∀ t, ∀ z : (EuclideanSpace ℝ (Fin 2)), ‖z‖ < R → ‖(1 - τ t * (1 - l)) • z‖ < R :=
      fun t z hz => by
    rw [norm_smul, Real.norm_of_nonneg (hscale _ (hτI t)).1.le]
    nlinarith [(hscale _ (hτI t)).2, norm_nonneg z]
  have h₁ : Surface.SmoothIsotopicThrough (𝓡 2) G F' ((L 1)⁻¹ * F' * L 1) := by
    refine ⟨fun t => (L t)⁻¹ * F' * L t,
      fun t => Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem (hL t)) hF'm) (hL t),
        hfix F' t fun z hz => hF'R _ (hnorm t z hz)⟩, ?_, ?_, rfl⟩
    · exact ContMDiff.comp (g := fun q : ℝ × X => (L q.1).symm q.2)
        (f := fun p : ℝ × X => (p.1, F' (L p.1 p.2))) hLs'
        (contMDiff_fst.prodMk (hF'm.1.1.1.comp hLs))
    · show (L 0)⁻¹ * F' * L 0 = F'
      rw [hL1 0 hS0, inv_one, one_mul, mul_one]
  have h₂ : Surface.SmoothIsotopicThrough (𝓡 2) G ((L 1)⁻¹ * F' * L 1) 1 := by
    refine ⟨fun t => (L 1)⁻¹ * H (1 - t) * L 1,
      fun t => Subgroup.mem_inf.2 ⟨mul_mem (mul_mem (inv_mem (hL 1)) (hHm _)) (hL 1),
        hfix _ 1 fun z hz => hHδ _ _ ?_⟩, ?_, ?_, ?_⟩
    · rw [hτ1, norm_smul, Real.norm_of_nonneg (by linarith : (0 : ℝ) ≤ 1 - 1 * (1 - l)),
        show 1 - 1 * (1 - l) = δ / 4 by rw [hldef]; ring]
      nlinarith [norm_nonneg z]
    · exact (hL 1).1.1.2.1.comp (ContMDiff.comp (g := fun q : ℝ × X => H q.1 q.2)
        (f := fun p : ℝ × X => (1 - p.1, L 1 p.2)) hHs
        (((contDiff_const.sub contDiff_id).contMDiff.comp contMDiff_fst).prodMk
          ((hL 1).1.1.1.comp contMDiff_snd)))
    · show (L 1)⁻¹ * H (1 - 0) * L 1 = (L 1)⁻¹ * F' * L 1
      rw [sub_zero]
    · show (L 1)⁻¹ * H (1 - 1) * L 1 = 1
      rw [sub_self, hH0, mul_one, inv_mul_cancel]
  exact h₁.trans h₂ h₁.mem_right.1.1.1.2.1

/-- A smooth isotopy from the identity which fixes the centre of an embedded plane and ends at a
diffeomorphism fixing the disc of radius `R ≤ 2` ends at a diffeomorphism isotopic to an integral
swirl through diffeomorphisms fixing that disc. -/
theorem exists_int_smoothIsotopicThrough_fixing (hDs : ContMDiff (𝓡 2) (𝓡 2) ∞ D)
    (hD : Injective D) (hDd : ∀ z, Bijective (mfderiv (𝓡 2) (𝓡 2) D z)) (K : ℝ → X ≃ₜ X)
    (hK : ∀ t, K t ∈ Surface.diffeoGroup o (∅ : Set X))
    (hKs : ContMDiff (𝓘(ℝ).prod (𝓡 2)) (𝓡 2) ∞ (fun p : ℝ × X => K p.1 p.2)) (hK0 : K 0 = 1)
    (hKp : ∀ t, K t (D 0) = D 0) {R : ℝ} (hR0 : 0 < R) (hR2 : R ≤ 2)
    (hKR : ∀ z, ‖z‖ < R → K 1 (D z) = D z) :
    ∃ k : ℤ, Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup o (∅ : Set X) ⊓ Homeomorph.fixing (D '' ball 0 R)) (K 1)
      (swirlHomeo hDs hD hDd k) := by
  obtain ⟨k, δ, H, hδ, hδ2, hHm, hHs, hH0, hH1, hHδ⟩ :=
    exists_int_isotopy_fixing_small_disc hDs hD hDd K hK hKs hK0 hKp hR0 hR2 hKR
  set T : ℝ → X ≃ₜ X := swirlHomeo hDs hD hDd with hTdef
  have hTk : ∀ (m : ℤ) z, ‖z‖ ≤ 2 → T m (D z) = D z := fun m z hz => by
    show swirl D m (D z) = D z
    rw [swirl_apply hD, planeSwirl_intCast_of_le_two m hz]
  have h₃ := smoothIsotopicThrough_fixing_one_of_small_disc hDs hD hDd H hHm hHs hH0 hδ hδ2 hHδ
    hR2 fun z hz => by
      rw [hH1, show (T (-(k : ℝ)) * K 1) (D z) = T (-(k : ℝ)) (K 1 (D z)) from rfl, hKR z hz,
        ← Int.cast_neg]
      exact hTk _ z (by linarith)
  rw [hH1] at h₃
  have hTm : T k ∈ Surface.diffeoGroup o (∅ : Set X) :=
    ⟨(swirlHomeo_mem_diffeoGroup o hDs hD hDd k).1, image_empty _⟩
  have hk : Surface.SmoothIsotopicThrough (𝓡 2)
      (Surface.diffeoGroup o (∅ : Set X) ⊓ Homeomorph.fixing (D '' ball 0 R)) (T k) (T k) :=
    Surface.SmoothIsotopicThrough.refl
      ⟨hTm, by rintro _ ⟨z, hz, rfl⟩; exact hTk k z (by linarith [mem_ball_zero_iff.1 hz])⟩
      hTm.1.1.1
  refine ⟨k, ?_⟩
  have h₄ := hk.mul h₃
  rw [mul_one, show T k * (T (-(k : ℝ)) * K 1) = K 1 from Homeomorph.ext fun x => by
    show swirl D k (swirl D (-(k : ℝ)) (K 1 x)) = K 1 x
    rw [← swirl_add hD, add_neg_cancel, swirl_zero hD]] at h₄
  exact h₄

end StableMappingClass
