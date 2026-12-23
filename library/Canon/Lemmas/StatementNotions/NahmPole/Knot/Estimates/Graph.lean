/-
The graph norm of the system on three coordinates.
-/
import Canon.Lemmas.Analysis.DiracSystem.Garding
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.Commute
import Canon.Lemmas.StatementNotions.NahmPole.Knot.Estimates.WeakKernel

/-!
# The graph norm

For compact supports on the half space, `∫ R ‖L u‖²` is the sum of the radial and the angular
energies, and on an annulus the graph norm bounds `y⁻¹ u` and all first derivatives in square mean.

## Main definitions

* `KapustinWitten.KnotEstimate.mass`, `KapustinWitten.KnotEstimate.System.angularEnergy`: the
  squares of the norms of `u` and `T u` in the weight `R⁻¹`.

## Main results

* `KapustinWitten.KnotEstimate.System.integral_radius_norm_sq_opThree`: the splitting.
* `KapustinWitten.KnotEstimate.System.exists_annulus_bound`: the bound on an annulus.
-/

open Set MeasureTheory Filter Topology
open scoped RealInnerProductSpace ContDiff

noncomputable section

namespace KapustinWitten.KnotEstimate

variable {F : Type*} [NormedAddCommGroup F]

/-- The square of the norm in the weight `R⁻¹`. -/
def mass (u : (Fin 3 → ℝ) → F) : ℝ := ∫ x, (radius x)⁻¹ * ‖u x‖ ^ 2

/-- It is not negative. -/
theorem mass_nonneg (u : (Fin 3 → ℝ) → F) : 0 ≤ mass u :=
  integral_nonneg fun _ => mul_nonneg (inv_nonneg.2 (Real.sqrt_nonneg _)) (sq_nonneg _)

/-- The distance to the origin is continuous. -/
theorem continuous_radius : Continuous radius :=
  (continuous_finsetSum _ fun b _ => (continuous_apply b).pow 2).sqrt

/-- It is smooth on the half space. -/
theorem contDiffAt_radius {x : Fin 3 → ℝ} (hx : x ∈ upperThree) : ContDiffAt ℝ ∞ radius x :=
  (ContDiff.sum fun a _ => (contDiff_apply ℝ ℝ a).pow 2).contDiffAt.sqrt
    (by rw [← radius_sq]; exact pow_ne_zero 2 (radius_pos hx).ne')

/-- The inverse distance is continuous on the half space. -/
theorem continuousAt_inv_radius {x : Fin 3 → ℝ} (hx : x ∈ upperThree) :
    ContinuousAt (fun y => (radius y)⁻¹) x :=
  continuous_radius.continuousAt.inv₀ (radius_pos hx).ne'

/-- A function continuous on the half space that vanishes off a compact subset of it is
integrable. -/
theorem integrable_of_upperThree {u : (Fin 3 → ℝ) → F} (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ upperThree) {g : (Fin 3 → ℝ) → ℝ}
    (hg : ∀ x ∈ upperThree, ContinuousAt g x) (h0 : ∀ x ∉ tsupport u, g x = 0) : Integrable g :=
  NahmPole.integrable_of_support
    (t := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2)
    huc (fun _ hx => hus hx) hg h0

/-- The integrand of the mass is integrable. -/
theorem integrable_mass {u : (Fin 3 → ℝ) → F} (hu : Continuous u) (huc : HasCompactSupport u)
    (hus : tsupport u ⊆ upperThree) : Integrable fun x => (radius x)⁻¹ * ‖u x‖ ^ 2 :=
  integrable_of_upperThree huc hus
    (fun _ hx => (continuousAt_inv_radius hx).mul (hu.continuousAt.norm.pow 2))
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]

end KapustinWitten.KnotEstimate

namespace KapustinWitten.KnotEstimate.System

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] (S : System F)

/-- The square of the norm of the angular operator in the weight `R⁻¹`. -/
def angularEnergy (u : (Fin 3 → ℝ) → F) : ℝ := mass (S.angular u)

/-- The angular operator keeps supports. -/
theorem angular_eq_zero {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hx : x ∉ tsupport u) :
    S.angular u x = 0 := by
  simp [angular, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

/-- So does the system. -/
theorem opThree_eq_zero {u : (Fin 3 → ℝ) → F} {x : Fin 3 → ℝ} (hx : x ∉ tsupport u) :
    S.opThree u x = 0 := by
  simp [opThree, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]

/-- The system of a function is continuous on the half space. -/
theorem continuousOn_opThree {u : (Fin 3 → ℝ) → F} (hu : ContDiffOn ℝ 1 u upperThree) :
    ContinuousOn (S.opThree u) upperThree :=
  (continuousOn_finsetSum _ fun b _ => (S.spatial b).continuous.comp_continuousOn
    ((hu.continuousOn_fderiv_of_isOpen isOpen_upperThree le_rfl).clm_apply continuousOn_const)).add
    (S.contDiffOn_zero.continuousOn.clm_apply hu.continuousOn)

/-- The angular operator of a smooth function is smooth on the half space. -/
theorem contDiffOn_angular {u : (Fin 3 → ℝ) → F} (hu : ContDiffOn ℝ ∞ u upperThree) :
    ContDiffOn ℝ ∞ (S.angular u) upperThree := by
  have hr : ContDiff ℝ ∞ S.radialAdj :=
    ContDiff.sum fun b _ => (contDiff_apply ℝ ℝ b).smul contDiff_const
  exact ((ContDiffOn.sum fun b _ => ((hr.clm_comp contDiff_const).sub
      ((contDiff_apply ℝ ℝ b).smul contDiff_const)).contDiffOn.clm_apply
      ((hu.fderiv_of_isOpen isOpen_upperThree le_rfl).clm_apply contDiffOn_const)).add
    (hr.contDiffOn.clm_apply (S.contDiffOn_zero.clm_apply hu))).sub hu

/-- The integrand of the angular energy is integrable. -/
theorem integrable_angularEnergy {u : (Fin 3 → ℝ) → F} (hu : ContDiff ℝ 1 u)
    (huc : HasCompactSupport u) (hus : tsupport u ⊆ upperThree) :
    Integrable fun x => (radius x)⁻¹ * ‖S.angular u x‖ ^ 2 :=
  integrable_of_upperThree huc hus
    (fun _ hx => (continuousAt_inv_radius hx).mul (((S.continuousOn_angular hu.contDiffOn
      ).continuousAt (isOpen_upperThree.mem_nhds hx)).norm.pow 2))
    fun x hx => by simp [S.angular_eq_zero hx]

/-- **The splitting of the graph norm.** -/
theorem integral_radius_norm_sq_opThree [FiniteDimensional ℝ F] {u : (Fin 3 → ℝ) → F}
    (hu : ContDiff ℝ ∞ u) (huc : HasCompactSupport u) (hus : tsupport u ⊆ upperThree) :
    ∫ x, radius x * ‖S.opThree u x‖ ^ 2 = mass (euler u) + S.angularEnergy u := by
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have he : Continuous (euler u) :=
    ((hu1.continuous_fderiv one_ne_zero).clm_apply continuous_id).add hu1.continuous
  have hz : ∀ x ∉ tsupport u, euler u x = 0 ∧ S.angular u x = 0 := fun x hx =>
    ⟨by simp [euler, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx],
      S.angular_eq_zero hx⟩
  have hTc : ∀ x ∈ upperThree, ContinuousAt (S.angular u) x := fun x hx =>
    (S.continuousOn_angular hu1.contDiffOn).continuousAt (isOpen_upperThree.mem_nhds hx)
  have i1 : Integrable fun x => (radius x)⁻¹ * ‖euler u x‖ ^ 2 :=
    integrable_of_upperThree huc hus
      (fun x hx => (continuousAt_inv_radius hx).mul (he.continuousAt.norm.pow 2))
      fun x hx => by simp [(hz x hx).1]
  have i2 := S.integrable_angularEnergy hu1 huc hus
  have i3 : Integrable fun x => (radius x)⁻¹ * ⟪euler u x, S.angular u x⟫ :=
    integrable_of_upperThree huc hus
      (fun x hx => (continuousAt_inv_radius hx).mul (he.continuousAt.inner (hTc x hx)))
      fun x hx => by simp [(hz x hx).1]
  calc ∫ x, radius x * ‖S.opThree u x‖ ^ 2
      = ∫ x, (((radius x)⁻¹ * ‖euler u x‖ ^ 2 + (radius x)⁻¹ * ‖S.angular u x‖ ^ 2) +
          2 * ((radius x)⁻¹ * ⟪euler u x, S.angular u x⟫)) := by
        refine integral_congr_ae (ae_of_all _ fun x => ?_)
        by_cases hx : x ∈ tsupport u
        · have hR := radius_pos (hus hx)
          have h := congrArg (· ^ 2) (S.radius_mul_norm_opThree u x)
          simp only [mul_pow] at h
          rw [show fderiv ℝ u x x + u x = euler u x from rfl, norm_add_sq_real] at h
          field_simp
          linear_combination h
        · simp [S.opThree_eq_zero hx, hz x hx]
    _ = _ := by
        have i4 : Integrable fun x => (radius x)⁻¹ * ‖euler u x‖ ^ 2 +
            (radius x)⁻¹ * ‖S.angular u x‖ ^ 2 := i1.add i2
        have i5 : Integrable fun x => 2 * ((radius x)⁻¹ * ⟪euler u x, S.angular u x⟫) :=
          i3.const_mul 2
        rw [integral_add i4 i5, integral_add i1 i2, integral_const_mul,
          S.integral_cross_eq_zero hu huc hus, mul_zero, add_zero]
        rfl

/-- The radial symbols preserve products up to the square of the radius. -/
theorem inner_radialAdj_radialAdj (x : Fin 3 → ℝ) (p q : F) :
    ⟪S.radialAdj x p, S.radialAdj x q⟫ = radius x ^ 2 * ⟪p, q⟫ := by
  rw [S.inner_radialAdj, S.radialSymbol_radialAdj, real_inner_smul_right, radius_sq]

/-- Integration by parts between the system and its adjoint. -/
theorem integral_inner_opThreeAdj {w ψ : (Fin 3 → ℝ) → F}
    (hw : ContDiffOn ℝ 1 w upperThree) (hψ : ContDiff ℝ 1 ψ) (hψc : HasCompactSupport ψ)
    (hψs : tsupport ψ ⊆ upperThree) :
    ∫ x, ⟪w x, S.opThreeAdj ψ x⟫ = ∫ x, ⟪S.opThree w x, ψ x⟫ := by
  set φ : Fin 3 → (Fin 3 → ℝ) → ℝ := fun b x => ⟪S.spatial b (w x), ψ x⟫
  have hwat : ∀ x ∈ upperThree, ContDiffAt ℝ 1 w x := fun x hx =>
    hw.contDiffAt (isOpen_upperThree.mem_nhds hx)
  have hφ : ∀ b, ContDiff ℝ 1 (φ b) := fun b =>
    NahmPole.contDiff_of_support (u := ψ)
      (t := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) 2) (fun _ hx => hψs hx)
      (fun x hx => ((S.spatial b).contDiff.contDiffAt.comp x (hwat x hx)).inner ℝ hψ.contDiffAt)
      fun x hx => by simp [φ, hx]
  have hφc : ∀ b, HasCompactSupport (φ b) := fun b => hψc.mono fun x hx hx' => hx (by simp [φ, hx'])
  have hint : ∀ b, Integrable fun x => fderiv ℝ (φ b) x (Pi.single b 1) := fun b =>
    (((hφ b).continuous_fderiv one_ne_zero).clm_apply
      continuous_const).integrable_of_hasCompactSupport ((hφc b).fderiv_apply ℝ _)
  have key : ∀ x, ∑ b, fderiv ℝ (φ b) x (Pi.single b 1) =
      ⟪S.opThree w x, ψ x⟫ - ⟪w x, S.opThreeAdj ψ x⟫ := by
    intro x
    by_cases hx : x ∈ tsupport ψ
    · have hb : ∀ b, fderiv ℝ (φ b) x (Pi.single b 1) =
          ⟪S.spatial b (fderiv ℝ w x (Pi.single b 1)), ψ x⟫ +
            ⟪w x, S.spatialAdj b (fderiv ℝ ψ x (Pi.single b 1))⟫ := fun b => by
        rw [show fderiv ℝ (φ b) x = _ from (((S.spatial b).hasFDerivAt.comp x
          ((hwat x (hψs hx)).differentiableAt one_ne_zero).hasFDerivAt).inner ℝ
            (hψ.differentiable one_ne_zero x).hasFDerivAt).fderiv]
        simp [S.inner_spatial, add_comm]
      simp only [hb, opThree, opThreeAdj, inner_add_left, inner_add_right, inner_neg_right,
        sum_inner, inner_sum, S.symm x (hψs hx), Finset.sum_add_distrib]
      ring
    · have hf : ∀ b, fderiv ℝ (φ b) x = 0 := fun b => fderiv_of_notMem_tsupport ℝ fun hb => hx
        (closure_mono (fun y (hy : φ b y ≠ 0) (hy' : ψ y = 0) => hy (by simp [φ, hy'])) hb)
      simp [hf, opThreeAdj, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have i1 : Integrable fun x => ⟪S.opThree w x, ψ x⟫ := integrable_of_upperThree hψc hψs
    (fun x hx => (((S.continuousOn_opThree hw).continuousAt (isOpen_upperThree.mem_nhds hx))).inner
      hψ.continuous.continuousAt) fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  have i2 : Integrable fun x => ⟪w x, S.opThreeAdj ψ x⟫ := integrable_of_upperThree hψc hψs
    (fun x hx => (hwat x hx).continuousAt.inner
      (((continuous_finsetSum _ fun b _ => (S.spatialAdj b).continuous.comp
        ((hψ.continuous_fderiv one_ne_zero).clm_apply continuous_const)).neg.continuousAt).add
        ((S.contDiffOn_zero.continuousOn.continuousAt (isOpen_upperThree.mem_nhds hx)).clm_apply
          hψ.continuous.continuousAt)))
    fun x hx => by
      simp [opThreeAdj, fderiv_of_notMem_tsupport ℝ hx, image_eq_zero_of_notMem_tsupport hx]
  have h := integral_finsetSum Finset.univ fun b (_ : b ∈ (Finset.univ : Finset (Fin 3))) => hint b
  simp only [key, DiracSystem.integral_fderiv_apply_eq_zero (hφ _) (hφc _),
    Finset.sum_const_zero] at h
  rw [integral_sub i1 i2, sub_eq_zero] at h
  exact h.symm

/-- **The bound on an annulus.** -/
theorem exists_annulus_bound {a b : ℝ} (ha : 0 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : (Fin 3 → ℝ) → F, ContDiff ℝ ∞ u → HasCompactSupport u →
      tsupport u ⊆ upperThree → (∀ x ∈ tsupport u, a ≤ radius x ∧ radius x ≤ b) →
      (∫ x, (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2) + ∑ j, ∫ x, ‖fderiv ℝ u x (Pi.single j 1)‖ ^ 2 ≤
        C * ((∫ x, ‖S.opThree u x‖ ^ 2) + ∫ x, ‖u x‖ ^ 2) := by
  set K : Set (Fin 3 → ℝ) := Icc (fun _ => -|b|) (fun _ => |b|) ∩ {x | a ≤ radius x}
  have hK : IsCompact K :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_radius)
  obtain ⟨C, hC, hcol⟩ := S.exists_collar_bound (μ := volume)
    (π := ContinuousLinearMap.id ℝ (Fin 3 → ℝ)) (e := Pi.single 2 1)
    (v := fun j : Fin 2 => Pi.single j.castSucc 1) (σ := Fin.succ) (Fin.succ_injective _) rfl
    (fun j => by fin_cases j <;> simp) hK fun x hx (h0 : x 2 = 0) => by
      have := pow_le_pow_left₀ ha.le (show a ≤ radius x from hx.2) 2
      rw [radius_sq, Fin.sum_univ_three, h0] at this
      show 0 < x 0 ^ 2 + x 1 ^ 2
      nlinarith [pow_pos ha 2]
  obtain ⟨B, hB⟩ := S.bound
  refine ⟨C + (2 + 2 * B ^ 2 * C), by positivity, fun u hu huc hus hR => ?_⟩
  have hu1 : ContDiff ℝ 1 u := hu.of_le (by simp)
  have hu2 : ContDiff ℝ 2 u := hu.of_le (WithTop.coe_le_coe.2 le_top)
  have hK0 : ∀ x ∉ K, (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2 = 0 := fun x hx => by
    rw [image_eq_zero_of_notMem_tsupport (f := u) (x := x) fun h => hx ⟨?_, (hR x h).1⟩]
    · simp
    have hb : ∀ i, |x i| ≤ |b| := fun i => (Real.abs_le_sqrt
      (Finset.single_le_sum (f := fun j => x j ^ 2) (fun j _ => sq_nonneg _)
        (Finset.mem_univ i))).trans ((hR x h).2.trans (le_abs_self b))
    exact ⟨fun i => (abs_le.1 (hb i)).1, fun i => (abs_le.1 (hb i)).2⟩
  have h1 := hcol u hu2 huc hus
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero
    (fun x hx => by simpa [height] using hK0 x hx)] at h1
  simp only [height, ContinuousLinearMap.comp_id, ContinuousLinearMap.proj_apply,
    ← S.opThree_eq_spaceOp] at h1
  have iD : Integrable fun x => ‖S.opThree u x‖ ^ 2 := integrable_of_upperThree huc hus
    (fun x hx => (((S.continuousOn_opThree hu1.contDiffOn).continuousAt
      (isOpen_upperThree.mem_nhds hx))).norm.pow 2)
    fun x hx => by simp [S.opThree_eq_zero hx]
  have iW : Integrable fun x => (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2 := integrable_of_upperThree huc hus
    (fun x hx => (((continuous_apply 2).continuousAt.pow 2).inv₀
      (pow_ne_zero 2 (show 0 < x 2 from hx).ne')).mul (hu.continuous.continuousAt.norm.pow 2))
    fun x hx => by simp [image_eq_zero_of_notMem_tsupport hx]
  set d : Fin 3 → (Fin 3 → ℝ) → F := fun j x => fderiv ℝ u x (Pi.single j 1)
  set P : (Fin 3 → ℝ) → F := fun x => ∑ j, S.spatial j (d j x)
  have dc : ∀ j, Continuous (d j) := fun j =>
    (hu1.continuous_fderiv one_ne_zero).clm_apply continuous_const
  have hd0 : ∀ j, ∀ x ∉ tsupport u, d j x = 0 := fun j x hx => by
    simp [d, fderiv_of_notMem_tsupport ℝ hx]
  have id' : ∀ j, Integrable fun x => ‖d j x‖ ^ 2 := fun j =>
    ((dc j).norm.pow 2).integrable_of_hasCompactSupport
      (HasCompactSupport.intro huc fun x hx => by simp [hd0 j x hx])
  have hd : ∑ j, ∫ x, ‖d j x‖ ^ 2 = ∫ x, ‖P x‖ ^ 2 := by
    have h := DiracSystem.integral_norm_sq_eq (μ := volume) hu2 huc
      (fun j => Pi.single j 1) (a := fun j _ => S.spatial j)
      (B := fun i j _ => S.spatialAdj i ∘L S.spatial j)
      (G := fun i j _ => if i = j then 1 else 0)
      (fun i j x p q => by rw [S.inner_spatial]; rfl) (fun i j => contDiff_const)
      (fun i j => contDiff_const) fun i j x => by
        ext p
        simp only [add_apply, ContinuousLinearMap.comp_apply, S.spatialAdj_spatial, smul_apply,
          ContinuousLinearMap.id_apply]
        split_ifs <;> simp [two_smul]
    rw [h, ← integral_finsetSum _ fun j _ => id' j]
    simp [d]
  have h2 : ∫ x, ‖P x‖ ^ 2 ≤
      2 * (∫ x, ‖S.opThree u x‖ ^ 2) + 2 * B ^ 2 * ∫ x, (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2 := by
    rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (iD.const_mul 2) (iW.const_mul _)]
    refine integral_mono (Continuous.integrable_of_hasCompactSupport
      ((continuous_finsetSum _ fun j _ => (S.spatial j).continuous.comp (dc j)).norm.pow 2)
      (HasCompactSupport.intro huc fun x hx => by simp [P, hd0 _ x hx]))
      ((iD.const_mul 2).add (iW.const_mul _)) fun x => ?_
    by_cases hx : x ∈ tsupport u
    · have hy : 0 < x 2 := hus hx
      have hb : ‖P x‖ ≤ ‖S.opThree u x‖ + B / x 2 * ‖u x‖ := by
        have e : P x = S.opThree u x - S.zero x (u x) := by simp [P, d, opThree]
        rw [e]
        exact (norm_sub_le _ _).trans (add_le_add le_rfl
          ((S.zero x).le_of_opNorm_le (hB x (hus hx)) _))
      calc ‖P x‖ ^ 2 ≤ 2 * (‖S.opThree u x‖ ^ 2 + (B / x 2 * ‖u x‖) ^ 2) :=
            (pow_le_pow_left₀ (norm_nonneg _) hb 2).trans add_sq_le
        _ = _ := by rw [mul_pow, div_pow]; ring
    · simp [P, hd0 _ x hx, S.opThree_eq_zero hx, image_eq_zero_of_notMem_tsupport hx]
  have hU : 0 ≤ ∫ x, ‖u x‖ ^ 2 := integral_nonneg fun x => sq_nonneg _
  have hBC := mul_le_mul_of_nonneg_left h1 (show 0 ≤ 2 * B ^ 2 by positivity)
  show (∫ x, (x 2 ^ 2)⁻¹ * ‖u x‖ ^ 2) + ∑ j, ∫ x, ‖d j x‖ ^ 2 ≤ _
  rw [hd]
  nlinarith

end KapustinWitten.KnotEstimate.System

end
