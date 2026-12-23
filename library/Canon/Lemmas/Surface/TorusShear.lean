/-
The twist of a band of the torus and its isotopy to a linear shear.
-/
import Canon.Lemmas.Surface.MappingClassExamples
import Canon.Lemmas.Surface.TorusOrientation
import Canon.Lemmas.Manifold.LocalHomeomorph
import Canon.Lemmas.Manifold.CircleExp
import Canon.Manifold.Orientation.Interval
import Canon.Lemmas.Manifold.Orientation.Basic
import Canon.Lemmas.Manifold.Orientation.PreservesAt
import Canon.Lemmas.Manifold.Orientation.Frame
import Canon.Lemmas.Manifold.Orientation.Diffeomorph
import Canon.Lemmas.Manifold.Orientation.Prod
import Mathlib.Analysis.Real.Pi.Bounds

/-!
# The twist of a band of the torus

On the torus `Circle × Circle` take the band of width one radian around the circle
`Circle × {exp (i a)}`, parametrised by the closed annulus `Circle × [0, 1]`
(`Surface.TorusShear.band a`).  The twist of the annulus by `n` turns, read through the band
and extended by the identity, is the shear `(z, w) ↦ (z * u(w), w)` of the torus, where the
circle map `u` has a smooth staircase angle function: constant off the band, rising by `2π n`
across it.  Interpolating the staircase with the linear angle function `t ↦ n t` gives a smooth
isotopy, through orientation-preserving diffeomorphisms, from this twist to the linear shear
`(z, w) ↦ (z * w ^ n, w)`, whose matrix has rows `(1, n)` and `(0, 1)`.

## Main definitions

* `Surface.TorusShear.stair n`: the staircase angle function.
* `Surface.TorusShear.circleFamily n a`, `Surface.TorusShear.shearFamily n a τ`: the family of
  circle maps and the family of shears of the torus.
* `Surface.TorusShear.shearMatrix n`: the matrix with rows `(1, n)` and `(0, 1)`.
* `Surface.TorusShear.band a`: the band.

## Main statements

* `Surface.TorusShear.smoothIsotopicThrough_shearFamily`: the isotopy.
* `Surface.TorusShear.shearFamily_zero_band`, `Surface.TorusShear.shearFamily_zero_of_notMem`:
  at time `0` the shear is the twist of the band and the identity off it.
* `Surface.TorusShear.preserves_band`: the band preserves orientation, for the product of the
  counterclockwise orientation of the circle and the increasing orientation of the segment.
* `Surface.TorusShear.exists_twist_band`: the twist of the band is an orientation-preserving
  diffeomorphism in the mapping class of the linear shear.
-/

open scoped Manifold ContDiff
open Set Real Module

noncomputable section

namespace Surface.TorusShear

/-- The staircase angle with `n` turns per step: a smooth function of the angle `t` which rises by
`2π n` over each period `2π`, following the profile of the annulus twist on the window
`|t| ≤ 1 / 2` of each period and constant elsewhere. -/
def stair (n t : ℝ) : ℝ :=
  2 * π * n * (⌊(t + π) / (2 * π)⌋ +
    AnnulusTwist.profile (t - 2 * π * ⌊(t + π) / (2 * π)⌋ + 1 / 2))

/-- On the window of width `2π + 2 / 3` around the `k`-th step the staircase is given by one
smooth formula. -/
theorem stair_eq (n : ℝ) (k : ℤ) {t : ℝ} (h1 : 2 * π * k - π - 1 / 3 < t)
    (h2 : t < 2 * π * k + π + 1 / 3) :
    stair n t = 2 * π * n * (k + AnnulusTwist.profile (t - 2 * π * k + 1 / 2)) := by
  have hpi : 3 < π := Real.pi_gt_three
  have h2pi : 0 < 2 * π := by positivity
  have hm1 : ((⌊(t + π) / (2 * π)⌋ : ℤ) : ℝ) ≤ (t + π) / (2 * π) := Int.floor_le _
  have hm2 : (t + π) / (2 * π) < (⌊(t + π) / (2 * π)⌋ : ℤ) + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi] at hm1
  rw [div_lt_iff₀ h2pi] at hm2
  unfold stair
  generalize ⌊(t + π) / (2 * π)⌋ = m at hm1 hm2
  have hmk1 : k - 1 ≤ m := by
    by_contra hlt
    have h3 : (m : ℝ) + 1 ≤ k - 1 := by exact_mod_cast (by omega : m + 1 ≤ k - 1)
    nlinarith
  have hmk2 : m ≤ k + 1 := by
    by_contra hlt
    have h3 : (k : ℝ) + 2 ≤ m := by exact_mod_cast (by omega : k + 2 ≤ m)
    nlinarith
  obtain h | h | h : m = k - 1 ∨ m = k ∨ m = k + 1 := by omega
  · subst h
    push_cast at hm1 hm2 ⊢
    rw [AnnulusTwist.profile_of_ge (by nlinarith), AnnulusTwist.profile_of_le (by nlinarith)]
    ring
  · subst h
    rfl
  · subst h
    push_cast at hm1 hm2 ⊢
    rw [AnnulusTwist.profile_of_le (by nlinarith), AnnulusTwist.profile_of_ge (by nlinarith)]
    ring

/-- Moving the angle by `m` periods raises the staircase by `m` steps. -/
theorem stair_add_int_mul (n t : ℝ) (m : ℤ) :
    stair n (t + m * (2 * π)) = stair n t + m * (2 * π * n) := by
  have h2pi : (2 * π) ≠ 0 := by positivity
  have h : (t + m * (2 * π) + π) / (2 * π) = (t + π) / (2 * π) + m := by
    field_simp
    exact add_right_comm _ _ _
  unfold stair
  rw [h, Int.floor_add_intCast]
  push_cast
  have h' : t + m * (2 * π) - 2 * π * (⌊(t + π) / (2 * π)⌋ + m) + 1 / 2 =
      t - 2 * π * ⌊(t + π) / (2 * π)⌋ + 1 / 2 := by ring
  rw [h']
  ring

/-- The staircase is a smooth function of the angle. -/
theorem contDiff_stair (n : ℝ) : ContDiff ℝ ∞ (stair n) := by
  refine contDiff_iff_contDiffAt.2 fun t₀ => ?_
  have hpi : 3 < π := Real.pi_gt_three
  have h2pi : 0 < 2 * π := by positivity
  set k : ℤ := ⌊(t₀ + π) / (2 * π)⌋ with hk
  have hm1 : (k : ℝ) ≤ (t₀ + π) / (2 * π) := Int.floor_le _
  have hm2 : (t₀ + π) / (2 * π) < k + 1 := Int.lt_floor_add_one _
  rw [le_div_iff₀ h2pi] at hm1
  rw [div_lt_iff₀ h2pi] at hm2
  have hg : ContDiff ℝ ∞
      (fun t : ℝ => 2 * π * n * (k + AnnulusTwist.profile (t - 2 * π * k + 1 / 2))) :=
    contDiff_const.mul (contDiff_const.add (AnnulusTwist.contDiff_profile.comp
      ((contDiff_id.sub contDiff_const).add contDiff_const)))
  refine hg.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen (Ioo (2 * π * k - π - 1 / 3) (2 * π * k + π + 1 / 3)) := isOpen_Ioo
  filter_upwards [hopen.mem_nhds ⟨by nlinarith, by nlinarith⟩] with t ht
  exact stair_eq n k ht.1 ht.2


/-! ### The family of angle functions and of circle maps -/

/-- The family of angle functions joining the staircase with `n` turns per step, moved to the
angle `a`, at time `0` to the linear angle function `t ↦ n t` at time `1`. -/
def angle (n : ℤ) (a τ t : ℝ) : ℝ := (1 - τ) * stair n (t - a) + τ * (n * t)

/-- Moving the angle by `m` periods changes each angle function by `m n` periods. -/
theorem angle_add_int_mul (n : ℤ) (a τ t : ℝ) (m : ℤ) :
    angle n a τ (t + m * (2 * π)) = angle n a τ t + ((m * n : ℤ) : ℝ) * (2 * π) := by
  unfold angle
  have h : t + m * (2 * π) - a = (t - a) + m * (2 * π) := add_sub_right_comm _ _ _
  rw [h, stair_add_int_mul]
  push_cast
  ring

/-- The angle functions are smooth in the time and the angle together. -/
theorem contDiff_angle (n : ℤ) (a : ℝ) :
    ContDiff ℝ ∞ (fun q : ℝ × ℝ => angle n a q.1 q.2) := by
  unfold angle
  exact ((contDiff_const.sub contDiff_fst).mul
    ((contDiff_stair n).comp (contDiff_snd.sub contDiff_const))).add
      (contDiff_fst.mul (contDiff_const.mul contDiff_snd))

/-- The family of self-maps of the circle with the angle functions `Surface.TorusShear.angle`:
at time `τ` the point `exp (i t)` goes to `exp (i θ)` with `θ = angle n a τ t`. -/
def circleFamily (n : ℤ) (a : ℝ) (p : ℝ × Circle) : Circle :=
  Circle.exp (angle n a p.1 (Complex.arg p.2))

/-- The circle maps of the family, read on angles. -/
theorem circleFamily_exp (n : ℤ) (a τ t : ℝ) :
    circleFamily n a (τ, Circle.exp t) = Circle.exp (angle n a τ t) := by
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 (Circle.exp_arg (Circle.exp t))
  unfold circleFamily
  simp only
  rw [hm, angle_add_int_mul, Circle.exp_add, Circle.exp_int_mul_two_pi, mul_one]

/-- The family of circle maps is smooth in the time and the point together. -/
theorem contMDiff_circleFamily (n : ℤ) (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 1)) (𝓡 1) ∞ (circleFamily n a) := by
  have hq : IsLocalDiffeomorph (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) (𝓘(ℝ, ℝ).prod (𝓡 1)) ∞
      (Prod.map (id : ℝ → ℝ) Circle.exp) :=
    IsLocalDiffeomorph.prodMap (Diffeomorph.refl 𝓘(ℝ, ℝ) ℝ ∞).isLocalDiffeomorph
      Manifold.isLocalDiffeomorph_circleExp
  have hs : Function.Surjective (Prod.map (id : ℝ → ℝ) Circle.exp) :=
    Function.surjective_id.prodMap Circle.exp_surjective
  refine (hq.contMDiff_comp_iff hs).1 ?_
  have h : circleFamily n a ∘ Prod.map (id : ℝ → ℝ) Circle.exp =
      fun q : ℝ × ℝ => Circle.exp (angle n a q.1 q.2) := by
    funext q
    exact circleFamily_exp n a q.1 q.2
  rw [h]
  have h2 : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℝ)) 𝓘(ℝ, ℝ) ∞
      (fun q : ℝ × ℝ => angle n a q.1 q.2) := by
    rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
    exact (contDiff_angle n a).contMDiff
  exact contMDiff_circleExp.comp h2


/-! ### The shears of the torus -/

/-- The family of shears of the torus `Circle × Circle` along its first factor: at time `τ` the
circle `Circle × {w}` is rotated by `Surface.TorusShear.circleFamily n a (τ, w)`.  At time `0`
this is the twist by `n` turns of a band around the circle `Circle × {exp (i a)}`, at time `1`
the linear shear `(z, w) ↦ (z * w ^ n, w)`. -/
def shearFamily (n : ℤ) (a τ : ℝ) : Circle × Circle ≃ₜ Circle × Circle where
  toFun p := (p.1 * circleFamily n a (τ, p.2), p.2)
  invFun p := (p.1 * (circleFamily n a (τ, p.2))⁻¹, p.2)
  left_inv p := by simp [mul_assoc]
  right_inv p := by simp [mul_assoc]
  continuous_toFun :=
    (continuous_fst.mul ((contMDiff_circleFamily n a).continuous.comp
      (continuous_const.prodMk continuous_snd))).prodMk continuous_snd
  continuous_invFun :=
    (continuous_fst.mul ((contMDiff_circleFamily n a).continuous.comp
      (continuous_const.prodMk continuous_snd)).inv).prodMk continuous_snd

/-- The formula for the shears. -/
theorem shearFamily_apply (n : ℤ) (a τ : ℝ) (p : Circle × Circle) :
    shearFamily n a τ p = (p.1 * circleFamily n a (τ, p.2), p.2) := rfl

/-- The shears are smooth in the time and the point together. -/
theorem contMDiff_shearFamily_joint (n : ℤ) (a : ℝ) :
    ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ((𝓡 1).prod (𝓡 1)) ∞
      (fun p : ℝ × (Circle × Circle) => shearFamily n a p.1 p.2) := by
  have hz : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => p.2.1) := contMDiff_fst.comp contMDiff_snd
  have hw : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => p.2.2) := contMDiff_snd.comp contMDiff_snd
  have hu : ContMDiff (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) (𝓡 1) ∞
      (fun p : ℝ × (Circle × Circle) => circleFamily n a (p.1, p.2.2)) :=
    (contMDiff_circleFamily n a).comp (contMDiff_fst.prodMk hw)
  exact (hz.mul hu).prodMk hw

/-- Each shear is a smooth map. -/
theorem contMDiff_shearFamily (n : ℤ) (a τ : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (shearFamily n a τ) := by
  have h : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓘(ℝ, ℝ).prod ((𝓡 1).prod (𝓡 1))) ∞
      (fun p : Circle × Circle => (τ, p)) := contMDiff_const.prodMk contMDiff_id
  have h2 := (contMDiff_shearFamily_joint n a).comp h
  exact h2

/-- The inverse of each shear is a smooth map. -/
theorem contMDiff_shearFamily_symm (n : ℤ) (a τ : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡 1)) ((𝓡 1).prod (𝓡 1)) ∞ (shearFamily n a τ).symm := by
  have hw : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞ (fun p : Circle × Circle => p.2) :=
    contMDiff_snd
  have hu : ContMDiff ((𝓡 1).prod (𝓡 1)) (𝓡 1) ∞
      (fun p : Circle × Circle => circleFamily n a (τ, p.2)) :=
    (contMDiff_circleFamily n a).comp (contMDiff_const.prodMk hw)
  exact (contMDiff_fst.mul hu.inv).prodMk hw

/-- The shears lift to the maps `(s, t) ↦ (s + θ(t), t)` of the plane, `θ` being the angle
function of the time. -/
theorem shearFamily_torusCover (n : ℤ) (a τ : ℝ) (q : ℝ × ℝ) :
    shearFamily n a τ (Prod.map Circle.exp Circle.exp q) =
      Prod.map Circle.exp Circle.exp (q.1 + angle n a τ q.2, q.2) := by
  rw [shearFamily_apply]
  simp only [Prod.map_apply, Prod.map_fst, Prod.map_snd]
  rw [circleFamily_exp, Circle.exp_add]

/-- Each shear preserves the standard orientation of the torus: its lift to the plane has
derivative of determinant `1`. -/
theorem shearFamily_preserves (n : ℤ) (a τ : ℝ) :
    torusOrientation.Preserves torusOrientation (shearFamily n a τ) := by
  intro x
  obtain ⟨p, rfl⟩ := Manifold.surjective_torusCover x
  have hsm : ContDiff ℝ ∞ (fun t : ℝ => angle n a τ t) :=
    (contDiff_angle n a).comp (contDiff_const.prodMk contDiff_id)
  have hd : HasDerivAt (fun t : ℝ => angle n a τ t) (deriv (fun t : ℝ => angle n a τ t) p.2) p.2 :=
    (hsm.differentiable (by simp) p.2).hasDerivAt
  set θ' : ℝ := deriv (fun t : ℝ => angle n a τ t) p.2 with hθ'
  have h1 : HasFDerivAt (fun q : ℝ × ℝ => q.1 + angle n a τ q.2)
      ((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + θ' • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    have h := (hasFDerivAt_fst (𝕜 := ℝ) (p := p)).add
      (hd.comp_hasFDerivAt p (hasFDerivAt_snd (𝕜 := ℝ) (p := p)))
    refine h.congr_fderiv ?_
    ext <;> simp
  have h2 : HasFDerivAt (fun q : ℝ × ℝ => q.2)
      ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ + (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) p := by
    refine (hasFDerivAt_snd (𝕜 := ℝ) (p := p)).congr_fderiv ?_
    ext <;> simp
  have hdet : 0 < LinearMap.det ((((1 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
      θ' • ContinuousLinearMap.snd ℝ ℝ ℝ).prod ((0 : ℝ) • ContinuousLinearMap.fst ℝ ℝ ℝ +
        (1 : ℝ) • ContinuousLinearMap.snd ℝ ℝ ℝ) : ℝ × ℝ →L[ℝ] ℝ × ℝ) : ℝ × ℝ →ₗ[ℝ] ℝ × ℝ) := by
    rw [Manifold.det_plane_linear]
    norm_num
  exact Manifold.Orientation.preservesAt_torus_of_lift_pos
    (w := _root_.Orientation.prod
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation
      ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
    (fun _ => rfl) preserves_torusCover preserves_torusCover (shearFamily_torusCover n a τ)
    (h1.prodMk h2) hdet ((contMDiff_shearFamily n a τ).mdifferentiableAt (by simp))

/-- Each shear is an orientation-preserving diffeomorphism of the torus. -/
theorem shearFamily_mem (n : ℤ) (a τ : ℝ) :
    shearFamily n a τ ∈ diffeoGroup torusOrientation (∅ : Set (Circle × Circle)) := by
  refine ⟨⟨⟨contMDiff_shearFamily n a τ, contMDiff_shearFamily_symm n a τ,
    shearFamily_preserves n a τ⟩, ?_⟩, ?_⟩
  · intro x hx
    rw [Torus.boundary_torus_eq_empty] at hx
    exact hx.elim
  · exact Set.image_empty _

/-- The shears form a smooth isotopy from the twist of the band to the linear shear. -/
theorem smoothIsotopicThrough_shearFamily (n : ℤ) (a : ℝ) :
    SmoothIsotopicThrough ((𝓡 1).prod (𝓡 1))
      (diffeoGroup torusOrientation (∅ : Set (Circle × Circle)))
      (shearFamily n a 0) (shearFamily n a 1) :=
  ⟨shearFamily n a, shearFamily_mem n a, contMDiff_shearFamily_joint n a, rfl, rfl⟩


/-! ### The two ends of the isotopy -/

/-- The matrix with rows `(1, n)` and `(0, 1)`, whose diffeomorphism of the torus is the linear
shear `(z, w) ↦ (z * w ^ n, w)`. -/
def shearMatrix (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, n; 0, 1], by simp [Matrix.det_fin_two]⟩

/-- The shear matrix with `n = 1` is the matrix of the Dehn twist. -/
theorem shearMatrix_one : shearMatrix 1 = Torus.twistMatrix := rfl

/-- The matrix with rows `(1, 0)` and `(n, 1)`, whose diffeomorphism of the torus is the linear
shear `(z, w) ↦ (z, z ^ n * w)` along the second factor. -/
def shearMatrixSnd (n : ℤ) : Matrix.SpecialLinearGroup (Fin 2) ℤ :=
  ⟨!![1, 0; n, 1], by simp [Matrix.det_fin_two]⟩

/-- The quarter turn conjugates the matrix of the Dehn twist, a shear along the first factor,
into a shear along the second factor, with the opposite sign. -/
theorem quarterTurnMatrix_mul_twistMatrix :
    Torus.quarterTurnMatrix * Torus.twistMatrix * Torus.quarterTurnMatrix⁻¹ =
      shearMatrixSnd (-1) := by
  decide

/-- The matrices of the Dehn twist along the first factor and of the shear along the second
factor with entry `-1` satisfy the braid relation. -/
theorem twistMatrix_braid :
    Torus.twistMatrix * shearMatrixSnd (-1) * Torus.twistMatrix =
      shearMatrixSnd (-1) * Torus.twistMatrix * shearMatrixSnd (-1) := by
  decide

/-- The matrices of the Dehn twist along the first factor and of the shear along the second
factor with entry `-1` do not commute. -/
theorem twistMatrix_not_commute :
    Torus.twistMatrix * shearMatrixSnd (-1) ≠ shearMatrixSnd (-1) * Torus.twistMatrix := by
  decide

/-- The linear shear in coordinates: `(z, w) ↦ (z * w ^ n, w)`. -/
theorem slDiffeo_shearMatrix_apply (n : ℤ) (x : Circle × Circle) :
    (Torus.slDiffeo torusOrientation (shearMatrix n) : Circle × Circle ≃ₜ Circle × Circle) x =
      (x.1 * x.2 ^ n, x.2) := by
  rw [Torus.slDiffeo_apply]
  simp [shearMatrix]

/-- At time `1` the shear is the linear shear. -/
theorem shearFamily_one (n : ℤ) (a : ℝ) :
    shearFamily n a 1 =
      (Torus.slDiffeo torusOrientation (shearMatrix n) : Circle × Circle ≃ₜ Circle × Circle) := by
  refine Homeomorph.ext fun p => ?_
  rw [slDiffeo_shearMatrix_apply, shearFamily_apply]
  obtain ⟨t, ht⟩ := Circle.exp_surjective p.2
  rw [← ht, circleFamily_exp, ← Circle.exp_intCast_mul]
  have h : angle n a 1 t = n * t := by
    unfold angle
    ring
  rw [h]

/-- The mapping class of the twist of the band is the class of the linear shear. -/
theorem mk_shearFamily_zero (n : ℤ) (a : ℝ) :
    (QuotientGroup.mk (⟨shearFamily n a 0, shearFamily_mem n a 0⟩ :
        diffeoGroup torusOrientation (∅ : Set (Circle × Circle))) :
      Mod torusOrientation (∅ : Set (Circle × Circle))) =
      Torus.modHom torusOrientation (shearMatrix n) := by
  rw [Torus.modHom_apply, Mod.mk_eq_mk_iff]
  have h := smoothIsotopicThrough_shearFamily n a
  rw [shearFamily_one] at h
  exact h

/-- On the central window the staircase is the profile of the annulus twist. -/
theorem stair_of_mem (n : ℝ) {t : ℝ} (h1 : -π - 1 / 3 < t) (h2 : t < π + 1 / 3) :
    stair n t = 2 * π * n * AnnulusTwist.profile (t + 1 / 2) := by
  have h := stair_eq n 0 (t := t) (by simpa using h1) (by simpa using h2)
  simpa using h

/-! ### The band around a circle of the torus -/

/-- The band around the circle `Circle × {exp (i a)}` of the torus, of width one radian, as a map
from the closed annulus: the height `s` goes to the angle `a + s - 1 / 2`. -/
def band (a : ℝ) (p : Circle × Icc (0 : ℝ) 1) : Circle × Circle :=
  (p.1, Circle.exp (a + p.2 - 1 / 2))

/-- The band is a smooth map. -/
theorem contMDiff_band (a : ℝ) :
    ContMDiff ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡 1)) ∞ (band a) := by
  have hv : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => (p.2 : ℝ)) :=
    contMDiff_subtypeVal_Icc.comp contMDiff_snd
  have ha : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℝ) ∞
      (fun p : Circle × Icc (0 : ℝ) 1 => a + (p.2 : ℝ) - 1 / 2) :=
    (contMDiff_const.add hv).sub contMDiff_const
  exact contMDiff_fst.prodMk (contMDiff_circleExp.comp ha)

/-- The band is injective: its width is less than a full turn. -/
theorem injective_band (a : ℝ) : Function.Injective (band a) := by
  intro p q h
  have h1 : (band a p).1 = (band a q).1 := congrArg Prod.fst h
  have h2 : (band a p).2 = (band a q).2 := congrArg Prod.snd h
  simp only [band] at h1 h2
  obtain ⟨m, hm⟩ := Circle.exp_eq_exp.1 h2
  have hpi : 3 < π := Real.pi_gt_three
  have hp := p.2.2
  have hq := q.2.2
  have hm0 : m = 0 := by
    by_contra hne
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · have h3 : (m : ℝ) ≤ -1 := by exact_mod_cast (by omega : m ≤ -1)
      nlinarith [hp.1, hp.2, hq.1, hq.2]
    · have h3 : (1 : ℝ) ≤ m := by exact_mod_cast (by omega : 1 ≤ m)
      nlinarith [hp.1, hp.2, hq.1, hq.2]
  rw [hm0] at hm
  refine Prod.ext h1 (Subtype.ext ?_)
  simp only [Int.cast_zero, zero_mul, add_zero] at hm
  linarith

/-- The band is an embedding of the closed annulus. -/
theorem isEmbedding_band (a : ℝ) : Topology.IsEmbedding (band a) :=
  ((contMDiff_band a).continuous.isClosedEmbedding (injective_band a)).isEmbedding

/-- The core circle of the band is the circle `Circle × {exp (i a)}`. -/
theorem band_image_core (a : ℝ) :
    band a '' {p | (p.2 : ℝ) = 1 / 2} = range fun z : Circle => (z, Circle.exp a) := by
  ext x
  constructor
  · rintro ⟨p, hp, rfl⟩
    refine ⟨p.1, ?_⟩
    have hp' : (p.2 : ℝ) = 1 / 2 := hp
    simp only [band, hp']
    rw [add_sub_cancel_right]
  · rintro ⟨z, rfl⟩
    refine ⟨(z, ⟨1 / 2, by norm_num, by norm_num⟩), rfl, ?_⟩
    simp only [band]
    rw [add_sub_cancel_right]

/-- The inclusion of the segment `[0, 1]` into the real line, oriented so that `1` is positive,
preserves orientation at every point, the two end points included. -/
theorem preserves_subtypeVal_icc :
    (Manifold.Orientation.icc 0 1).Preserves
      (Manifold.Orientation.ofModel 𝓘(ℝ, ℝ)
        ((Basis.singleton (Fin 1) ℝ).reindex (finCongr (finrank_self ℝ).symm)).orientation)
      (Subtype.val : Icc (0 : ℝ) 1 → ℝ) := by
  intro z
  have hn : finrank ℝ (EuclideanSpace ℝ (Fin 1)) = 1 := finrank_euclideanSpace_fin
  have hn' : finrank ℝ ℝ = 1 := finrank_self ℝ
  by_cases hz : (z : ℝ) < 1
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ)
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = 1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    refine Manifold.Orientation.preservesAt_of_basis_det_pos hn hn'
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) (if_pos hz) rfl ?_
    rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_lt 0 1 hz).mfderiv]
    exact hdet.symm ▸ one_pos
  · have hdet : (Basis.singleton (Fin 1) ℝ).det (fun i =>
        (-(EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ))
          ((EuclideanSpace.basisFun (Fin 1) ℝ).toBasis i)) = -1 := by
      simp [Basis.det_apply, Matrix.det_unique, Basis.toMatrix_apply]
    refine Manifold.Orientation.preservesAt_neg_neg_iff.1 ?_
    refine Manifold.Orientation.preservesAt_neg_of_basis_det_neg hn hn'
      (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis (Basis.singleton (Fin 1) ℝ) ?_ rfl ?_
    · rw [Manifold.Orientation.neg_toFun]
      exact (congrArg Neg.neg (if_neg hz)).trans (_root_.neg_neg Manifold.Orientation.line)
    · rw [(Manifold.hasMFDerivAt_subtypeVal_Icc_of_le 0 1 (not_lt.1 hz)).mfderiv]
      exact hdet.symm ▸ neg_one_lt_zero

/-- The band around a circle `Circle × {w}` of the torus, parametrised by the closed annulus,
preserves orientation: the annulus carries the product of the counterclockwise orientation of
the circle and the increasing orientation of the segment, the torus its product orientation. -/
theorem preserves_band (a : ℝ) :
    (circleOrientation.prod (Manifold.Orientation.icc 0 1)).Preserves torusOrientation
      (band a) := by
  have hψ : (Manifold.Orientation.icc 0 1).Preserves circleOrientation
      (fun s : Icc (0 : ℝ) 1 => Circle.exp (a + s - 1 / 2)) := by
    intro s
    have hfun : (fun s : Icc (0 : ℝ) 1 => Circle.exp (a + s - 1 / 2)) =
        ((fun z : Circle => Circle.exp (a - 1 / 2) * z) ∘ Circle.exp) ∘ Subtype.val := by
      funext s
      simp only [Function.comp_apply]
      rw [← Circle.exp_add]
      congr 1
      ring
    have h1 := preserves_subtypeVal_icc s
    have hd1 : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ, ℝ) (Subtype.val : Icc (0 : ℝ) 1 → ℝ) s :=
      contMDiff_subtypeVal_Icc.mdifferentiableAt (n := 1) one_ne_zero
    have hd2 : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 1) Circle.exp (s : ℝ) :=
      (contMDiff_circleExp (m := 1)).mdifferentiableAt one_ne_zero
    have hd3 : MDifferentiableAt (𝓡 1) (𝓡 1) (fun z : Circle => Circle.exp (a - 1 / 2) * z)
        (Circle.exp (s : ℝ)) :=
      (contMDiff_mul_left (I := 𝓡 1) (n := 1)).mdifferentiableAt one_ne_zero
    have h2 := Manifold.Orientation.PreservesAt.comp
      (preserves_circleOrientation_mul_left (Circle.exp (a - 1 / 2)) (Circle.exp (s : ℝ)))
      (preserves_circleExp (s : ℝ)) hd3 hd2
    have h3 := Manifold.Orientation.PreservesAt.comp h2 h1
      (hd3.comp (s : ℝ) hd2) hd1
    rw [hfun]
    exact h3
  have hid : circleOrientation.Preserves circleOrientation (id : Circle → Circle) :=
    fun x => Manifold.Orientation.preservesAt_id _ x
  have hψd : MDifferentiable (𝓡∂ 1) (𝓡 1) (fun s : Icc (0 : ℝ) 1 => Circle.exp (a + s - 1 / 2)) := by
    have hv : ContMDiff (𝓡∂ 1) 𝓘(ℝ, ℝ) 1 (fun s : Icc (0 : ℝ) 1 => a + (s : ℝ) - 1 / 2) :=
      (contMDiff_const.add contMDiff_subtypeVal_Icc).sub contMDiff_const
    exact ((contMDiff_circleExp (m := 1)).comp hv).mdifferentiable one_ne_zero
  exact Manifold.Orientation.Preserves.prodMap hid hψ mdifferentiable_id hψd

/-- Read through the band, the shear at time `0` is the twist of the annulus by `n` turns. -/
theorem shearFamily_zero_band (n : ℤ) (a : ℝ) (p : Circle × Icc (0 : ℝ) 1) :
    shearFamily n a 0 (band a p) = band a (AnnulusTwist.twist n p) := by
  have hpi : 3 < π := Real.pi_gt_three
  have hp := p.2.2
  have h : angle n a 0 (a + p.2 - 1 / 2) = 2 * π * n * AnnulusTwist.profile p.2 := by
    unfold angle
    have hs : a + (p.2 : ℝ) - 1 / 2 - a = (p.2 : ℝ) - 1 / 2 := by ring
    rw [hs, stair_of_mem n (by linarith [hp.1]) (by linarith [hp.2]), sub_add_cancel]
    ring
  rw [shearFamily_apply, AnnulusTwist.twist_apply]
  simp only [band]
  rw [circleFamily_exp, h]

/-- Off the band the shear at time `0` is the identity. -/
theorem shearFamily_zero_of_notMem (n : ℤ) (a : ℝ) {x : Circle × Circle}
    (hx : x ∉ range (band a)) : shearFamily n a 0 x = x := by
  have hpi : 3 < π := Real.pi_gt_three
  set θ : ℝ := Complex.arg ((x.2 * Circle.exp (-a) : Circle) : ℂ) with hθ
  have hx2 : x.2 = Circle.exp (a + θ) := by
    rw [Circle.exp_add, hθ, Circle.exp_arg, mul_comm, mul_assoc, ← Circle.exp_add,
      neg_add_cancel, Circle.exp_zero, mul_one]
  have hθ1 : -π < θ := Complex.neg_pi_lt_arg _
  have hθ2 : θ ≤ π := Complex.arg_le_pi _
  have hout : θ < -(1 / 2) ∨ 1 / 2 < θ := by
    by_contra hcon
    rw [not_or, not_lt, not_lt] at hcon
    refine hx ⟨(x.1, ⟨θ + 1 / 2, neg_le_iff_add_nonneg.1 hcon.1, le_sub_iff_add_le.1
        (hcon.2.trans (by norm_num))⟩), ?_⟩
    refine Prod.ext rfl ?_
    simp only [band]
    rw [hx2]
    congr 1
    ring
  have hang : angle n a 0 (a + θ) = 2 * π * n * AnnulusTwist.profile (θ + 1 / 2) := by
    unfold angle
    rw [add_sub_cancel_left, stair_of_mem n (by linarith) (lt_add_of_le_of_pos hθ2 (by norm_num))]
    ring
  have hu : circleFamily n a (0, x.2) = 1 := by
    rw [hx2, circleFamily_exp, hang]
    rcases hout with h | h
    · rw [AnnulusTwist.profile_of_le (by linarith), mul_zero, Circle.exp_zero]
    · rw [AnnulusTwist.profile_of_ge (sub_le_iff_le_add.1 (le_trans (by norm_num) h.le)), mul_one]
      have h2 : 2 * π * (n : ℝ) = n * (2 * π) := mul_comm _ _
      rw [h2, Circle.exp_int_mul_two_pi]
  rw [shearFamily_apply, hu, mul_one]

/-- **The twist of a band of the torus.**  For the band around the circle `Circle × {exp (i a)}`
there is an orientation-preserving diffeomorphism of the torus which is the identity off the
band, which read through the band is the twist of the annulus by `n` turns, and whose mapping
class is the class of the linear shear `(z, w) ↦ (z * w ^ n, w)`. -/
theorem exists_twist_band (n : ℤ) (a : ℝ) :
    ∃ f : diffeoGroup torusOrientation (∅ : Set (Circle × Circle)),
      (∀ p, (f : Circle × Circle ≃ₜ Circle × Circle) (band a p) =
        band a (AnnulusTwist.twist n p)) ∧
      (∀ x, x ∉ range (band a) → (f : Circle × Circle ≃ₜ Circle × Circle) x = x) ∧
      (QuotientGroup.mk f : Mod torusOrientation (∅ : Set (Circle × Circle))) =
        Torus.modHom torusOrientation (shearMatrix n) :=
  ⟨⟨shearFamily n a 0, shearFamily_mem n a 0⟩, shearFamily_zero_band n a,
    fun _ hx => shearFamily_zero_of_notMem n a hx, mk_shearFamily_zero n a⟩

end Surface.TorusShear
