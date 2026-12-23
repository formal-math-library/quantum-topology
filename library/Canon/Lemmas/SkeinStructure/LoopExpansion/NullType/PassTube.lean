/-
A solid torus of a framed family in the coordinates turn, depth and angle.
-/
import Canon.Clasper.FramedSurgery
import Canon.Lemmas.Clasper.FramedTubes
import Canon.Lemmas.Manifold.SphereCurve
import Canon.Manifold.Orientation.Sphere
import Mathlib.Analysis.SpecialFunctions.Complex.Circle
import Mathlib.Analysis.SpecialFunctions.Trigonometric.ArctanDeriv

/-!
# A solid torus in the coordinates turn, depth and angle

For a radius `0 < r < 1` the depth `s` is turned into the radius `passRadius r s`, which falls
from `r` at depth `0`, and stays in `(0, 1)` for every real depth.  So `passTube κ x r` carries all
triples of turn, depth and angle into the solid torus `κ x` off its core, as an immersion.

## Main statements

* `SkeinStructure.NullType.contDiff_coe_passTube`, `fderiv_coe_passTube_injective`: it is an
  immersion of `ℝ³`.
* `SkeinStructure.NullType.passTube_eq_iff`: its identifications are the periods.
* `SkeinStructure.NullType.mfderiv_eq_smul_of_deriv_coe`: velocities on the 3-sphere read in `ℝ⁴`.
-/

open Real Metric Set
open scoped Manifold ContDiff

noncomputable section

namespace SkeinStructure.NullType

/-- Space of dimension four. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

/-- The three-sphere in it. -/
private abbrev S3 : Type := sphere (0 : EuclideanSpace ℝ (Fin 4)) 1

section Ambient

/-- Velocities of two curves on the 3-sphere through one point compare as in `ℝ⁴`. -/
theorem mfderiv_eq_smul_of_deriv_coe {f g : ℝ → S3} {s t c : ℝ}
    (hf : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) f s) (hg : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡 3) g t)
    (hst : f s = g t)
    (h : deriv (fun u => (f u : E4)) s = c • deriv (fun u => (g u : E4)) t) :
    mfderiv 𝓘(ℝ, ℝ) (𝓡 3) f s (1 : ℝ) = c • mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t (1 : ℝ) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  rw [← fderiv_apply_one_eq_deriv, ← fderiv_apply_one_eq_deriv, Manifold.mfderiv_coe_sphere_comp hf,
    Manifold.mfderiv_coe_sphere_comp hg, ← hst] at h
  apply Manifold.injective_mfderiv_coe_sphere (E := E4) (m := 3) (f s)
  exact h.trans ((mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (f s) :
      EuclideanSpace ℝ (Fin 3) →L[ℝ] E4).map_smul c
    ((mfderiv 𝓘(ℝ, ℝ) (𝓡 3) g t : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 3)) (1 : ℝ))).symm

/-- A map into the 3-sphere is an immersion when it is one in `ℝ⁴`. -/
theorem mfderiv_injective_of_fderiv_coe {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]
    {f : V → S3} {p : V} (hf : MDifferentiableAt 𝓘(ℝ, V) (𝓡 3) f p)
    (h : Function.Injective (fderiv ℝ (fun q => (f q : E4)) p)) :
    Function.Injective (mfderiv 𝓘(ℝ, V) (𝓡 3) f p) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hc : fderiv ℝ (fun q => (f q : E4)) p =
      (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (f p)).comp
        (mfderiv 𝓘(ℝ, V) (𝓡 3) f p) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp p ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)) hf
  intro v w hvw
  apply h
  rw [hc]
  exact congrArg (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (f p)) hvw

end Ambient

variable {ι : Type*} {κ : ι → ℝ × ℂ → S3}

/-- On the open solid torus `κ x` is smooth as a map to `ℝ⁴`. -/
theorem contDiffAt_coe_tube (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ) (x : ι)
    {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) : ContDiffAt ℝ ∞ (fun q => (κ x q : E4)) q := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  have hnhds : (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 ∈ nhds q :=
    prod_mem_nhds Filter.univ_mem
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))
        ball_subset_closedBall)
  have h := (contMDiff_coe_sphere (E := E4) (n := 3) (m := ∞)).comp_contMDiffOn (hk.2.1 x)
  exact contMDiffAt_iff_contDiffAt.1 (h.contMDiffAt hnhds)

/-- On the open solid torus the differential of `κ x` in `ℝ⁴` is injective. -/
theorem fderiv_coe_tube_injective (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ)
    (x : ι) {q : ℝ × ℂ} (hq : ‖q.2‖ < 1) :
    Function.Injective (fderiv ℝ (fun q => (κ x q : E4)) q) := by
  have : Fact (Module.finrank ℝ E4 = 3 + 1) := ⟨finrank_euclideanSpace_fin⟩
  obtain ⟨A, hA, -⟩ := hk.2.2.1 x q ⟨mem_univ _, mem_ball_zero_iff.2 hq⟩
  have hnhds : (univ : Set ℝ) ×ˢ closedBall (0 : ℂ) 1 ∈ nhds q :=
    prod_mem_nhds Filter.univ_mem
      (Filter.mem_of_superset (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 hq))
        ball_subset_closedBall)
  have hf : MDifferentiableAt 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ x) q :=
    ((hk.2.1 x).contMDiffAt hnhds).mdifferentiableAt (by simp)
  have hc : fderiv ℝ (fun q => (κ x q : E4)) q =
      (mfderiv (𝓡 3) 𝓘(ℝ, E4) (Subtype.val : S3 → E4) (κ x q)).comp
        (mfderiv 𝓘(ℝ, ℝ × ℂ) (𝓡 3) (κ x) q) := by
    rw [← mfderiv_eq_fderiv]
    exact mfderiv_comp q ((contMDiff_coe_sphere (m := 1)).mdifferentiableAt (by simp)) hf
  rw [hc]
  refine (Manifold.injective_mfderiv_coe_sphere (E := E4) (m := 3) (κ x q)).comp ?_
  intro v w hvw
  exact A.injective ((hA v).trans (hvw.trans (hA w).symm))

/-- The radius at a depth: it falls from `r` at depth `0`. -/
def passRadius (r s : ℝ) : ℝ := r - 4 * (min r (1 - r) / 3) / π * arctan s

/-- The radius at depth `0` is `r`. -/
theorem passRadius_zero (r : ℝ) : passRadius r 0 = r := by simp [passRadius]

variable {r : ℝ}

/-- The radius stays between `0` and `1`. -/
theorem passRadius_mem (h0 : 0 < r) (h1 : r < 1) (s : ℝ) : passRadius r s ∈ Ioo (0 : ℝ) 1 := by
  set d := min r (1 - r) / 3 with hd
  have hd0 : 0 < d := div_pos (lt_min h0 (by linarith)) (by norm_num)
  have hd1 : 3 * d ≤ r ∧ 3 * d ≤ 1 - r :=
    ⟨by linarith [min_le_left r (1 - r)], by linarith [min_le_right r (1 - r)]⟩
  have hb := arctan_mem_Ioo s
  have hlo : -(2 * d) < 4 * d / π * arctan s := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ pi_pos]
    nlinarith [hb.1]
  have hhi : 4 * d / π * arctan s < 2 * d := by
    rw [div_mul_eq_mul_div, div_lt_iff₀ pi_pos]
    nlinarith [hb.2]
  constructor <;> · rw [passRadius, ← hd]; linarith

/-- The radius falls with the depth. -/
theorem strictAnti_passRadius (h0 : 0 < r) (h1 : r < 1) : StrictAnti (passRadius r) := by
  intro s t hst
  have hc : 0 < 4 * (min r (1 - r) / 3) / π :=
    div_pos (by linarith [lt_min h0 (show 0 < 1 - r by linarith)]) pi_pos
  rw [passRadius, passRadius]
  linarith [mul_lt_mul_of_pos_left (arctan_strictMono hst) hc]

/-- At nonnegative depth the radius is at most `r`. -/
theorem passRadius_le (h0 : 0 < r) (h1 : r < 1) {s : ℝ} (hs : 0 ≤ s) : passRadius r s ≤ r :=
  ((strictAnti_passRadius h0 h1).antitone hs).trans_eq (passRadius_zero r)

/-- The derivative of the radius. -/
theorem hasDerivAt_passRadius (r s : ℝ) :
    HasDerivAt (passRadius r) (-(4 * (min r (1 - r) / 3) / π * (1 / (1 + s ^ 2)))) s :=
  ((hasDerivAt_arctan s).const_mul _).const_sub r

/-- The disc coordinate at a depth and an angle. -/
def passPoint (r s α : ℝ) : ℂ := (passRadius r s : ℂ) * Circle.exp α

/-- The disc coordinate has the radius of its depth as norm. -/
theorem norm_passPoint (h0 : 0 < r) (h1 : r < 1) (s α : ℝ) :
    ‖passPoint r s α‖ = passRadius r s := by
  rw [passPoint, norm_mul, Circle.norm_coe, mul_one, Complex.norm_real,
    Real.norm_of_nonneg (passRadius_mem h0 h1 s).1.le]

/-- Two disc coordinates agree when depth and angle do, up to the period. -/
theorem passPoint_eq_iff (h0 : 0 < r) (h1 : r < 1) {s s' α α' : ℝ} :
    passPoint r s α = passPoint r s' α' ↔ s = s' ∧ ∃ k : ℤ, α - α' = k * (2 * π) := by
  constructor
  · intro h
    have hn := congrArg norm h
    rw [norm_passPoint h0 h1, norm_passPoint h0 h1] at hn
    have hs : s = s' := (strictAnti_passRadius h0 h1).injective hn
    subst hs
    rw [passPoint, passPoint] at h
    have he := mul_left_cancel₀
      (Complex.ofReal_ne_zero.2 (passRadius_mem h0 h1 s).1.ne') h
    obtain ⟨k, hk⟩ := Circle.exp_eq_exp.1 (Circle.coe_inj.1 he)
    exact ⟨rfl, k, by linarith⟩
  · rintro ⟨rfl, k, hk⟩
    rw [passPoint, passPoint,
      Circle.exp_eq_exp.2 ⟨k, (by linarith : α = α' + k * (2 * π))⟩]

/-- Turn, depth and angle as a point of `ℝ × ℂ`. -/
def passMap (r : ℝ) (q : ℝ × ℝ × ℝ) : ℝ × ℂ := (q.1, passPoint r q.2.1 q.2.2)

/-- The radius is smooth. -/
theorem contDiff_passRadius (r : ℝ) : ContDiff ℝ ∞ (passRadius r) :=
  contDiff_const.sub (contDiff_const.mul contDiff_arctan)

/-- Turn, depth and angle give a smooth map. -/
theorem contDiff_passMap (r : ℝ) : ContDiff ℝ ∞ (passMap r) := by
  refine contDiff_fst.prodMk ?_
  simp only [passPoint, Circle.coe_exp]
  exact (Complex.ofRealCLM.contDiff.comp
    ((contDiff_passRadius r).comp (contDiff_fst.comp contDiff_snd))).mul
    (((Complex.ofRealCLM.contDiff.comp (contDiff_snd.comp contDiff_snd)).mul
      contDiff_const).cexp)

/-- Turn, depth and angle give an immersion. -/
theorem fderiv_passMap_injective (h0 : 0 < r) (h1 : r < 1) (q : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (passMap r) q) := by
  obtain ⟨τ, s, α⟩ := q
  set cd := -(4 * (min r (1 - r) / 3) / π * (1 / (1 + s ^ 2))) with hcd
  have hcd0 : cd ≠ 0 := by
    have : 0 < 4 * (min r (1 - r) / 3) / π * (1 / (1 + s ^ 2)) := by
      have := lt_min h0 (show 0 < 1 - r by linarith)
      positivity
    rw [hcd]
    linarith
  have hA : HasFDerivAt (fun q : ℝ × ℝ × ℝ => (passRadius r q.2.1 : ℂ))
      (Complex.ofRealCLM.comp (cd • (ContinuousLinearMap.fst ℝ ℝ ℝ).comp
        (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))) (τ, s, α) :=
    Complex.ofRealCLM.hasFDerivAt.comp (τ, s, α)
      ((hasDerivAt_passRadius r s).comp_hasFDerivAt (f := fun q : ℝ × ℝ × ℝ => q.2.1) (τ, s, α)
        (HasFDerivAt.comp (g := @Prod.fst ℝ ℝ) (f := @Prod.snd ℝ (ℝ × ℝ)) (τ, s, α)
          hasFDerivAt_fst hasFDerivAt_snd))
  have hB : HasFDerivAt (fun q : ℝ × ℝ × ℝ => Complex.exp ((q.2.2 : ℂ) * Complex.I))
      (Complex.exp ((α : ℂ) * Complex.I) • Complex.I • (Complex.ofRealCLM.comp
        ((ContinuousLinearMap.snd ℝ ℝ ℝ).comp (ContinuousLinearMap.snd ℝ ℝ (ℝ × ℝ)))))
      (τ, s, α) :=
    ((Complex.ofRealCLM.hasFDerivAt.comp (τ, s, α)
      (HasFDerivAt.comp (g := @Prod.snd ℝ ℝ) (f := @Prod.snd ℝ (ℝ × ℝ)) (τ, s, α)
        hasFDerivAt_snd hasFDerivAt_snd)).mul_const Complex.I).cexp
  have hP : HasFDerivAt (passMap r) _ (τ, s, α) := hasFDerivAt_fst.prodMk (hA.mul hB)
  refine (injective_iff_map_eq_zero _).2 ?_
  rintro ⟨v₀, v₁, v₂⟩ hv
  rw [hP.fderiv] at hv
  simp only [ContinuousLinearMap.prod_apply, Prod.mk_eq_zero, ContinuousLinearMap.coe_fst',
    add_apply, FunLike.coe_smul, Pi.smul_apply,
    ContinuousLinearMap.coe_comp, Function.comp_apply, ContinuousLinearMap.coe_snd',
    Complex.ofRealCLM_apply, smul_eq_mul] at hv
  obtain ⟨hv0, hv1⟩ := hv
  have hz : (passRadius r s * v₂ : ℂ) * Complex.I + (cd * v₁ : ℂ) = 0 := by
    have hne := Complex.exp_ne_zero ((α : ℂ) * Complex.I)
    refine (mul_eq_zero.1 ?_).resolve_left hne
    push_cast at hv1
    linear_combination hv1
  have hre := congrArg Complex.re hz
  have him := congrArg Complex.im hz
  simp at hre him
  rcases hre with hre | hre
  · exact absurd hre hcd0
  rcases him with him | him
  · exact absurd him (passRadius_mem h0 h1 s).1.ne'
  simp [hv0, hre, him]

/-- The solid torus `κ x` in turn, depth and angle. -/
def passTube (κ : ι → ℝ × ℂ → S3) (x : ι) (r : ℝ) (q : ℝ × ℝ × ℝ) : S3 := κ x (passMap r q)

/-- The coordinates lie in the open solid torus. -/
theorem norm_passMap_snd (h0 : 0 < r) (h1 : r < 1) (q : ℝ × ℝ × ℝ) : ‖(passMap r q).2‖ < 1 :=
  (norm_passPoint h0 h1 _ _).trans_lt (passRadius_mem h0 h1 _).2

/-- The solid torus in turn, depth and angle is smooth in `ℝ⁴`. -/
theorem contDiff_coe_passTube (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ)
    (x : ι) (h0 : 0 < r) (h1 : r < 1) :
    ContDiff ℝ ∞ fun q => (passTube κ x r q : E4) :=
  contDiff_iff_contDiffAt.2 fun q =>
    (contDiffAt_coe_tube hk x (norm_passMap_snd h0 h1 q)).comp q
      (contDiff_passMap r).contDiffAt

/-- The solid torus in these coordinates is immersed. -/
theorem fderiv_coe_passTube_injective
    (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ) (x : ι) (h0 : 0 < r)
    (h1 : r < 1) (q : ℝ × ℝ × ℝ) :
    Function.Injective (fderiv ℝ (fun q => (passTube κ x r q : E4)) q) := by
  rw [show (fun q => (passTube κ x r q : E4)) = (fun q => (κ x q : E4)) ∘ passMap r from rfl,
    fderiv_comp q
      ((contDiffAt_coe_tube hk x (norm_passMap_snd h0 h1 q)).differentiableAt (by simp))
      ((contDiff_passMap r).differentiable (by simp) q)]
  exact (fderiv_coe_tube_injective hk x (norm_passMap_snd h0 h1 q)).comp
    (fderiv_passMap_injective h0 h1 q)

/-- Two triples give one point when depth agrees and turn and angle agree up to the period. -/
theorem passTube_eq_iff (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ) (x : ι)
    (h0 : 0 < r) (h1 : r < 1) {τ s α τ' s' α' : ℝ} :
    passTube κ x r (τ, s, α) = passTube κ x r (τ', s', α') ↔
      (∃ k : ℤ, τ - τ' = k * (2 * π)) ∧ s = s' ∧ ∃ k : ℤ, α - α' = k * (2 * π) := by
  simp only [passTube, passMap]
  rw [hk.apply_eq_iff ((norm_passPoint h0 h1 s α).trans_lt (passRadius_mem h0 h1 s).2).le
    ((norm_passPoint h0 h1 s' α').trans_lt (passRadius_mem h0 h1 s').2).le,
    passPoint_eq_iff h0 h1]
  constructor
  · rintro ⟨-, h, ht⟩
    exact ⟨Clasper.exists_int_of_exp_mul_I_eq ht, h⟩
  · rintro ⟨⟨k, hk'⟩, h⟩
    exact ⟨rfl, h, Clasper.exp_mul_I_eq_of_sub_eq hk'⟩

/-- Nonnegative depth stays in the closed solid torus. -/
theorem passTube_mem_image (κ : ι → ℝ × ℂ → S3) (x : ι) (h0 : 0 < r) (h1 : r < 1) {τ s α : ℝ}
    (hs : 0 ≤ s) : passTube κ x r (τ, s, α) ∈ κ x '' (univ ×ˢ closedBall (0 : ℂ) r) :=
  ⟨_, ⟨mem_univ _, mem_closedBall_zero_iff.2
    ((norm_passPoint h0 h1 s α).trans_le (passRadius_le h0 h1 hs))⟩, rfl⟩

/-- The coordinates avoid the cores. -/
theorem passTube_notMem_tubeCores (hk : Clasper.IsFramedTubes (Manifold.sphereOrientation 3) κ)
    (x : ι) (h0 : 0 < r) (h1 : r < 1) (q : ℝ × ℝ × ℝ) :
    passTube κ x r q ∉ Clasper.GraphClasper.tubeCores κ :=
  hk.notMem_tubeCores x _
    (norm_pos_iff.1 ((passRadius_mem h0 h1 q.2.1).1.trans_eq (norm_passPoint h0 h1 _ _).symm))
    (norm_passMap_snd h0 h1 q).le

end SkeinStructure.NullType

end
