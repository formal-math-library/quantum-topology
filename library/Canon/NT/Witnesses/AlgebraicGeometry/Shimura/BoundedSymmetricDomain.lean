import Canon.AlgebraicGeometry.Shimura.BoundedSymmetricDomain
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace
import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

open Filter Set TopologicalSpace ComplexManifold ComplexConjugate UpperHalfPlane
open scoped Manifold Topology ContDiff

namespace NT.Witnesses.AlgebraicGeometry.Shimura.BoundedSymmetricDomain

/-- The involution of an open `U ⊆ ℂ` given by `g` with `g ∘ g = id` on `U`. -/
def involPerm (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U) (hg : ∀ z ∈ U, g (g z) = z) :
    Equiv.Perm U where
  toFun z := ⟨g z, hU z z.2⟩
  invFun z := ⟨g z, hU z z.2⟩
  left_inv z := Subtype.ext (hg z z.2)
  right_inv z := Subtype.ext (hg z z.2)

lemma involPerm_mem (U : Opens ℂ) (g : ℂ → ℂ) (hU : ∀ z ∈ U, g z ∈ U)
    (hg : ∀ z ∈ U, g (g z) = z) (hd : ∀ z ∈ U, ContDiffAt ℂ ∞ g z) :
    involPerm U g hU hg ∈ holomorphicAutomorphismGroup ℂ U := by
  have hc : ContMDiff 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) ∞ (involPerm U g hU hg) := by
    rw [← ContMDiff.subtypeVal_comp_iff]
    intro z
    exact (contMDiffAt_subtype_iff (U := U) (f := g) (x := z)
      (I := 𝓘(ℂ, ℂ)) (I' := 𝓘(ℂ, ℂ)) (n := ∞)).mpr
      (contMDiffAt_iff_contDiffAt.mpr (hd z z.2))
  have h : MDifferentiable 𝓘(ℂ, ℂ) 𝓘(ℂ, ℂ) (involPerm U g hU hg) := hc.mdifferentiable (by simp)
  exact ⟨h, h⟩

/-- `z ↦ -z` is a holomorphic symmetry at `0` of a `(-1)`-stable open `U ∋ 0`. -/
lemma neg_isHolomorphicSymmetryAt (U : Opens ℂ) (hU : ∀ z ∈ U, -z ∈ U) (h0 : (0 : ℂ) ∈ U) :
    IsHolomorphicSymmetryAt ℂ (⟨0, h0⟩ : U)
      (involPerm U (fun z ↦ -z) hU fun z _ ↦ neg_neg z) := by
  refine ⟨involPerm_mem _ _ _ _ fun z _ ↦ contDiff_neg.contDiffAt,
    Equiv.ext fun z ↦ Subtype.ext ?_, Subtype.ext neg_zero,
    Eventually.of_forall fun z hz ↦ Subtype.ext ?_⟩
  · show -(-(z : ℂ)) = z
    exact neg_neg _
  · have := congrArg Subtype.val hz
    change -(z : ℂ) = z at this
    change (z : ℂ) = 0
    linear_combination -this / 2

/-- The Möbius involution `z ↦ (a - z) / (1 - ā z)` of the unit disc, swapping `a, 0`. -/
noncomputable def mobius (a z : ℂ) : ℂ := (a - z) / (1 - conj a * z)

lemma normSq_one_sub_conj_mul (a z : ℂ) : Complex.normSq (1 - conj a * z) =
    Complex.normSq (a - z) + (1 - Complex.normSq a) * (1 - Complex.normSq z) := by
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
    Complex.conj_re, Complex.conj_im, Complex.one_re, Complex.one_im]
  ring

lemma normSq_lt_one_of_mem {z : ℂ} (hz : z ∈ Metric.ball (0 : ℂ) 1) : Complex.normSq z < 1 := by
  rw [mem_ball_zero_iff] at hz
  rw [← Complex.sq_norm]
  nlinarith [norm_nonneg z]

lemma mobius_den_ne_zero {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : 1 - conj a * z ≠ 0 := by
  intro h
  have := normSq_one_sub_conj_mul a z
  rw [h, map_zero] at this
  nlinarith [Complex.normSq_nonneg (a - z), normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]

lemma mobius_mem {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1) (hz : z ∈ Metric.ball (0 : ℂ) 1) :
    mobius a z ∈ Metric.ball (0 : ℂ) 1 := by
  have hpos : 0 < Complex.normSq (1 - conj a * z) :=
    Complex.normSq_pos.mpr (mobius_den_ne_zero ha hz)
  have key : Complex.normSq (mobius a z) < 1 := by
    rw [mobius, map_div₀, div_lt_one hpos, normSq_one_sub_conj_mul]
    nlinarith [normSq_lt_one_of_mem ha, normSq_lt_one_of_mem hz]
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (mobius a z), Complex.sq_norm (mobius a z)]

lemma mobius_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : mobius a (mobius a z) = z := by
  have hd := mobius_den_ne_zero ha hz
  have h1 := mobius_den_ne_zero ha ha
  have e1 : 1 - conj a * mobius a z = (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, mul_assoc, div_mul_cancel₀ _ hd]
    ring
  have e2 : a - mobius a z = z * (1 - conj a * a) / (1 - conj a * z) := by
    unfold mobius
    rw [eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]
    ring
  show (a - mobius a z) / (1 - conj a * mobius a z) = z
  rw [e1, e2, div_eq_iff (div_ne_zero h1 hd), mul_div_assoc]

lemma contDiffAt_mobius {a z : ℂ} (ha : a ∈ Metric.ball (0 : ℂ) 1)
    (hz : z ∈ Metric.ball (0 : ℂ) 1) : ContDiffAt ℂ ∞ (mobius a) z := by
  show ContDiffAt ℂ ∞ (fun w ↦ (a - w) / (1 - conj a * w)) z
  exact (contDiffAt_const.sub contDiffAt_id).div
    (contDiffAt_const.sub (contDiffAt_const.mul contDiffAt_id)) (mobius_den_ne_zero ha hz)

/-- The open unit disc `D_1` is a bounded symmetric domain. -/
theorem isBoundedSymmetricDomain_ball : IsBoundedSymmetricDomain (Metric.ball (0 : ℂ) 1) := by
  let U : Opens ℂ := ⟨Metric.ball 0 1, Metric.isOpen_ball⟩
  let m (a : U) : Equiv.Perm U := involPerm U (mobius a) (fun z hz ↦ mobius_mem a.2 hz)
    (fun z hz ↦ mobius_mobius a.2 hz)
  have hm (a : U) : m a ∈ holomorphicAutomorphismGroup ℂ U :=
    involPerm_mem _ _ _ _ fun z hz ↦ contDiffAt_mobius a.2 hz
  refine ⟨⟨Metric.isOpen_ball, Metric.isConnected_ball one_pos, fun x y ↦ ⟨m y * m x,
    mul_mem (hm y) (hm x), Subtype.ext ?_⟩, ⟨⟨0, Metric.mem_ball_self one_pos⟩, _,
    neg_isHolomorphicSymmetryAt U (fun z hz ↦ ?_) (Metric.mem_ball_self one_pos)⟩⟩,
    Metric.isBounded_ball⟩
  · show mobius y (mobius x x) = y
    simp [mobius]
  · show -z ∈ Metric.ball (0 : ℂ) 1
    rw [mem_ball_zero_iff, norm_neg]
    exact mem_ball_zero_iff.mp hz

/-- The Cayley transform `w ↦ (w - i)/(w + i)` on `ℂ`. -/
noncomputable def cayley (w : ℂ) : ℂ := (w - Complex.I) / (w + Complex.I)

/-- Its inverse `w ↦ i(1 + w)/(1 - w)`. -/
noncomputable def cayleyInv (w : ℂ) : ℂ := Complex.I * (1 + w) / (1 - w)

lemma add_I_ne_zero {w : ℂ} (hw : 0 < w.im) : w + Complex.I ≠ 0 := fun h ↦ by
  have := congrArg Complex.im h
  simp at this
  linarith

lemma one_sub_ne_zero {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 1 - w ≠ 0 := fun h ↦ by
  rw [sub_eq_zero] at h
  subst h
  simp at hw

lemma cayley_mem {w : ℂ} (hw : 0 < w.im) : cayley w ∈ Metric.ball (0 : ℂ) 1 := by
  have hd := add_I_ne_zero hw
  have hpos : 0 < Complex.normSq (w + Complex.I) := Complex.normSq_pos.mpr hd
  have key : Complex.normSq (cayley w) < 1 := by
    rw [cayley, map_div₀, div_lt_one hpos]
    simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.add_re,
      Complex.add_im, Complex.I_re, Complex.I_im]
    nlinarith
  rw [mem_ball_zero_iff]
  nlinarith [norm_nonneg (cayley w), Complex.sq_norm (cayley w)]

lemma cayleyInv_im_pos {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : 0 < (cayleyInv w).im := by
  have hd := one_sub_ne_zero hw
  have hn := normSq_lt_one_of_mem hw
  have hpos : 0 < Complex.normSq (1 - w) := Complex.normSq_pos.mpr hd
  rw [cayleyInv, Complex.div_im]
  simp only [Complex.mul_re, Complex.mul_im, Complex.I_re, Complex.I_im, Complex.add_re,
    Complex.add_im, Complex.one_re, Complex.one_im, Complex.sub_re, Complex.sub_im]
  rw [Complex.normSq_apply] at hn
  simp only [Complex.normSq_apply, Complex.sub_re, Complex.sub_im, Complex.one_re,
    Complex.one_im] at hpos ⊢
  rw [← sub_div]
  apply div_pos _ hpos
  nlinarith

lemma cayleyInv_cayley {w : ℂ} (hw : 0 < w.im) : cayleyInv (cayley w) = w := by
  have hd := add_I_ne_zero hw
  have h2 : 1 - cayley w = 2 * Complex.I / (w + Complex.I) := by
    rw [cayley, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  have h3 : 1 + cayley w = 2 * w / (w + Complex.I) := by
    rw [cayley, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  rw [cayleyInv, h2, h3]
  field_simp

lemma cayley_cayleyInv {w : ℂ} (hw : w ∈ Metric.ball (0 : ℂ) 1) : cayley (cayleyInv w) = w := by
  have hd := one_sub_ne_zero hw
  have h1 : cayleyInv w - Complex.I = 2 * Complex.I * w / (1 - w) := by
    rw [cayleyInv, eq_div_iff hd, sub_mul, div_mul_cancel₀ _ hd]; ring
  have h2 : cayleyInv w + Complex.I = 2 * Complex.I / (1 - w) := by
    rw [cayleyInv, eq_div_iff hd, add_mul, div_mul_cancel₀ _ hd]; ring
  rw [cayley, h1, h2]
  field_simp

lemma differentiableAt_cayley {w : ℂ} (hw : 0 < w.im) : DifferentiableAt ℂ cayley w :=
  (differentiableAt_id.sub (differentiableAt_const _)).div
    (differentiableAt_id.add (differentiableAt_const _)) (add_I_ne_zero hw)

/-- The Cayley transform as a homeomorphism `𝔥 ≃ D_1`. -/
noncomputable def cayleyHomeomorph : ℍ ≃ₜ Metric.ball (0 : ℂ) 1 where
  toFun z := ⟨cayley z, cayley_mem z.im_pos⟩
  invFun w := UpperHalfPlane.mk (cayleyInv w) (cayleyInv_im_pos w.2)
  left_inv z := UpperHalfPlane.coe_injective (cayleyInv_cayley z.im_pos)
  right_inv w := Subtype.ext (cayley_cayleyInv w.2)
  continuous_toFun := by
    refine Continuous.subtype_mk ?_ _
    exact continuous_iff_continuousAt.mpr fun z ↦
      ((differentiableAt_cayley z.im_pos).continuousAt).comp
        UpperHalfPlane.continuous_coe.continuousAt
  continuous_invFun := by
    refine UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr ?_
    show Continuous fun w : Metric.ball (0 : ℂ) 1 ↦ cayleyInv w
    refine continuous_iff_continuousAt.mpr fun w ↦ ContinuousAt.comp (g := cayleyInv) ?_
      continuous_subtype_val.continuousAt
    exact (continuousAt_const.mul (continuousAt_const.add continuousAt_id)).div
      (continuousAt_const.sub continuousAt_id) (one_sub_ne_zero w.2)

lemma range_cayley_comp_coe : range (cayley ∘ ((↑) : ℍ → ℂ)) = Metric.ball (0 : ℂ) 1 := by
  have : cayley ∘ ((↑) : ℍ → ℂ) =
      ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ∘ cayleyHomeomorph := by
    ext z; rfl
  rw [this, range_comp, cayleyHomeomorph.range_coe, image_univ, Subtype.range_coe]

/-- The Harish-Chandra embedding of the upper half plane `𝔥 = SL(2, ℝ)/SO(2)` (Mathlib's `ℍ`,
basepoint `i`): the Cayley transform `z ↦ (z - i)/(z + i)` onto the unit disc `D_1`, the case
`n = 1` of Goresky's `𝔥_n → D_n` (Clay Math. Proc. 4, §2.3, pdf p. 567, and §2.5). -/
noncomputable def cayleyHarishChandraEmbedding : HarishChandraEmbedding ℂ ℍ where
  toFun := cayley ∘ ((↑) : ℍ → ℂ)
  basepoint := UpperHalfPlane.I
  mdifferentiable z := (differentiableAt_cayley z.im_pos).mdifferentiableAt.comp z
    (mdifferentiable_coe z)
  isOpenEmbedding := by
    have : cayley ∘ ((↑) : ℍ → ℂ) =
      ((↑) : Metric.ball (0 : ℂ) 1 → ℂ) ∘ cayleyHomeomorph := by
      ext z; rfl
    rw [this]
    exact Metric.isOpen_ball.isOpenEmbedding_subtypeVal.comp cayleyHomeomorph.isOpenEmbedding
  isBoundedSymmetricDomain_range := by
    rw [range_cayley_comp_coe]; exact isBoundedSymmetricDomain_ball
  map_basepoint := by simp [cayley, UpperHalfPlane.I]
  smul_mem_range z hz x := by
    rw [range_cayley_comp_coe, mem_ball_zero_iff, norm_smul, hz, one_mul,
      ← mem_ball_zero_iff, ← range_cayley_comp_coe]
    exact mem_range_self x

end NT.Witnesses.AlgebraicGeometry.Shimura.BoundedSymmetricDomain
