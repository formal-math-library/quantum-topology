/-
The curvatures of a centred model at its centre.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.Adapted

/-!
# The curvatures at a centre

A model of Dirac frame data in coordinates about a centre has at the origin the curvature on
spinors, the curvature of the frame and the twisting curvature of the data at the centre.
-/

open Finset Set
open scoped Topology ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- Clifford generators are linearly independent. -/
theorem IsClifford.linearIndependent [Nontrivial W] {γ : ι → W →L[ℝ] W} (h : IsClifford γ) :
    LinearIndependent ℝ γ := by
  refine Fintype.linearIndependent_iff.2 fun g hg b => ?_
  have e : (∑ a, g a • γ a) * γ b + γ b * ∑ a, g a • γ a = (-2 * g b) • (1 : W →L[ℝ] W) := by
    simp only [Finset.sum_mul, Finset.mul_sum, smul_mul_assoc, mul_smul_comm,
      ← Finset.sum_add_distrib, ← smul_add, h _ b, ite_smul, zero_smul, smul_ite, smul_zero,
      Finset.sum_ite_eq', Finset.mem_univ, if_true, smul_smul]
    rw [mul_comm]
  rw [hg, zero_mul, mul_zero, add_zero] at e
  obtain ⟨w, hw⟩ := exists_ne (0 : W)
  have e2 := congrArg (fun L : W →L[ℝ] W => L w) e.symm
  simpa [smul_eq_zero, hw] using e2

namespace IsCentredModel

variable {F : DiracFrame ι E W} {γ : ι → W →L[ℝ] W} {F' : E → DiracFrame ι (ι → ℝ) W}
  {R : E × (ι → ℝ) → ι → ι → ℝ} {G Ginv : E × (ι → ℝ) → W →L[ℝ] W}
  (h : IsCentredModel F γ F' R G Ginv)
include h

/-- **The curvature on spinors at a centre** is that of the data there. -/
theorem spinCurvature_centre (hF : IsDiracFrame F) {x : E} (hx : x ∈ F.domain)
    (hinv : (frameMap F x).IsInvertible) (a b : ι) :
    (F' x).spinCurvature a b 0 = F.spinCurvature a b x := by
  have h0 : ((x, (0 : ι → ℝ))) ∈ centreSet F := zero_mem_centreSet hx
  have hF' := h.family.isDiracFrame x
  have hmem : (0 : ι → ℝ) ∈ (F' x).domain := by rw [h.family.domain_eq]; exact h0
  refine ContinuousLinearMap.ext fun v => ?_
  -- a spinor with the value `v` whose covariant derivatives vanish at `x`
  obtain ⟨L, hL⟩ : ∃ L : E →L[ℝ] W, ∀ c, L (F.vec c x) = -F.conn c x v := by
    refine ⟨(∑ c, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) c).smulRight
      (-F.conn c x v)).comp (frameMap F x).inverse, fun c => ?_⟩
    have e : frameMap F x (Pi.single c 1) = F.vec c x := by
      simp [frameMap, Pi.single_apply, ite_smul]
    simp [← e, hinv.inverse_apply_self, Pi.single_apply, ite_smul]
  set ψ : E → W := fun y => v + L (y - x)
  have hψ : ContDiff ℝ ∞ ψ := contDiff_const.add (L.contDiff.comp (contDiff_id.sub contDiff_const))
  have hψ0 : ψ x = v := by simp [ψ]
  have hn0 : ∀ c, F.nabla c ψ x = 0 := fun c => by
    have hd : HasFDerivAt ψ L x := by
      simpa [ψ, Function.comp_def] using
        (L.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const x)).const_add v
    simp [DiracFrame.nabla, DiracFrame.dv, hd.fderiv, hL, hψ0]
  have hψd : ∀ y, DifferentiableAt ℝ ψ y := fun y => (hψ.differentiable (by simp)) y
  set φ : (ι → ℝ) → W := fun w => Ginv (x, w) (ψ (centreMap F (x, w)))
  have hsl : ∀ {f : E × (ι → ℝ) → W →L[ℝ] W},
      ContDiffOn ℝ ∞ f (centreSet F) → ContDiffOn ℝ 2 (fun w => f (x, w)) (F' x).domain :=
    fun hf => h.family.contDiffOn_slice hf x
  have hΦ : ContDiff ℝ ∞ fun w : ι → ℝ => centreMap F (x, w) :=
    contDiff_const.add (frameMap F x).contDiff
  have hφ : ContDiffOn ℝ 2 φ (F' x).domain := (hsl h.contDiffOn_inv).clm_apply
    ((hψ.comp hΦ).contDiffOn.of_le (WithTop.coe_le_coe.2 le_top))
  have hto : MapsTo (fun w => centreMap F (x, w)) (F' x).domain F.domain := fun w hw => by
    rw [h.family.domain_eq] at hw
    exact hw.2
  have hψ2 : ContDiffOn ℝ 2 ψ F.domain := hψ.contDiffOn.of_le (WithTop.coe_le_coe.2 le_top)
  have hχ : ∀ c, DifferentiableAt ℝ
      (fun w => Ginv (x, w) (F.nabla c ψ (centreMap F (x, w)))) 0 := fun c =>
    (hF'.differentiableAt two_ne_zero (hsl h.contDiffOn_inv) hmem).clm_apply
      (DifferentiableAt.comp (g := F.nabla c ψ) (f := fun w => centreMap F (x, w)) 0
        (hF.differentiableAt one_ne_zero (hF.contDiffOn_nabla c hψ2) (hto hmem))
        (hΦ.differentiable (by simp) 0))
  have hr : ∀ p c, DifferentiableAt ℝ (fun w => R (x, w) p c) 0 := fun p c =>
    hF'.differentiableAt two_ne_zero
      (h.family.contDiffOn_slice (n := 2)
        (contDiffOn_pi.1 (contDiffOn_pi.1 h.contDiffOn_rot p) c) x) hmem
  have hc : centreMap F (x, (0 : ι → ℝ)) = x := by simp [centreMap]
  have key : ∀ p q, (F' x).nabla p ((F' x).nabla q φ) 0 = F.nabla p (F.nabla q ψ) x := by
    intro p q
    have hev : (F' x).nabla q φ =ᶠ[𝓝 (0 : ι → ℝ)]
        fun w => ∑ c, R (x, w) q c • Ginv (x, w) (F.nabla c ψ (centreMap F (x, w))) :=
      Filter.eventually_of_mem (hF'.isOpen.mem_nhds hmem) fun w hw => by
        rw [h.family.domain_eq] at hw
        exact h.nabla_eq (x, w) hw q ψ (hψd _)
    have hq := h.nabla_eq (x, 0) h0 p (F.nabla q ψ)
      (hF.differentiableAt one_ne_zero (hF.contDiffOn_nabla q hψ2) (hto hmem))
    simp only [h.rot_centre x hx, h.inv_centre hx, hc, ite_smul, one_smul, zero_smul,
      Finset.sum_ite_eq, Finset.mem_univ, if_true] at hq
    rw [DiracFrame.nabla_congr _ hev]
    refine Eq.trans ?_ hq
    change fderiv ℝ (fun w => ∑ c, R (x, w) q c • Ginv (x, w) (F.nabla c ψ (centreMap F (x, w))))
      0 ((F' x).vec p 0) + (F' x).conn p 0
        (∑ c, R (x, 0) q c • Ginv (x, 0) (F.nabla c ψ (centreMap F (x, 0)))) =
      fderiv ℝ (fun w => Ginv (x, w) (F.nabla q ψ (centreMap F (x, w)))) 0 ((F' x).vec p 0) +
        (F' x).conn p 0 (Ginv (x, 0) (F.nabla q ψ (centreMap F (x, 0))))
    rw [fderiv_fun_sum (A := fun c w => R (x, w) q c • Ginv (x, w) (F.nabla c ψ
      (centreMap F (x, w)))) fun c _ => (hr q c).smul (hχ c)]
    simp only [fun c => fderiv_fun_smul (hr q c) (hχ c), hc, hn0, h.rot_centre x hx,
      map_zero, smul_zero, Finset.sum_const_zero, _root_.sum_apply, add_apply,
      ContinuousLinearMap.smulRight_apply, add_zero, ite_smul, one_smul, zero_smul]
    simp [apply_ite DFunLike.coe, ite_apply]
  have hφ0 : φ 0 = v := by simp [φ, hc, hψ0, h.inv_centre hx]
  have hnφ : ∀ c, (F' x).nabla c φ 0 = 0 := fun c => by
    rw [h.nabla_eq (x, 0) h0 c ψ (hψd _)]
    simp [hc, hn0]
  have e1 := hF'.nabla_comm hφ hmem a b
  have e2 := hF.nabla_comm hψ2 hx a b
  simp only [hnφ, smul_zero, Finset.sum_const_zero, add_zero, key, hφ0] at e1
  simp only [hn0, smul_zero, Finset.sum_const_zero, add_zero, hψ0] at e2
  exact e1.symm.trans e2

/-- **The curvature of the frame at a centre** is that of the data there. -/
theorem riemann_eq [Nontrivial W] (hF : IsDiracFrame F) {x : E} (hx : x ∈ F.domain)
    (hγ : ∀ a, F.cliff a x = γ a) (hinv : (frameMap F x).IsInvertible) (a b c d : ι) :
    (F' x).riemann a b c d 0 = F.riemann a b c d x := by
  have h0 : ((x, (0 : ι → ℝ))) ∈ centreSet F := zero_mem_centreSet hx
  have hmem : (0 : ι → ℝ) ∈ (F' x).domain := by rw [h.family.domain_eq]; exact h0
  have hγ' : ∀ a, (F' x).cliff a 0 = γ a := fun a => h.family.cliff_eq (x, 0) h0 a
  have hcl : IsClifford γ := by simpa [hγ] using hF.clifford x hx
  have e1 := (h.family.isDiracFrame x).spinCurvature_cliff hmem a b c
  have e2 := hF.spinCurvature_cliff hx a b c
  simp only [h.spinCurvature_centre hF hx hinv, hγ'] at e1
  simp only [hγ] at e2
  rw [e1, ← sub_eq_zero, ← Finset.sum_sub_distrib] at e2
  simp only [← sub_smul] at e2
  exact sub_eq_zero.1 (Fintype.linearIndependent_iff.1 hcl.linearIndependent _ e2 d)

/-- **The twisting curvature at a centre** is that of the data there. -/
theorem twist_eq [Nontrivial W] (hF : IsDiracFrame F) {x : E} (hx : x ∈ F.domain)
    (hγ : ∀ a, F.cliff a x = γ a) (hinv : (frameMap F x).IsInvertible) (a b : ι) :
    (F' x).twist a b 0 = F.twist a b x := by
  have hγ' : ∀ a, (F' x).cliff a 0 = γ a := fun a =>
    h.family.cliff_eq (x, 0) (zero_mem_centreSet hx) a
  simp only [DiracFrame.twist, h.spinCurvature_centre hF hx hinv, hγ, hγ',
    h.riemann_eq hF hx hγ hinv]

end IsCentredModel

end Weitzenbock

end Riemannian
