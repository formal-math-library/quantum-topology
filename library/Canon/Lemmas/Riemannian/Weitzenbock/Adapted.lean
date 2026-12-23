/-
Adapted coordinates and frames about every point of the domain of Dirac frame data.
-/
import Canon.Lemmas.Riemannian.Weitzenbock.FrameFamily
import Canon.Lemmas.Riemannian.Weitzenbock.SkewExp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-!
# Adapted coordinates and frames

Given smooth Dirac frame data with constant Clifford multiplication there is, jointly smoothly in
the centre `x` and the point `z`, a model of them in the affine coordinates at `x` in which the
frame is standard at the origin, the connection coefficients and the connection on spinors vanish
there and the frame is radially parallel to second order.  These are the data from which the heat
parametrix computes the supertrace at `x`.
-/

open Finset Set
open scoped Topology ContDiff

noncomputable section

namespace Riemannian

namespace Weitzenbock

variable {ι E W : Type*} [Fintype ι] [DecidableEq ι] [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup W] [InnerProductSpace ℝ W]

/-- The differential of the affine coordinates at `x`: the frame at `x` applied to coefficients. -/
def frameMap (F : DiracFrame ι E W) (x : E) : (ι → ℝ) →L[ℝ] E :=
  ∑ a, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a).smulRight (F.vec a x)

/-- The affine coordinates at a centre, as a map of centre and coefficients. -/
def centreMap (F : DiracFrame ι E W) (q : E × (ι → ℝ)) : E := q.1 + frameMap F q.1 q.2

/-- The pairs of a centre in the domain and coefficients of a point in the domain. -/
def centreSet (F : DiracFrame ι E W) : Set (E × (ι → ℝ)) :=
  {q | q.1 ∈ F.domain ∧ centreMap F q ∈ F.domain}

/-- The data in the affine coordinates at `x`. -/
def centred (F : DiracFrame ι E W) (x : E) : DiracFrame ι (ι → ℝ) W :=
  F.pullback (fun z => centreMap F (x, z)) {z | (x, z) ∈ centreSet F}

/-- A family of data modelled on `F` in the affine coordinates at each centre by the rotations
`R` and the changes of spinor frame `G`. -/
structure IsCentredModel (F : DiracFrame ι E W) (γ : ι → W →L[ℝ] W)
    (F' : E → DiracFrame ι (ι → ℝ) W) (R : E × (ι → ℝ) → ι → ι → ℝ)
    (G Ginv : E × (ι → ℝ) → W →L[ℝ] W) : Prop where
  /-- The models form a smooth family. -/
  family : IsFrameFamily γ F' (centreSet F)
  /-- The rotations are smooth. -/
  contDiffOn_rot : ContDiffOn ℝ ∞ R (centreSet F)
  /-- The changes of spinor frame are smooth. -/
  contDiffOn_frame : ContDiffOn ℝ ∞ G (centreSet F)
  /-- Their inverses are smooth. -/
  contDiffOn_inv : ContDiffOn ℝ ∞ Ginv (centreSet F)
  /-- They are lifts of the rotations. -/
  lift : ∀ q ∈ centreSet F, IsLift γ (R q) (G q) (Ginv q)
  /-- The fields are the rotated fields of `F`. -/
  vec_eq : ∀ q ∈ centreSet F, ∀ a, (F' q.1).vec a q.2 =
    ∑ b, R q a b • (frameMap F q.1).inverse (F.vec b (centreMap F q))
  /-- The Dirac operators correspond. -/
  dirac_eq : ∀ q ∈ centreSet F, ∀ ψ : E → W, DifferentiableAt ℝ ψ (centreMap F q) →
    (F' q.1).dirac (fun w => Ginv (q.1, w) (ψ (centreMap F (q.1, w)))) q.2 =
      Ginv q (F.dirac ψ (centreMap F q))
  /-- The covariant derivatives of spinors correspond. -/
  nabla_eq : ∀ q ∈ centreSet F, ∀ a, ∀ ψ : E → W, DifferentiableAt ℝ ψ (centreMap F q) →
    (F' q.1).nabla a (fun w => Ginv (q.1, w) (ψ (centreMap F (q.1, w)))) q.2 =
      ∑ b, R q a b • Ginv q (F.nabla b ψ (centreMap F q))
  /-- Nothing is rotated at the centre. -/
  rot_centre : ∀ x ∈ F.domain, R (x, 0) = fun a b => if a = b then 1 else 0
  /-- The spinor frame is kept at the centre. -/
  frame_centre : ∀ x ∈ F.domain, G (x, 0) = 1
  /-- The change of spinor frame is even: it commutes with whatever anticommutes with the
  generators and commutes with their commutant, as a grading does. -/
  frame_even : ∀ ε : W →L[ℝ] W, (∀ a, ε * γ a = -(γ a * ε)) →
    (∀ X, (∀ a, Commute X (γ a)) → Commute ε X) → ∀ q ∈ centreSet F, Commute ε (G q)

variable {F : DiracFrame ι E W} {γ : ι → W →L[ℝ] W}

omit [DecidableEq ι] in
/-- The centre lies in the coordinate set of its own. -/
theorem zero_mem_centreSet {x : E} (hx : x ∈ F.domain) : ((x, 0) : E × (ι → ℝ)) ∈ centreSet F :=
  ⟨hx, by simpa [centreMap] using hx⟩

omit [DecidableEq ι] in
/-- The centre of a pair of the coordinate set is again a pair of it. -/
theorem fst_zero_mem_centreSet {q : E × (ι → ℝ)} (hq : q ∈ centreSet F) :
    (q.1, (0 : ι → ℝ)) ∈ centreSet F :=
  zero_mem_centreSet hq.1

namespace IsCentredModel

variable {F' : E → DiracFrame ι (ι → ℝ) W} {R : E × (ι → ℝ) → ι → ι → ℝ}
  {G Ginv : E × (ι → ℝ) → W →L[ℝ] W} (h : IsCentredModel F γ F' R G Ginv)
include h

/-- The inverse of the spinor frame is one at the centre. -/
theorem inv_centre {x : E} (hx : x ∈ F.domain) : Ginv (x, 0) = 1 := by
  simpa [h.frame_centre x hx] using (h.lift _ (zero_mem_centreSet hx)).inv_mul

/-- The frame is standard at the centre. -/
theorem vec_centre [CompleteSpace E] {x : E} (hx : x ∈ F.domain)
    (hinv : (frameMap F x).IsInvertible) (a : ι) : (F' x).vec a 0 = Pi.single a 1 := by
  have e : frameMap F x (Pi.single a 1) = F.vec a x := by
    simp [frameMap, Pi.single_apply, ite_smul]
  rw [h.vec_eq (x, 0) (zero_mem_centreSet hx) a, h.rot_centre x hx]
  simp [centreMap, ite_smul, ← e, hinv.inverse_apply_self]

/-- A model is rotated to a model. -/
theorem rotate {R₂ : E × (ι → ℝ) → ι → ι → ℝ} {G₂ I₂ : E × (ι → ℝ) → W →L[ℝ] W}
    (hR : ContDiffOn ℝ ∞ R₂ (centreSet F)) (hG : ContDiffOn ℝ ∞ G₂ (centreSet F))
    (hI : ContDiffOn ℝ ∞ I₂ (centreSet F))
    (hlift : ∀ q ∈ centreSet F, IsLift γ (R₂ q) (G₂ q) (I₂ q))
    (hR0 : ∀ x ∈ F.domain, R₂ (x, 0) = fun a b => if a = b then 1 else 0)
    (hG0 : ∀ x ∈ F.domain, G₂ (x, 0) = 1)
    (hG2 : ∀ ε : W →L[ℝ] W, (∀ a, ε * γ a = -(γ a * ε)) →
      (∀ X, (∀ a, Commute X (γ a)) → Commute ε X) → ∀ q ∈ centreSet F, Commute ε (G₂ q)) :
    IsCentredModel F γ (rotateFamily F' R₂ G₂ I₂) (fun q a c => ∑ b, R₂ q a b * R q b c)
      (fun q => G q * G₂ q) (fun q => I₂ q * Ginv q) := by
  have hc : ∀ {R' : E × (ι → ℝ) → ι → ι → ℝ}, ContDiffOn ℝ ∞ R' (centreSet F) →
      ∀ a b, ContDiffOn ℝ ∞ (fun q => R' q a b) (centreSet F) := fun hh a b =>
    contDiffOn_pi.1 (contDiffOn_pi.1 hh a) b
  refine
    { family := h.family.rotate hR hG hI hlift
      contDiffOn_rot := contDiffOn_pi.2 fun a => contDiffOn_pi.2 fun c =>
        ContDiffOn.sum fun b _ => (hc hR a b).mul (hc h.contDiffOn_rot b c)
      contDiffOn_frame := h.contDiffOn_frame.mul hG
      contDiffOn_inv := hI.mul h.contDiffOn_inv
      lift := fun q hq => (h.lift q hq).mul (hlift q hq)
      vec_eq := fun q hq a => ?_
      dirac_eq := fun q hq ψ hψ => ?_
      nabla_eq := fun q hq a ψ hψ => ?_
      rot_centre := fun x hx => ?_
      frame_centre := fun x hx => ?_
      frame_even := fun ε h1 h2 q hq => (h.frame_even ε h1 h2 q hq).mul_right (hG2 ε h1 h2 q hq) }
  · simp only [rotateFamily, DiracFrame.rotate, h.vec_eq q hq, Finset.smul_sum, smul_smul,
      Finset.sum_smul]
    exact Finset.sum_comm
  · have hmem : q.2 ∈ (F' q.1).domain := by rw [h.family.domain_eq]; exact hq
    have hnhds := (h.family.isDiracFrame q.1).isOpen.mem_nhds hmem
    have hd : ∀ {f : E × (ι → ℝ) → W →L[ℝ] W}, ContDiffOn ℝ ∞ f (centreSet F) →
        DifferentiableAt ℝ (fun w => f (q.1, w)) q.2 := fun hf =>
      ((h.family.contDiffOn_slice (n := 1) hf q.1).contDiffAt hnhds).differentiableAt (by norm_num)
    have hdψ : DifferentiableAt ℝ (fun w => ψ (centreMap F (q.1, w))) q.2 :=
      hψ.comp q.2 ((frameMap F q.1).differentiableAt.const_add q.1)
    have hev : (fun w => G₂ (q.1, w) ((I₂ (q.1, w) * Ginv (q.1, w)) (ψ (centreMap F (q.1, w)))))
        =ᶠ[𝓝 q.2] fun w => Ginv (q.1, w) (ψ (centreMap F (q.1, w))) := by
      filter_upwards [hnhds] with w hw
      rw [h.family.domain_eq] at hw
      exact congrArg (fun L : W →L[ℝ] W => L (Ginv (q.1, w) (ψ (centreMap F (q.1, w)))))
        (hlift _ hw).mul_inv
    have key := (h.family.isRotation hR hG hI hlift q.1).dirac_rotate (h.family.isDiracFrame q.1)
      hmem (φ := fun w => (I₂ (q.1, w) * Ginv (q.1, w)) (ψ (centreMap F (q.1, w))))
      (((hd hI).mul (hd h.contDiffOn_inv)).clm_apply hdψ)
    rw [DiracFrame.dirac_congr _ hev, h.dirac_eq q hq ψ hψ] at key
    exact key
  · have hmem : q.2 ∈ (F' q.1).domain := by rw [h.family.domain_eq]; exact hq
    have hnhds := (h.family.isDiracFrame q.1).isOpen.mem_nhds hmem
    have hd : ∀ {f : E × (ι → ℝ) → W →L[ℝ] W}, ContDiffOn ℝ ∞ f (centreSet F) →
        DifferentiableAt ℝ (fun w => f (q.1, w)) q.2 := fun hf =>
      ((h.family.contDiffOn_slice (n := 1) hf q.1).contDiffAt hnhds).differentiableAt (by norm_num)
    have hdψ : DifferentiableAt ℝ (fun w => ψ (centreMap F (q.1, w))) q.2 :=
      hψ.comp q.2 ((frameMap F q.1).differentiableAt.const_add q.1)
    have hev : (fun w => G₂ (q.1, w) ((I₂ (q.1, w) * Ginv (q.1, w)) (ψ (centreMap F (q.1, w)))))
        =ᶠ[𝓝 q.2] fun w => Ginv (q.1, w) (ψ (centreMap F (q.1, w))) := by
      filter_upwards [hnhds] with w hw
      rw [h.family.domain_eq] at hw
      exact congrArg (fun L : W →L[ℝ] W => L (Ginv (q.1, w) (ψ (centreMap F (q.1, w)))))
        (hlift _ hw).mul_inv
    have key := (h.family.isRotation hR hG hI hlift q.1).nabla_rotate (h.family.isDiracFrame q.1)
      hmem a (φ := fun w => (I₂ (q.1, w) * Ginv (q.1, w)) (ψ (centreMap F (q.1, w))))
      (((hd hI).mul (hd h.contDiffOn_inv)).clm_apply hdψ)
    simp only [DiracFrame.nabla_congr _ hev, h.nabla_eq q hq _ ψ hψ] at key
    have hc : ∀ w, I₂ q (G₂ (q.1, q.2) w) = w := fun w =>
      congrArg (fun L : W →L[ℝ] W => L w) (hlift q hq).inv_mul
    have e := congrArg (I₂ q) key
    rw [hc] at e
    refine Eq.trans e ?_
    simp only [map_sum, map_smul, Finset.sum_smul, Finset.smul_sum, smul_smul,
      ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply]
    rw [Finset.sum_comm]
  · funext a c
    simp [hR0 x hx, h.rot_centre x hx]
  · rw [h.frame_centre x hx, hG0 x hx, one_mul]

end IsCentredModel

/-- The differential of the affine coordinates is invertible on the domain. -/
theorem isInvertible_frameMap [FiniteDimensional ℝ E] (hF : IsDiracFrame F)
    (hdim : Module.finrank ℝ E = Fintype.card ι) {x : E} (hx : x ∈ F.domain) :
    (frameMap F x).IsInvertible := by
  have hinj : Function.Injective (frameMap F x).toLinearMap := by
    refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
    funext a
    exact Fintype.linearIndependent_iff.1 (hF.independent x hx) v
      (by simpa [frameMap] using hv) a
  exact ⟨(LinearEquiv.ofInjectiveOfFinrankEq _ hinj
    (by rw [hdim, Module.finrank_fintype_fun_eq_card])).toContinuousLinearEquiv, rfl⟩

/-- The data in affine coordinates are a model. -/
theorem isCentredModel_centred [FiniteDimensional ℝ E] (hF : IsDiracFrame F)
    (hdim : Module.finrank ℝ E = Fintype.card ι)
    (hv : ∀ a, ContDiffOn ℝ ∞ (F.vec a) F.domain)
    (hω : ∀ a b c, ContDiffOn ℝ ∞ (F.coeff a b c) F.domain)
    (hC : ∀ a, ContDiffOn ℝ ∞ (F.conn a) F.domain)
    (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a) :
    IsCentredModel F γ (centred F) (fun _ a b => if a = b then 1 else 0) (fun _ => 1) fun _ => 1 := by
  set U : Set (E × (ι → ℝ)) := {q | q.1 ∈ F.domain}
  have hU : IsOpen U := hF.isOpen.preimage continuous_fst
  have hv' : ∀ a, ContDiffOn ℝ ∞ (fun q : E × (ι → ℝ) => F.vec a q.1) U := fun a =>
    (hv a).comp contDiff_fst.contDiffOn fun q hq => hq
  have hL : ContDiffOn ℝ ∞ (fun q : E × (ι → ℝ) => frameMap F q.1) U :=
    ContDiffOn.sum fun a _ => ContDiffOn.smulRight contDiffOn_const (hv' a)
  have hmap : ContDiffOn ℝ ∞ (centreMap F) U :=
    contDiff_fst.contDiffOn.add (hL.clm_apply contDiff_snd.contDiffOn)
  have hO : IsOpen (centreSet F) :=
    hmap.continuousOn.isOpen_inter_preimage hU hF.isOpen
  have hsub : centreSet F ⊆ U := fun q hq => hq.1
  have hto : MapsTo (centreMap F) (centreSet F) F.domain := fun q hq => hq.2
  have hfd : ∀ (x : E) (z : ι → ℝ), fderiv ℝ (fun w => centreMap F (x, w)) z = frameMap F x :=
    fun x z => ((frameMap F x).hasFDerivAt.const_add x).fderiv
  have hchange : ∀ x, IsChange F (fun z => centreMap F (x, z)) {z | (x, z) ∈ centreSet F} := fun x =>
    { isOpen := hO.preimage (Continuous.prodMk_right x)
      mapsTo := fun z hz => hz.2
      contDiffOn := (contDiff_const.add (frameMap F x).contDiff).contDiffOn
      invertible := fun z hz => by rw [hfd]; exact isInvertible_frameMap hF hdim hz.1 }
  have hmap' : ContDiffOn ℝ ∞ (centreMap F) (centreSet F) := hmap.mono hsub
  have hinvL : ContDiffOn ℝ ∞ (fun q : E × (ι → ℝ) => (frameMap F q.1).inverse) (centreSet F) := by
    intro q hq
    obtain ⟨e, he⟩ := isInvertible_frameMap hF hdim hq.1
    exact ((show ContDiffAt ℝ ∞ ContinuousLinearMap.inverse (frameMap F q.1) from
      he ▸ contDiffAt_map_inverse e).comp q
        (hL.contDiffAt (hU.mem_nhds hq.1))).contDiffWithinAt
  refine
    { family :=
        { isOpen := hO
          domain_eq := fun x => rfl
          zero_mem := fun q hq => fst_zero_mem_centreSet hq
          isDiracFrame := fun x => (hchange x).isDiracFrame hF
          cliff_eq := fun q hq a => hγ a _ hq.2
          contDiffOn_vec := fun a => (hinvL.clm_apply ((hv a).comp hmap' hto)).congr fun q _ => by
            simp [centred, DiracFrame.pullback, hfd]
          contDiffOn_coeff := fun a b c => (hω a b c).comp hmap' hto
          contDiffOn_conn := fun a => (hC a).comp hmap' hto }
      contDiffOn_rot := contDiffOn_const
      contDiffOn_frame := contDiffOn_const
      contDiffOn_inv := contDiffOn_const
      lift := fun q _ => IsLift.one γ
      vec_eq := fun q _ a => by simp [centred, DiracFrame.pullback, hfd, ite_smul]
      dirac_eq := fun q hq ψ hψ => (hchange q.1).dirac_pullback hq hψ
      nabla_eq := fun q hq a ψ hψ => by
        simp [centred, (hchange q.1).nabla_pullback hq a hψ, ite_smul]
      rot_centre := fun _ _ => rfl
      frame_centre := fun _ _ => rfl
      frame_even := fun ε _ _ _ _ => Commute.one_right ε }

/-- The composition with a map that vanishes to first order at a point has there the derivative
applied to the second derivative. -/
theorem fderiv_fderiv_comp_of_fderiv_eq_zero {X Y : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {r : Y → ℝ} (hr : ContDiff ℝ ∞ r) {g : X → Y}
    (hg : ContDiff ℝ ∞ g) {z : X} (hd : fderiv ℝ g z = 0) (v w : X) :
    fderiv ℝ (fderiv ℝ fun y => r (g y)) z v w = fderiv ℝ r (g z) (fderiv ℝ (fderiv ℝ g) z v w) := by
  have e : (fderiv ℝ fun y => r (g y)) = fun y => (fderiv ℝ r (g y)).comp (fderiv ℝ g y) :=
    funext fun y => fderiv_comp y (hr.differentiable (by simp) _) (hg.differentiable (by simp) _)
  have h1 : DifferentiableAt ℝ (fun y => fderiv ℝ r (g y)) z :=
    (((hr.fderiv_right (m := ∞) le_rfl).comp hg).differentiable (by simp)).differentiableAt
  have h2 : DifferentiableAt ℝ (fderiv ℝ g) z :=
    ((hg.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt
  rw [e, fderiv_clm_comp h1 h2]
  simp [hd]

/-- A quadratic form in the coordinates is smooth, has derivative zero at the origin, and its
second derivative there is its symmetrised matrix. -/
theorem quadratic_array {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] (M : ι → ι → V) :
    ContDiff ℝ ∞ (fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) ∧
      fderiv ℝ (fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) 0 = 0 ∧
      ∀ i j, fderiv ℝ (fderiv ℝ fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) 0
        (Pi.single i 1) (Pi.single j 1) = M i j + M j i := by
  set π : ι → (ι → ℝ) →L[ℝ] ℝ := fun k =>
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) k
  have hd : (fderiv ℝ fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) = fun z =>
      ∑ k, ∑ a, (z k • π a + z a • π k).smulRight (M k a) := by
    funext z
    exact (HasFDerivAt.fun_sum (u := univ) fun k _ => HasFDerivAt.fun_sum (u := univ) fun a _ =>
      ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) k z).mul
        (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) a z)).smul_const (M k a)).fderiv
  refine ⟨ContDiff.sum fun k _ => ContDiff.sum fun a _ =>
    ((contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ a)).smul contDiff_const, ?_, fun i j => ?_⟩
  · rw [hd]
    exact ContinuousLinearMap.ext fun v => by simp [π]
  · have hQ : ContDiff ℝ ∞ fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a :=
      ContDiff.sum fun k _ => ContDiff.sum fun a _ =>
        ((contDiff_apply ℝ ℝ k).mul (contDiff_apply ℝ ℝ a)).smul contDiff_const
    have hdiff : DifferentiableAt ℝ (fderiv ℝ fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) 0 :=
      ((hQ.fderiv_right (m := ∞) le_rfl).differentiable (by simp)).differentiableAt
    obtain ⟨v, hv⟩ : ∃ v : ι → ℝ, v = Pi.single i 1 := ⟨_, rfl⟩
    obtain ⟨w, hw⟩ : ∃ w : ι → ℝ, w = Pi.single j 1 := ⟨_, rfl⟩
    rw [← hv, ← hw, show fderiv ℝ (fderiv ℝ fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) 0 v w
      = fderiv ℝ (fun y => fderiv ℝ (fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M k a) y w) 0 v by
      rw [fderiv_clm_apply hdiff (differentiableAt_const _)]; simp, hd]
    have hlin : HasFDerivAt (fun z : ι → ℝ => ∑ k, ∑ a, (z k * w a + z a * w k) • M k a)
        (∑ k, ∑ a, (w a • π k + w k • π a).smulRight (M k a)) (0 : ι → ℝ) :=
      HasFDerivAt.fun_sum (u := univ) fun k _ => HasFDerivAt.fun_sum (u := univ) fun a _ =>
        (((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) k 0).mul_const (w a)).add
          ((hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) a 0).mul_const (w k))).smul_const _
    have e : (fun y : ι → ℝ => (∑ k, ∑ a, (y k • π a + y a • π k).smulRight (M k a)) w)
        = fun z => ∑ k, ∑ a, (z k * w a + z a * w k) • M k a := by
      funext z
      simp [π]
    rw [e, hlin.fderiv, hv, hw]
    simp [π, Pi.single_apply, add_smul, ite_smul, Finset.sum_add_distrib, apply_ite DFunLike.coe,
      ite_apply]

omit [DecidableEq ι] in
/-- Clifford multiplication being constant and the coefficients zero at a point, the connection
there commutes with it. -/
theorem IsFrameFamily.commute_conn {P E' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] [DecidableEq ι] {F' : P → DiracFrame ι E' W}
    {O : Set (P × E')} (h : IsFrameFamily γ F' O) {x : P} {z : E'} (hz : (x, z) ∈ O)
    (h0 : ∀ a b c, (F' x).coeff a b c z = 0) (a b : ι) : Commute ((F' x).conn a z) (γ b) := by
  have hF := h.isDiracFrame x
  have hm : z ∈ (F' x).domain := by rw [h.domain_eq]; exact hz
  have hev : (F' x).cliff b =ᶠ[𝓝 z] fun _ => γ b :=
    Filter.eventually_of_mem (hF.isOpen.mem_nhds hm) fun y hy => by
      rw [h.domain_eq] at hy
      exact h.cliff_eq (x, y) hy b
  have e := hF.compatible a b z hm
  simp only [DiracFrame.dv, hev.fderiv_eq, fderiv_fun_const, Pi.zero_apply, zero_apply,
    h0, zero_smul, Finset.sum_const_zero, zero_add] at e
  rw [show (F' x).cliff b z = γ b from h.cliff_eq (x, z) hz b] at e
  exact sub_eq_zero.1 e

/-- The derivatives of the coefficients of a family at the centre are skew in the last pair. -/
theorem IsFrameFamily.fderiv_coeff_skew {P E' : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P]
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {F' : P → DiracFrame ι E' W} {O : Set (P × E')}
    (h : IsFrameFamily γ F' O) {x : P} {z : E'} (hz : (x, z) ∈ O) (a b c : ι) :
    fderiv ℝ ((F' x).coeff a c b) z = -fderiv ℝ ((F' x).coeff a b c) z := by
  have hm : z ∈ (F' x).domain := by rw [h.domain_eq]; exact hz
  have hev : (F' x).coeff a c b =ᶠ[𝓝 z] fun y => -(F' x).coeff a b c y :=
    Filter.eventually_of_mem ((h.isDiracFrame x).isOpen.mem_nhds hm)
      fun y hy => (h.isDiracFrame x).coeff_skew a c b y hy
  rw [hev.fderiv_eq, fderiv_fun_neg]

/-- The derivative at the origin of the exponential of a linear map into the endomorphisms. -/
theorem fderiv_exp_neg_sum [CompleteSpace W] (C : ι → W →L[ℝ] W) (a : ι) :
    fderiv ℝ (fun z : ι → ℝ => NormedSpace.exp (-∑ b, z b • C b)) 0 (Pi.single a 1) = -C a := by
  have hd : HasFDerivAt (fun z : ι → ℝ => -∑ b, z b • C b)
      (-∑ b, (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) b).smulRight (C b))
      (0 : ι → ℝ) :=
    (HasFDerivAt.fun_sum (u := univ) fun b _ =>
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) b (0 : ι → ℝ)).smul_const (C b)).neg
  have he : HasFDerivAt (NormedSpace.exp : (W →L[ℝ] W) → W →L[ℝ] W)
      (1 : (W →L[ℝ] W) →L[ℝ] W →L[ℝ] W) ((fun z : ι → ℝ => -∑ b, z b • C b) 0) := by
    simpa using hasFDerivAt_exp_zero (𝕂 := ℝ) (𝔸 := W →L[ℝ] W)
  refine (congrArg (fun L => L (Pi.single a (1 : ℝ))) (HasFDerivAt.comp (0 : ι → ℝ) he hd).fderiv).trans ?_
  simp [Pi.single_apply, ite_smul]

namespace IsCentredModel

variable {F' : E → DiracFrame ι (ι → ℝ) W} {R : E × (ι → ℝ) → ι → ι → ℝ}
  {G Ginv : E × (ι → ℝ) → W →L[ℝ] W}

/-- A model may be rotated so that the coefficients vanish at the centres. -/
theorem exists_coeff_eq_zero [CompleteSpace E] (h : IsCentredModel F γ F' R G Ginv)
    (hinv : ∀ x ∈ F.domain, (frameMap F x).IsInvertible) (hcl : IsClifford γ)
    (hskew : ∀ a u v, inner ℝ (γ a u) v = -inner ℝ u (γ a v)) :
    ∃ F₂ R₂ G₂ I₂, IsCentredModel F γ F₂ R₂ G₂ I₂ ∧
      ∀ x ∈ F.domain, ∀ a b c, (F₂ x).coeff a b c 0 = 0 := by
  obtain ⟨ρ, Γ, Γinv, hρ, hΓ, hΓi, hlift, hρ0, hΓ0, hdρ, heven⟩ := IsLift.exists_smooth_lift hcl hskew
  set Θ : E × (ι → ℝ) → ι → ι → ℝ := fun q b c => ∑ a, q.2 a * -(F' q.1).coeff a b c 0
  have hΘ : ContDiffOn ℝ ∞ Θ (centreSet F) := contDiffOn_pi.2 fun b => contDiffOn_pi.2 fun c =>
    ContDiffOn.sum fun a _ => ((contDiff_apply ℝ ℝ a).comp contDiff_snd).contDiffOn.mul
      ((h.family.contDiffOn_coeff a b c).comp
        (contDiff_fst.prodMk contDiff_const).contDiffOn fun q hq => fst_zero_mem_centreSet hq).neg
  have hΘ0 : ∀ x, Θ (x, 0) = 0 := fun x => by
    funext b c
    simp [Θ]
  have hR : ContDiffOn ℝ ∞ (fun q => ρ (Θ q)) (centreSet F) := hρ.comp_contDiffOn hΘ
  have hG : ContDiffOn ℝ ∞ (fun q => Γ (Θ q)) (centreSet F) := hΓ.comp_contDiffOn hΘ
  have hI : ContDiffOn ℝ ∞ (fun q => Γinv (Θ q)) (centreSet F) := hΓi.comp_contDiffOn hΘ
  refine ⟨_, _, _, _, h.rotate hR hG hI (fun q _ => hlift _) (fun x _ => by simp [hΘ0, hρ0])
    (fun x _ => by simp [hΘ0, hΓ0]) (fun ε h1 _ q _ => heven ε h1 _), fun x hx a b c => ?_⟩
  rw [IsFrameFamily.rotateFamily_coeff (F := F') (q := (x, 0)) (by simp [hΘ0, hρ0]) a b c,
    h.vec_centre hx (hinv x hx)]
  have hd : HasFDerivAt (fun z => Θ (x, z))
      (ContinuousLinearMap.pi fun b => ContinuousLinearMap.pi fun c => ∑ a,
        (-(F' x).coeff a b c 0) • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : ι => ℝ) a)
      (0 : ι → ℝ) :=
    hasFDerivAt_pi.2 fun b => hasFDerivAt_pi.2 fun c => HasFDerivAt.fun_sum (u := univ) fun a _ =>
      (hasFDerivAt_apply (𝕜 := ℝ) (F' := fun _ : ι => ℝ) a (0 : ι → ℝ)).mul_const
        (-(F' x).coeff a b c 0)
  have hρd : HasFDerivAt ρ (fderiv ℝ ρ 0) (Θ (x, (0 : ι → ℝ))) := by
    rw [hΘ0]
    exact (hρ.differentiable (by simp) 0).hasFDerivAt
  have hd' : HasFDerivAt (fun z => ρ (Θ (x, z)) b c) _ (0 : ι → ℝ) :=
    hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 (hρd.comp 0 hd) b) c
  have hm : (0 : ι → ℝ) ∈ (F' x).domain := by
    rw [h.family.domain_eq]
    exact zero_mem_centreSet hx
  rw [hd'.fderiv]
  simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hdρ]
  simp [ContinuousLinearMap.pi_apply, Pi.single_apply, (h.family.isDiracFrame x).coeff_skew a c b 0 hm]
  ring

/-- A model with vanishing coefficients at the centres may be rotated to be radially parallel to
second order there. -/
theorem exists_radial [CompleteSpace E] (h : IsCentredModel F γ F' R G Ginv)
    (hinv : ∀ x ∈ F.domain, (frameMap F x).IsInvertible) (hcl : IsClifford γ)
    (hskew : ∀ a u v, inner ℝ (γ a u) v = -inner ℝ u (γ a v))
    (h0 : ∀ x ∈ F.domain, ∀ a b c, (F' x).coeff a b c 0 = 0) :
    ∃ F₂ R₂ G₂ I₂, IsCentredModel F γ F₂ R₂ G₂ I₂ ∧
      ∀ x ∈ F.domain, (∀ a b c, (F₂ x).coeff a b c 0 = 0) ∧
        ∀ k j b c, fderiv ℝ ((F₂ x).coeff j b c) 0 (Pi.single k 1) =
          -fderiv ℝ ((F₂ x).coeff k b c) 0 (Pi.single j 1) := by
  obtain ⟨ρ, Γ, Γinv, hρ, hΓ, hΓi, hlift, hρ0, hΓ0, hdρ, heven⟩ := IsLift.exists_smooth_lift hcl hskew
  set M : E → ι → ι → ι → ι → ℝ := fun x k a b c =>
    -(fderiv ℝ ((F' x).coeff a b c) 0 (Pi.single k 1)
      + fderiv ℝ ((F' x).coeff k b c) 0 (Pi.single a 1)) / 4
  set Θ : E × (ι → ℝ) → ι → ι → ℝ := fun q => ∑ k, ∑ a, (q.2 k * q.2 a) • M q.1 k a
  have hM : ∀ k a, ContDiffOn ℝ ∞ (fun q : E × (ι → ℝ) => M q.1 k a) (centreSet F) := fun k a =>
    contDiffOn_pi.2 fun b => contDiffOn_pi.2 fun c => by
      have hp : ∀ a k, ContDiffOn ℝ ∞
          (fun q : E × (ι → ℝ) => fderiv ℝ ((F' q.1).coeff a b c) 0 (Pi.single k 1))
          (centreSet F) := fun a k =>
        (contDiffOn_partial h.family.isOpen (h.family.contDiffOn_coeff a b c)
          (contDiffOn_const (c := (Pi.single k 1 : ι → ℝ)))).comp
          (contDiff_fst.prodMk contDiff_const).contDiffOn fun q hq => fst_zero_mem_centreSet hq
      exact ((hp a k).add (hp k a)).neg.div_const 4
  have hΘ : ContDiffOn ℝ ∞ Θ (centreSet F) := ContDiffOn.sum fun k _ => ContDiffOn.sum fun a _ =>
    (((contDiff_apply ℝ ℝ k).comp contDiff_snd).mul
      ((contDiff_apply ℝ ℝ a).comp contDiff_snd)).contDiffOn.smul (hM k a)
  have hΘ0 : ∀ x, Θ (x, 0) = 0 := fun x => by simp [Θ]
  have hR : ContDiffOn ℝ ∞ (fun q => ρ (Θ q)) (centreSet F) := hρ.comp_contDiffOn hΘ
  have hG : ContDiffOn ℝ ∞ (fun q => Γ (Θ q)) (centreSet F) := hΓ.comp_contDiffOn hΘ
  have hI : ContDiffOn ℝ ∞ (fun q => Γinv (Θ q)) (centreSet F) := hΓi.comp_contDiffOn hΘ
  have hpi : ∀ b c : ι, ContDiff ℝ ∞ fun Y : ι → ι → ℝ => ρ Y b c := fun b c =>
    ((contDiff_apply ℝ ℝ c).comp (contDiff_apply ℝ (ι → ℝ) b)).comp hρ
  refine ⟨_, _, _, _, h.rotate hR hG hI (fun q _ => hlift _) (fun x _ => by simp [hΘ0, hρ0])
    (fun x _ => by simp [hΘ0, hΓ0]) (fun ε h1 _ q _ => heven ε h1 _), fun x hx => ?_⟩
  obtain ⟨hQ, hQ1, hQ2⟩ := quadratic_array (ι := ι) (M x)
  have hdR : ∀ b c, fderiv ℝ (fun z => ρ (Θ (x, z)) b c) 0 = 0 := by
    intro b c
    rw [show (fun z => ρ (Θ (x, z)) b c) =
        (fun Y => ρ Y b c) ∘ fun z : ι → ℝ => ∑ k, ∑ a, (z k * z a) • M x k a from rfl,
      fderiv_comp 0 ((hpi b c).differentiable (by simp) _) (hQ.differentiable (by simp) _), hQ1,
      ContinuousLinearMap.comp_zero]
  refine ⟨fun a b c => ?_, fun k j b c => ?_⟩
  · rw [IsFrameFamily.rotateFamily_coeff (F := F') (q := (x, 0)) (by simp [hΘ0, hρ0]) a b c,
      hdR, h0 x hx]
    simp
  have key : ∀ k j, fderiv ℝ ((rotateFamily F' (fun q => ρ (Θ q)) (fun q => Γ (Θ q))
      (fun q => Γinv (Θ q)) x).coeff j b c) 0 (Pi.single k 1) =
      (fderiv ℝ ((F' x).coeff j b c) 0 (Pi.single k 1)
        - fderiv ℝ ((F' x).coeff k b c) 0 (Pi.single j 1)) / 2 := by
    intro k j
    rw [h.family.fderiv_rotateFamily_coeff (q := (x, 0)) hR (zero_mem_centreSet hx)
      (by simp [hΘ0, hρ0]) hdR (h0 x hx) j b c (Pi.single k 1), h.vec_centre hx (hinv x hx),
      show (fun z => ρ (Θ ((x, (0 : ι → ℝ)).1, z)) b c) =
        fun z => (fun Y => ρ Y b c) (∑ k, ∑ a, (z k * z a) • M x k a) from rfl,
      fderiv_fderiv_comp_of_fderiv_eq_zero (hpi b c) hQ hQ1, hQ2,
      show ∑ k, ∑ a, ((0 : ι → ℝ) k * (0 : ι → ℝ) a) • M x k a = 0 by simp]
    have hρ' : fderiv ℝ (fun Y : ι → ι → ℝ => ρ Y b c) 0
        = ((ContinuousLinearMap.proj c).comp (ContinuousLinearMap.proj b)).comp (fderiv ℝ ρ 0) :=
      (hasFDerivAt_pi'.1 (hasFDerivAt_pi'.1 (hρ.differentiable (by simp) 0).hasFDerivAt b) c).fderiv
    rw [hρ']
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.proj_apply, hdρ]
    simp [M, h.family.fderiv_coeff_skew (zero_mem_centreSet hx) _ b c]
    ring
  rw [key, key]
  ring

/-- A model with vanishing coefficients at the centres may be given vanishing connection on
spinors there as well, keeping radial parallelism. -/
theorem exists_conn_eq_zero [CompleteSpace E] [CompleteSpace W]
    (h : IsCentredModel F γ F' R G Ginv) (hinv : ∀ x ∈ F.domain, (frameMap F x).IsInvertible)
    (h0 : ∀ x ∈ F.domain, ∀ a b c, (F' x).coeff a b c 0 = 0) :
    ∃ F₂ R₂ G₂ I₂, IsCentredModel F γ F₂ R₂ G₂ I₂ ∧
      ∀ x ∈ F.domain, (∀ a b c, (F₂ x).coeff a b c 0 = 0) ∧ (∀ a, (F₂ x).conn a 0 = 0) ∧
        ∀ a b c v, fderiv ℝ ((F₂ x).coeff a b c) 0 v = fderiv ℝ ((F' x).coeff a b c) 0 v := by
  set X : E × (ι → ℝ) → W →L[ℝ] W := fun q => -∑ a, q.2 a • (F' q.1).conn a 0
  have hX : ContDiffOn ℝ ∞ X (centreSet F) := (ContDiffOn.sum fun a _ =>
    ((contDiff_apply ℝ ℝ a).comp contDiff_snd).contDiffOn.smul
      ((h.family.contDiffOn_conn a).comp
        (contDiff_fst.prodMk contDiff_const).contDiffOn fun q hq => fst_zero_mem_centreSet hq)).neg
  have hX0 : ∀ x, X (x, 0) = 0 := fun x => by simp [X]
  have hG : ContDiffOn ℝ ∞ (fun q => NormedSpace.exp (X q)) (centreSet F) :=
    contDiff_exp_clm.comp_contDiffOn hX
  have hI : ContDiffOn ℝ ∞ (fun q => NormedSpace.exp (-X q)) (centreSet F) :=
    contDiff_exp_clm.comp_contDiffOn hX.neg
  have hlift : ∀ q ∈ centreSet F, IsLift γ (fun a b => if a = b then 1 else 0)
      (NormedSpace.exp (X q)) (NormedSpace.exp (-X q)) := by
    intro q hq
    have hm : (0 : ι → ℝ) ∈ (F' q.1).domain := by
      rw [h.family.domain_eq]
      exact zero_mem_centreSet hq.1
    refine isLift_exp (fun u v => ?_) fun b => (Commute.sum_left _ _ _ fun a _ =>
      Commute.smul_left (h.family.commute_conn (zero_mem_centreSet hq.1) (h0 q.1 hq.1) a b) _
      ).neg_left
    simp only [X, neg_apply, _root_.sum_apply, smul_apply, inner_neg_left, inner_neg_right,
      sum_inner, inner_sum, real_inner_smul_left, real_inner_smul_right,
      (h.family.isDiracFrame q.1).conn_skew _ _ hm, mul_neg, Finset.sum_neg_distrib]
  refine ⟨_, _, _, _, h.rotate (R₂ := fun _ a b => if a = b then 1 else 0) contDiffOn_const hG hI
    hlift (fun _ _ => rfl) (fun x _ => by simp [hX0]) (fun ε _ h2 q hq => (Commute.neg_right
      (Commute.sum_right _ _ _ fun a _ => Commute.smul_right
        (h2 _ fun b => h.family.commute_conn (zero_mem_centreSet hq.1) (h0 q.1 hq.1) a b) _)
      ).exp_right), fun x hx => ⟨fun a b c => ?_, fun a => ?_,
      fun a b c v => ?_⟩⟩
  · rw [IsFrameFamily.rotateFamily_coeff (F := F') (q := (x, 0)) rfl a b c, h0 x hx]
    simp
  · rw [IsFrameFamily.rotateFamily_conn (F := F') (R := fun _ a b => if a = b then 1 else 0)
      (G := fun q => NormedSpace.exp (X q)) (Ginv := fun q => NormedSpace.exp (-X q))
      (q := (x, 0)) rfl (by simp [hX0]) (by simp [hX0]) a, h.vec_centre hx (hinv x hx),
      fderiv_exp_neg_sum (fun b => (F' x).conn b 0) a, add_neg_cancel]
  · rw [h.family.fderiv_rotateFamily_coeff (q := (x, 0)) contDiffOn_const (zero_mem_centreSet hx)
      rfl (fun a b => by simp) (h0 x hx) a b c v]
    simp

end IsCentredModel

/-- **Adapted models.**  Smooth data with constant Clifford multiplication have a model about
each point, smooth jointly in centre and point, with standard frame, vanishing connections and
radially parallel to second order at the centre. -/
theorem exists_adapted [FiniteDimensional ℝ E] [FiniteDimensional ℝ W] (hF : IsDiracFrame F)
    (hdim : Module.finrank ℝ E = Fintype.card ι)
    (hv : ∀ a, ContDiffOn ℝ ∞ (F.vec a) F.domain)
    (hω : ∀ a b c, ContDiffOn ℝ ∞ (F.coeff a b c) F.domain)
    (hC : ∀ a, ContDiffOn ℝ ∞ (F.conn a) F.domain)
    (hγ : ∀ a, ∀ y ∈ F.domain, F.cliff a y = γ a) (hcl : IsClifford γ)
    (hskew : ∀ a u v, inner ℝ (γ a u) v = -inner ℝ u (γ a v)) :
    ∃ F' R G Ginv, IsCentredModel F γ F' R G Ginv ∧ ∀ x ∈ F.domain,
      (∀ a, (F' x).vec a 0 = Pi.single a 1) ∧ (∀ a b c, (F' x).coeff a b c 0 = 0) ∧
        (∀ a, (F' x).conn a 0 = 0) ∧
        ∀ k j b c, fderiv ℝ ((F' x).coeff j b c) 0 (Pi.single k 1) =
          -fderiv ℝ ((F' x).coeff k b c) 0 (Pi.single j 1) := by
  have hinv : ∀ x ∈ F.domain, (frameMap F x).IsInvertible := fun x hx =>
    isInvertible_frameMap hF hdim hx
  obtain ⟨F₂, R₂, G₂, I₂, h₂, h₂0⟩ :=
    (isCentredModel_centred hF hdim hv hω hC hγ).exists_coeff_eq_zero hinv hcl hskew
  obtain ⟨F₃, R₃, G₃, I₃, h₃, h₃0⟩ := h₂.exists_radial hinv hcl hskew h₂0
  obtain ⟨F₄, R₄, G₄, I₄, h₄, h₄0⟩ :=
    h₃.exists_conn_eq_zero hinv fun x hx => (h₃0 x hx).1
  refine ⟨F₄, R₄, G₄, I₄, h₄, fun x hx => ⟨fun a => h₄.vec_centre hx (hinv x hx) a,
    (h₄0 x hx).1, (h₄0 x hx).2.1, fun k j b c => ?_⟩⟩
  rw [(h₄0 x hx).2.2, (h₄0 x hx).2.2]
  exact (h₃0 x hx).2 k j b c

end Weitzenbock

end Riemannian
