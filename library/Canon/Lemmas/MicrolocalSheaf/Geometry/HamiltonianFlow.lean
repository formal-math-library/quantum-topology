/-
The homogeneous flow of a homogeneous Hamiltonian with compact support.
-/
import Canon.Lemmas.FurtherTheory.SymplecticKhovanov.Transport.DrivenFlow
import Canon.Lemmas.MicrolocalSheaf.Geometry.Fragment

/-!
# The flow of a homogeneous Hamiltonian

Let `H (t, x, ξ)` be a function of time and non-zero covector on a finite-dimensional inner product
space that is positively homogeneous in `ξ` and vanishes unless `(t, x)` lies in a compact set.
Hamilton's equations `x' = ∂H/∂ξ`, `ξ' = -∂H/∂x` have solutions for all times, and their flow and
its inverse are homogeneous families.

The velocity is not bounded near the zero section.  In the coordinates base point, direction and
logarithm of the norm of the covector it is bounded, and the solutions stay on the unit sphere of
directions, where the field can be extended to a smooth bounded field on the whole space.

## Main statements

* `IsHomogeneousHamiltonian.inner_fderiv`: solutions of Hamilton's equations preserve `ξ dx`.
* `exists_hamiltonianFlow`: the flow.
-/

open Set Filter Topology
open scoped ContDiff RealInnerProductSpace

noncomputable section

namespace MicrolocalSheaf

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- A function of time and covector that is smooth and positively homogeneous of degree one
outside the zero section. -/
structure IsHomogeneousHamiltonian (H : ℝ × E × E → ℝ) : Prop where
  /-- The function is smooth outside the zero section. -/
  smooth : ContDiffOn ℝ ∞ H (nonzeroSet ℝ E)
  /-- The function is positively homogeneous. -/
  map_smul : ∀ q ∈ nonzeroSet ℝ E, ∀ c : ℝ, 0 < c → H (q.1, q.2.1, c • q.2.2) = c * H q

namespace IsHomogeneousHamiltonian

variable {H : ℝ × E × E → ℝ} (h : IsHomogeneousHamiltonian H) {q : ℝ × E × E}
include h

/-- The function is smooth at a non-zero covector. -/
theorem contDiffAt (hq : q ∈ nonzeroSet ℝ E) : ContDiffAt ℝ ∞ H q :=
  h.smooth.contDiffAt (isOpen_nonzeroSet.mem_nhds hq)

/-- The differential at a multiple of a covector. -/
theorem fderiv_smul (hq : q ∈ nonzeroSet ℝ E) {c : ℝ} (hc : 0 < c) (a : ℝ) (b d : E) :
    fderiv ℝ H (q.1, q.2.1, c • q.2.2) (a, b, c • d) = c * fderiv ℝ H q (a, b, d) := by
  let m : ℝ × E × E →L[ℝ] ℝ × E × E :=
    (ContinuousLinearMap.fst ℝ ℝ (E × E)).prod
      (((ContinuousLinearMap.fst ℝ E E).comp (.snd ℝ ℝ (E × E))).prod
        (c • (ContinuousLinearMap.snd ℝ E E).comp (.snd ℝ ℝ (E × E))))
  have h1 : HasFDerivAt (fun p => H (m p)) ((fderiv ℝ H (m q)).comp m) q :=
    ((h.contDiffAt (q := m q) (smul_ne_zero hc.ne' hq)).differentiableAt
      (by simp)).hasFDerivAt.comp q m.hasFDerivAt
  have h2 : HasFDerivAt (fun p => H (m p)) (c • fderiv ℝ H q) q :=
    (((h.contDiffAt hq).differentiableAt (by simp)).hasFDerivAt.const_mul c).congr_of_eventuallyEq
      (eventually_of_mem (isOpen_nonzeroSet.mem_nhds hq) fun p hp => h.map_smul p hp c hc)
  exact DFunLike.congr_fun (h1.unique h2) (a, b, d)

/-- **Euler's identity** for a homogeneous function. -/
theorem fderiv_covector (hq : q ∈ nonzeroSet ℝ E) : fderiv ℝ H q (0, 0, q.2.2) = H q := by
  have h1 : HasDerivAt (fun c : ℝ => (q.1, q.2.1, c • q.2.2)) ((0 : ℝ), (0 : E), q.2.2) 1 := by
    simpa using (hasDerivAt_const (1 : ℝ) q.1).prodMk
      ((hasDerivAt_const (1 : ℝ) q.2.1).prodMk ((hasDerivAt_id (1 : ℝ)).smul_const q.2.2))
  have h2 := ((h.contDiffAt hq).differentiableAt (by simp)).hasFDerivAt.comp_hasDerivAt_of_eq
    (1 : ℝ) h1 (by simp)
  have h3 : HasDerivAt (fun c : ℝ => c * H q) (H q) 1 := by
    simpa using (hasDerivAt_id (1 : ℝ)).mul_const (H q)
  exact h2.unique (h3.congr_of_eventuallyEq (eventually_of_mem (Ioi_mem_nhds one_pos)
    fun c hc => h.map_smul q hq c hc))

variable [CompleteSpace E]

/-- The gradient in the base point is homogeneous of degree one. -/
theorem gradBase_smul (hq : q ∈ nonzeroSet ℝ E) {c : ℝ} (hc : 0 < c) :
    gradBase H (q.1, q.2.1, c • q.2.2) = c • gradBase H q := by
  refine ext_inner_right ℝ fun b => ?_
  rw [inner_gradBase, real_inner_smul_left, inner_gradBase, ← h.fderiv_smul hq hc, smul_zero]

/-- The gradient in the covector is homogeneous of degree zero. -/
theorem gradFib_smul (hq : q ∈ nonzeroSet ℝ E) {c : ℝ} (hc : 0 < c) :
    gradFib H (q.1, q.2.1, c • q.2.2) = gradFib H q := by
  refine ext_inner_right ℝ fun d => ?_
  rw [inner_gradFib, inner_gradFib, ← mul_right_inj' hc.ne', ← h.fderiv_smul hq hc, ← smul_eq_mul,
    ← _root_.map_smul]
  simp

/-- Euler's identity for the gradient in the covector. -/
theorem inner_gradFib_covector (hq : q ∈ nonzeroSet ℝ E) : ⟪gradFib H q, q.2.2⟫ = H q := by
  rw [inner_gradFib, h.fderiv_covector hq]

/-- The gradient in the base point is smooth outside the zero section. -/
theorem contDiffOn_gradBase : ContDiffOn ℝ ∞ (gradBase H) (nonzeroSet ℝ E) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    ((h.smooth.fderiv_of_isOpen isOpen_nonzeroSet (m := ∞) (by simp)).clm_comp contDiffOn_const)

/-- The gradient in the covector is smooth outside the zero section. -/
theorem contDiffOn_gradFib : ContDiffOn ℝ ∞ (gradFib H) (nonzeroSet ℝ E) :=
  (InnerProductSpace.toDual ℝ E).symm.contDiff.comp_contDiffOn
    ((h.smooth.fderiv_of_isOpen isOpen_nonzeroSet (m := ∞) (by simp)).clm_comp contDiffOn_const)

end IsHomogeneousHamiltonian

/-- The velocity of a homogeneous Hamiltonian at a unit covector, in the coordinates base point,
direction and logarithm of the norm of the covector. -/
def polarField [CompleteSpace E] (H : ℝ × E × E → ℝ) (q : ℝ × E × E) : E × E × ℝ :=
  (gradFib H q, ⟪gradBase H q, q.2.2⟫ • q.2.2 - gradBase H q, -⟪gradBase H q, q.2.2⟫)

/-- Both gradients vanish outside the support. -/
theorem grad_eq_zero_of_notMem [CompleteSpace E] {H : ℝ × E × E → ℝ} {S : Set (ℝ × E)}
    (hS : IsClosed S) (hsupp : ∀ q ∈ nonzeroSet ℝ E, (q.1, q.2.1) ∉ S → H q = 0)
    {q : ℝ × E × E} (hq : q ∈ nonzeroSet ℝ E) (hqS : (q.1, q.2.1) ∉ S) :
    gradBase H q = 0 ∧ gradFib H q = 0 := by
  have h1 : H =ᶠ[𝓝 q] fun _ => 0 := by
    have h2 : ∀ᶠ p : ℝ × E × E in 𝓝 q, (p.1, p.2.1) ∉ S :=
      (continuous_fst.prodMk (continuous_fst.comp continuous_snd)).continuousAt.eventually
        (hS.isOpen_compl.mem_nhds hqS)
    filter_upwards [h2, isOpen_nonzeroSet.mem_nhds hq] with p hp hp'
    exact hsupp p hp' hp
  constructor <;> refine ext_inner_right ℝ fun b => ?_
  · simp [inner_gradBase, h1.fderiv_eq]
  · simp [inner_gradFib, h1.fderiv_eq]

/-- A vector is orthogonal to the part of another vector orthogonal to its direction. -/
theorem inner_sub_component (u w : E) : ⟪u, ⟪w, direction u⟫ • direction u - w⟫ = 0 := by
  rcases eq_or_ne u 0 with hu | hu
  · simp [hu]
  · have h1 : ⟪direction u, ⟪w, direction u⟫ • direction u - w⟫ = 0 := by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, norm_direction hu,
        real_inner_comm w, one_pow, mul_one, sub_self]
    calc _ = ⟪‖u‖ • direction u, ⟪w, direction u⟫ • direction u - w⟫ := by
          rw [norm_smul_direction]
      _ = 0 := by rw [real_inner_smul_left, h1, mul_zero]

/-- A smooth function that vanishes near the origin and is one on the unit sphere. -/
theorem exists_sphereCutoff [FiniteDimensional ℝ E] : ∃ θ : E → ℝ, ContDiff ℝ ∞ θ ∧
    (∀ᶠ u in 𝓝 (0 : E), θ u = 0) ∧ (∀ u, ‖u‖ = 1 → θ u = 1) ∧ ∀ u, |θ u| ≤ 1 := by
  let β : ContDiffBump (0 : E) := ⟨1 / 3, 1 / 2, by norm_num, by norm_num⟩
  refine ⟨fun u => 1 - β u, contDiff_const.sub β.contDiff, ?_, fun u hu => ?_, fun u => ?_⟩
  · filter_upwards [β.eventuallyEq_one] with u hu
    simp [hu]
  · have h1 : β u = 0 := β.zero_of_le_dist (by rw [dist_zero_right, hu]; norm_num [β])
    simp [h1]
  · rw [abs_le]
    constructor <;> linarith [β.nonneg (x := u), β.le_one (x := u)]

namespace IsHomogeneousHamiltonian

variable {H : ℝ × E × E → ℝ} (h : IsHomogeneousHamiltonian H)
include h

/-- The velocity in the coordinates direction and norm is smooth outside the zero section. -/
theorem contDiffOn_polarField [CompleteSpace E] :
    ContDiffOn ℝ ∞ (polarField H) (nonzeroSet ℝ E) := by
  have h1 : ContDiffOn ℝ ∞ (fun q : ℝ × E × E => ⟪gradBase H q, q.2.2⟫) (nonzeroSet ℝ E) :=
    h.contDiffOn_gradBase.inner ℝ (contDiff_snd.comp contDiff_snd).contDiffOn
  exact h.contDiffOn_gradFib.prodMk (((h1.smul (contDiff_snd.comp contDiff_snd).contDiffOn).sub
    h.contDiffOn_gradBase).prodMk h1.neg)

variable [FiniteDimensional ℝ E]

/-- The velocity at unit covectors is bounded if the Hamiltonian has compact support. -/
theorem exists_polarField_le {S : Set (ℝ × E)} (hS : IsCompact S)
    (hsupp : ∀ q ∈ nonzeroSet ℝ E, (q.1, q.2.1) ∉ S → H q = 0) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ q : ℝ × E × E, ‖q.2.2‖ = 1 → ‖polarField H q‖ ≤ C := by
  have hP : ProperSpace E := FiniteDimensional.proper ℝ E
  let K : Set (ℝ × E × E) := (fun p : (ℝ × E) × E => (p.1.1, p.1.2, p.2)) ''
    (S ×ˢ Metric.sphere (0 : E) 1)
  have hK : IsCompact K := (hS.prod (isCompact_sphere 0 1)).image (by fun_prop)
  have hKn : K ⊆ nonzeroSet ℝ E := by
    rintro _ ⟨p, hp, rfl⟩
    exact norm_ne_zero_iff.1 (by rw [mem_sphere_zero_iff_norm.1 hp.2]; exact one_ne_zero)
  obtain ⟨C, hC⟩ := hK.exists_bound_of_continuousOn (h.contDiffOn_polarField.continuousOn.mono hKn)
  refine ⟨max C 0, le_max_right _ _, fun q hq => ?_⟩
  by_cases hqS : (q.1, q.2.1) ∈ S
  · exact (hC q ⟨((q.1, q.2.1), q.2.2), ⟨hqS, mem_sphere_zero_iff_norm.2 hq⟩, rfl⟩).trans
      (le_max_left _ _)
  · have h1 := grad_eq_zero_of_notMem hS.isClosed hsupp (q := q)
      (norm_ne_zero_iff.1 (by rw [hq]; exact one_ne_zero)) hqS
    simp [polarField, h1]

/-- The flow of a homogeneous Hamiltonian with compact support, in the coordinates base point,
direction and logarithm of the norm of the covector. -/
theorem exists_polarFlow {S : Set (ℝ × E)} (hS : IsCompact S)
    (hsupp : ∀ q ∈ nonzeroSet ℝ E, (q.1, q.2.1) ∉ S → H q = 0) :
    ∃ Θ : ℝ → ℝ → E × E × ℝ → E × E × ℝ,
      ContDiff ℝ ∞ (fun p : ℝ × ℝ × E × E × ℝ => Θ p.1 p.2.1 p.2.2) ∧ (∀ b y, Θ 0 b y = y) ∧
      (∀ s t b y, Θ (s + t) b y = Θ s (b + t) (Θ t b y)) ∧
      (∀ t b y, ‖y.2.1‖ = 1 → ‖(Θ t b y).2.1‖ = 1) ∧
      (∀ t b y, ‖y.2.1‖ = 1 → HasDerivAt (fun s => Θ s b y)
        (polarField H (b + t, (Θ t b y).1, (Θ t b y).2.1)) t) ∧
      (∀ t b y a, Θ t b (y.1, y.2.1, y.2.2 + a) =
        ((Θ t b y).1, (Θ t b y).2.1, (Θ t b y).2.2 + a)) ∧
      ∀ t b y, (∀ s, (s, y.1) ∉ S) → Θ t b y = y := by
  obtain ⟨θ, hθ, hθ0, hθ1, hθb⟩ := exists_sphereCutoff (E := E)
  obtain ⟨C, hC, hb⟩ := h.exists_polarField_le hS hsupp
  let X : ℝ × E × E × ℝ → E × E × ℝ := fun p =>
    θ p.2.2.1 • polarField H (p.1, p.2.1, direction p.2.2.1)
  have hX : ContDiff ℝ ∞ X := by
    rw [contDiff_iff_contDiffAt]
    intro p
    rcases eq_or_ne p.2.2.1 0 with hp | hp
    · have h1 : ContinuousAt (fun p : ℝ × E × E × ℝ => p.2.2.1) p := by fun_prop
      rw [← hp] at hθ0
      refine (contDiffAt_const (c := (0 : E × E × ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [h1.eventually hθ0] with p' hp'
      simp [X, hp']
    · have h1 : ContDiffAt ℝ ∞ (fun p : ℝ × E × E × ℝ => (p.1, p.2.1, direction p.2.2.1)) p :=
        contDiffAt_fst.prodMk ((contDiffAt_fst.comp p contDiffAt_snd).prodMk
          ((contDiffAt_direction hp).comp p (contDiffAt_fst.comp p (contDiffAt_snd.comp p
            contDiffAt_snd))))
      have h2 : (p.1, p.2.1, direction p.2.2.1) ∈ nonzeroSet ℝ E :=
        norm_ne_zero_iff.1 (by rw [norm_direction hp]; exact one_ne_zero)
      exact (hθ.contDiffAt.comp p (by fun_prop)).smul
        (ContDiffAt.comp (g := polarField H) p
          (h.contDiffOn_polarField.contDiffAt (isOpen_nonzeroSet.mem_nhds h2)) h1)
  have hXb : ∀ b y, ‖X (b, y)‖ ≤ C * (1 + ‖y‖) := fun b y => by
    have h3 : C ≤ C * (1 + ‖y‖) := le_mul_of_one_le_right hC (by linarith [norm_nonneg y])
    refine le_trans ?_ h3
    rcases eq_or_ne y.2.1 0 with hp | hp
    · simp [X, hp, hθ0.self_of_nhds, hC]
    · rw [norm_smul]
      exact (mul_le_of_le_one_left (norm_nonneg _) (hθb _)).trans (hb _ (norm_direction hp))
  obtain ⟨Θ, hΘ, hΘ0, hΘd, hΘa⟩ := SeidelSmith.Transport.exists_drivenFlow (1 : ℝ) hX
    (c := fun _ => C) continuous_const hXb
  simp only [smul_eq_mul, mul_one] at hΘd hΘa
  have huniq : ∀ (b : ℝ) (f g : ℝ → E × E × ℝ), (∀ t, HasDerivAt f (X (b + t, f t)) t) →
      (∀ t, HasDerivAt g (X (b + t, g t)) t) → f 0 = g 0 → f = g := by
    intro b f g hf hg h0
    have hV : ContDiff ℝ 1 fun p : ℝ × E × E × ℝ => ((1 : ℝ), X p) :=
      (contDiff_const.prodMk hX).of_le (by simp)
    have h1 : ∀ f : ℝ → E × E × ℝ, (∀ t, HasDerivAt f (X (b + t, f t)) t) → ∀ t,
        HasDerivAt (fun t => (b + t, f t)) ((1 : ℝ), X (b + t, f t)) t := fun f hf t =>
      ((hasDerivAt_id t).const_add b).prodMk (hf t)
    have h2 := FlowOrbit.eq_of_hasDerivAt hV (h1 f hf) (h1 g hg) (c := 0) (by simp [h0])
    exact funext fun t => congrArg Prod.snd (congrFun h2 t)
  have hnorm : ∀ t b y, ‖y.2.1‖ = 1 → ‖(Θ t b y).2.1‖ = 1 := by
    intro t b y hy
    have h1 : ∀ s, HasDerivAt (fun s => ‖(Θ s b y).2.1‖ ^ 2) 0 s := fun s => by
      have h2 : HasDerivAt (fun s => (Θ s b y).2.1) (X (b + s, Θ s b y)).2.1 s :=
        (hΘd s b y).snd.fst
      refine h2.norm_sq.congr_deriv ?_
      simp only [X, polarField, Prod.smul_snd, Prod.smul_fst, real_inner_smul_right,
        inner_sub_component, mul_zero]
    have h2 := is_const_of_deriv_eq_zero (fun s => (h1 s).differentiableAt)
      (fun s => (h1 s).deriv) t 0
    rw [hΘ0, hy] at h2
    exact (sq_eq_sq₀ (norm_nonneg _) zero_le_one).1 h2
  refine ⟨Θ, hΘ, hΘ0, hΘa, hnorm, fun t b y hy => ?_, fun t b y a => ?_, fun t b y hy => ?_⟩
  · refine (hΘd t b y).congr_deriv ?_
    have h1 := hnorm t b y hy
    simp [X, hθ1 _ h1, direction, h1]
  · refine congrFun (huniq b (fun t => Θ t b (y.1, y.2.1, y.2.2 + a))
      (fun t => ((Θ t b y).1, (Θ t b y).2.1, (Θ t b y).2.2 + a)) (fun t => hΘd t b _)
      (fun t => ?_) (by simp [hΘ0])) t
    exact (hΘd t b y).fst.prodMk ((hΘd t b y).snd.fst.prodMk ((hΘd t b y).snd.snd.add_const a))
  · refine congrFun (huniq b (fun t => Θ t b y) (fun _ => y) (fun t => hΘd t b y)
      (fun t => ?_) (hΘ0 b y)) t
    refine (hasDerivAt_const t y).congr_deriv ?_
    rcases eq_or_ne y.2.1 0 with hp | hp
    · simp [X, hp, hθ0.self_of_nhds]
    · have h1 := grad_eq_zero_of_notMem hS.isClosed hsupp (q := (b + t, y.1, direction y.2.1))
        (norm_ne_zero_iff.1 (by rw [norm_direction hp]; exact one_ne_zero)) (hy _)
      simp [X, polarField, h1, Prod.ext_iff]

end IsHomogeneousHamiltonian

/-- The pairing of the covector part of a family with the base part of its derivative in a fixed
direction, differentiated. -/
theorem hasFDerivAt_inner_fderiv {F : ℝ × E × E → E × E} {q : ℝ × E × E} (hF : ContDiffAt ℝ ∞ F q)
    (u : ℝ × E × E) :
    ∃ K : ℝ × E × E →L[ℝ] ℝ, HasFDerivAt (fun w => ⟪(F w).2, (fderiv ℝ F w u).1⟫) K q ∧
      ∀ a, K a = ⟪(F q).2, (fderiv ℝ (fderiv ℝ F) q a u).1⟫ +
        ⟪(fderiv ℝ F q a).2, (fderiv ℝ F q u).1⟫ := by
  have h1 : HasFDerivAt F (fderiv ℝ F q) q := (hF.differentiableAt (by simp)).hasFDerivAt
  have h2 : HasFDerivAt (fderiv ℝ F) (fderiv ℝ (fderiv ℝ F) q) q :=
    ((hF.fderiv_right (m := 1) (WithTop.coe_le_coe.2 le_top)).differentiableAt
      one_ne_zero).hasFDerivAt
  exact ⟨_, h1.snd.inner ℝ (h2.clm_apply (hasFDerivAt_const u q)).fst, fun a => by simp⟩

/-- The solutions of Hamilton's equations of a homogeneous Hamiltonian preserve the form
`ξ dx`. -/
theorem IsHomogeneousHamiltonian.inner_fderiv [CompleteSpace E] {H : ℝ × E × E → ℝ}
    (h : IsHomogeneousHamiltonian H) {F : ℝ × E × E → E × E}
    (hF : ContDiffOn ℝ ∞ F (nonzeroSet ℝ E)) (hne : ∀ q ∈ nonzeroSet ℝ E, (F q).2 ≠ 0)
    (h0 : ∀ v : E × E, v.2 ≠ 0 → F (0, v) = v)
    (hd : ∀ q ∈ nonzeroSet ℝ E, HasDerivAt (fun t => F (t, q.2))
      (gradFib H (q.1, F q), -gradBase H (q.1, F q)) q.1) {q : ℝ × E × E}
    (hq : q ∈ nonzeroSet ℝ E) (v : E × E) :
    ⟪(F q).2, (fderiv ℝ F q (0, v)).1⟫ = ⟪q.2.2, v.1⟫ := by
  have hFa : ∀ q ∈ nonzeroSet ℝ E, ContDiffAt ℝ ∞ F q := fun q hq =>
    hF.contDiffAt (isOpen_nonzeroSet.mem_nhds hq)
  have hFd : ∀ q ∈ nonzeroSet ℝ E, HasFDerivAt F (fderiv ℝ F q) q := fun q hq =>
    ((hFa q hq).differentiableAt (by simp)).hasFDerivAt
  have hFt : ∀ q ∈ nonzeroSet ℝ E,
      fderiv ℝ F q (1, 0) = (gradFib H (q.1, F q), -gradBase H (q.1, F q)) := fun q hq => by
    have h1 : HasDerivAt (fun t => (t, q.2)) ((1 : ℝ), (0 : E × E)) q.1 :=
      (hasDerivAt_id q.1).prodMk (hasDerivAt_const q.1 q.2)
    exact ((hFd q hq).comp_hasDerivAt q.1 h1).unique (hd q hq)
  -- the derivative in time vanishes
  have key : ∀ t, HasDerivAt (fun t => ⟪(F (t, q.2)).2, (fderiv ℝ F (t, q.2) (0, v)).1⟫) 0 t := by
    intro t
    have hp : (t, q.2) ∈ nonzeroSet ℝ E := hq
    obtain ⟨K, hK, hKa⟩ := hasFDerivAt_inner_fderiv (hFa _ hp) (0, v)
    obtain ⟨L, hL, hLa⟩ := hasFDerivAt_inner_fderiv (hFa _ hp) (1, 0)
    have h1 : HasDerivAt (fun t => (t, q.2)) ((1 : ℝ), (0 : E × E)) t :=
      (hasDerivAt_id t).prodMk (hasDerivAt_const t q.2)
    refine (hK.comp_hasDerivAt t h1).congr_deriv ?_
    have h2 : HasFDerivAt (fun w : ℝ × E × E => H (w.1, F w))
        ((fderiv ℝ H (t, F (t, q.2))).comp
          ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod (fderiv ℝ F (t, q.2)))) (t, q.2) :=
      HasFDerivAt.comp (g := H) (t, q.2)
        ((h.contDiffAt (q := (t, F (t, q.2))) (hne _ hp)).differentiableAt (by simp)).hasFDerivAt
        (hasFDerivAt_fst.prodMk (hFd _ hp))
    have h3 := hL.unique (h2.congr_of_eventuallyEq (eventually_of_mem
      (isOpen_nonzeroSet.mem_nhds hp) fun w hw => by
        dsimp only
        rw [hFt w hw, real_inner_comm]
        exact h.inner_gradFib_covector (q := (w.1, F w)) (hne w hw)))
    have h4 := DFunLike.congr_fun h3 (0, v)
    have h5 := (hFa _ hp).isSymmSndFDerivAt (by
      rw [minSmoothness_of_isRCLikeNormedField]
      exact WithTop.coe_le_coe.2 le_top) (1, 0) (0, v)
    rw [hLa, hFt _ hp] at h4
    rw [hKa, h5, hFt _ hp]
    simp only [ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
      ContinuousLinearMap.coe_fst'] at h4
    have h6 := fderiv_eq_timeDeriv_add H (t, F (t, q.2)) 0 (fderiv ℝ F (t, q.2) (0, v)).1
      (fderiv ℝ F (t, q.2) (0, v)).2
    rw [map_zero, zero_add] at h6
    rw [h6, real_inner_comm (gradFib H _)] at h4
    simp only [inner_neg_left]
    linarith
  have h1 := is_const_of_deriv_eq_zero (fun s => (key s).differentiableAt)
    (fun s => (key s).deriv) q.1 0
  have hp : ((0 : ℝ), q.2) ∈ nonzeroSet ℝ E := hq
  have h2 : fderiv ℝ F (0, q.2) (0, v) = v := by
    have h3 : HasFDerivAt (fun w => F (0, w)) ((fderiv ℝ F (0, q.2)).comp (.inr ℝ ℝ (E × E))) q.2 :=
      (hFd _ hp).comp q.2 (hasFDerivAt_prodMk_right 0 q.2)
    have h4 : {w : E × E | w.2 ≠ 0} ∈ 𝓝 q.2 :=
      (isOpen_ne_fun continuous_snd continuous_const).mem_nhds hq
    exact DFunLike.congr_fun (h3.unique ((hasFDerivAt_id q.2).congr_of_eventuallyEq
      (eventually_of_mem h4 fun w hw => h0 w hw))) v
  rw [h2, h0 _ hq] at h1
  exact h1

/-- Base point, direction and logarithm of the norm of a covector. -/
def toPolar (v : E × E) : E × E × ℝ := (v.1, direction v.2, Real.log ‖v.2‖)

/-- The covector with given base point, direction and logarithm of the norm. -/
def ofPolar (y : E × E × ℝ) : E × E := (y.1, Real.exp y.2.2 • y.2.1)

/-- A non-zero covector is determined by its base point, direction and norm. -/
theorem ofPolar_toPolar {v : E × E} (hv : v.2 ≠ 0) : ofPolar (toPolar v) = v := by
  simp [ofPolar, toPolar, Real.exp_log (norm_pos_iff.2 hv), norm_smul_direction]

/-- The direction and norm of a covector that is given by them. -/
theorem toPolar_ofPolar {y : E × E × ℝ} (hy : ‖y.2.1‖ = 1) : toPolar (ofPolar y) = y := by
  simp [ofPolar, toPolar, norm_smul, hy, direction]

/-- Base point, direction and norm depend smoothly on a non-zero covector. -/
theorem contDiffAt_toPolar {v : E × E} (hv : v.2 ≠ 0) : ContDiffAt ℝ ∞ (toPolar (E := E)) v :=
  contDiffAt_fst.prodMk (((contDiffAt_direction hv).comp v contDiffAt_snd).prodMk
    (((contDiffAt_norm ℝ hv).log (norm_ne_zero_iff.2 hv)).comp v contDiffAt_snd))

/-- A covector depends smoothly on its base point, direction and norm. -/
theorem contDiff_ofPolar : ContDiff ℝ ∞ (ofPolar (E := E)) :=
  contDiff_fst.prodMk ((Real.contDiff_exp.comp (contDiff_snd.comp contDiff_snd)).smul
    (contDiff_fst.comp contDiff_snd))

/-- **The flow of a homogeneous Hamiltonian.**  A function of time and non-zero covector that is
positively homogeneous and supported over a compact set of times and points has a flow for all
times.  The flow and its inverse are homogeneous families, and the flow fixes the covectors at the
points that are never in the support. -/
theorem exists_hamiltonianFlow [FiniteDimensional ℝ E] {H : ℝ × E × E → ℝ}
    (hH : ContDiffOn ℝ ∞ H (nonzeroSet ℝ E))
    (hhom : ∀ q ∈ nonzeroSet ℝ E, ∀ c : ℝ, 0 < c → H (q.1, q.2.1, c • q.2.2) = c * H q)
    {S : Set (ℝ × E)} (hS : IsCompact S)
    (hsupp : ∀ q ∈ nonzeroSet ℝ E, (q.1, q.2.1) ∉ S → H q = 0) :
    ∃ F G : ℝ × E × E → E × E,
      IsHomogeneousFamilyOn F (nonzeroSet ℝ E) ∧ IsHomogeneousFamilyOn G (nonzeroSet ℝ E) ∧
      (∀ q ∈ nonzeroSet ℝ E, G (q.1, F q) = q.2 ∧ F (q.1, G q) = q.2) ∧
      (∀ v : E × E, v.2 ≠ 0 → F (0, v) = v) ∧
      (∀ q ∈ nonzeroSet ℝ E, HasDerivAt (fun t => F (t, q.2))
        (gradFib H (q.1, F q), -gradBase H (q.1, F q)) q.1) ∧
      ∀ q ∈ nonzeroSet ℝ E, (∀ t, (t, q.2.1) ∉ S) → F q = q.2 := by
  have h : IsHomogeneousHamiltonian H := ⟨hH, hhom⟩
  obtain ⟨Θ, hΘ, hΘ0, hΘa, hΘn, hΘd, hΘs, hΘc⟩ := h.exists_polarFlow hS hsupp
  have hu : ∀ v : E × E, v.2 ≠ 0 → ‖(toPolar v).2.1‖ = 1 := fun v hv => norm_direction hv
  have hpt : ∀ {q : ℝ × E × E}, q ∈ nonzeroSet ℝ E →
      ContDiffAt ℝ ∞ (fun q : ℝ × E × E => toPolar q.2) q := fun {q} hq =>
    (contDiffAt_toPolar hq).comp q contDiffAt_snd
  -- general properties of the evolution from a time to another
  have hne : ∀ s b v, v.2 ≠ 0 → (ofPolar (Θ s b (toPolar v))).2 ≠ 0 := fun s b v hv =>
    smul_ne_zero (Real.exp_pos _).ne' (norm_ne_zero_iff.1 (by
      rw [hΘn s b _ (hu v hv)]; exact one_ne_zero))
  have hsm : ∀ s b v, v.2 ≠ 0 → ∀ c : ℝ, 0 < c → ofPolar (Θ s b (toPolar (v.1, c • v.2))) =
      ((ofPolar (Θ s b (toPolar v))).1, c • (ofPolar (Θ s b (toPolar v))).2) := by
    intro s b v hv c hc
    have h1 : toPolar (v.1, c • v.2) =
        ((toPolar v).1, (toPolar v).2.1, (toPolar v).2.2 + Real.log c) := by
      simp [toPolar, direction_smul hc, norm_smul, abs_of_pos hc,
        Real.log_mul hc.ne' (norm_ne_zero_iff.2 hv), add_comm]
    rw [h1, hΘs]
    simp [ofPolar, Real.exp_add, Real.exp_log hc, smul_smul, mul_comm]
  let F : ℝ × E × E → E × E := fun q => ofPolar (Θ q.1 0 (toPolar q.2))
  let G : ℝ × E × E → E × E := fun q => ofPolar (Θ (-q.1) q.1 (toPolar q.2))
  have hFs : ContDiffOn ℝ ∞ F (nonzeroSet ℝ E) := fun q hq =>
    (contDiff_ofPolar.contDiffAt.comp q (hΘ.contDiffAt.comp q
      (contDiffAt_fst.prodMk (contDiffAt_const.prodMk (hpt hq))))).contDiffWithinAt
  have hGs : ContDiffOn ℝ ∞ G (nonzeroSet ℝ E) := fun q hq =>
    (contDiff_ofPolar.contDiffAt.comp q (hΘ.contDiffAt.comp q
      (contDiffAt_fst.neg.prodMk (contDiffAt_fst.prodMk (hpt hq))))).contDiffWithinAt
  have hF0 : ∀ v : E × E, v.2 ≠ 0 → F (0, v) = v := fun v hv => by
    simp [F, hΘ0, ofPolar_toPolar hv]
  have hGF : ∀ q ∈ nonzeroSet ℝ E, G (q.1, F q) = q.2 := fun q hq => by
    have h1 := hΘa (-q.1) q.1 0 (toPolar q.2)
    rw [neg_add_cancel, hΘ0, zero_add] at h1
    simp only [F, G, toPolar_ofPolar (hΘn q.1 0 _ (hu q.2 hq)), ← h1, ofPolar_toPolar hq]
  have hFG : ∀ q ∈ nonzeroSet ℝ E, F (q.1, G q) = q.2 := fun q hq => by
    have h1 := hΘa q.1 (-q.1) q.1 (toPolar q.2)
    rw [add_neg_cancel, hΘ0] at h1
    simp only [F, G, toPolar_ofPolar (hΘn (-q.1) q.1 _ (hu q.2 hq)), ← h1, ofPolar_toPolar hq]
  have hFd : ∀ q ∈ nonzeroSet ℝ E, HasDerivAt (fun t => F (t, q.2))
      (gradFib H (q.1, F q), -gradBase H (q.1, F q)) q.1 := by
    intro q hq
    have h1 := hΘd q.1 0 (toPolar q.2) (hu q.2 hq)
    rw [zero_add] at h1
    have h2 := hΘn q.1 0 _ (hu q.2 hq)
    set y := Θ q.1 0 (toPolar q.2) with hy
    have h3 : (q.1, y.1, y.2.1) ∈ nonzeroSet ℝ E :=
      norm_ne_zero_iff.1 (by rw [h2]; exact one_ne_zero)
    have h4 := h.gradFib_smul h3 (Real.exp_pos y.2.2)
    have h5 := h.gradBase_smul h3 (Real.exp_pos y.2.2)
    have h6 : HasDerivAt (fun t => (Θ t 0 (toPolar q.2)).2.2)
      (-⟪gradBase H (q.1, y.1, y.2.1), y.2.1⟫) q.1 := h1.snd.snd
    have h7 : HasDerivAt (fun t => (Θ t 0 (toPolar q.2)).2.1)
      (⟪gradBase H (q.1, y.1, y.2.1), y.2.1⟫ • y.2.1 - gradBase H (q.1, y.1, y.2.1)) q.1 :=
      h1.snd.fst
    have h8 : HasDerivAt (fun t => (Θ t 0 (toPolar q.2)).1) (gradFib H (q.1, y.1, y.2.1)) q.1 :=
      h1.fst
    refine (h8.prodMk (h6.exp.smul h7)).congr_deriv (Prod.ext h4.symm ?_)
    refine Eq.trans ?_ (congrArg Neg.neg h5).symm
    rw [← hy]
    module
  have hFl := fun {q} hq v => h.inner_fderiv hFs (fun q hq => hne _ _ _ hq) hF0 hFd (q := q) hq v
  have hFf : IsHomogeneousFamilyOn F (nonzeroSet ℝ E) :=
    { isOpen := isOpen_nonzeroSet
      subset := subset_rfl
      conic := fun q hq c hc => smul_ne_zero hc.ne' hq
      smooth := hFs
      ne_zero := fun q hq => hne _ _ _ hq
      map_smul := fun q hq c hc => hsm _ _ _ hq c hc
      inner_fderiv := fun q hq v => hFl hq v }
  refine ⟨F, G, hFf, ?_, fun q hq => ⟨hGF q hq, hFG q hq⟩, hF0, hFd, fun q hq hS' => ?_⟩
  · refine
    { isOpen := isOpen_nonzeroSet
      subset := subset_rfl
      conic := fun q hq c hc => smul_ne_zero hc.ne' hq
      smooth := hGs
      ne_zero := fun q hq => hne _ _ _ hq
      map_smul := fun q hq c hc => hsm _ _ _ hq c hc
      inner_fderiv := fun q hq v => ?_ }
    have hq' : (q.1, G q) ∈ nonzeroSet ℝ E := hne _ _ _ hq
    have h1 : HasFDerivAt G (fderiv ℝ G q) q :=
      ((hGs.contDiffAt (isOpen_nonzeroSet.mem_nhds hq)).differentiableAt (by simp)).hasFDerivAt
    have h2 : HasFDerivAt (fun w => F (w.1, G w)) ((fderiv ℝ F (q.1, G q)).comp
        ((ContinuousLinearMap.fst ℝ ℝ (E × E)).prod (fderiv ℝ G q))) q :=
      HasFDerivAt.comp (g := F) q (hFf.differentiableAt hq').hasFDerivAt
        (hasFDerivAt_fst.prodMk h1)
    have h3 := DFunLike.congr_fun (h2.unique (hasFDerivAt_snd.congr_of_eventuallyEq
      (eventually_of_mem (isOpen_nonzeroSet.mem_nhds hq) fun w hw => hFG w hw))) (0, v)
    have h4 : fderiv ℝ F (q.1, G q) (0, fderiv ℝ G q (0, v)) = v := h3
    have h5 := hFl hq' (fderiv ℝ G q (0, v))
    rw [h4, hFG q hq] at h5
    exact h5.symm
  · change ofPolar (Θ q.1 0 (toPolar q.2)) = q.2
    rw [hΘc _ _ _ hS', ofPolar_toPolar hq]

end MicrolocalSheaf
