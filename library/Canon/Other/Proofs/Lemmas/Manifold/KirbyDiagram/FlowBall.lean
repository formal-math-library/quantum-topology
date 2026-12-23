import Canon.Other.Proofs.Lemmas.Manifold.InjectiveLocalDiffeomorph
import Canon.Other.Proofs.Lemmas.Manifold.KirbyDiagram.FlowBox
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.Rokhlin.TraceModel

/-!
# Balls of a flow

A ball of a flow is an embedded open part `B` of the unit ball of four-space, a cone over the
complement of a closed set `Z` of directions near the sphere, in which the radial lines there are
orbits with time the logarithm of the radius, the sphere being a section of the flow. Tubes in the
section about the feet of boxes give weights on the sphere, and the ball stretched along the orbits
by `handleTime` ends where the handles of the boxes begin.

## Main definitions

* `Canon.FlowHandle.IsFlowBall`, `IsFlowTubes`, `footWeight`, `stretchedBall`.

## Main results

* `Canon.FlowHandle.IsFlowBall.isLocalDiffeomorphAt_stretchedBall`, `injOn_stretchedBall`,
  `preservesOrientationAt_stretchedBall`.
-/

noncomputable section

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

namespace Canon.FlowHandle

open SpinBall RokhlinTrace

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M]

/-- The orbits through a section indexed by the sphere. -/
def orbitMap (φ : ℝ → M → M) (κ : SphereThree → M) (q : ℝ × SphereThree) : M := φ q.1 (κ q.2)

/-- The ball with its collar run along the orbits as far as the weights `e` allow. -/
def stretchedBall (φ : ℝ → M → M) (κ : SphereThree → M) (Ψ : EuclideanSpace ℝ (Fin 4) → M)
    (e : SphereThree → ℝ) (x : EuclideanSpace ℝ (Fin 4)) : M :=
  if (√2)⁻¹ < ‖x‖ then
    φ (handleTime (e (Ball.direction x)) (-Real.log ‖x‖)) (κ (Ball.direction x))
  else Ψ x

/-- An open part `B` of the unit ball, embedded by `Ψ`, which near the sphere is the cone over the
complement of `Z` and consists there of orbits through the section `κ`, taken before time zero. -/
structure IsFlowBall (φ : ℝ → M → M) (Z : Set SphereThree) (B : Set (EuclideanSpace ℝ (Fin 4)))
    (Ψ : EuclideanSpace ℝ (Fin 4) → M) (κ : SphereThree → M) : Prop where
  isClosed : IsClosed Z
  isOpen : IsOpen B
  subset_ball : B ⊆ ball 0 1
  smul_mem_iff : ∀ (p : SphereThree) (r : ℝ), r ∈ Ioo (√2)⁻¹ 1 →
    (r • (p : EuclideanSpace ℝ (Fin 4)) ∈ B ↔ p ∉ Z)
  isLocalDiffeomorphAt : ∀ x ∈ B, IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Ψ x
  injOn : InjOn Ψ B
  collar : ∀ p ∉ Z, ∀ r ∈ Ioo (√2)⁻¹ 1,
    Ψ (r • (p : EuclideanSpace ℝ (Fin 4))) = φ (Real.log r) (κ p)
  isLocalDiffeomorphAt_orbit : ∀ p ∉ Z, ∀ t : ℝ,
    IsLocalDiffeomorphAt (𝓘(ℝ, ℝ).prod (𝓡 3)) (𝓡 4) ∞ (orbitMap φ κ) (t, p)
  injOn_orbit : InjOn (orbitMap φ κ) (univ ×ˢ Zᶜ)
  orbit_neg : ∀ x ∈ B, ∀ p ∉ Z, ∀ t, Ψ x = φ t (κ p) → t < 0

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup F] [InnerProductSpace ℝ F] {J : Type*}

/-- Disjoint boxes whose sides `‖x‖ = 1` lie in the section, at the points `foot`, and whose
cocores stay off the orbits of the ball and of the section. -/
structure IsFlowTubes (φ : ℝ → M → M) (Z : Set SphereThree) (B : Set (EuclideanSpace ℝ (Fin 4)))
    (Ψ : EuclideanSpace ℝ (Fin 4) → M) (κ : SphereThree → M) (c : J → E × F → M)
    (foot : J → E × F → SphereThree) : Prop where
  isFlowBox : ∀ j, IsFlowBox φ (c j)
  disjoint : Pairwise fun i j => Disjoint (c i '' boxDomain) (c j '' boxDomain)
  foot_notMem : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → foot j (u, w) ∉ Z
  section_foot : ∀ j u w, ‖u‖ = 1 → ‖w‖ < 2 → κ (foot j (u, w)) = c j (u, w)
  cocore : ∀ j y, ‖y‖ < 2 → ∀ t, φ t (c j (0, y)) ∉ Ψ '' B ∪ κ '' Zᶜ

/-- The weight of a point of the section for one box: that of the cocore point on its orbit. -/
def footWeight (c : E × F → M) (κ : SphereThree → M) (p : SphereThree) : ℝ :=
  (c '' boxDomain).indicator
    (fun x => expNegInvGlue (1 - ‖(invFunOn c boxDomain x).2‖ ^ 2)) (κ p)

/-- The weight of a point of the section. -/
def totalWeight [Fintype J] (c : J → E × F → M) (κ : SphereThree → M) (p : SphereThree) : ℝ :=
  ∑ j, footWeight (c j) κ p

variable [IsManifold (𝓡 4) ∞ M] {V : M → EuclideanSpace ℝ (Fin 4)} {φ : ℝ → M → M}
  {Z : Set SphereThree} {B : Set (EuclideanSpace ℝ (Fin 4))}
  {Ψ : EuclideanSpace ℝ (Fin 4) → M} {κ : SphereThree → M} {c : J → E × F → M}
  {foot : J → E × F → SphereThree} {e : SphereThree → ℝ}

theorem inv_sqrt_two_pos : (0 : ℝ) < (√2)⁻¹ := by positivity

theorem inv_sqrt_two_lt_exp : (√2)⁻¹ < Real.exp (-(1 / 4)) := by
  rw [inv_lt_iff_one_lt_mul₀ (by positivity), Real.exp_neg, ← div_eq_inv_mul,
    one_lt_div (Real.exp_pos _)]
  refine Real.lt_sqrt_of_sq_lt ?_
  rw [← Real.exp_nat_mul]
  have h1 := Real.add_one_lt_exp (x := -(1 / 2 : ℝ)) (by norm_num)
  have h2 : Real.exp (((2 : ℕ) : ℝ) * (1 / 4)) * Real.exp (-(1 / 2)) = 1 := by
    rw [← Real.exp_add]; norm_num
  nlinarith [Real.exp_pos (((2 : ℕ) : ℝ) * (1 / 4))]

omit [IsManifold (𝓡 4) ∞ M] in
theorem IsFlowBall.direction_notMem (h : IsFlowBall φ Z B Ψ κ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ B) (hn : (√2)⁻¹ < ‖x‖) : Ball.direction x ∉ Z := by
  have h0 : x ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hn)
  refine (h.smul_mem_iff _ ‖x‖ ⟨hn, mem_ball_zero_iff.1 (h.subset_ball hx)⟩).1 ?_
  rwa [Ball.coe_direction h0, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]

omit [IsManifold (𝓡 4) ∞ M] in
/-- Near the sphere the ball consists of orbit points. -/
theorem IsFlowBall.eq_orbit (h : IsFlowBall φ Z B Ψ κ) {x : EuclideanSpace ℝ (Fin 4)}
    (hx : x ∈ B) (hn : (√2)⁻¹ < ‖x‖) :
    Ψ x = φ (Real.log ‖x‖) (κ (Ball.direction x)) := by
  have h0 : x ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hn)
  have := h.collar _ (h.direction_notMem hx hn) ‖x‖ ⟨hn, mem_ball_zero_iff.1 (h.subset_ball hx)⟩
  rwa [Ball.coe_direction h0, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)] at this

omit [IsManifold (𝓡 4) ∞ M] in
theorem IsFlowBall.contMDiffAt_section (h : IsFlowBall φ Z B Ψ κ) (hφ : ∀ x, φ 0 x = x)
    {p : SphereThree} (hp : p ∉ Z) : ContMDiffAt (𝓡 3) (𝓡 4) ∞ κ p := by
  have h2 := (h.isLocalDiffeomorphAt_orbit p hp 0).contMDiffAt.comp p
    ((contMDiffAt_const (c := (0 : ℝ))).prodMk contMDiffAt_id)
  exact h2.congr_of_eventuallyEq (.of_forall fun q => (hφ (κ q)).symm)

omit [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] [IsManifold (𝓡 4) ∞ M] in
/-- The stretched ball on a radial line near the sphere. -/
theorem stretchedBall_smul {r : ℝ} (hr : (√2)⁻¹ < r) (p : SphereThree) :
    stretchedBall φ κ Ψ e (r • (p : EuclideanSpace ℝ (Fin 4))) =
      φ (handleTime (e p) (-Real.log r)) (κ p) := by
  have hr0 := inv_sqrt_two_pos.trans hr
  have hn : ‖r • (p : EuclideanSpace ℝ (Fin 4))‖ = r := by
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr0.le]
  have hd : Ball.direction (r • (p : EuclideanSpace ℝ (Fin 4))) = p := by
    refine Subtype.ext ?_
    rw [Ball.coe_direction (smul_ne_zero hr0.ne' (ne_zero_of_mem_unit_sphere p)), hn,
      inv_smul_smul₀ hr0.ne']
  rw [stretchedBall, hn, hd, if_pos hr]

/-- Every time after the ball and before the exit is reached in the collar. -/
theorem exists_depth_eq {e t : ℝ} (he : 0 ≤ e) (he1 : e ≤ 1) (ht : -(1 / 4) < t)
    (hexit : ¬(0 < e ∧ -Real.log e ≤ t)) : ∃ s, 0 < s ∧ s ≤ 1 / 4 ∧ handleTime e s = t := by
  have hend : handleTime e (1 / 4) ≤ t := by
    rw [handleTime_of_ge le_rfl]; exact ht.le
  rcases eq_or_lt_of_le he with rfl | hpos
  · have hc : Tendsto blend (𝓝 0) (𝓝 0) :=
      contDiff_blend.continuous.tendsto' 0 0 (blend_of_nonpos le_rfl)
    obtain ⟨s, hs0, hs4, hs⟩ : ∃ s, 0 < s ∧ s < 1 / 4 ∧ blend s < Real.exp (-t - 1) := by
      have h1 : ∀ᶠ s in 𝓝[>] (0 : ℝ), blend s < Real.exp (-t - 1) :=
        nhdsWithin_le_nhds (hc.eventually (eventually_lt_nhds (Real.exp_pos _)))
      have h2 : ∀ᶠ s in 𝓝[>] (0 : ℝ), s ∈ Ioo (0 : ℝ) (1 / 4) := Ioo_mem_nhdsGT (by norm_num)
      obtain ⟨s, hs, hs'⟩ := (h2.and h1).exists
      exact ⟨s, hs.1, hs.2, hs'⟩
    have hbig : t ≤ handleTime 0 s := by
      have := Real.log_lt_log (blend_pos hs0) hs
      rw [Real.log_exp] at this
      simp only [handleTime, mul_zero, zero_add]
      linarith
    obtain ⟨s', hs', e'⟩ := intermediate_value_Icc' hs4.le (fun x hx =>
      (hasDerivAt_handleTime le_rfl (.inr (hs0.trans_le hx.1))).continuousAt.continuousWithinAt)
      ⟨hend, hbig⟩
    exact ⟨s', hs0.trans_le hs'.1, hs'.2, e'⟩
  · have hlt : t < handleTime e 0 := by
      rw [handleTime_of_nonpos le_rfl, neg_zero, zero_sub]
      exact not_le.1 fun hle => hexit ⟨hpos, hle⟩
    obtain ⟨s', hs', e'⟩ := intermediate_value_Icc' (by norm_num : (0 : ℝ) ≤ 1 / 4) (fun x _ =>
      (hasDerivAt_handleTime he (.inl hpos)).continuousAt.continuousWithinAt) ⟨hend, hlt.le⟩
    refine ⟨s', hs'.1.lt_of_ne fun h0 => ?_, hs'.2, e'⟩
    rw [← h0] at e'
    exact hlt.ne' e'

omit [IsManifold (𝓡 4) ∞ M] in
/-- Radial lines mapped to orbits, with a time increasing at nonzero speed along each, give a
local diffeomorphism. -/
theorem IsFlowBall.isLocalDiffeomorphAt_radial (h : IsFlowBall φ Z B Ψ κ)
    {T : EuclideanSpace ℝ (Fin 4) → ℝ} {x : EuclideanSpace ℝ (Fin 4)}
    {U : Set (EuclideanSpace ℝ (Fin 4))} (hU : IsOpen U) (hxU : x ∈ U) (hU0 : (0 : _) ∉ U)
    (hq : Ball.direction x ∉ Z) (hT : ContDiffOn ℝ ∞ T U) {D : ℝ}
    (hD : HasDerivAt (fun s : ℝ => T (s • x)) D 1) (hD0 : D ≠ 0) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (fun y => φ (T y) (κ (Ball.direction y))) x := by
  have hne : ∀ y ∈ U, y ≠ 0 := fun y hy h0 => hU0 (h0 ▸ hy)
  have h0 := hne x hxU
  set Λ : EuclideanSpace ℝ (Fin 4) → EuclideanSpace ℝ (Fin 4) := fun y =>
    Real.exp (T y) • ‖y‖⁻¹ • y with hΛ
  have hTd : ∀ y ∈ U, ContDiffAt ℝ ∞ T y := fun y hy => hT.contDiffAt (hU.mem_nhds hy)
  have hΛs : ∀ y ∈ U, ContDiffAt ℝ ∞ Λ y := fun y hy =>
    (hTd y hy).exp.smul (((contDiffAt_norm ℝ (hne y hy)).inv
      (norm_ne_zero_iff.2 (hne y hy))).smul contDiffAt_id)
  have hΛd : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ Λ x := by
    refine isLocalDiffeomorphAt_of_bijective_mfderiv hU
      (fun y hy => (hΛs y hy).contMDiffAt.contMDiffWithinAt) hxU ?_
    rw [mfderiv_eq_fderiv]
    have hinj : Injective (fderiv ℝ Λ x) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      have hγ : HasDerivAt (fun s : ℝ => x + s • v) v 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).smul_const v).const_add x
      set μ := fun s : ℝ => Real.exp (T (x + s • v)) * ‖x + s • v‖⁻¹ with hμ
      have hμd : DifferentiableAt ℝ μ 0 := by
        have := (((hTd x hxU).differentiableAt (by simp)).exp.mul
          (((contDiffAt_norm ℝ (n := 1) h0).differentiableAt one_ne_zero).inv
            (norm_ne_zero_iff.2 h0)))
        have hx0 : x + (0 : ℝ) • v = x := by simp
        exact DifferentiableAt.comp (f := fun s : ℝ => x + s • v) (0 : ℝ) (hx0.symm ▸ this)
          hγ.differentiableAt
      have h1 : HasDerivAt (fun s : ℝ => Λ (x + s • v)) 0 0 := by
        have := HasFDerivAt.comp_hasDerivAt_of_eq 0
          ((hΛs x hxU).differentiableAt (by simp)).hasFDerivAt hγ (by simp)
        rwa [hv] at this
      have h2 : HasDerivAt (fun s : ℝ => Λ (x + s • v)) (μ 0 • v + deriv μ 0 • x) 0 := by
        have := hμd.hasDerivAt.smul hγ
        simp only [zero_smul, add_zero] at this
        refine this.congr_of_eventuallyEq (.of_forall fun s => ?_)
        simp [hΛ, hμ, smul_smul]
      have hμ0 : μ 0 ≠ 0 := by simp [hμ, h0]
      obtain ⟨a, rfl⟩ : ∃ a : ℝ, v = a • x := ⟨-(deriv μ 0) / μ 0, by
        rw [neg_div, neg_smul, eq_neg_iff_add_eq_zero, div_eq_inv_mul, ← smul_smul]
        refine smul_right_injective _ hμ0 ?_
        simp only [smul_add, smul_inv_smul₀ hμ0, smul_zero]
        exact (h1.unique h2).symm⟩
      -- along the radial line only the time varies
      have hline : ∀ᶠ s : ℝ in 𝓝 0,
          Λ (x + s • a • x) = Real.exp (T ((1 + s * a) • x)) • ‖x‖⁻¹ • x := by
        have hc : Tendsto (fun s : ℝ => 1 + s * a) (𝓝 0) (𝓝 1) :=
          Continuous.tendsto' (by fun_prop) 0 1 (by simp)
        filter_upwards [hc.eventually (eventually_gt_nhds one_pos)] with s hs
        have hxs : x + s • a • x = (1 + s * a) • x := by module
        simp only [hΛ]
        rw [hxs, norm_smul, Real.norm_of_nonneg hs.le, smul_smul (_ : ℝ)⁻¹, mul_inv,
          mul_right_comm, inv_mul_cancel₀ hs.ne', one_mul]
      have h4 : HasDerivAt (fun s : ℝ => 1 + s * a) a 0 := by
        simpa using ((hasDerivAt_id (0 : ℝ)).mul_const a).const_add 1
      have h5 := ((hD.comp_of_eq 0 h4 (by simp)).exp).smul_const (‖x‖⁻¹ • x)
      have h6 := (h5.congr_of_eventuallyEq hline).unique h1
      have := (smul_eq_zero.1 h6).resolve_right
        (smul_ne_zero (inv_ne_zero (norm_ne_zero_iff.2 h0)) h0)
      have ha : a = 0 := by simpa [Real.exp_ne_zero, hD0] using this
      simp [ha]
    exact ⟨hinj, (LinearMap.injective_iff_surjective (f := (fderiv ℝ Λ x).toLinearMap)).1 hinj⟩
  have hΛ0 : Λ x ∈ ({0}ᶜ : Set (EuclideanSpace ℝ (Fin 4))) := by simp [hΛ, h0]
  have hP : IsLocalDiffeomorphAt (𝓡 4) (𝓘(ℝ).prod (𝓡 3)) ∞
      (fun y => (Real.log ‖y‖, Ball.direction y)) (Λ x) := by
    have h1 : IsLocalDiffeomorphAt (𝓡 4) ((𝓡 3).prod 𝓘(ℝ)) ∞ polarChart.symm (Λ x) :=
      ⟨polarChart.symm, hΛ0, fun _ _ => rfl⟩
    exact h1.comp (K := 𝓘(ℝ).prod (𝓡 3)) (P := ℝ × SphereThree)
      (g := Prod.swap)
          (hg := (Diffeomorph.prodComm (𝓡 3) 𝓘(ℝ) SphereThree ℝ ∞).isLocalDiffeomorph _)
  have hdir : ∀ y ∈ U, Ball.direction (Λ y) = Ball.direction y ∧
      Real.log ‖Λ y‖ = T y := fun y hy => by
    have hy0 := hne y hy
    have hn : ‖Λ y‖ = Real.exp (T y) := by simp [hΛ, norm_smul, hy0]
    refine ⟨Subtype.ext ?_, by rw [hn, Real.log_exp]⟩
    rw [Ball.coe_direction (norm_pos_iff.1 (hn ▸ Real.exp_pos _)), Ball.coe_direction hy0, hn]
    simp [hΛ, smul_smul]
  have hO : IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞
      (fun y => orbitMap φ κ (Real.log ‖y‖, Ball.direction y)) (Λ x) := by
    refine hP.comp (K := 𝓡 4) (P := M) (g := orbitMap φ κ) (hg := ?_)
    exact h.isLocalDiffeomorphAt_orbit _ ((hdir x hxU).1.symm ▸ hq) _
  refine (hΛd.comp (K := 𝓡 4) (P := M)
    (g := fun y => orbitMap φ κ (Real.log ‖y‖, Ball.direction y))
    (hg := hO)).congr_of_eventuallyEq ?_
  filter_upwards [hU.mem_nhds hxU] with y hy
  obtain ⟨h1, h2⟩ := hdir y hy
  simp only [Function.comp_apply, orbitMap, h1, h2]

variable (h : IsFlowBall φ Z B Ψ κ)
include h

omit [IsManifold (𝓡 4) ∞ M] in
/-- Deep in the ball nothing is stretched. -/
theorem IsFlowBall.stretchedBall_of_le {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ B)
    (hn : ‖x‖ ≤ Real.exp (-(1 / 4))) : stretchedBall φ κ Ψ e x = Ψ x := by
  unfold stretchedBall
  split_ifs with h1
  · rw [h.eq_orbit hx h1, handleTime_of_ge, neg_neg]
    have := Real.log_le_log (inv_sqrt_two_pos.trans h1) hn
    rw [Real.log_exp] at this
    linarith
  · rfl

omit [IsManifold (𝓡 4) ∞ M] in
theorem IsFlowBall.injOn_stretchedBall (he : ∀ p ∉ Z, e p ∈ Icc (0 : ℝ) 1) :
    InjOn (stretchedBall φ κ Ψ e) B := by
  have key : ∀ x ∈ B, ∀ y ∈ B, (√2)⁻¹ < ‖y‖ → ¬(√2)⁻¹ < ‖x‖ →
      stretchedBall φ κ Ψ e x ≠ stretchedBall φ κ Ψ e y := by
    intro x hx y hy hny hnx heq
    by_cases hdeep : ‖y‖ ≤ Real.exp (-(1 / 4))
    · rw [h.stretchedBall_of_le hy hdeep, show stretchedBall φ κ Ψ e x = Ψ x from if_neg hnx]
        at heq
      exact hnx (h.injOn hx hy heq ▸ hny)
    set q := Ball.direction y
    set s := -Real.log ‖y‖
    have hq := h.direction_notMem hy hny
    have hy0 := inv_sqrt_two_pos.trans hny
    have hs : 0 < s := neg_pos.2 (Real.log_neg hy0 (mem_ball_zero_iff.1 (h.subset_ball hy)))
    have hs4 : s < 1 / 4 := by
      have := Real.log_lt_log (Real.exp_pos _) (not_le.1 hdeep)
      rw [Real.log_exp] at this
      linarith
    simp only [stretchedBall, if_pos hny, if_neg hnx] at heq
    have ht : handleTime (e q) s < 0 := h.orbit_neg x hx q hq _ heq
    have ht' : -(1 / 4) < handleTime (e q) s :=
      (neg_lt_neg hs4).trans_le (neg_le_handleTime (he q hq).1 (he q hq).2 (.inr hs))
    set r := Real.exp (handleTime (e q) s)
    have hr : r ∈ Ioo (√2)⁻¹ 1 :=
      ⟨inv_sqrt_two_lt_exp.trans (Real.exp_lt_exp.2 ht'), Real.exp_lt_one_iff.2 ht⟩
    have hmem : r • (q : EuclideanSpace ℝ (Fin 4)) ∈ B := (h.smul_mem_iff q r hr).2 hq
    have hc := h.collar q hq r hr
    rw [Real.log_exp, ← heq] at hc
    rw [← h.injOn hmem hx hc] at hnx
    refine hnx ?_
    rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg (Real.exp_pos _).le]
    exact hr.1
  intro x hx y hy heq
  by_cases hnx : (√2)⁻¹ < ‖x‖ <;> by_cases hny : (√2)⁻¹ < ‖y‖
  · simp only [stretchedBall, if_pos hnx, if_pos hny] at heq
    have hqx := h.direction_notMem hx hnx
    have hqy := h.direction_notMem hy hny
    obtain ⟨ht, hq⟩ := Prod.ext_iff.1 (h.injOn_orbit (mk_mem_prod (mem_univ _) hqx)
      (mk_mem_prod (mem_univ _) hqy) heq)
    simp only at ht hq
    rw [hq] at ht hqx
    have hpos : ∀ z ∈ B, (√2)⁻¹ < ‖z‖ → 0 < -Real.log ‖z‖ := fun z hz hnz =>
      neg_pos.2 (Real.log_neg (inv_sqrt_two_pos.trans hnz)
        (mem_ball_zero_iff.1 (h.subset_ball hz)))
    have hnorm : ‖x‖ = ‖y‖ := by
      refine Real.log_injOn_pos (inv_sqrt_two_pos.trans hnx) (inv_sqrt_two_pos.trans hny) ?_
      rcases lt_trichotomy (-Real.log ‖x‖) (-Real.log ‖y‖) with hlt | heq' | hlt
      · exact absurd ht (handleTime_lt_handleTime (he _ hqy).1 (he _ hqy).2
          (.inr (hpos x hx hnx)) hlt).ne'
      · linarith
      · exact absurd ht (handleTime_lt_handleTime (he _ hqy).1 (he _ hqy).2
          (.inr (hpos y hy hny)) hlt).ne
    have h0x : x ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hnx)
    have h0y : y ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hny)
    have hd := congrArg Subtype.val hq
    rw [Ball.coe_direction h0x, Ball.coe_direction h0y, hnorm] at hd
    exact smul_right_injective _ (inv_ne_zero (norm_ne_zero_iff.2 h0y)) hd
  · exact absurd heq.symm (key y hy x hx hnx hny)
  · exact absurd heq (key x hx y hy hny hnx)
  · simp only [stretchedBall, if_neg hnx, if_neg hny] at heq
    exact h.injOn hx hy heq

omit [IsManifold (𝓡 4) ∞ M] in
/-- Where the weights are smooth the stretched ball is a local diffeomorphism. -/
theorem IsFlowBall.isLocalDiffeomorphAt_stretchedBall (hes : ∀ p ∉ Z,
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ e p) (he : ∀ p ∉ Z, e p ∈ Icc (0 : ℝ) 1)
    {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ B) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (stretchedBall φ κ Ψ e) x := by
  by_cases hdeep : ‖x‖ < Real.exp (-(1 / 4))
  · refine (h.isLocalDiffeomorphAt x hx).congr_of_eventuallyEq ?_
    filter_upwards [h.isOpen.mem_nhds hx,
      (isOpen_lt continuous_norm continuous_const).mem_nhds hdeep] with y hy hy'
    exact h.stretchedBall_of_le hy (le_of_lt hy')
  have hn : (√2)⁻¹ < ‖x‖ := inv_sqrt_two_lt_exp.trans_le (not_lt.1 hdeep)
  have hq := h.direction_notMem hx hn
  have h0 : x ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hn)
  set U : Set (EuclideanSpace ℝ (Fin 4)) := B ∩ {y | (√2)⁻¹ < ‖y‖}
  have hU : IsOpen U := h.isOpen.inter (isOpen_lt continuous_const continuous_norm)
  have hpos : ∀ y ∈ U, 0 < -Real.log ‖y‖ := fun y hy =>
    neg_pos.2 (Real.log_neg (inv_sqrt_two_pos.trans hy.2)
      (mem_ball_zero_iff.1 (h.subset_ball hy.1)))
  set T : EuclideanSpace ℝ (Fin 4) → ℝ := fun y =>
    handleTime (e (Ball.direction y)) (-Real.log ‖y‖) with hTdef
  have hT : ∀ y ∈ U, ContDiffAt ℝ ∞ T y := fun y hy => by
    have hy0 : y ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hy.2)
    have hd : ContMDiffAt (𝓡 4) 𝓘(ℝ, ℝ) ∞ (fun z => e (Ball.direction z)) y :=
      (hes _ (h.direction_notMem hy.1 hy.2)).comp y
        (Ball.contMDiffOn_direction.contMDiffAt (isOpen_compl_singleton.mem_nhds hy0))
    exact (contDiffAt_handleTime (he _ (h.direction_notMem hy.1 hy.2)).1 (.inr (hpos y hy))).comp
      (f := fun z => (e (Ball.direction z), -Real.log ‖z‖)) y
      ((contMDiffAt_iff_contDiffAt.1 hd).prodMk
        ((contDiffAt_norm ℝ hy0).log (norm_ne_zero_iff.2 hy0)).neg)
  have hxU : x ∈ U := ⟨hx, hn⟩
  have hs0 := hpos x hxU
  have hline : ∀ᶠ s : ℝ in 𝓝 1, T (s • x) =
      handleTime (e (Ball.direction x)) (-(Real.log s + Real.log ‖x‖)) := by
    filter_upwards [eventually_gt_nhds one_pos] with s hs
    have hd : Ball.direction (s • x) = Ball.direction x := Subtype.ext (by
      rw [Ball.coe_direction (smul_ne_zero hs.ne' h0), Ball.coe_direction h0, norm_smul,
        Real.norm_of_nonneg hs.le, smul_smul, mul_inv, mul_right_comm,
        inv_mul_cancel₀ hs.ne', one_mul])
    simp only [hTdef]
    rw [hd, norm_smul, Real.norm_of_nonneg hs.le, Real.log_mul hs.ne' (norm_ne_zero_iff.2 h0)]
  have h4 : HasDerivAt (fun s : ℝ => -(Real.log s + Real.log ‖x‖)) (-1) 1 := by
    simpa using ((Real.hasDerivAt_log one_ne_zero).add_const (Real.log ‖x‖)).fun_neg
  have hD := deriv_handleTime_neg (he _ hq).1 (he _ hq).2 (.inr hs0)
  refine (h.isLocalDiffeomorphAt_radial hU hxU
    (fun h' => (inv_sqrt_two_pos.trans h'.2).ne' norm_zero) hq
    (fun y hy => (hT y hy).contDiffWithinAt)
    (((hasDerivAt_handleTime (he _ hq).1 (.inr hs0)).comp_of_eq 1 h4
      (by simp)).congr_of_eventuallyEq hline) ?_).congr_of_eventuallyEq ?_
  · rw [(hasDerivAt_handleTime (he _ hq).1 (.inr hs0)).deriv] at hD
    exact mul_ne_zero hD.ne (by norm_num)
  filter_upwards [hU.mem_nhds hxU] with y hy
  simp only [stretchedBall, hTdef]
  rw [if_pos (show (√2)⁻¹ < ‖y‖ from hy.2)]

/-- Stretching keeps the orientation. -/
theorem IsFlowBall.preservesOrientationAt_stretchedBall
    {o₀ : ManifoldOrientation (𝓡 4) (EuclideanSpace ℝ (Fin 4))} {o : ManifoldOrientation (𝓡 4) M}
    (hes : ∀ p ∉ Z, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ e p) (he : ∀ p ∉ Z, e p ∈ Icc (0 : ℝ) 1)
    (ho : ∀ x ∈ B, PreservesOrientationAt o₀ o Ψ x) {x : EuclideanSpace ℝ (Fin 4)} (hx : x ∈ B) :
    PreservesOrientationAt o₀ o (stretchedBall φ κ Ψ e) x := by
  have hdeep : ∀ y ∈ B, ‖y‖ < Real.exp (-(1 / 4)) →
      PreservesOrientationAt o₀ o (stretchedBall φ κ Ψ e) y := fun y hy hlt =>
    (ho y hy).congr <| by
      filter_upwards [h.isOpen.mem_nhds hy,
        (isOpen_lt continuous_norm continuous_const).mem_nhds hlt] with z hz hz'
      exact h.stretchedBall_of_le hz (le_of_lt hz')
  by_cases hn : ‖x‖ < Real.exp (-(1 / 4))
  · exact hdeep x hx hn
  have hn' : (√2)⁻¹ < ‖x‖ := inv_sqrt_two_lt_exp.trans_le (not_lt.1 hn)
  have h0 : x ≠ 0 := norm_pos_iff.1 (inv_sqrt_two_pos.trans hn')
  set q := Ball.direction x
  have hq := h.direction_notMem hx hn'
  set S := (fun r : ℝ => r • (q : EuclideanSpace ℝ (Fin 4))) '' Ioo (√2)⁻¹ 1 with hS
  have hSB : S ⊆ B := by
    rintro _ ⟨r, hr, rfl⟩
    exact (h.smul_mem_iff q r hr).2 hq
  have hxS : x ∈ S := ⟨‖x‖, ⟨hn', mem_ball_zero_iff.1 (h.subset_ball hx)⟩, by
    simp only [q, Ball.coe_direction h0, smul_inv_smul₀ (norm_ne_zero_iff.2 h0)]⟩
  obtain ⟨r, hr⟩ := exists_between inv_sqrt_two_lt_exp
  have hr1 : r < 1 := hr.2.trans (Real.exp_lt_one_iff.2 (by norm_num))
  have hyS : r • (q : EuclideanSpace ℝ (Fin 4)) ∈ S := mem_image_of_mem _ ⟨hr.1, hr1⟩
  refine PreservesOrientationAt.of_isPreconnected
    (isPreconnected_Ioo.image _ (continuous_id.smul continuous_const).continuousOn)
    (fun y hy => (h.isLocalDiffeomorphAt_stretchedBall hes he (hSB hy)).contMDiffAt.of_le
      (by simp))
    (fun y hy => bijective_differential (h.isLocalDiffeomorphAt_stretchedBall hes he (hSB hy))
      (by simp))
    hyS (hdeep _ (hSB hyS) ?_) hxS
  rw [norm_smul, norm_eq_of_mem_sphere, mul_one,
    Real.norm_of_nonneg (inv_sqrt_two_pos.trans hr.1).le]
  exact hr.2

end Canon.FlowHandle

end
