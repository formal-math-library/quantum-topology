/-
A function on a surgery of the cylinder with the surgered middle as regular level.
-/
import Canon.Bridge.Proofs.SimplyConnectedFour.CylinderTubes
import Canon.Lemmas.SimplyConnectedFour.Proofs.Stabilisation.System

/-!
# The height after surgery on circles in the middle of a cylinder

If the tubes of a simultaneous surgery of a cylinder lie over solid tubes of the middle, the
height of the cylinder, rescaled by positive factors near the spheres, becomes a smooth function
without critical points at height zero: on the core of each sphere it is a multiple of the last
coordinate.

## Main results

* `SimplyConnectedFour.exists_levelFunction`: the function.
-/

open Set Function Filter Topology Metric Module
open BordismB (cylinder cylinderDiffeomorph)
open Canon (exists_exp_two_pi_eq)
open HandleCalculus.Wall
open Manifold.CircleSurgery (circleVector norm_circleVector retraction_coe)
open scoped Manifold ContDiff Real

noncomputable section

namespace SimplyConnectedFour

/-- Space. -/
private abbrev R3 : Type := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev R2 : Type := EuclideanSpace ℝ (Fin 2)

/-- The two-sphere. -/
private abbrev S2 : Type := sphere (0 : R3) 1

/-- The bump about the centre of the fibre. -/
private def fibreBump : ContDiffBump (0 : R2) := ⟨1 / 2, 1, by norm_num, by norm_num⟩

/-- The positive factor of the height in a sphere tube: `1` near the core, as in the circle tube
far out. -/
private def fibreWeight (v : R2) : ℝ :=
  fibreBump v + (1 - fibreBump v) * (‖v‖ / √(1 + ‖v‖ ^ 2))

/-- The factor is smooth. -/
private theorem contDiff_fibreWeight : ContDiff ℝ ∞ fibreWeight := by
  refine contDiff_iff_contDiffAt.2 fun v => ?_
  rcases eq_or_ne v 0 with rfl | hv
  · refine (contDiffAt_const (c := (1 : ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [fibreBump.eventuallyEq_one] with w hw
    simp only [fibreWeight, hw, Pi.one_apply, sub_self, zero_mul, add_zero]
  · exact fibreBump.contDiffAt.add ((contDiffAt_const.sub fibreBump.contDiffAt).mul
      ((contDiffAt_norm ℝ hv).div ((contDiffAt_const.add ((contDiffAt_norm ℝ hv).pow 2)).sqrt
        (by positivity)) (Real.sqrt_ne_zero'.2 (by positivity))))

/-- The factor is positive. -/
private theorem fibreWeight_pos (v : R2) : 0 < fibreWeight v := by
  have h0 : (0 : ℝ) ≤ fibreBump v := fibreBump.nonneg
  have h1 : fibreBump v ≤ 1 := fibreBump.le_one
  rcases eq_or_ne v 0 with rfl | hv
  · rw [fibreWeight, fibreBump.one_of_mem_closedBall (mem_closedBall_self (by simp [fibreBump]))]
    norm_num
  · have hd : 0 < ‖v‖ / √(1 + ‖v‖ ^ 2) :=
      div_pos (norm_pos_iff.2 hv) (Real.sqrt_pos.2 (by positivity))
    rcases h1.lt_or_eq with h | h
    · exact add_pos_of_nonneg_of_pos h0 (mul_pos (sub_pos.2 h) hd)
    · simp [fibreWeight, h]

/-- Far out the factor is that of the squeeze. -/
private theorem fibreWeight_of_one_le {v : R2} (hv : 1 ≤ ‖v‖) :
    fibreWeight v = ‖v‖ / √(1 + ‖v‖ ^ 2) := by
  have h : fibreBump v = 0 := fibreBump.zero_of_le_dist (by simpa [fibreBump] using hv)
  simp [fibreWeight, h]

/-- A function has surjective differential where it grows along some curve. -/
theorem surjective_mfderiv_of_curve {E H : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M]
    [ChartedSpace H M] {f : M → ℝ} {γ : ℝ → M} {y : M} {d : ℝ}
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ 0) (hγ0 : γ 0 = y)
    (hf : MDifferentiableAt I 𝓘(ℝ, ℝ) f y) (hd : HasDerivAt (f ∘ γ) d 0) (hd0 : d ≠ 0) :
    Surjective (mfderiv I 𝓘(ℝ, ℝ) f y) := by
  subst hγ0
  have h : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (f ∘ γ) 0 =
      (mfderiv I 𝓘(ℝ, ℝ) f (γ 0)).comp (mfderiv 𝓘(ℝ, ℝ) I γ 0) := mfderiv_comp 0 hf hγ
  rw [mfderiv_eq_fderiv, hd.hasFDerivAt.fderiv] at h
  intro w
  let r : ℝ := w
  refine ⟨mfderiv 𝓘(ℝ, ℝ) I γ 0 (r / d : ℝ), ?_⟩
  refine (DFunLike.congr_fun h (r / d : ℝ)).symm.trans ?_
  show (r / d) • d = r
  rw [smul_eq_mul, div_mul_cancel₀ r hd0]

/-- **The height after the surgeries.** -/
theorem exists_levelFunction {N : BordismB.ClosedOrientedManifold 3} [Nonempty N.carrier] {n : ℕ}
    {σ : Fin n → ℝ × ℂ → N.carrier} {ρ : ℝ} (hρ : 0 < ρ) (hρ2 : ρ < 1 / 2) {η : Fin n → ℝ}
    (hη : ∀ j, η j = 1 ∨ η j = -1) {U : Fin n → CircleModel → (cylinder N).carrier}
    (hU : ∀ j (a : R3) (t : ℝ), U j (a, Circle.exp (2 * π * t)) = cylinderPoint N
      (η j * squash ρ a 2, σ j (t, (squash ρ a 0 : ℂ) + (squash ρ a 1 : ℂ) * Complex.I)))
    {P : BordismB N N} {G : Fin n → SphereModel → P.carrier}
    {K : (cylinder N).carrier → P.carrier} (h : IsSurgerySystem (cylinder N) P U G K) :
    ∃ f : P.carrier → ℝ, ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f ∧
      (∀ x ∉ circleCores U, ∃ c : ℝ, 0 < c ∧ f (K x) = c * cylinderHeight N x) ∧
      (∀ a : N.carrier, f (P.inEnd a) = -(1 / 2) ∧ f (P.outEnd a) = 1 / 2) ∧
      (∀ j (s : S2), f (G j (s, 0)) = η j * ρ * (s : R3) 2) ∧
      ∀ y, f y = 0 → Surjective (mfderiv (𝓡∂ 4) 𝓘(ℝ, ℝ) f y) := by
  classical
  have hη0 : ∀ j, η j * ρ ≠ 0 := fun j => mul_ne_zero (by rcases hη j with h | h <;> simp [h]) hρ.ne'
  -- the height in the circle tubes
  have hUh : ∀ j (a : R3) (θ : Circle),
      cylinderHeight N (U j (a, θ)) = η j * squash ρ a 2 := fun j a θ => by
    obtain ⟨t, rfl⟩ := exists_exp_two_pi_eq θ
    rw [hU]
    refine (cylinderHeight_point ?_).1
    have h1 : |squash ρ a 2| ≤ ‖squash ρ a‖ := by simpa using PiLp.norm_apply_le (squash ρ a) 2
    rw [abs_mul, show |η j| = 1 by rcases hη j with h | h <;> simp [h], one_mul]
    linarith [norm_squash_lt hρ a]
  have hUa : ∀ (j : Fin n) (s : S2) (θ : Circle) {r : ℝ}, 0 < r →
      cylinderHeight N (U j (r • (s : R3), θ)) = η j * ρ * (s : R3) 2 * (r / √(1 + r ^ 2)) :=
    fun j s θ r hr => by
      rw [hUh]
      show η j * ((ρ / √(1 + ‖r • (s : R3)‖ ^ 2)) • r • (s : R3)) 2 = _
      rw [norm_smul, norm_eq_of_mem_sphere, mul_one, Real.norm_of_nonneg hr.le]
      simp only [PiLp.smul_apply, smul_eq_mul]
      ring
  have : Nonempty (cylinder N).carrier := ⟨cylinderPoint N (0, Classical.arbitrary N.carrier)⟩
  obtain ⟨k', hk'⟩ := h.exists_inverse
  have hk'K : ∀ x ∉ circleCores U, k' (K x) = x := fun x hx => by
    obtain ⟨h1, h2, -⟩ := hk' _ (h.apply_notMem hx)
    exact h.injOn h1 hx h2
  -- a point of a sphere tube off the core
  have htube : ∀ j (q : SphereModel), q.2 ≠ 0 → ∃ a : R3, a ≠ 0 ∧ ∃ θ : Circle,
      K (U j (a, θ)) = G j q ∧
      cylinderHeight N (U j (a, θ)) = η j * ρ * (q.1 : R3) 2 * (‖q.2‖ / √(1 + ‖q.2‖ ^ 2)) := by
    intro j q hq
    obtain ⟨a, ha, θ, hθ⟩ := exists_meridian_coords hq
    refine ⟨a, ha, θ, by rw [h.map_tube j a ha θ, hθ], ?_⟩
    subst hθ
    have hn : ‖‖a‖ • circleVector θ‖ = ‖a‖ := by
      rw [norm_smul, norm_norm, norm_circleVector, mul_one]
    simp only [hn]
    conv_lhs => rw [show a = ‖a‖ • (Schoenflies.sphereRetraction 2 a : R3) by
      rw [Schoenflies.coe_sphereRetraction ha, smul_smul,
        mul_inv_cancel₀ (norm_ne_zero_iff.2 ha), one_smul]]
    exact hUa j _ θ (norm_pos_iff.2 ha)
  let G₁ : Fin n × SphereModel → P.carrier := fun p => G p.1 p.2
  have hG₁ : Injective G₁ := fun p q hpq => by
    by_cases hij : p.1 = q.1
    · obtain ⟨i, p⟩ := p
      obtain ⟨l, q⟩ := q
      obtain rfl : i = l := hij
      exact Prod.ext rfl ((h.sphereTube i).injective hpq)
    · exact absurd ⟨q.2, hpq.symm⟩ (disjoint_left.1 (h.disjoint_spheres hij) (mem_range_self p.2))
  let outer : P.carrier → ℝ := cylinderHeight N ∘ k'
  let model : Fin n × SphereModel → ℝ := fun p =>
    η p.1 * ρ * (p.2.1 : R3) 2 * fibreWeight p.2.2
  let f : P.carrier → ℝ := extend G₁ model outer
  have hfG : ∀ j q, f (G j q) = η j * ρ * (q.1 : R3) 2 * fibreWeight q.2 := fun j q =>
    hG₁.extend_apply model outer (j, q)
  have hcoreG : ∀ j (q : SphereModel), q.2 ≠ 0 → G j q ∉ sphereCores G := fun j q hq hc => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
    have := congrArg (fun p : Fin n × SphereModel => p.2.2) (@hG₁ (i, (s, 0)) (j, q) hs)
    exact hq this.symm
  let C : Set P.carrier := ⋃ j, G j '' (univ ×ˢ closedBall (0 : R2) 1)
  have hC : IsClosed C := (isCompact_iUnion fun j => (isCompact_univ.prod
    (isCompact_closedBall _ _)).image (h.sphereTube j).isOpenEmbedding.continuous).isClosed
  have hout : ∀ y ∉ C, f y = outer y := fun y hy => by
    by_cases hr : ∃ p, G₁ p = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      have hq : 1 < ‖q.2‖ := not_le.1 fun hle =>
        hy (mem_iUnion.2 ⟨j, q, ⟨trivial, mem_closedBall_zero_iff.2 hle⟩, rfl⟩)
      have hq0 : q.2 ≠ 0 := norm_pos_iff.1 (one_pos.trans hq)
      obtain ⟨a, ha, θ, hK, hh⟩ := htube j q hq0
      show f (G j q) = cylinderHeight N (k' (G j q))
      rw [hfG, fibreWeight_of_one_le hq.le, ← hK, hk'K _ (h.notMem_circleCores j (p := (a, θ)) ha),
        hh]
    · exact extend_apply' _ _ _ hr
  have hcores : ∀ y ∉ C, y ∉ sphereCores G := fun y hy hc => by
    obtain ⟨i, s, hs⟩ := mem_iUnion.1 hc
    exact hy (mem_iUnion.2 ⟨i, (s, 0), ⟨trivial, by simp⟩, hs⟩)
  have hfs : ContMDiff (𝓡∂ 4) 𝓘(ℝ, ℝ) ∞ f := fun y => by
    by_cases hr : ∃ p, G₁ p = y
    · obtain ⟨⟨j, q⟩, rfl⟩ := hr
      have hm : ContMDiff ((𝓡 2).prod (𝓡 2)) 𝓘(ℝ, ℝ) ∞
          fun q : SphereModel => η j * ρ * (q.1 : R3) 2 * fibreWeight q.2 := by
        have : Fact (finrank ℝ R3 = 2 + 1) := ⟨finrank_euclideanSpace_fin⟩
        exact (contMDiff_const.mul ((EuclideanSpace.proj (𝕜 := ℝ) (2 : Fin 3)).contDiff.contMDiff.comp
          ((contMDiff_coe_sphere (n := 2)).comp contMDiff_fst))).mul
          (contDiff_fibreWeight.contMDiff.comp contMDiff_snd)
      have hloc := (h.sphereTube j).isLocalDiffeomorph q
      refine ((hm _).comp _ hloc.localInverse_contMDiffAt).congr_of_eventuallyEq ?_
      filter_upwards [hloc.localInverse_eventuallyEq_right] with w hw
      show f w = _
      conv_lhs => rw [← show G j (hloc.localInverse w) = w from hw, hfG]
      rfl
    · have hy : y ∉ C := fun hc => by
        obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hc
        exact hr ⟨(j, q), hq⟩
      refine ((contMDiff_cylinderHeight _).comp y
        (hk' _ (hcores y hy)).2.2.1.contMDiffAt).congr_of_eventuallyEq ?_
      exact eventually_of_mem (hC.isOpen_compl.mem_nhds hy) hout
  have hrange : ∀ x ∉ circleCores U, ∀ j q, G j q = K x →
      q.2 ≠ 0 ∧ ∃ θ : Circle, ∃ a : R3, a ≠ 0 ∧ U j (a, θ) = x ∧
        cylinderHeight N x = η j * ρ * (q.1 : R3) 2 * (‖q.2‖ / √(1 + ‖q.2‖ ^ 2)) := by
    intro x hx j q hq
    have hq0 : q.2 ≠ 0 := fun h0 => h.apply_notMem hx (mem_iUnion.2 ⟨j, q.1, by
      show G j (q.1, 0) = K x
      rw [← h0]
      exact hq⟩)
    obtain ⟨a, ha, θ, hK, hh⟩ := htube j q hq0
    have hxe : U j (a, θ) = x :=
      h.injOn (h.notMem_circleCores j (p := (a, θ)) ha) hx (hK.trans hq)
    exact ⟨hq0, θ, a, ha, hxe, hxe ▸ hh⟩
  refine ⟨f, hfs, fun x hx => ?_, fun a => ?_, fun j s => ?_, fun y hy => ?_⟩
  · by_cases hr : ∃ p, G₁ p = K x
    · obtain ⟨⟨j, q⟩, hq⟩ := hr
      obtain ⟨hq0, θ, a, -, -, hh⟩ := hrange x hx j q hq
      have hd : 0 < ‖q.2‖ / √(1 + ‖q.2‖ ^ 2) :=
        div_pos (norm_pos_iff.2 hq0) (Real.sqrt_pos.2 (by positivity))
      refine ⟨fibreWeight q.2 / (‖q.2‖ / √(1 + ‖q.2‖ ^ 2)), div_pos (fibreWeight_pos _) hd, ?_⟩
      rw [← hq, show G₁ (j, q) = G j q from rfl, hfG, hh]
      field_simp
    · refine ⟨1, one_pos, ?_⟩
      rw [one_mul]
      refine (extend_apply' _ _ _ hr).trans ?_
      exact congrArg (cylinderHeight N) (hk'K x hx)
  · have he : ∀ (x : (cylinder N).carrier), |cylinderHeight N x| = 1 / 2 →
        f (K x) = cylinderHeight N x := fun x hx => by
      have hxU : ∀ j p, U j p ≠ x := fun j p he => by
        have h1 : |squash ρ p.1 2| ≤ ‖squash ρ p.1‖ := by
          simpa using PiLp.norm_apply_le (squash ρ p.1) 2
        rw [← he, hUh j p.1 p.2, abs_mul,
          show |η j| = 1 by rcases hη j with h | h <;> simp [h], one_mul] at hx
        linarith [norm_squash_lt hρ p.1]
      have hx' : x ∉ circleCores U := fun hc => by
        obtain ⟨j, θ, hθ⟩ := mem_iUnion.1 hc
        exact hxU j _ hθ
      refine (extend_apply' _ _ _ ?_).trans (congrArg (cylinderHeight N) (hk'K x hx'))
      rintro ⟨⟨j, q⟩, hq⟩
      obtain ⟨-, θ, b, -, hb, -⟩ := hrange x hx' j q hq
      exact hxU j _ hb
    rw [← h.map_inEnd, ← h.map_outEnd, he _ (by rw [(cylinderHeight_end a).1]; norm_num),
      he _ (by rw [(cylinderHeight_end a).2]; norm_num)]
    exact cylinderHeight_end a
  · rw [hfG, fibreWeight, fibreBump.one_of_mem_closedBall
      (mem_closedBall_self (by simp [fibreBump]))]
    simp
  -- no critical points at the level
  by_cases hr : ∃ p, G₁ p = y
  · obtain ⟨⟨j, ⟨s, v⟩⟩, rfl⟩ := hr
    change f (G j (s, v)) = 0 at hy
    rw [hfG] at hy
    have hs : (s : R3) 2 = 0 := by
      simpa [hη0 j, (fibreWeight_pos v).ne'] using hy
    let e : R3 := EuclideanSpace.single 2 1
    have hne : ∀ t : ℝ, (s : R3) + t • e ≠ 0 := fun t he => by
      have h2 : (s : R3) 2 + t = 0 := by simpa [e] using congrArg (fun w : R3 => w 2) he
      have : t = 0 := by linarith
      exact ne_zero_of_mem_unit_sphere s (by simpa [this] using he)
    have hnorm : ∀ t : ℝ, ‖(s : R3) + t • e‖ = √(1 + t ^ 2) := fun t => by
      have h1 : ‖(s : R3)‖ = 1 := norm_eq_of_mem_sphere s
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_three] at h1 ⊢
      rw [Real.sqrt_eq_one] at h1
      congr 1
      simp [e, hs] at h1 ⊢
      linarith
    let γ : ℝ → P.carrier := fun t => G j (Schoenflies.sphereRetraction 2 ((s : R3) + t • e), v)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 4) γ 0 := by
      have h1 : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡 2) ∞
          (fun t : ℝ => Schoenflies.sphereRetraction 2 ((s : R3) + t • e)) (0 : ℝ) :=
        (Manifold.contMDiffAt_sphereRetraction (hne 0)).comp (f := fun t : ℝ => (s : R3) + t • e)
          (0 : ℝ)
          (contDiff_const.add (contDiff_id.smul contDiff_const) :
            ContDiff ℝ ∞ fun t : ℝ => (s : R3) + t • e).contMDiff.contMDiffAt
      exact (((h.sphereTube j).isLocalDiffeomorph.contMDiff _).comp
        (f := fun t : ℝ => (Schoenflies.sphereRetraction 2 ((s : R3) + t • e), v)) (0 : ℝ)
        (h1.prodMk contMDiffAt_const)).mdifferentiableAt (by simp)
    have hfγ : ∀ t, f (γ t) = η j * ρ * fibreWeight v * (t / √(1 + t ^ 2)) := fun t => by
      show f (G j _) = _
      rw [hfG, Schoenflies.coe_sphereRetraction (hne t), hnorm]
      simp [e, hs]
      ring
    have hd : HasDerivAt (fun t : ℝ => t / √(1 + t ^ 2)) 1 0 := by
      have h2 : HasDerivAt (fun t : ℝ => √(1 + t ^ 2)) 0 0 := by
        have h3 : HasDerivAt (fun t : ℝ => 1 + t ^ 2) 0 0 := by
          simpa using ((hasDerivAt_pow 2 (0 : ℝ)).const_add 1)
        simpa using h3.sqrt (by norm_num)
      exact ((hasDerivAt_id' (0 : ℝ)).div h2 (by norm_num)).congr_deriv (by norm_num)
    refine surjective_mfderiv_of_curve hγ ?_ ((hfs _).mdifferentiableAt (by simp))
      ((hd.const_mul (η j * ρ * fibreWeight v)).congr_of_eventuallyEq
        (Eventually.of_forall hfγ)) (by simp [hη0 j, (fibreWeight_pos v).ne'])
    show G j _ = G j (s, v)
    rw [zero_smul, add_zero, retraction_coe]
  · have hyC : y ∉ C := fun hc => by
      obtain ⟨j, q, -, hq⟩ := mem_iUnion.1 hc
      exact hr ⟨(j, q), hq⟩
    obtain ⟨hx, hKx, -⟩ := hk' y (hcores y hyC)
    rw [hout y hyC] at hy
    set z : N.carrier := (cylinderDiffeomorph N (k' y)).2
    have hp : cylinderPoint N (0, z) = k' y := by
      have := cylinderPoint_height (k' y)
      rwa [show cylinderHeight N (k' y) = 0 from hy] at this
    let γ : ℝ → P.carrier := fun t => K (cylinderPoint N (t, z))
    have hγ0 : γ 0 = y := (congrArg K hp).trans hKx
    have h0 : |((0 : ℝ), z).1| < 1 / 2 := by norm_num
    have hc : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 4) ∞ (fun t : ℝ => cylinderPoint N (t, z)) 0 :=
      (isLocalDiffeomorphAt_cylinderPoint h0).contMDiffAt.comp (f := fun t : ℝ => (t, z)) (0 : ℝ)
        (contMDiffAt_id.prodMk contMDiffAt_const)
    have hγ : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 4) γ 0 :=
      (((h.isLocalDiffeomorphAt _ (hp ▸ hx)).contMDiffAt).comp
        (f := fun t : ℝ => cylinderPoint N (t, z)) (0 : ℝ) hc).mdifferentiableAt (by simp)
    have hcl : IsClosed (circleCores U) := isClosed_iUnion_of_finite fun i =>
      (isCompact_range ((h.circleTube i).isOpenEmbedding.continuous.comp
        (continuous_const.prodMk continuous_id))).isClosed
    have hev : (fun t => f (γ t)) =ᶠ[𝓝 (0 : ℝ)] id := by
      filter_upwards [hγ.continuousAt.eventually (hC.isOpen_compl.mem_nhds
          (show γ 0 ∈ Cᶜ by rw [hγ0]; exact hyC)),
        hc.continuousAt.eventually (hcl.isOpen_compl.mem_nhds
          (show cylinderPoint N (0, z) ∈ (circleCores U)ᶜ by rw [hp]; exact hx)),
        Metric.ball_mem_nhds (0 : ℝ) (show (0 : ℝ) < 1 / 2 by norm_num)] with t h1 h2 h3
      show f (γ t) = t
      rw [hout _ h1]
      show cylinderHeight N (k' (K _)) = t
      rw [hk'K _ h2, (cylinderHeight_point (by simpa using (mem_ball_zero_iff.1 h3).le)).1]
    exact surjective_mfderiv_of_curve hγ hγ0 ((hfs _).mdifferentiableAt (by simp))
      ((hasDerivAt_id' (0 : ℝ)).congr_of_eventuallyEq hev) one_ne_zero

end SimplyConnectedFour
