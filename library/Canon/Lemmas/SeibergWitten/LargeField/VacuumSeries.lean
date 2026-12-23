/-
The solutions of the Seiberg-Witten equations near a vacuum, order by order.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Neck.Exact
import Canon.Lemmas.SeibergWitten.LargeField.SpinorSeries
import Canon.Lemmas.SeibergWitten.LargeField.Vacuum

/-!
# The expansion of a vacuum

For the perturbation `r v + b` of the Seiberg-Witten equations a vacuum is the first term of a
series in `r⁻¹` which solves the equations to all orders off the zeros of its spinor. The equation
for the curvature gives the next spinor, whose vector along `v` it prescribes, and then the Dirac
equation gives the next one-form: the curvature is closed, so that the rest of the Dirac equation is
orthogonal to `φ n`. The terms are local, and vanish where `b` is the curvature of the vacuum.

## Main results

* `SeibergWitten.LargeField.codifferential_inner_mul`: the divergence of the vector of a spinor.
* `SeibergWitten.LargeField.IsVacuum.exists_series`: the series.
-/

open scoped Manifold ContDiff Quaternion RealInnerProductSpace Matrix Topology
open Set Filter Manifold MonopoleFloer Manifold.FrameHodge FurtherProofs.MonopoleKnot
open Finset (antidiagonal)

noncomputable section

namespace SeibergWitten.LargeField

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (x : Y) → TangentSpace (𝓡 3) x} {v b : Y → Fin 3 → ℝ} {y : Y}

/-- The divergence of the vector of two spinors. -/
theorem codifferential_inner_mul (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {φ ψ : Y → ℍ[ℝ]} {y : Y} (hn : direction he u y ⬝ᵥ direction he u y = 1)
    (hφ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) φ y) (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ y)
    (a : Fin 3 → ℝ) :
    FrameHodge.codifferential he (fun k x =>
        ⟪imQ (Pi.single k 1) * φ x, ψ x * imQ (direction he u x)⟫) y =
      -(⟪dirac he u y a (φ y) (fun i => frameDeriv e i φ y), ψ y * imQ (direction he u y)⟫ +
        ⟪dirac he u y a (ψ y) (fun i => frameDeriv e i ψ y), φ y * imQ (direction he u y)⟫) := by
  have hN : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x => imQ (direction he u x)) y :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have hm : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x => ψ x * imQ (direction he u x)) y :=
    (hψ.hasMFDerivAt.mul' hN.hasMFDerivAt).mdifferentiableAt
  have hm' (k : Fin 3) : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
      (fun x => imQ (Pi.single k 1) * φ x) y :=
    (ContinuousLinearMap.mul ℝ ℍ[ℝ]
      (imQ (Pi.single k 1))).differentiableAt.comp_mdifferentiableAt hφ
  have h1 (k : Fin 3) : frameDeriv e k (fun x =>
      ⟪imQ (Pi.single k 1) * φ x, ψ x * imQ (direction he u x)⟫) y =
      ⟪imQ (Pi.single k 1) * frameDeriv e k φ y, ψ y * imQ (direction he u y)⟫ +
        ⟪imQ (Pi.single k 1) * φ y, ψ y * imQ (frameDeriv e k (direction he u) y) +
          frameDeriv e k ψ y * imQ (direction he u y)⟫ := by
    have h2 := frameDeriv_fun_bilin e k (innerSL ℝ) (hm' k) hm
    have h3 := frameDeriv_clm_apply e k (ContinuousLinearMap.mul ℝ ℍ[ℝ] (imQ (Pi.single k 1))) hφ
    rw [frameDeriv_fun_mul e k hψ hN,
      frameDeriv_imQ_direction_of_contMDiff he (hdir.of_le (by simp))] at h2
    exact h2.trans (congrArg (⟪·, ψ y * imQ (direction he u y)⟫ + _) h3)
  have hc (i j k : Fin 3) : structureFunction he i j k y = -structureFunction he j i k y :=
    structureFunction_swap he i j k y
  have h0 (i k : Fin 3) : structureFunction he i i k y = 0 := by linarith [hc i i k]
  have sr (i : Fin 3) : (spinCoeff he i y).re = 0 := rfl
  have si (i : Fin 3) : (spinCoeff he i y).imI = frameLeviCivitaCoeff he i 1 2 y := rfl
  have sj (i : Fin 3) : (spinCoeff he i y).imJ = frameLeviCivitaCoeff he i 2 0 y := rfl
  have sk (i : Fin 3) : (spinCoeff he i y).imK = frameLeviCivitaCoeff he i 0 1 y := rfl
  have hN (p q : ℍ[ℝ]) : ⟪p * imQ (direction he u y), q * imQ (direction he u y)⟫ = ⟪p, q⟫ := by
    rw [inner_mul_imQ, mul_assoc, imQ_mul_self_of_dotProduct_self hn, mul_neg_one, inner_neg_right,
      neg_neg]
  simp only [FrameHodge.codifferential, h1, dirac, spinorDeriv, frameDivergence, clifford,
    frameDeriv_imQ_direction_of_contMDiff he (hdir.of_le (by simp : (1 : WithTop ℕ∞) ≤ ∞)),
    Fin.sum_univ_three, mul_add, mul_sub, inner_add_left, inner_sub_left, inner_add_right,
    mul_smul_comm, real_inner_smul_left, ← mul_assoc, hN]
  generalize direction he u y = n
  generalize frameDeriv e 0 (direction he u) y = d0
  generalize frameDeriv e 1 (direction he u) y = d1
  generalize frameDeriv e 2 (direction he u) y = d2
  generalize φ y = p
  generalize ψ y = q
  generalize frameDeriv e 0 φ y = p0
  generalize frameDeriv e 1 φ y = p1
  generalize frameDeriv e 2 φ y = p2
  generalize frameDeriv e 0 ψ y = q0
  generalize frameDeriv e 1 ψ y = q1
  generalize frameDeriv e 2 ψ y = q2
  simp [Quaternion.inner_def, imQ_re, imQ_imI, imQ_imJ, imQ_imK, sr, si, sj, sk,
    frameLeviCivitaCoeff, h0, hc 1 0, hc 2 0, hc 2 1]
  ring

/-- The codifferential at a point depends on the form near the point. -/
theorem codifferential_congr {μ ν : Fin 3 → Y → ℝ} (h : ∀ k, μ k =ᶠ[𝓝 y] ν k) :
    codifferential he μ y = codifferential he ν y := by
  have hd (i : Fin 3) : frameDeriv e i (μ i) y = frameDeriv e i (ν i) y :=
    congrArg (fun L : TangentSpace (𝓡 3) y →L[ℝ] ℝ => L (e i y)) (h i).mfderiv_eq
  simp only [codifferential, hd, (h _).eq_of_nhds]

variable [T2Space Y] [CompactSpace Y]

/-- The curl of a field which is smooth near a point. -/
theorem contMDiffAt_frameCurl (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    {c : Y → Fin 3 → ℝ} (hc : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun z k => frameCurl he (fun l x => c x l) k z) y := by
  obtain ⟨c', hc', h⟩ := exists_contMDiff_eventuallyEq hc
  refine (contMDiff_frameCurl_pi he hc' y).congr_of_eventuallyEq ?_
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact funext fun k => frameCurl_congr he (fun l => hz.symm.fun_comp (· l)) k

/-- The exterior derivative of a one-form which is smooth near a point is closed there. -/
theorem codifferential_frameCurl_of_eventually {c : Y → Fin 3 → ℝ}
    (hc : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c z) :
    codifferential he (fun k z => frameCurl he (fun l x => c x l) k z) y = 0 := by
  borelize Y
  obtain ⟨c', hc', h⟩ := exists_contMDiff_eventuallyEq hc
  rw [← codifferential_frameCurl he hc' y]
  refine codifferential_congr fun k => ?_
  filter_upwards [h.eventuallyEq_nhds] with z hz
  exact frameCurl_congr he (fun l => hz.symm.fun_comp (· l)) k

/-- The curvature is closed. -/
theorem codifferential_starCurvature
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1) {c : Y → Fin 3 → ℝ}
    (hc : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ c z) :
    codifferential he (fun k z => starCurvature he u c z k) y = 0 := by
  have h1 := codifferential_frameCurl_of_eventually (he := he) hc
  have h2 : codifferential he (fun k => areaComponent e (direction he u) (k + 1) (k + 2)) y = 0 :=
    neg_eq_zero.2 (sum_frameDeriv_areaComponent he hdir (Eventually.of_forall hn))
  have h3 := codifferential_comb (he := he)
    (fun k => (contMDiffAt_pi_space.1 (contMDiffAt_frameCurl he hc) k).mdifferentiableAt (by simp))
    (fun k => (contMDiff_areaComponent he hdir (k + 1) (k + 2)).mdifferentiableAt (by simp))
    (x := y) 1 (-1)
  rw [h1, h2, mul_zero, mul_zero, add_zero] at h3
  simpa only [starCurvature_eq_frameCurl_sub, sub_eq_add_neg, neg_one_mul, one_mul] using h3

/-- The Dirac operator takes fields which are smooth near a point to such. -/
theorem contMDiffAt_dirac (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    {a : Y → Fin 3 → ℝ} {φ : Y → ℍ[ℝ]}
    (ha : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ a z)
    (hφ : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ φ z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z => dirac he u z (a z) (φ z) fun i => frameDeriv e i φ z) y := by
  obtain ⟨a', ha', h1⟩ := exists_contMDiff_eventuallyEq ha
  obtain ⟨φ', hφ', h2⟩ := exists_contMDiff_eventuallyEq hφ
  have h3 := (isSmoothField_gradient he hdir (x := (a', φ')) ⟨ha', hφ'⟩).2.neg y
  refine h3.congr_of_eventuallyEq ?_
  filter_upwards [h1, h2.eventuallyEq_nhds] with z hz hz'
  have hd (i : Fin 3) : frameDeriv e i φ z = frameDeriv e i φ' z :=
    congrArg (fun L : TangentSpace (𝓡 3) z →L[ℝ] ℍ[ℝ] => L (e i z)) hz'.symm.mfderiv_eq
  simp [gradient, diracOperator, hd, hz, hz'.eq_of_nhds]

/-- A quaternion orthogonal to a unit one is its product with an imaginary one. -/
theorem imQ_imCoords_mul {x ψ : ℍ[ℝ]} (hψ : ‖ψ‖ = 1) (h : ⟪x, ψ⟫ = 0) :
    imQ (imCoords (x * star ψ)) * ψ = x := by
  have h1 : star ψ * ψ = 1 := by
    rw [Quaternion.star_mul_self, Quaternion.normSq_eq_norm_mul_self, hψ]
    simp
  have h2 : imQ (imCoords (x * star ψ)) = x * star ψ := by
    rw [Quaternion.inner_def] at h
    ext <;> simp [imQ_re, imQ_imI, imQ_imJ, imQ_imK, imCoord_apply, ← h]
  rw [h2, mul_assoc, h1, mul_one]

variable (he u b) in
/-- The form of order `n` in the equation for the curvature. -/
def curvatureTerm (s : ℕ → MonopoleFloer.Field Y) (n : ℕ) (y : Y) (k : Fin 3) : ℝ :=
  if n = 0 then starCurvature he u (s 0).1 y k - b y k
  else frameCurl he (fun l x => (s n).1 x l) k y

variable (he u b) in
/-- The next spinor of a series. -/
def nextSpinor (s : ℕ → MonopoleFloer.Field Y) (n : ℕ) (y : Y) : ℍ[ℝ] :=
  -(1 / 2 : ℝ) • (imQ (fun k => curvatureTerm he u b s n y k -
    ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0), ⟪imQ (Pi.single k 1) *
      (s p.1).2 y, (s p.2).2 y * imQ (direction he u y)⟫) * (s 0).2 y * imQ (direction he u y))

variable (he u b) in
/-- The next one-form of a series. -/
def nextForm (s : ℕ → MonopoleFloer.Field Y) (n : ℕ) (y : Y) : Fin 3 → ℝ :=
  imCoords (((2 : ℝ) • dirac he u y ((s 0).1 y) (nextSpinor he u b s n y)
      (fun i => frameDeriv e i (nextSpinor he u b s n) y) -
    ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
      imQ ((s p.1).1 y) * (s p.2).2 y * imQ (direction he u y)) *
        star ((s 0).2 y * imQ (direction he u y)))


omit [T2Space Y] [CompactSpace Y] in
/-- The next term depends on the terms before it. -/
theorem next_congr (s s' : ℕ → MonopoleFloer.Field Y) (n : ℕ) (h : ∀ p ≤ n, s p = s' p) :
    (nextForm he u b s n, nextSpinor he u b s n) =
      (nextForm he u b s' n, nextSpinor he u b s' n) := by
  have h0 := h 0 n.zero_le
  have hp {p : ℕ × ℕ} (hp : p ∈ (antidiagonal (n + 1)).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0) :
      s p.1 = s' p.1 ∧ s p.2 = s' p.2 := by
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    exact ⟨h _ (by omega), h _ (by omega)⟩
  have h1 : nextSpinor he u b s n = nextSpinor he u b s' n := by
    funext y
    simp only [nextSpinor, curvatureTerm, h0, h n le_rfl]
    congr 5
    funext k
    congr 1
    exact Finset.sum_congr rfl fun p h => by rw [(hp h).1, (hp h).2]
  refine Prod.ext ?_ h1
  funext y
  simp only [nextForm, h1, h0]
  congr 3
  exact Finset.sum_congr rfl fun p h => by rw [(hp h).1, (hp h).2]

variable {s : ℕ → MonopoleFloer.Field Y}

omit [T2Space Y] [CompactSpace Y] in
/-- The equation for the curvature. -/
theorem curvatureTerm_eq_sum (hn : direction he u y ⬝ᵥ direction he u y = 1) (hφ : ‖(s 0).2 y‖ = 1)
    (n : ℕ) (hs : (s (n + 1)).2 y = nextSpinor he u b s n y) (k : Fin 3) :
    curvatureTerm he u b s n y k = ∑ p ∈ antidiagonal (n + 1), ⟪imQ (Pi.single k 1) * (s p.1).2 y,
      (s p.2).2 y * imQ (direction he u y)⟫ := by
  rw [sum_antidiagonal_succ_eq (f := fun p => ⟪imQ (Pi.single k 1) * (s p.1).2 y,
    (s p.2).2 y * imQ (direction he u y)⟫) (fun p q => inner_imQ_mul_comm _ _ _ _) n]
  simp only [hs, nextSpinor, mul_smul_comm, real_inner_smul_left, inner_imQ_mul_imQ_mul hn hφ]
  ring

/-- The terms of the equation for the curvature are smooth. -/
theorem contMDiffAt_curvatureTerm (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) (n : ℕ)
    (h : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (s n).1 z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (curvatureTerm he u b s n) y := by
  have h1 := contMDiffAt_frameCurl he h
  obtain rfl | hn := eq_or_ne n 0
  · have h2 (k : Fin 3) := (contMDiff_areaComponent he hdir (k + 1) (k + 2)) y
    refine (h1.sub (contMDiffAt_pi_space.2 h2)).sub (hb y) |>.congr_of_eventuallyEq
      (Eventually.of_forall fun z => funext fun k => ?_)
    simp [curvatureTerm, starCurvature_eq_frameCurl_sub]
  · exact h1.congr_of_eventuallyEq (Eventually.of_forall fun z => funext fun k => by
      simp [curvatureTerm, hn])

/-- The terms of the equation for the curvature are closed. -/
theorem codifferential_curvatureTerm
    (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : codifferential he (fun k x => b x k) y = 0) (n : ℕ)
    (h : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (s n).1 z) :
    codifferential he (fun k x => curvatureTerm he u b s n x k) y = 0 := by
  obtain rfl | h0 := eq_or_ne n 0
  · have h1 := codifferential_starCurvature hdir hn h
    have h2 (k : Fin 3) :
        MDifferentiableAt (𝓡 3) 𝓘(ℝ) (fun z => starCurvature he u (s 0).1 z k) y := by
      have h3 := (contMDiffAt_pi_space.1 (contMDiffAt_curvatureTerm hdir hb 0 h) k).add
        (contMDiffAt_pi_space.1 (hb y) k)
      refine ContMDiffAt.mdifferentiableAt (n := ∞)
        (h3.congr_of_eventuallyEq (Eventually.of_forall fun z => ?_)) (by simp)
      simp [curvatureTerm]
    have h3 := codifferential_comb (he := he) h2
      (fun k => (contMDiffAt_pi_space.1 (hb y) k).mdifferentiableAt (by simp)) 1 (-1)
    rw [h1, hb0, mul_zero, mul_zero, add_zero] at h3
    simpa only [curvatureTerm, if_pos, sub_eq_add_neg, neg_one_mul, one_mul] using h3
  · simpa only [curvatureTerm, if_neg h0] using codifferential_frameCurl_of_eventually (he := he) h

omit [T2Space Y] [CompactSpace Y] in
/-- The codifferential of a sum. -/
theorem codifferential_fun_sum {ι : Type*} (A : Finset ι) {μ : ι → Fin 3 → Y → ℝ}
    (hμ : ∀ p ∈ A, ∀ k, MDifferentiableAt (𝓡 3) 𝓘(ℝ) (μ p k) y) :
    codifferential he (fun k z => ∑ p ∈ A, μ p k z) y = ∑ p ∈ A, codifferential he (μ p) y := by
  simp only [codifferential, Finset.sum_neg_distrib]
  rw [Finset.sum_comm]
  refine congrArg _ (Finset.sum_congr rfl fun i _ => ?_)
  rw [frameDeriv_finsetSum e i A fun p hp => hμ p hp i, Finset.mul_sum, Finset.sum_add_distrib]

omit [T2Space Y] [CompactSpace Y] in
/-- The Dirac equation of the next order. -/
theorem dirac_next (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn : direction he u y ⬝ᵥ direction he u y = 1) (hφ : ‖(s 0).2 y‖ = 1) {n : ℕ}
    (hF : ∀ᶠ z in 𝓝 y, ∀ k, curvatureTerm he u b s n z k = ∑ p ∈ antidiagonal (n + 1),
      ⟪imQ (Pi.single k 1) * (s p.1).2 z, (s p.2).2 z * imQ (direction he u z)⟫)
    (h0 : codifferential he (fun k x => curvatureTerm he u b s n x k) y = 0)
    (hd : ∀ p ≤ n + 1, MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (s p).2 y)
    (hD : ∀ p ≤ n, dirac he u y ((s 0).1 y) ((s p).2 y) (fun i => frameDeriv e i (s p).2 y) =
      ∑ i ∈ (antidiagonal p).filter (·.1 ≠ 0),
        (1 / 2 : ℝ) • (imQ ((s i.1).1 y) * (s i.2).2 y * imQ (direction he u y)))
    (hs : s (n + 1) = (nextForm he u b s n, nextSpinor he u b s n)) :
    dirac he u y ((s 0).1 y) ((s (n + 1)).2 y) (fun i => frameDeriv e i (s (n + 1)).2 y) =
      ∑ i ∈ (antidiagonal (n + 1)).filter (·.1 ≠ 0),
        (1 / 2 : ℝ) • (imQ ((s i.1).1 y) * (s i.2).2 y * imQ (direction he u y)) := by
  set D : ℕ → ℍ[ℝ] := fun p =>
    dirac he u y ((s 0).1 y) ((s p).2 y) (fun i => frameDeriv e i (s p).2 y) with hDdef
  have hmem {p : ℕ × ℕ} (hp : p ∈ antidiagonal (n + 1)) : p.1 ≤ n + 1 ∧ p.2 ≤ n + 1 := by
    rw [Finset.mem_antidiagonal] at hp
    omega
  have hN : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) (fun x => imQ (direction he u x)) y :=
    (imQCLM.contMDiff.comp hdir).mdifferentiableAt (by simp)
  have h1 : ∑ p ∈ antidiagonal (n + 1), ⟪D p.1, (s p.2).2 y * imQ (direction he u y)⟫ = 0 := by
    have h2 := codifferential_congr (he := he) fun k => hF.mono fun z hz => hz k
    rw [h0, codifferential_fun_sum, Finset.sum_congr rfl fun p hp => codifferential_inner_mul
      hdir hn (hd p.1 (hmem hp).1) (hd p.2 (hmem hp).2) ((s 0).1 y), Finset.sum_neg_distrib,
      Finset.sum_add_distrib, eq_comm, neg_eq_zero] at h2
    · have h3 := Finset.Nat.sum_antidiagonal_swap (n := n + 1) (f := fun p : ℕ × ℕ =>
        ⟪D p.1, (s p.2).2 y * imQ (direction he u y)⟫)
      simp only [Prod.fst_swap, Prod.snd_swap] at h3
      simp only [hDdef] at h3 ⊢
      linarith
    · intro p hp k
      have h4 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
          (fun x => imQ (Pi.single k 1) * (s p.1).2 x) y :=
        (ContinuousLinearMap.mul ℝ ℍ[ℝ]
          (imQ (Pi.single k 1))).differentiableAt.comp_mdifferentiableAt (hd _ (hmem hp).1)
      have h5 : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ])
          (fun x => (s p.2).2 x * imQ (direction he u x)) y :=
        ((hd _ (hmem hp).2).hasMFDerivAt.mul' hN.hasMFDerivAt).mdifferentiableAt
      exact (isBoundedBilinearMap_inner (𝕜 := ℝ).differentiableAt _).comp_mdifferentiableAt
        (h4.prodMk_space h5)
  have h6 := inner_sub_sum_eq_zero hn (a := fun p => (s p).1 y) (φ := fun p => (s p).2 y) hD h1
  have h7 : ∑ i ∈ (antidiagonal (n + 1)).filter (·.1 ≠ 0),
      (1 / 2 : ℝ) • (imQ ((s i.1).1 y) * (s i.2).2 y * imQ (direction he u y)) =
      (1 / 2 : ℝ) • (imQ ((s (n + 1)).1 y) * (s 0).2 y * imQ (direction he u y)) +
        (1 / 2 : ℝ) • ∑ i ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
          (imQ ((s i.1).1 y) * (s i.2).2 y * imQ (direction he u y)) := by
    have h8 : (antidiagonal (n + 1)).filter (·.1 ≠ 0) =
        insert (n + 1, 0) ((antidiagonal (n + 1)).filter fun p => p.1 ≠ 0 ∧ p.2 ≠ 0) := by
      ext p
      simp only [Finset.mem_filter, Finset.mem_antidiagonal, Finset.mem_insert, Prod.ext_iff]
      omega
    rw [h8, Finset.sum_insert (by simp), Finset.smul_sum]
  have h8 : imQ ((s (n + 1)).1 y) * (s 0).2 y * imQ (direction he u y) = (2 : ℝ) • D (n + 1) -
      ∑ i ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
          (imQ ((s i.1).1 y) * (s i.2).2 y * imQ (direction he u y)) := by
    rw [h7, inner_sub_left, inner_add_left, real_inner_smul_left, inner_mul_imQ_mul_imQ hn] at h6
    have h9 : ⟪imQ ((s (n + 1)).1 y) * (s 0).2 y, (s 0).2 y⟫ = 0 := by
      have := inner_imQ_mul ((s (n + 1)).1 y) ((s 0).2 y) ((s 0).2 y)
      rw [real_inner_comm] at this ⊢
      linarith
    rw [h9, mul_zero, zero_add, ← inner_sub_left] at h6
    have h10 : ‖(s 0).2 y * imQ (direction he u y)‖ = 1 := by
      rw [norm_mul, hφ, one_mul, norm_imQ hn]
    have h11 : (s (n + 1)).1 y = imCoords (((2 : ℝ) • D (n + 1) -
      ∑ i ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
          (imQ ((s i.1).1 y) * (s i.2).2 y * imQ (direction he u y))) *
            star ((s 0).2 y * imQ (direction he u y))) := by
      simp only [hDdef, hs]
      rfl
    rw [mul_assoc, h11]
    refine imQ_imCoords_mul h10 ?_
    have h12 := congrArg (2 * ·) h6
    simp only [← real_inner_smul_left, smul_sub, smul_smul, mul_zero] at h12
    norm_num at h12
    exact h12
  rw [h7, h8, smul_sub, smul_smul]
  norm_num [hDdef]

omit [IsManifold (𝓡 3) ∞ Y] [T2Space Y] [CompactSpace Y] in
/-- The product of two spinors which are smooth at a point. -/
theorem contMDiffAt_mul {f g : Y → ℍ[ℝ]} (hf : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ f y)
    (hg : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g y) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z => f z * g z) y :=
  (contDiff_mul (𝕜 := ℝ) (𝔸 := ℍ[ℝ])).comp_contMDiffAt (hf.prodMk_space hg)

/-- The next spinor is smooth. -/
theorem contMDiffAt_next (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b) {n : ℕ}
    (h : ∀ p ≤ n, ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (s p).1 z ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s p).2 z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (nextSpinor he u b s n) y := by
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (direction he u x) :=
    imQCLM.contMDiff.comp hdir
  have h0 (p : ℕ) (hp : p ≤ n) := (h p hp).self_of_nhds
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (fun z k =>
      ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0), ⟪imQ (Pi.single k 1) *
      (s p.1).2 z, (s p.2).2 z * imQ (direction he u z)⟫) y := by
    refine contMDiffAt_pi_space.2 fun k => contMDiffAt_finsetSum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    exact (contDiff_inner (𝕜 := ℝ)).comp_contMDiffAt ((contMDiffAt_mul contMDiffAt_const
      (h0 p.1 (by omega)).2).prodMk_space (contMDiffAt_mul (h0 p.2 (by omega)).2 (hN y)))
  have h2 := contMDiffAt_curvatureTerm (b := b) hdir hb n ((h n le_rfl).mono fun z hz => hz.1)
  exact (contDiff_const_smul _).comp_contMDiffAt (contMDiffAt_mul (contMDiffAt_mul
    (imQCLM.contDiff.comp_contMDiffAt (h2.sub h1)) (h0 0 n.zero_le).2) (hN y))

/-- The next one-form is smooth. -/
theorem contMDiffAt_nextForm (hdir : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u)) {n : ℕ}
    (h : ∀ p ≤ n, ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (s p).1 z ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s p).2 z)
    (h' : ∀ᶠ z in 𝓝 y, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (nextSpinor he u b s n) z) :
    ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (nextForm he u b s n) y := by
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (direction he u x) :=
    imQCLM.contMDiff.comp hdir
  have h0 (p : ℕ) (hp : p ≤ n) := (h p hp).self_of_nhds
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun z =>
      ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
        imQ ((s p.1).1 z) * (s p.2).2 z * imQ (direction he u z)) y := by
    refine contMDiffAt_finsetSum fun p hp => ?_
    simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
    exact contMDiffAt_mul (contMDiffAt_mul (imQCLM.contDiff.comp_contMDiffAt (h0 p.1 (by omega)).1)
      (h0 p.2 (by omega)).2) (hN y)
  have h2 := contMDiffAt_dirac hdir ((h 0 n.zero_le).mono fun z hz => hz.1) h'
  have h3 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞
      (fun z => star ((s 0).2 z * imQ (direction he u z))) y :=
    starQuaternionCLM.contDiff.comp_contMDiffAt
      (contMDiffAt_mul (h0 0 n.zero_le).2 (hN y))
  exact imCoords.contDiff.comp_contMDiffAt (contMDiffAt_mul
    (((contDiff_const_smul (2 : ℝ)).comp_contMDiffAt h2).sub h1) h3)

/-- **The expansion of a vacuum.** -/
theorem IsVacuum.exists_series {S : Set Y} {x : MonopoleFloer.Field Y} (hS : IsClosed S)
    (hu : ContMDiff (𝓡 3) ((𝓡 3).prod 𝓘(ℝ, EuclideanSpace ℝ (Fin 3))) ∞
      (fun y => (⟨y, u y⟩ : TangentBundle (𝓡 3) Y))) (hu0 : ∀ y, u y ≠ 0)
    (hb : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ b)
    (hb0 : ∀ y, FrameHodge.codifferential he (fun k x => b x k) y = 0)
    (hx : IsVacuum he u v S x) :
    ∃ (a : ℕ → Y → Fin 3 → ℝ) (φ : ℕ → Y → ℍ[ℝ]), a 0 = x.1 ∧ φ 0 = x.2 ∧
      (∀ n, ContMDiffOn (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (a n) Sᶜ ∧
        ContMDiffOn (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ n) Sᶜ) ∧
      (∀ n, ∀ y ∉ S, ∀ k, (if n = 0 then starCurvature he u (a 0) y k - b y k
          else frameCurl he (fun l x => a n x l) k y) =
        ∑ p ∈ antidiagonal (n + 1), ⟪imQ (Pi.single k 1) * φ p.1 y,
          φ p.2 y * imQ (direction he u y)⟫) ∧
      (∀ n, ∀ y ∉ S, dirac he u y (a 0 y) (φ n y) (fun i => frameDeriv e i (φ n) y) =
        ∑ p ∈ (antidiagonal n).filter (·.1 ≠ 0),
          (1 / 2 : ℝ) • (imQ (a p.1 y) * φ p.2 y * imQ (direction he u y))) ∧
      ∀ U : Set Y, IsOpen U → (∀ y ∈ U \ S, starCurvature he u x.1 y = b y) →
        ∀ n ≠ 0, ∀ y ∈ U \ S, a n y = 0 ∧ φ n y = 0 := by
  have hdir := contMDiff_direction he u hu hu0
  have hn (y : Y) := dotProduct_direction_self he u (hu0 y)
  obtain ⟨s, hs0, hs⟩ := exists_seq_of_next x
    (F := fun s n => (nextForm he u b s n, nextSpinor he u b s n)) next_congr
  have hφ (y : Y) (hy : y ∉ S) : ‖(s 0).2 y‖ = 1 := by rw [hs0, hx.norm_eq_one y hy]
  have hF (n : ℕ) (y : Y) (hy : y ∉ S) (k : Fin 3) :=
    curvatureTerm_eq_sum (he := he) (b := b) (hn y) (hφ y hy) n (by rw [hs]) k
  have hev {p : Y → Prop} (hp : ∀ y ∉ S, p y) (y : Y) (hy : y ∉ S) : ∀ᶠ z in 𝓝 y, p z :=
    (hS.isOpen_compl.eventually_mem hy).mono hp
  have hN : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ fun x => imQ (direction he u x) :=
    imQCLM.contMDiff.comp hdir
  have key (n : ℕ) : (∀ y ∉ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (s n).1 y ∧
      ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s n).2 y) ∧
      ∀ y ∉ S, dirac he u y ((s 0).1 y) ((s n).2 y) (fun i => frameDeriv e i (s n).2 y) =
        ∑ p ∈ (antidiagonal n).filter (·.1 ≠ 0),
          (1 / 2 : ℝ) • (imQ ((s p.1).1 y) * (s p.2).2 y * imQ (direction he u y)) := by
    induction n using Nat.strong_induction_on with
    | _ n ih =>
      obtain _ | n := n
      · refine ⟨fun y hy => ?_, fun y hy => ?_⟩
        · rw [hs0]
          exact ⟨(hx.contMDiffOn_form y hy).contMDiffAt (hS.isOpen_compl.mem_nhds hy),
            (hx.contMDiffOn_spinor y hy).contMDiffAt (hS.isOpen_compl.mem_nhds hy)⟩
        · rw [hs0, hx.dirac_eq_zero y hy]
          simp [Finset.filter_singleton]
      · have h1 : ∀ y ∉ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (s (n + 1)).2 y := by
          intro y hy
          rw [hs]
          exact contMDiffAt_next hdir hb fun p hp =>
            hev (ih p (Nat.lt_succ_of_le hp)).1 y hy
        have h2 : ∀ y ∉ S, ContMDiffAt (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (s (n + 1)).1 y := by
          intro y hy
          rw [hs] at h1 ⊢
          exact contMDiffAt_nextForm hdir (fun p hp => hev (ih p (Nat.lt_succ_of_le hp)).1 y hy)
            (hev h1 y hy)
        refine ⟨fun y hy => ⟨h2 y hy, h1 y hy⟩, fun y hy => ?_⟩
        refine dirac_next hdir (hn y) (hφ y hy) (hev (hF n) y hy) (codifferential_curvatureTerm hdir
          hn hb (hb0 y) n (hev (fun z hz => ((ih n n.lt_succ_self).1 z hz).1) y hy))
          (fun p hp => ?_) (fun p hp => (ih p (Nat.lt_succ_of_le hp)).2 y hy) (hs n)
        obtain rfl | hp := hp.eq_or_lt
        · exact (h1 y hy).mdifferentiableAt (by simp)
        · exact ((ih p hp).1 y hy).2.mdifferentiableAt (by simp)
  refine ⟨fun n => (s n).1, fun n => (s n).2, congrArg Prod.fst hs0,
    congrArg Prod.snd hs0, fun n =>
    ⟨fun y hy => ((key n).1 y hy).1.contMDiffWithinAt,
      fun y hy => ((key n).1 y hy).2.contMDiffWithinAt⟩,
    hF, fun n => (key n).2, fun U hU hUb n => ?_⟩
  have hUS : IsOpen (U \ S) := hU.sdiff hS
  suffices h : n ≠ 0 → ∀ y ∈ U \ S, (s n).1 y = 0 ∧ (s n).2 y = 0 from h
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    obtain _ | n := n
    · simp
    intro _
    have h1 : ∀ y ∈ U \ S, (s (n + 1)).2 y = 0 := by
      intro y hy
      have h2 (k : Fin 3) : curvatureTerm he u b s n y k = 0 := by
        obtain rfl | hn0 := eq_or_ne n 0
        · simp [curvatureTerm, hs0, hUb y hy]
        · rw [curvatureTerm, if_neg hn0, frameCurl_congr he (μ' := fun _ _ => 0) fun l => ?_]
          · simp [frameCurl, frameDeriv_fun_const]
          · filter_upwards [hUS.mem_nhds hy] with z hz
            rw [(ih n n.lt_succ_self hn0 z hz).1, Pi.zero_apply]
      have h3 (k : Fin 3) : ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
          ⟪imQ (Pi.single k 1) * (s p.1).2 y, (s p.2).2 y * imQ (direction he u y)⟫ = 0 := by
        refine Finset.sum_eq_zero fun p hp => ?_
        simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
        rw [(ih p.1 (by omega) hp.2.1 y hy).2, mul_zero, inner_zero_left]
      simp only [hs, nextSpinor, h2, h3, sub_zero]
      rw [show imQ (fun _ => 0) = 0 from map_zero imQCLM, zero_mul, zero_mul, smul_zero]
    refine fun y hy => ⟨?_, h1 y hy⟩
    have h4 : nextSpinor he u b s n =ᶠ[𝓝 y] fun _ => 0 := by
      filter_upwards [hUS.mem_nhds hy] with z hz
      rw [← h1 z hz, hs]
    have h5 (i : Fin 3) : frameDeriv e i (nextSpinor he u b s n) y = 0 := by
      rw [frameDeriv, h4.mfderiv_eq]
      exact frameDeriv_fun_const e i 0 y
    have h6 : ∑ p ∈ (antidiagonal (n + 1)).filter (fun p => p.1 ≠ 0 ∧ p.2 ≠ 0),
        imQ ((s p.1).1 y) * (s p.2).2 y * imQ (direction he u y) = 0 := by
      refine Finset.sum_eq_zero fun p hp => ?_
      simp only [Finset.mem_filter, Finset.mem_antidiagonal] at hp
      rw [(ih p.2 (by omega) hp.2.2 y hy).2, mul_zero, zero_mul]
    simp only [hs, nextForm, h4.eq_of_nhds, h5, h6]
    simp [dirac, spinorDeriv, clifford]

end SeibergWitten.LargeField
