/-
Static solutions of the Seiberg-Witten equations near multiple closed orbits.
-/
import Canon.Lemmas.SeibergWitten.VortexEnd.FittedSection
import Canon.Lemmas.SeibergWitten.VortexEnd.JoinedField
import Canon.Lemmas.SeibergWitten.VortexEnd.TubePatch

/-!
# Static solutions near multiple orbits

A surface that does not move contains cylinders over closed orbits with multiplicities. In a tube
about such an orbit there is a solution of the Seiberg-Witten equations that does not move either.
Off a smaller tube it is close to the explicit field of a normal section of the surface.

## Main results

* `SeibergWitten.VortexEnd.exists_isTubeSection_const`: normal sections near a multiple orbit.
* `SeibergWitten.VortexEnd.IsTubeSection.exists_static`: the solutions.
-/

open Complex Filter Manifold MonopoleFloer Polynomial SeibergWitten.PlaneVortex
open SeibergWitten.VortexLine SeibergWitten.VortexSurface Set Topology
open scoped ContDiff Manifold Matrix Quaternion RealInnerProductSpace

noncomputable section

namespace SeibergWitten.VortexEnd

variable {Y : Type*} [TopologicalSpace Y] [T2Space Y] [CompactSpace Y]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y]
  {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {T : LinearTube e}

/-- **Sections near a multiple orbit.** A positive multiple of a power of the coordinate continues
to the orbit. -/
theorem exists_isTubeSection_const
    (hT : ∀ p : ℝ × ℂ, ‖p.2‖ < T.radius → direction he u (T p) = ![-1, 0, 0]) {s σ : Y → ℍ[ℝ]}
    (hs : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ s) (hσ : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ σ) {f : Y → ℂ}
    (hf : ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ f) {n : ℤ} {k : ℕ} {r d : ℝ} (hr : 0 < r) (hrT : r ≤ T.radius)
    (hd : d < 3 / 4 * T.radius) (hsf : ∀ p : ℝ × ℂ, ‖p.2‖ ≤ 3 / 4 * T.radius → s (T p) =
      orbitSpinor (exp (f (T p)) * (exp (2 * Real.pi * I * n * p.1 / T.period) * p.2 ^ k)))
    (hσs : ∀ p : ℝ × ℂ, r / 2 ≤ ‖p.2‖ → ‖p.2‖ ≤ 3 / 4 * T.radius →
      ∃ c : ℝ, 0 < c ∧ σ (T p) = c • s (T p))
    (ν : ℝ) : ∃ (σ₀ : Y → ℍ[ℝ]) (θ h : Y → ℝ),
      IsTubeSection he u T ν 1 (2 * Real.pi * n / T.period + k * ν) (fun _ : Fin k => 0)
        {q | ‖q.2.2‖ ≤ 3 / 4 * T.radius} (fun _ => σ₀) (fun _ => θ) (fun _ => h) ∧
      ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ ≤ d → σ₀ (T p) = σ (T p) := by
  have hR := T.radius_pos
  have hs0 (p : ℝ × ℂ) (hp : r / 2 ≤ ‖p.2‖) (hp' : ‖p.2‖ ≤ 3 / 4 * T.radius) : s (T p) ≠ 0 := by
    rw [hsf p hp', ← norm_pos_iff, norm_orbitSpinor, norm_pos_iff]
    exact mul_ne_zero (exp_ne_zero _) (mul_ne_zero (exp_ne_zero _)
      (pow_ne_zero k (norm_pos_iff.1 ((half_pos hr).trans_le hp))))
  -- a cut-off function
  have hU : IsOpen (T.image (3 / 4 * T.radius) \ T '' {p | ‖p.2‖ ≤ r / 2}) :=
    (T.isOpen_image he (by linarith)).sdiff (T.isClosed_image_le (by linarith))
  have hK : IsClosed (T '' {p | ‖p.2‖ ≤ d} \ T.image r) :=
    (T.isClosed_image_le (by linarith)).sdiff (T.isOpen_image he hrT)
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_contMDiffMap_zero_one_nhds_of_isClosed (𝓡 3) (n := ⊤)
    hU.isClosed_compl hK (disjoint_compl_left_iff_subset.2 (by
      rintro - ⟨⟨p, hp, rfl⟩, h⟩
      refine ⟨⟨p, (show ‖p.2‖ ≤ d from hp).trans_lt hd, rfl⟩, fun ⟨q, hq, h1⟩ => h ?_⟩
      exact ⟨q, (show ‖q.2‖ ≤ r / 2 from hq).trans_lt (by linarith), h1⟩))
  -- the logarithm of the multiple
  let F (y : Y) : ℝ := ψ y * Real.log (⟪s y, σ y⟫ / ‖s y‖ ^ 2)
  have hF1 (p : ℝ × ℂ) (hp : r / 2 ≤ ‖p.2‖) (hp' : ‖p.2‖ ≤ 3 / 4 * T.radius) :
      ∃ c : ℝ, 0 < c ∧ σ (T p) = c • s (T p) ∧ ⟪s (T p), σ (T p)⟫ / ‖s (T p)‖ ^ 2 = c := by
    obtain ⟨c, hc, h⟩ := hσs p hp hp'
    refine ⟨c, hc, h, ?_⟩
    rw [h, real_inner_smul_right, real_inner_self_eq_norm_sq, mul_div_assoc,
      div_self (pow_ne_zero 2 (norm_ne_zero_iff.2 (hs0 p hp hp'))), mul_one]
  have hF : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ F := fun y => by
    by_cases hy : y ∈ T.image (3 / 4 * T.radius) \ T '' {p | ‖p.2‖ ≤ r / 2}
    · obtain ⟨⟨p, hp, rfl⟩, h1⟩ := hy
      have h2 : r / 2 ≤ ‖p.2‖ := le_of_not_ge fun h => h1 ⟨p, h, rfl⟩
      obtain ⟨c, hc, -, h3⟩ := hF1 p h2 (le_of_lt hp)
      have h4 : ContMDiffAt (𝓡 3) 𝓘(ℝ, ℝ) ∞ (fun y => ⟪s y, σ y⟫ / ‖s y‖ ^ 2) (T p) := by
        have h5 : ContDiffAt ℝ ∞ (fun q : ℍ[ℝ] × ℍ[ℝ] => ⟪q.1, q.2⟫ / ‖q.1‖ ^ 2)
            (s (T p), σ (T p)) :=
          (contDiff_fst.inner ℝ contDiff_snd).contDiffAt.div (contDiff_fst.norm_sq ℝ).contDiffAt
            (pow_ne_zero 2 (norm_ne_zero_iff.2 (hs0 p h2 (le_of_lt hp))))
        exact h5.contMDiffAt.comp (T p) (hs.prodMk_space hσ (T p))
      exact ψ.contMDiff.contMDiffAt.mul
        ((Real.contDiffAt_log.2 (h3.trans_ne hc.ne')).contMDiffAt.comp (T p) h4)
    · exact contMDiffAt_const (c := (0 : ℝ)).congr_of_eventuallyEq
        ((eventually_nhdsSet_iff_forall.1 hψ0 y hy).mono fun z hz => by simp [F, hz])
  refine ⟨fun y => Real.exp (F y) • s y, _, _, isTubeSection_of_log hT (f := fun _ y => f y + F y)
    (hasBoundedDerivs_const he (hf.add (ofRealCLM.contMDiff.comp hF))) fun _ p hp =>
      ⟨(show ‖p.2‖ ≤ _ from hp).trans_lt (by linarith), ?_⟩, fun p hp hp' => ?_⟩
  · rw [hsf p hp, smul_orbitSpinor, ofReal_exp, ← mul_assoc, ← exp_add, add_comm]
    congr 3
    simp only [sheetPolynomial, ofReal_one, Pi.zero_apply, mul_zero, C_0, sub_zero,
      Finset.prod_const, Finset.card_univ, Fintype.card_fin, eval_pow, eval_X, mul_pow]
    rw [← mul_assoc, ← exp_nat_mul, ← exp_add]
    ring_nf
    simp
  · obtain ⟨c, hc, h1, h2⟩ := hF1 p (by linarith) (by linarith)
    have h3 : ψ (T p) = 1 := (eventually_nhdsSet_iff_forall.1 hψ1 (T p) ⟨⟨p, hp', rfl⟩, fun h =>
      (((T.apply_mem_image (by linarith) hrT).1 h).trans_le hp).false⟩).self_of_nhds
    have h4 : F (T p) = Real.log c := by simp only [F, h3, one_mul, h2]
    exact (congrArg (· • s (T p)) ((congrArg Real.exp h4).trans (Real.exp_log hc))).trans h1.symm

variable {v b₀ : Y → Fin 3 → ℝ}

omit [T2Space Y] in
/-- **Static solutions near a multiple orbit.** Where `σ` is not small they are close to its
explicit field. -/
theorem IsTubeSection.exists_static (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
    (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) (hv1 : ∀ y, v y ⬝ᵥ v y = 1)
    (hT : T.IsAdapted he u v b₀) {κ ν : ℝ} (hκ : 0 < κ)
    (hν : ∀ t, T.rotation t = ν ∧ T.shear t = 0) {f : ℂ → ℝ} (hf : IsProfile κ f) {k : ℕ}
    {j r d c : ℝ} {Ω : Set (ℝ × Y)} {σ σ₀ P B : Y → ℍ[ℝ]} {θ h : Y → ℝ} (hc : 0 < c)
    (hdT : d ≤ 3 / 4 * T.radius)
    (hσ : IsNormalSection he u (fun _ => v) Ω (fun _ => σ) (fun _ => P) fun _ => B)
    (hθ : IsTubeSection he u T ν 1 j (fun _ : Fin k => 0) {q | ‖q.2.2‖ ≤ 3 / 4 * T.radius}
      (fun _ => σ₀) (fun _ => θ) fun _ => h)
    (hσ₀ : ∀ p : ℝ × ℂ, r ≤ ‖p.2‖ → ‖p.2‖ ≤ d → σ₀ (T p) = σ (T p) ∧ c ≤ ‖σ (T p)‖) :
    ∃ K C ρ₀ : ℝ, ∀ ρ, ρ₀ ≤ ρ → ∃ A φ : Y → ℍ[ℝ],
      IsNearTubeField he u T κ ν ρ 0 K {q | ‖q.2.2‖ < T.radius} (fun _ => X ^ k)
        (fun _ => potential κ (X ^ k)) (fun _ => A) (fun _ => φ) ∧
      (∀ S, IsPatchField he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) C ρ S
        (univ ×ˢ T.image T.radius) (fun _ => A) fun _ => φ) ∧
      ∀ t (p : ℝ × ℂ), r < ‖p.2‖ → ‖p.2‖ < d →
        ‖A (T p) - vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t (T p)‖ ≤ C / ρ ∧
          ‖φ (T p) - vortexSpinor κ f ρ (fun _ => σ) (fun _ => B) t (T p)‖ ≤ C / ρ := by
  have hR := T.radius_pos
  have ha := isSheets_zero k T.period (1 * ν * T.period) (-2)
  obtain ⟨C₁, ε₁, S₁, hε₁, -, h1⟩ := ha.exists_norm_tubeForm_le hκ ν j (.inl rfl)
  obtain ⟨C₂, ρ₂, h2⟩ := hθ.exists_norm_sub_tubeForm_le hn hn1 hv hv1 hT hκ hν hf (.inl rfl) ha hc
    one_pos hσ
  obtain ⟨K, hK⟩ := hθ.exists_abs_pathDerivs_le
  refine ⟨max K |j|, |C₁| + |C₂| + 8 * |K|, max ρ₂ 1, fun ρ hρ => ?_⟩
  obtain ⟨hρ2, hρ1⟩ := max_le_iff.1 hρ
  have hρ0 : 0 < ρ := one_pos.trans_le hρ1
  obtain ⟨A, φ, h4⟩ := ha.exists_solution hT hn hν hκ.le (.inl rfl) hθ.exp_eq
    (isNearPotential_core k ρ T.period (1 * ν * T.period) (-2) hκ zero_le_one)
    (isEndVortex_core k ρ (-2) hκ) (θ := fun _ => θ) hθ.contMDiff_phase
  simp only [sheetPolynomial_zero] at h4
  -- the solution does not move
  have h5 (t : ℝ) (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) :
      A 0 (T p) = tubeForm ν j ρ (fun _ => potential κ (X ^ k)) t p -
        2 * pathGradient e (fun _ => θ) t (T p) ∧
      φ 0 (T p) = spinorSMul (direction he u (T p)) (exp (θ (T p) * I))
        (tubeSpinor κ ν j ρ (fun _ => X ^ k) (fun _ => potential κ (X ^ k)) t p) := by
    obtain ⟨h6, h7, -⟩ := h4 0 p (by norm_num) hp
    refine ⟨h6.trans ?_, h7⟩
    rw [tubeForm_const ν j ρ _ 0 t]
    simp only [pathGradient, VortexSurface.pathDeriv, deriv_const]
  have h6 (p : ℝ × ℂ) (hp : ‖p.2‖ < T.radius) : ∀ᶠ q : ℝ × Y in 𝓝 (0, T p),
      A q.1 q.2 = A 0 q.2 ∧ φ q.1 q.2 = φ 0 q.2 := by
    filter_upwards [prod_mem_nhds (Ioi_mem_nhds (show (-2 : ℝ) < 0 by norm_num))
      ((T.isOpen_image he le_rfl).mem_nhds ⟨p, hp, rfl⟩)] with q ⟨hq, p', hp', hqp⟩
    obtain ⟨h6, h7, -⟩ := h4 q.1 p' (by rwa [one_mul]) hp'
    rw [← hqp, h6, h7]
    exact ⟨(h5 q.1 p' hp').1.symm, (h5 q.1 p' hp').2.symm⟩
  have h7 {F : ℝ → Y → ℍ[ℝ]} (t : ℝ) {y : Y}
      (h : ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => F q.1 q.2) (0, y)) :
      ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℍ[ℝ]) ∞ (fun q : ℝ × Y => F 0 q.2) (t, y) :=
    h.comp (t, y) (f := fun q : ℝ × Y => ((0 : ℝ), q.2)) (contMDiffAt_const.prodMk contMDiffAt_snd)
  refine ⟨A 0, φ 0, ⟨j, fun _ => θ, le_max_right _ _, fun _ => ?_, hθ.contMDiff_phase,
    fun l hl s y => (hK l hl s y).trans (le_max_left _ _), fun s p hp => ?_⟩,
    fun S => ⟨?_, ?_, ?_, fun _ _ _ _ _ => ⟨rfl, rfl⟩⟩, fun t p hp hp' => ?_⟩
  · rw [natDegree_X_pow]
    exact hθ.exp_eq
  · obtain ⟨h8, h9⟩ := h5 s p hp
    exact ⟨(norm_sub_eq_zero_iff.2 h8).le, (norm_sub_eq_zero_iff.2 h9).le⟩
  · rintro ⟨t, -⟩ ⟨-, p, hp, rfl⟩
    obtain ⟨-, -, h8, h9, -⟩ := h4 0 p (by norm_num) hp
    exact ⟨h7 t h8, h7 t h9⟩
  · rintro ⟨t, -⟩ ⟨-, p, hp, rfl⟩
    obtain ⟨h8, h9⟩ := h5 (max S₁ 0 + 1) p hp
    obtain ⟨h10, h11⟩ := h1 ρ (max S₁ 0) _ hρ1 (le_max_left _ _) (isNearPotential_core k ρ T.period
      (1 * ν * T.period) (max S₁ 0) hκ hε₁.le) (max S₁ 0 + 1) p (by simp)
    simp only [sheetPolynomial_zero] at h11
    constructor
    · refine (congrArg norm h8).trans_le ((norm_sub_le _ _).trans ((add_le_add h10
        (norm_two_mul_pathGradient_le fun k => hK [k] (by simp) _ (T p))).trans ?_))
      have h12 := mul_le_mul_of_nonneg_right (le_abs_self C₁) hρ0.le
      have h13 := le_mul_of_one_le_right (show 0 ≤ |C₂| + 8 * |K| by positivity) hρ1
      linarith [le_abs_self K, abs_nonneg C₂]
    · refine (congrArg norm h9).trans_le ((norm_spinorSMul (sum_sq_eq_one (hn1 _))
        (norm_exp_ofReal_mul_I _) _).trans_le (h11.trans (mul_le_mul_of_nonneg_right ?_ hρ0.le)))
      linarith [le_abs_self C₁, abs_nonneg C₂, abs_nonneg K]
  · rintro ⟨t, -⟩ ⟨-, p, hp, rfl⟩
    obtain ⟨-, -, -, -, h8⟩ := h4 0 p (by norm_num) hp
    have h9 := pathError_congr (he := he) (u := u) (w := fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y)
      (A := A) (A' := fun _ => A 0) (φ := φ) (φ' := fun _ => φ 0)
      ((h6 p hp).mono fun q hq => hq.1) ((h6 p hp).mono fun q hq => hq.2)
    have h10 : pathError he u (fun _ y => (2 * κ * ρ ^ 2) • v y - b₀ y) (fun _ => A 0)
        (fun _ => φ 0) t (T p) = 0 := by
      rw [← h8, h9]
      simp only [pathError, pathCurvature, pathDirac, deriv_const]
    exact (norm_eq_zero.2 h10).trans_le (by positivity)
  · have hp1 : ‖p.2‖ < T.radius := by linarith
    obtain ⟨h8, h9⟩ := h5 0 p hp1
    obtain ⟨h10, h11⟩ := h2 ρ _ hρ2 (isNearPotential_core k ρ T.period (1 * ν * T.period) (-2) hκ
      zero_le_one) (isEndVortex_core k ρ (-2) hκ) 0 p (by norm_num) hp1 (by
        filter_upwards [continuous_snd.snd.norm.continuousAt.eventually (Ioo_mem_nhds hp hp')]
          with x hx using ⟨hx.2.le.trans hdT, (hσ₀ x.2 hx.1.le hx.2.le).1⟩) (hσ₀ p hp.le hp'.le).2
    simp only [sheetPolynomial_zero] at h11
    have h12 : vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) t (T p) =
        vortexForm he u (fun _ => v) f ρ (fun _ => P) (fun _ => σ) 0 (T p) := by
      simp only [vortexForm, pathGradient, VortexSurface.pathDeriv, pathDirac, deriv_const]
    have h13 : C₂ / ρ ≤ (|C₁| + |C₂| + 8 * |K|) / ρ := by
      gcongr
      linarith [le_abs_self C₂, abs_nonneg C₁, abs_nonneg K]
    rw [h12, h8, h9, norm_sub_rev, norm_sub_rev (spinorSMul _ _ _)]
    exact ⟨h10.trans h13, h11.trans h13⟩

end SeibergWitten.VortexEnd
