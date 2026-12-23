/-
A difference of points in a framing standard at infinity.
-/
import Canon.Lemmas.Manifold.DifferentialForm.Pullback
import Canon.Lemmas.Manifold.Propagator.EndField
import Mathlib.Analysis.Calculus.ContDiff.RCLike

/-!
# The direction map of a framed end

For a framing standard at infinity of a compact three-manifold there is a map `G` of pairs of
points to three-space, changing sign with their exchange, that is the difference of the end field
where one of the points is near infinity and has the framing as inverse differential along the
diagonal.  It is not zero on the pairs of distinct points of a neighbourhood of the diagonal and
of the two lines at infinity.

## Main results

* `Manifold.IsStandardAtInfinity.exists_directionMap`: the map and the neighbourhood.
-/

open Set Filter Function Metric
open scoped Manifold ContDiff Topology

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

/-- Three-space. -/
private abbrev E₃ : Type := EuclideanSpace ℝ (Fin 3)

/-- A function of two variables that vanishes on the diagonal and has injective derivative in the
second variable vanishes only there, near a point of the diagonal. -/
theorem eventually_eq_of_eq_zero_of_fderiv_injective {P F : Type*} [NormedAddCommGroup P]
    [NormedSpace ℝ P] [FiniteDimensional ℝ P] [NormedAddCommGroup F] [NormedSpace ℝ F]
    {g : P × P → F} {a : P} (hg : ContDiffAt ℝ ∞ g (a, a)) (h0 : ∀ᶠ z in 𝓝 a, g (z, z) = 0)
    (hd : ∀ u, fderiv ℝ (fun w => g (a, w)) a u = 0 → u = 0) :
    ∀ᶠ p in 𝓝 (a, a), g p = 0 → p.1 = p.2 := by
  set L := fderiv ℝ g (a, a)
  have hL : HasStrictFDerivAt g L (a, a) := hg.hasStrictFDerivAt (by simp)
  have hB : fderiv ℝ (fun w => g (a, w)) a = L.comp (ContinuousLinearMap.inr ℝ P P) :=
    (hL.hasFDerivAt.comp a (hasFDerivAt_prodMk_right a a)).fderiv
  set B := L.comp (ContinuousLinearMap.inr ℝ P P)
  obtain ⟨K, hK, hKB⟩ := B.toLinearMap.exists_antilipschitzWith (LinearMap.ker_eq_bot'.2
    fun u hu => hd u (by rw [hB]; exact hu))
  have hK' : (0 : ℝ) < K := by exact_mod_cast hK
  have hlo := Asymptotics.isLittleO_iff.1 hL.isLittleO (c := (2 * (K : ℝ))⁻¹) (by positivity)
  have hm : Tendsto (fun p : P × P => ((p, (p.1, p.1)) : (P × P) × (P × P))) (𝓝 (a, a))
      (𝓝 ((a, a), (a, a))) :=
    (continuous_id.prodMk (continuous_fst.prodMk continuous_fst)).tendsto' _ _ rfl
  filter_upwards [hm.eventually hlo,
    (continuous_fst.tendsto' (a, a) a rfl).eventually h0] with p hp hz hgp
  have hsub : p - (p.1, p.1) = ContinuousLinearMap.inr ℝ P P (p.2 - p.1) := by
    ext <;> simp
  rw [hgp, hz, sub_self, zero_sub, norm_neg, hsub] at hp
  have hn : ‖ContinuousLinearMap.inr ℝ P P (p.2 - p.1)‖ = ‖p.2 - p.1‖ := by
    simp [Prod.norm_def]
  rw [hn, show L (ContinuousLinearMap.inr ℝ P P (p.2 - p.1)) = B (p.2 - p.1) from rfl] at hp
  have h1 := hKB.le_mul_norm (map_zero B.toLinearMap) (p.2 - p.1)
  have h2 : ‖p.2 - p.1‖ ≤ 1 / 2 * ‖p.2 - p.1‖ := by
    calc ‖p.2 - p.1‖ ≤ K * ‖B (p.2 - p.1)‖ := h1
      _ ≤ K * ((2 * (K : ℝ))⁻¹ * ‖p.2 - p.1‖) := by gcongr
      _ = 1 / 2 * ‖p.2 - p.1‖ := by field_simp
  have h3 : ‖p.2 - p.1‖ = 0 := by linarith [norm_nonneg (p.2 - p.1)]
  exact (sub_eq_zero.1 (norm_eq_zero.1 h3)).symm

/-- The cut-off inversion is no longer than the inversion. -/
theorem norm_cutInversion_le (r : ℝ) (w : E₃) : ‖cutInversion r w‖ ≤ ‖w‖⁻¹ := by
  rw [cutInversion, norm_smul, Real.norm_eq_abs,
    abs_of_nonneg (Real.smoothTransition.nonneg _), EuclideanGeometry.inversion_def]
  simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, norm_smul, norm_pow,
    norm_div, norm_one, norm_norm]
  rcases eq_or_ne w 0 with rfl | hw
  · simp
  · refine (mul_le_of_le_one_left (by positivity) (Real.smoothTransition.le_one _)).trans_eq ?_
    field_simp

variable {M : Type*} [TopologicalSpace M] [ChartedSpace E₃ M] [IsManifold (𝓡 3) ∞ M]
  {o : Orientation (𝓡 3) M} {e : E₃ → M} {r : ℝ}
  {τ : (p : M) → E₃ ≃ₗ[ℝ] TangentSpace (𝓡 3) p}

omit [IsManifold (𝓡 3) ∞ M] in
/-- In a parametrisation, a map whose differential in the second point on the diagonal inverts the
framing has as second partial derivative there the framed coordinates of the differential of the
parametrisation. -/
theorem fderiv_comp_eq_symm_mfderiv {G : M × M → E₃} {ψ : E₃ → M} {z : E₃}
    (hG : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ G (ψ z, ψ z))
    (hd : ∀ v : E₃, mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (ψ z, y)) (ψ z) (τ (ψ z) v) = v)
    (hψ : ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ ψ z) (u : E₃) :
    fderiv ℝ (fun w => G (ψ z, ψ w)) z u =
      (τ (ψ z)).symm (mfderiv 𝓘(ℝ, E₃) (𝓡 3) ψ z u) := by
  have h1 : ContMDiffAt (𝓡 3) 𝓘(ℝ, E₃) ∞ (fun y => G (ψ z, y)) (ψ z) :=
    hG.comp (ψ z) (contMDiffAt_const.prodMk contMDiffAt_id)
  have hc := mfderiv_comp z (h1.mdifferentiableAt (by simp)) (hψ.mdifferentiableAt (by simp))
  rw [← mfderiv_eq_fderiv]
  refine (congrArg (fun L => L u) hc).trans ?_
  obtain ⟨v, hv⟩ : ∃ v, mfderiv 𝓘(ℝ, E₃) (𝓡 3) ψ z u = τ (ψ z) v :=
    ⟨_, ((τ (ψ z)).apply_symm_apply _).symm⟩
  show mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (ψ z, y)) (ψ z) (mfderiv 𝓘(ℝ, E₃) (𝓡 3) ψ z u) = _
  rw [hv, LinearEquiv.symm_apply_apply]
  exact hd v

namespace IsStandardAtInfinity

/-- The image of a small ball is an open neighbourhood of infinity. -/
theorem isOpen_image_ball (h : IsStandardAtInfinity o e r τ) {ρ : ℝ} (hρ : ρ ≤ r) :
    IsOpen (e '' ball 0 ρ) :=
  h.1.isOpen_image isOpen_ball (ball_subset_ball (hρ.trans h.2.2.1))

/-- A point other than infinity at which the end field agrees with its value at a point very
near infinity is that point. -/
theorem eq_of_invertedEndField_eq (h : IsStandardAtInfinity o e r τ) {x y : M} (hx : x ≠ e 0)
    (hy : y ≠ e 0) (hxB : x ∈ e '' ball 0 (r / 16))
    (hJ : invertedEndField e r x = invertedEndField e r y) :
    x = y := by
  have hr := h.2.1
  obtain ⟨w, hw, rfl⟩ := hxB
  rw [mem_ball_zero_iff] at hw
  have hw0 : w ≠ 0 := fun h0 => hx (by rw [h0])
  have hwn : 0 < ‖w‖ := norm_pos_iff.2 hw0
  rw [h.invertedEndField_apply (by linarith)] at hJ
  have hbig : 16 / r < ‖EuclideanGeometry.inversion (0 : E₃) 1 w‖ := by
    rw [EuclideanGeometry.inversion_def]
    simp only [vsub_eq_sub, sub_zero, vadd_eq_add, add_zero, dist_zero_right, norm_smul, norm_pow,
      norm_div, norm_one, norm_norm]
    field_simp
    nlinarith
  by_cases hyB : y ∈ e '' ball 0 1
  · obtain ⟨u, hu, rfl⟩ := hyB
    rw [invertedEndField, h.1.endExtension_apply _ hu] at hJ
    have hu0 : u ≠ 0 := fun h0 => hy (by rw [h0])
    by_cases hur : ‖u‖ ≤ r / 4
    · rw [cutInversion_of_le hr hur] at hJ
      rw [EuclideanGeometry.inversion_injective (0 : E₃) one_ne_zero hJ]
    · have h2 : ‖u‖⁻¹ ≤ 16 / r := by
        rw [not_le] at hur
        rw [show (16 : ℝ) / r = (r / 16)⁻¹ by rw [inv_div]]
        exact inv_anti₀ (by positivity) (by linarith)
      have h3 := (norm_cutInversion_le r u).trans h2
      rw [← hJ] at h3
      linarith
  · rw [invertedEndField, endExtension, if_neg hyB] at hJ
    rw [hJ, norm_zero] at hbig
    exact absurd hbig (not_lt.2 (by positivity))

variable [T2Space M] [CompactSpace M]

/-- **The direction map**: a map of pairs of points to three-space that changes sign with their
exchange, is smooth away from infinity, is the difference of the end field where one point is very
near infinity, has the inverse of the framing as differential in the second point on the diagonal,
and is not zero at the pairs of distinct finite points of a symmetric neighbourhood of the
diagonal and of the lines at infinity. -/
theorem exists_directionMap (h : IsStandardAtInfinity o e r τ) :
    ∃ (G : M × M → E₃) (R : Set (M × M)),
      (∀ p : M × M, p.1 ≠ e 0 → p.2 ≠ e 0 →
        ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ G p) ∧
      (∀ p : M × M, G p.swap = -G p) ∧
      (∀ x y : M, x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
        G (x, y) = invertedEndField e r y - invertedEndField e r x) ∧
      (∀ x, x ≠ e 0 → ∀ v : E₃,
        mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v) ∧
      IsOpen R ∧ (∀ p, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R) ∧ (∀ p ∈ R, p.swap ∈ R) ∧
      ∀ p ∈ R, p.1 ≠ p.2 → p.1 ≠ e 0 → p.2 ≠ e 0 → G p ≠ 0 := by
  have hr := h.2.1
  obtain ⟨n, ι, hι, -, hιd⟩ := exists_embedding_euclidean_of_compact (I := 𝓡 3) (M := M)
  obtain ⟨C, hC, hCd⟩ := h.exists_completion hι hιd
  let ρ : ContDiffBump (0 : E₃) := ⟨r / 16, r / 8, by positivity, by linarith⟩
  let μ : M → ℝ := fun x => 1 - endExtension e ρ x
  have hμs : ContMDiff (𝓡 3) 𝓘(ℝ, ℝ) ∞ μ := fun x => contMDiffAt_const.sub
    (h.1.contMDiffAt_endExtension (R := r / 8) (by linarith [h.2.2.1])
      (fun w _ hw => ρ.zero_of_le_dist (by
        rw [mem_closedBall_zero_iff, not_le] at hw
        rw [dist_zero_right]
        exact hw.le)) fun w _ _ => ρ.contDiff.contDiffAt)
  have hμ0 : ∀ x ∈ e '' ball 0 (r / 16), μ x = 0 := by
    rintro _ ⟨w, hw, rfl⟩
    show 1 - endExtension e ρ (e w) = 0
    rw [h.1.endExtension_apply _ (h.mem_ball ((mem_ball_zero_iff.1 hw).trans (by linarith))),
      ρ.one_of_mem_closedBall (ball_subset_closedBall hw), sub_self]
  let G : M × M → E₃ := fun p => invertedEndField e r p.2 - invertedEndField e r p.1 +
    (μ p.1 * μ p.2 / 2) • (C p.1 + C p.2) (ι p.2 - ι p.1)
  have hGB : ∀ x y : M, x ∈ e '' ball 0 (r / 16) ∨ y ∈ e '' ball 0 (r / 16) →
      G (x, y) = invertedEndField e r y - invertedEndField e r x := by
    intro x y hxy
    show _ + (μ x * μ y / 2) • _ = _
    rcases hxy with hx | hy
    · simp [hμ0 x hx]
    · simp [hμ0 y hy]
  have hsm : ∀ p : M × M, p.1 ≠ e 0 → p.2 ≠ e 0 →
      ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ G p := by
    intro p h1 h2
    have f1 : ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ Prod.fst p := contMDiffAt_fst
    have f2 : ContMDiffAt ((𝓡 3).prod (𝓡 3)) (𝓡 3) ∞ Prod.snd p := contMDiffAt_snd
    exact (((h.contMDiffAt_invertedEndField h2).comp p f2).sub ((h.contMDiffAt_invertedEndField
      h1).comp p f1)).add
      (((((hμs _).comp p f1).mul ((hμs _).comp p f2)).div_const 2).smul
        ((((hC _).comp p f1).add ((hC _).comp p f2)).clm_apply
          (((hι _).comp p f2).sub ((hι _).comp p f1))))
  have hanti : ∀ p : M × M, G p.swap = -G p := by
    rintro ⟨x, y⟩
    simp only [G, Prod.swap_prod_mk, map_sub, add_apply]
    module
  have hdiag : ∀ x, x ≠ e 0 → ∀ v : E₃,
      mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x (τ x v) = v := by
    intro x hx v
    by_cases hxB : x ∈ e '' ball 0 (r / 16)
    · have hev : (fun y => G (x, y)) =ᶠ[𝓝 x] fun y =>
          invertedEndField e r y - invertedEndField e r x :=
        Eventually.of_forall fun y => hGB x y (Or.inl hxB)
      rw [hev.mfderiv_eq]
      obtain ⟨w, hw, rfl⟩ := hxB
      have := h.mfderiv_invertedEndField (fun h0 => hx (by rw [h0]))
        ((mem_ball_zero_iff.1 hw).trans (by linarith)) v
      have hd := ((h.contMDiffAt_invertedEndField hx).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (invertedEndField e r (e w)) (e w))
      rw [show mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y =>
          invertedEndField e r y - invertedEndField e r (e w)) (e w) = _
        from hd.mfderiv]
      exact (congrArg (fun L => L (τ (e w) v)) (sub_zero
        (mfderiv (𝓡 3) 𝓘(ℝ, E₃) (invertedEndField e r) (e w)))).trans this
    · have dJ := ((h.contMDiffAt_invertedEndField hx).mdifferentiableAt (by simp)).hasMFDerivAt.sub
        (hasMFDerivAt_const (invertedEndField e r x) x)
      have dι := (((hι x).mdifferentiableAt (by simp)).hasMFDerivAt).sub
        (hasMFDerivAt_const (ι x) x)
      have da : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℝ) (fun y => μ x * μ y / 2) x :=
        ((contMDiffAt_const.mul (hμs x)).div_const 2).mdifferentiableAt (by simp)
      have dA : MDifferentiableAt (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] E₃)
          (fun y => C x + C y) x := (contMDiffAt_const.add (hC x)).mdifferentiableAt (by simp)
      let Φ : ℝ × (EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) × EuclideanSpace ℝ (Fin n) → E₃ :=
        fun q => q.1 • q.2.1 q.2.2
      let q₀ : ℝ × (EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) × EuclideanSpace ℝ (Fin n) :=
        (μ x * μ x / 2, C x + C x, ι x - ι x)
      have hΦ : HasFDerivAt Φ _ q₀ := (hasFDerivAt_fst (𝕜 := ℝ) (p := q₀)).smul
        (((hasFDerivAt_snd (𝕜 := ℝ) (p := q₀)).fst).clm_apply
          ((hasFDerivAt_snd (𝕜 := ℝ) (p := q₀)).snd))
      have hd := dJ.add (HasMFDerivAt.comp (I := 𝓡 3) (f := fun y =>
        ((μ x * μ y / 2, C x + C y, ι y - ι x) :
          ℝ × (EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) × EuclideanSpace ℝ (Fin n))) x
        hΦ.hasMFDerivAt ⟨da.hasMFDerivAt.1.prodMk (dA.hasMFDerivAt.1.prodMk dι.1),
          da.hasMFDerivAt.2.prodMk (dA.hasMFDerivAt.2.prodMk dι.2)⟩)
      rw [show mfderiv (𝓡 3) 𝓘(ℝ, E₃) (fun y => G (x, y)) x = _ from hd.mfderiv]
      let ξ : TangentSpace (𝓡 3) x := τ x v
      let vJ : E₃ := mfderiv (𝓡 3) 𝓘(ℝ, E₃) (invertedEndField e r) x ξ
      let vι : EuclideanSpace ℝ (Fin n) := mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n)) ι x ξ
      let va : ℝ := mfderiv (𝓡 3) 𝓘(ℝ, ℝ) (fun y => μ x * μ y / 2) x ξ
      let vA : EuclideanSpace ℝ (Fin n) →L[ℝ] E₃ :=
        mfderiv (𝓡 3) 𝓘(ℝ, EuclideanSpace ℝ (Fin n) →L[ℝ] E₃) (fun y => C x + C y) x ξ
      show (vJ - 0) + ((μ x * μ x / 2) • ((C x + C x) (vι - 0) + vA (ι x - ι x)) +
        va • (C x + C x) (ι x - ι x)) = v
      have hC' : C x vι = v - vJ := hCd x hx v
      simp only [sub_self, map_zero, smul_zero, add_zero, sub_zero, add_apply, hC']
      suffices hμ : (μ x * μ x) • (v - vJ) = v - vJ by
        calc vJ + (μ x * μ x / 2) • (v - vJ + (v - vJ))
            = vJ + (μ x * μ x) • (v - vJ) := by module
          _ = v := by rw [hμ]; abel
      by_cases hx4 : x ∈ e '' ball 0 (r / 4)
      · obtain ⟨w, hw, rfl⟩ := hx4
        have : vJ = v := h.mfderiv_invertedEndField (fun h0 => hx (by rw [h0]))
          (mem_ball_zero_iff.1 hw) v
        rw [this, sub_self, smul_zero]
      · have : μ x = 1 := by
          show 1 - endExtension e ρ x = 1
          have hz : endExtension e ρ x = 0 := by
            refine (h.1.endExtension_eventuallyEq_zero (R := r / 8) (by linarith [h.2.2.1])
              (fun w _ hw => ρ.zero_of_le_dist (by
                rw [mem_closedBall_zero_iff, not_le] at hw
                rw [dist_zero_right]
                exact hw.le)) (fun hm => hx4 ?_)).self_of_nhds
            exact image_mono (closedBall_subset_ball (by linarith)) hm
          rw [hz, sub_zero]
        rw [this, mul_one, one_smul]
  let R₀ : Set (M × M) := interior {p | p.1 ≠ p.2 → p.1 ≠ e 0 → p.2 ≠ e 0 → G p ≠ 0}
  have hline : ∀ p : M × M, p.1 ∈ e '' ball 0 (r / 16) ∨ p.2 ∈ e '' ball 0 (r / 16) →
      p ∈ R₀ := by
    have hB := h.isOpen_image_ball (ρ := r / 16) (by linarith)
    intro p hp
    refine mem_interior.2 ⟨{q | q.1 ∈ e '' ball 0 (r / 16) ∨ q.2 ∈ e '' ball 0 (r / 16)}, ?_,
      (hB.preimage continuous_fst).union (hB.preimage continuous_snd), hp⟩
    rintro ⟨x, y⟩ (hx | hy) hne h1 h2 hG
    · rw [hGB x y (Or.inl hx), sub_eq_zero] at hG
      exact hne (h.eq_of_invertedEndField_eq h1 h2 hx hG.symm)
    · rw [hGB x y (Or.inr hy), sub_eq_zero] at hG
      exact hne (h.eq_of_invertedEndField_eq h2 h1 hy hG).symm
  refine ⟨G, R₀ ∩ Prod.swap ⁻¹' R₀, hsm, hanti, hGB, hdiag,
    isOpen_interior.inter (isOpen_interior.preimage continuous_swap), ?_,
    fun p hp => ⟨hp.2, by simpa using hp.1⟩, fun p hp => interior_subset hp.1⟩
  have h0 : e 0 ∈ e '' ball 0 (r / 16) := mem_image_of_mem e (mem_ball_self (by positivity))
  have hD : ∀ p : M × M, p.1 = p.2 ∨ p.1 = e 0 ∨ p.2 = e 0 → p ∈ R₀ := by
    rintro ⟨x, y⟩ (hxy | hx | hy)
    · obtain rfl : x = y := hxy
      by_cases hx0 : x = e 0
      · exact hline _ (Or.inl (by rw [hx0]; exact h0))
      · set φ := extChartAt (𝓡 3) x with hφ
        have hxs : x ∈ φ.source := mem_extChartAt_source x
        have hψ : ContMDiffAt 𝓘(ℝ, E₃) (𝓡 3) ∞ φ.symm (φ x) :=
          (contMDiffOn_extChartAt_symm x).contMDiffAt
            ((isOpen_extChartAt_target x).mem_nhds (φ.map_source hxs))
        have hψx : φ.symm (φ x) = x := φ.left_inv hxs
        have hg : ContDiffAt ℝ ∞ (fun q : E₃ × E₃ => G (φ.symm q.1, φ.symm q.2)) (φ x, φ x) := by
          have hgp : ContMDiffAt ((𝓡 3).prod (𝓡 3)) 𝓘(ℝ, E₃) ∞ G (φ.symm (φ x), φ.symm (φ x)) :=
            hsm _ (by rw [hψx]; exact hx0) (by rw [hψx]; exact hx0)
          have hf : ContMDiffAt 𝓘(ℝ, E₃ × E₃) ((𝓡 3).prod (𝓡 3)) ∞
              (fun q : E₃ × E₃ => (φ.symm q.1, φ.symm q.2)) (φ x, φ x) :=
            (hψ.comp (φ x, φ x) contDiffAt_fst.contMDiffAt).prodMk
              (hψ.comp (φ x, φ x) contDiffAt_snd.contMDiffAt)
          exact contMDiffAt_iff_contDiffAt.1
            (ContMDiffAt.comp (g := G) (f := fun q : E₃ × E₃ => (φ.symm q.1, φ.symm q.2))
              (φ x, φ x) hgp hf)
        have hGxx : ∀ y, G (y, y) = 0 := fun y => by
          simp [G]
        have hinj := eventually_eq_of_eq_zero_of_fderiv_injective hg
          (Eventually.of_forall fun z => hGxx _) fun u hu => by
            have hd := fderiv_comp_eq_symm_mfderiv (τ := τ) (G := G) (ψ := φ.symm) (z := φ x)
              (hsm _ (by rw [hψx]; exact hx0) (by rw [hψx]; exact hx0))
              (fun v => hdiag _ (by rw [hψx]; exact hx0) v) hψ u
            rw [hu, eq_comm, LinearEquiv.map_eq_zero_iff] at hd
            have hk := mfderivWithin_extChartAt_symm_eq_tangentCoordChange (I := 𝓡 3)
              (x₀ := x) (x := x) (by simp)
            rw [ModelWithCorners.range_eq_univ, mfderivWithin_univ, ← hφ] at hk
            rw [hk] at hd
            exact (tangentCoordChange_self hxs).symm.trans hd
        have hc : Tendsto (fun p : M × M => (φ p.1, φ p.2)) (𝓝 (x, x)) (𝓝 (φ x, φ x)) :=
          (ContinuousAt.comp (g := φ) (f := Prod.fst) (x := ((x, x) : M × M))
            (continuousAt_extChartAt x) continuousAt_fst).prodMk_nhds
            (ContinuousAt.comp (g := φ) (f := Prod.snd) (x := ((x, x) : M × M))
              (continuousAt_extChartAt x) continuousAt_snd)
        have hs : ∀ᶠ p : M × M in 𝓝 (x, x), p.1 ∈ φ.source ∧ p.2 ∈ φ.source :=
          (((isOpen_extChartAt_source x).prod (isOpen_extChartAt_source x))).mem_nhds ⟨hxs, hxs⟩
        refine mem_interior_iff_mem_nhds.2 ?_
        filter_upwards [hc.eventually hinj, hs] with p hp hps hne _ _ hG
        refine hne (φ.injOn hps.1 hps.2 (hp ?_))
        simpa [φ.left_inv hps.1, φ.left_inv hps.2] using hG
    · exact hline _ (Or.inl (by rw [show x = e 0 from hx]; exact h0))
    · exact hline _ (Or.inr (by rw [show y = e 0 from hy]; exact h0))
  exact fun p hp => ⟨hD p hp, hD _ (by rcases hp with h' | h' | h' <;> simp [h'])⟩

end IsStandardAtInfinity

end Manifold

end
