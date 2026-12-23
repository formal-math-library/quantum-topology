/-
Unknots that bound discs in a level, and planar unknots.
-/
import Canon.Lemmas.Links5.Proofs.Cerf.Framings
import Canon.Lemmas.Links5.Proofs.Cerf.LevelIsotopy
import Canon.Lemmas.Links5.Proofs.Cerf.Normals
import Canon.Lemmas.Manifold.RadialSqueeze
import Canon.QuantumInvariant.Dichromatic.Proofs.Invariance.Births.Planar

/-!
# Unknots that bound discs

A tube whose core bounds a disc in the level, and which is framed by this disc, shrinks in the disc
to the planar unknot of a small cylinder about the centre of the disc.

## Main results

* `Links5.Cerf.isTubeSystem_planar`: the planar unknot of a cylinder as a tube.
* `Links5.Cerf.exists_isotopic_planar`: a tube framed by a disc is isotopic to a planar unknot.
-/

open Set Filter Function Metric Manifold HandleCalculus.Cerf
open scoped Manifold ContDiff Topology Real

noncomputable section

namespace Links5.Cerf

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 4)) M] {h : M → ℝ}
  {m : ℕ} {T : Fin m → ℝ × ℂ → M}

/-- The domain of a born unknot is open. -/
theorem isOpen_unknotDomain : IsOpen unknotDomain :=
  (isOpen_lt continuous_fst.norm continuous_const).inter
    (isOpen_lt continuous_snd.abs continuous_const)

/-- A planar tube of radius less than two lies in the domain of a born unknot. -/
theorem planarTube_mem_unknotDomain_of_lt {w : ℂ} (hw : ‖w‖ < 2) (s : ℝ) :
    planarTube s w ∈ unknotDomain := by
  have h1 := abs_lt.1 ((Complex.abs_re_le_norm w).trans_lt hw)
  have h2 := abs_lt.1 ((Complex.abs_im_le_norm w).trans_lt hw)
  refine ⟨?_, abs_lt.2 ⟨?_, ?_⟩⟩
  · show ‖((1 + w.re / 8 : ℝ) : ℂ) * (Circle.exp s : ℂ)‖ < 4
    rw [norm_mul, Circle.norm_coe, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_lt]
    constructor <;> linarith
  · show -1 < w.im / 8
    linarith
  · show w.im / 8 < 1
    linarith

/-- One of the tubes is replaced by the planar unknot of a cylinder that the others miss. -/
theorem isTubeSystem_planar {S : Set M} (hT : IsTubeSystem S T) (i₀ : Fin m) {Φ : ℂ × ℝ → M}
    (hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain) (hΦi : InjOn Φ unknotDomain)
    (hΦd : ∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p))
    (hΦS : MapsTo Φ unknotDomain S) (hdis : ∀ i, i ≠ i₀ → ∀ p, T i p ∉ Φ '' unknotDomain)
    {ψ : ℂ → ℂ} (hψ : ContDiff ℝ ∞ ψ) (hψb : ∀ w, ‖ψ w‖ < 2) (hψi : Injective ψ)
    (hψd : ∀ w, Injective (fderiv ℝ ψ w)) :
    IsTubeSystem S (update T i₀ fun p => Φ (planarTube p.1 (ψ p.2))) := by
  set P : ℝ × ℂ → ℂ × ℝ := fun p => planarTube p.1 (ψ p.2)
  have hP : ContDiff ℝ ∞ P := contDiff_planarTube.comp (contDiff_fst.prodMk (hψ.comp contDiff_snd))
  have hmem : ∀ p, P p ∈ unknotDomain := fun p => planarTube_mem_unknotDomain_of_lt (hψb _) _
  have hΦat : ∀ p, ContMDiffAt 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ (P p) := fun p =>
    hΦ.contMDiffAt (isOpen_unknotDomain.mem_nhds (hmem p))
  have hre : ∀ w, -8 < (ψ w).re := fun w => by
    linarith [(abs_lt.1 ((Complex.abs_re_le_norm _).trans_lt (hψb w))).1]
  have hs : ContMDiff (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞ (Φ ∘ P) := fun p =>
    (hΦat p).comp p (contMDiff_cylinder hP p)
  have hd : ∀ p, Injective (mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) (Φ ∘ P) p) := fun p => by
    rw [mfderiv_comp p ((hΦat p).mdifferentiableAt (by simp))
      ((contMDiff_cylinder hP).mdifferentiableAt (by simp))]
    refine (hΦd _ (hmem p)).comp ?_
    have e1 : mfderiv (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) 𝓘(ℝ, ℂ × ℝ) P p = fderiv ℝ P p := by
      rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod, mfderiv_eq_fderiv]
    have h2 : HasFDerivAt P ((fderiv ℝ (fun x : ℝ × ℂ => planarTube x.1 x.2) (p.1, ψ p.2)).comp
        ((ContinuousLinearMap.id ℝ ℝ).prodMap (fderiv ℝ ψ p.2))) p :=
      HasFDerivAt.comp (g := fun x : ℝ × ℂ => planarTube x.1 x.2)
        (f := fun x : ℝ × ℂ => (x.1, ψ x.2)) p
        (contDiff_planarTube.differentiable (by simp) (p.1, ψ p.2)).hasFDerivAt
        ((hasFDerivAt_id (𝕜 := ℝ) p.1).prodMap (p := p)
          (hψ.differentiable (by simp) p.2).hasFDerivAt)
    rw [e1, h2.fderiv]
    exact (injective_fderiv_planarTube_of_re (hre _)).comp
      ((injective_id (α := ℝ)).prodMap (hψd p.2))
  have hdis' : ∀ i, i ≠ i₀ → ∀ p p', T i p ≠ Φ (P p') := fun i hi p p' e =>
    hdis i hi p ⟨_, hmem p', e.symm⟩
  have e0 : update T i₀ (fun p => Φ (planarTube p.1 (ψ p.2))) i₀ = Φ ∘ P := update_self ..
  have e1 : ∀ i, i ≠ i₀ → update T i₀ (fun p => Φ (planarTube p.1 (ψ p.2))) i = T i := fun i hi =>
    update_of_ne hi ..
  refine ⟨fun i => ?_, fun i t w => ?_, fun i p => ?_, fun i j s t w w' e => ?_, fun i p => ?_⟩
  · rcases eq_or_ne i i₀ with rfl | hi
    exacts [e0 ▸ hs, e1 i hi ▸ hT.contMDiff i]
  · rcases eq_or_ne i i₀ with rfl | hi
    · rw [e0]
      show Φ (planarTube (t + 2 * π) (ψ w)) = Φ (planarTube t (ψ w))
      simp only [planarTube, Circle.exp_add_two_pi]
    · rw [e1 i hi, hT.periodic]
  · rcases eq_or_ne i i₀ with rfl | hi
    exacts [e0 ▸ hd p, e1 i hi ▸ hT.mfderiv_injective i p]
  · by_cases hi : i = i₀ <;> by_cases hj : j = i₀
    · rw [hi, hj, e0] at e
      obtain ⟨h1, h2⟩ := planarTube_eq_imp_of_re (hre w) (hre w') (hΦi (hmem _) (hmem _) e)
      exact ⟨hi.trans hj.symm, hψi h1, h2⟩
    · rw [hi, e0, e1 j hj] at e
      exact absurd e.symm (hdis' j hj _ _)
    · rw [hj, e0, e1 i hi] at e
      exact absurd e (hdis' i hi _ _)
    · rw [e1 i hi, e1 j hj] at e
      exact hT.injective i j s t w w' e
  · rcases eq_or_ne i i₀ with rfl | hi
    exacts [e0 ▸ hΦS (hmem p), e1 i hi ▸ hT.mem i p]

variable [IsManifold (𝓡 4) ∞ M] [T2Space M] [CompactSpace M]

/-- A disc in the level is the restriction of a map of a larger disc into the level. -/
theorem exists_disc_extension (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) {d : ℂ → M}
    (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ d)
    (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) d z))
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 1, h (d z) = 0) :
    ∃ (r : ℝ) (D : ℂ → M), 1 < r ∧ ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 4) ∞ D (ball 0 r) ∧
      (∀ z ∈ ball (0 : ℂ) r, h (D z) = 0) ∧ (∀ z ∈ closedBall (0 : ℂ) 1, D z = d z) ∧
      ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) D z) := by
  obtain ⟨U, ρ, hU, hUl, hρ, hρl, hρ0⟩ := exists_level_retraction hh hreg
  obtain ⟨δ, hδ, hδU⟩ := (isCompact_closedBall (0 : ℂ) 1).exists_thickening_subset_open
    (hU.preimage hd.continuous) fun z hz => hUl (hlev z hz)
  rw [thickening_closedBall hδ zero_le_one] at hδU
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 (δ + 1) := closedBall_subset_ball (by linarith)
  have hD : ContMDiffOn 𝓘(ℝ, ℂ) (𝓡 4) ∞ (ρ ∘ d) (ball 0 (δ + 1)) :=
    hρ.comp hd.contMDiffOn hδU
  have heq : ∀ z ∈ closedBall (0 : ℂ) 1, (ρ ∘ d) z = d z := fun z hz => hρ0 _ (hlev z hz)
  refine ⟨δ + 1, ρ ∘ d, by linarith, hD, fun z hz => hρl _ (hδU hz), heq, fun z hz => ?_⟩
  have hu : UniqueMDiffWithinAt 𝓘(ℝ, ℂ) (closedBall (0 : ℂ) 1) z :=
    ((uniqueDiffOn_convex (convex_closedBall 0 1) (by
      rw [interior_closedBall _ one_ne_zero]
      exact nonempty_ball.2 one_pos)) z hz).uniqueMDiffWithinAt
  have e := mfderivWithin_congr (I := 𝓘(ℝ, ℂ)) (I' := 𝓡 4) heq (heq z hz)
  rw [mfderivWithin_eq_mfderiv hu ((hD.contMDiffAt
    (isOpen_ball.mem_nhds (hsub hz))).mdifferentiableAt (by simp)),
    mfderivWithin_eq_mfderiv hu (hd.mdifferentiableAt (by simp))] at e
  exact e ▸ hdd z hz

/-- **A tube framed by a disc is isotopic to a planar unknot.**  The core of the tube `i₀` bounds a
disc in the level, which also contains the parallels of the core at the small positive numbers, and
a closed set that holds the other tubes does not meet the disc.  Then the tube `i₀` is isotopic, up
to a reflection, to the planar unknot of a cylinder which the closed set does not meet either. -/
theorem exists_isotopic_planar (hh : ContMDiff (𝓡 4) 𝓘(ℝ, ℝ) ∞ h)
    (hreg : ∀ x, h x = 0 → mfderiv (𝓡 4) 𝓘(ℝ, ℝ) h x ≠ 0) (hT : IsTubeSystem {x | h x = 0} T)
    {i₀ : Fin m} {d : ℂ → M} (hd : ContMDiff 𝓘(ℝ, ℂ) (𝓡 4) ∞ d)
    (hdi : InjOn d (closedBall 0 1))
    (hdd : ∀ z ∈ closedBall (0 : ℂ) 1, Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) d z))
    (hlev : ∀ z ∈ closedBall (0 : ℂ) 1, h (d z) = 0) {C : Set M} (hC : IsClosed C)
    (hdC : ∀ z ∈ closedBall (0 : ℂ) 1, d z ∉ C) (hTC : ∀ i, i ≠ i₀ → ∀ p, T i p ∈ C)
    (hcore : ∀ t : ℝ, T i₀ (t, 0) = d (Circle.exp t))
    (hframe : ∀ t : ℝ, ∀ᶠ u : ℝ in 𝓝[>] 0, T i₀ (t, u) ∈ d '' closedBall 0 1) :
    ∃ Φ : ℂ × ℝ → M, ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain ∧ InjOn Φ unknotDomain ∧
      (∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p)) ∧
      MapsTo Φ unknotDomain {x | h x = 0} ∧ (∀ p ∈ unknotDomain, Φ p ∉ C) ∧
      ∃ P : Fin m → ℝ × ℂ → M, IsTubeSystem {x | h x = 0} P ∧ (∀ i, i ≠ i₀ → P i = T i) ∧
        (∀ s w, ‖w‖ ≤ 1 → P i₀ (s, w) = Φ (planarTube s w)) ∧
        ∃ σ : Fin m → Bool,
          AreIsotopicTubes {x | h x = 0} T fun i p => P i (p.1, reflection (σ i) p.2) := by
  obtain ⟨r, D, hr, hD, hDl, hDd, hDi⟩ := exists_disc_extension hh hreg hd hdd hlev
  have hsub : closedBall (0 : ℂ) 1 ⊆ ball 0 r := closedBall_subset_ball hr
  have h0 : (0 : ℂ) ∈ closedBall (0 : ℂ) 1 := mem_closedBall_self zero_le_one
  -- a cylinder about the centre of the disc
  obtain ⟨δ, G, hδ, hG, hGi, hGd, hGl, hG0⟩ := exists_level_thickening hh hreg isOpen_ball
    (hsub h0) hD hDl (hDi 0 h0) hC.isOpen_compl (by rw [hDd 0 h0]; exact hdC 0 h0)
  obtain ⟨ε, hε, hε1, hεδ⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ 1 ∧ 4 * ε ≤ δ :=
    ⟨min (δ / 4) 1, lt_min (by positivity) one_pos, min_le_right _ _, by
      linarith [min_le_left (δ / 4) 1]⟩
  have hmaps : ∀ p ∈ unknotDomain, ε • p ∈ {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ} := fun p hp => by
    constructor
    · show ‖ε • p.1‖ < δ
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [hp.1]
    · show |ε • p.2| < δ
      rw [smul_eq_mul, abs_mul, abs_of_pos hε]
      nlinarith [hp.2]
  set Φ : ℂ × ℝ → M := fun p => G (ε • p) with hΦdef
  have hΦ : ContMDiffOn 𝓘(ℝ, ℂ × ℝ) (𝓡 4) ∞ Φ unknotDomain :=
    hG.comp (contDiff_const_smul ε).contMDiff.contMDiffOn hmaps
  have hΦi : InjOn Φ unknotDomain := fun p hp q hq e =>
    smul_right_injective _ hε.ne' (hGi (hmaps p hp) (hmaps q hq) e)
  have hGo : IsOpen {p : ℂ × ℝ | ‖p.1‖ < δ ∧ |p.2| < δ} :=
    (isOpen_lt continuous_fst.norm continuous_const).inter
      (isOpen_lt continuous_snd.abs continuous_const)
  have hΦd : ∀ p ∈ unknotDomain, Injective (mfderiv 𝓘(ℝ, ℂ × ℝ) (𝓡 4) Φ p) := fun p hp => by
    have hs : HasMFDerivAt 𝓘(ℝ, ℂ × ℝ) 𝓘(ℝ, ℂ × ℝ) (fun p : ℂ × ℝ => ε • p) p
        (ε • ContinuousLinearMap.id ℝ (ℂ × ℝ)) :=
      ((hasFDerivAt_id p).const_smul ε).hasMFDerivAt
    have hGp := (hG.contMDiffAt (hGo.mem_nhds (hmaps p hp))).mdifferentiableAt (by simp)
    rw [show Φ = G ∘ fun p => ε • p from rfl, (hGp.hasMFDerivAt.comp p hs).mfderiv]
    exact (hGd _ (hmaps p hp)).comp (smul_right_injective (ℂ × ℝ) hε.ne')
  -- the isotopy which shrinks the disc
  have hcoef : ∀ t ∈ Icc (0 : ℝ) 1, 0 < 1 - t * (1 - ε) ∧ 1 - t * (1 - ε) ≤ 1 := fun t ht => by
    have := mul_nonneg ht.1 (sub_nonneg.2 hε1)
    have := mul_nonneg (sub_nonneg.2 ht.2) (sub_nonneg.2 hε1)
    constructor <;> linarith
  have hball : ∀ {s : ℝ}, ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ ball (0 : ℂ) s,
      (1 - t * (1 - ε)) • z ∈ ball (0 : ℂ) s := fun t ht z hz => by
    rw [mem_ball_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (hcoef t ht).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) (hcoef t ht).2).trans_lt hz
  have hcball : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
      (1 - t * (1 - ε)) • z ∈ closedBall (0 : ℂ) 1 := fun t ht z hz => by
    rw [mem_closedBall_zero_iff] at hz ⊢
    rw [norm_smul, Real.norm_of_nonneg (hcoef t ht).1.le]
    exact (mul_le_of_le_one_left (norm_nonneg z) (hcoef t ht).2).trans hz
  have hFs : ContMDiffOn (𝓘(ℝ, ℝ).prod 𝓘(ℝ, ℂ)) (𝓡 4) ∞
      (fun q : ℝ × ℂ => D ((1 - q.1 * (1 - ε)) • q.2)) (Icc (0 : ℝ) 1 ×ˢ ball 0 r) :=
    hD.comp (contMDiff_cylinder (((contDiff_const.sub (contDiff_fst.mul contDiff_const)).smul
      contDiff_snd))).contMDiffOn fun q hq => hball q.1 hq.1 q.2 hq.2
  have hFi : ∀ t ∈ Icc (0 : ℝ) 1, InjOn (fun z => D ((1 - t * (1 - ε)) • z))
      (closedBall (0 : ℂ) 1) := fun t ht z hz z' hz' e => by
    simp only [hDd _ (hcball t ht z hz), hDd _ (hcball t ht z' hz')] at e
    exact smul_right_injective ℂ (hcoef t ht).1.ne' (hdi (hcball t ht z hz) (hcball t ht z' hz') e)
  have hFd : ∀ t ∈ Icc (0 : ℝ) 1, ∀ z ∈ closedBall (0 : ℂ) 1,
      Injective (mfderiv 𝓘(ℝ, ℂ) (𝓡 4) (fun z => D ((1 - t * (1 - ε)) • z)) z) :=
    fun t ht z hz => by
    have hs : HasMFDerivAt 𝓘(ℝ, ℂ) 𝓘(ℝ, ℂ) (fun z : ℂ => (1 - t * (1 - ε)) • z) z
        ((1 - t * (1 - ε)) • ContinuousLinearMap.id ℝ ℂ) :=
      ((hasFDerivAt_id (𝕜 := ℝ) z).const_smul (1 - t * (1 - ε))).hasMFDerivAt
    have hDz := (hD.contMDiffAt (isOpen_ball.mem_nhds (hsub (hcball t ht z hz)))).mdifferentiableAt
      (by simp)
    rw [show (fun z => D ((1 - t * (1 - ε)) • z)) = D ∘ fun z : ℂ => (1 - t * (1 - ε)) • z from rfl,
      (hDz.hasMFDerivAt.comp z hs).mfderiv]
    exact (hDi _ (hcball t ht z hz)).comp (smul_right_injective ℂ (hcoef t ht).1.ne')
  obtain ⟨g, hg, hgC, hgT⟩ := exists_level_isotopy hh hreg isOpen_ball hFs
    (fun t ht z hz => hDl _ (hball t ht z hz)) (isCompact_closedBall (0 : ℂ) 1) hsub hFi hFd
    hC.isOpen_compl fun t ht z hz => by
      rw [hDd _ (hcball t ht z hz)]
      exact hdC _ (hcball t ht z hz)
  have hgd : ∀ z ∈ closedBall (0 : ℂ) 1, g (d z) = Φ (z, 0) := fun z hz => by
    have h1 := hg z hz
    simp only [zero_mul, sub_zero, one_smul, one_mul, sub_sub_cancel] at h1
    have h2 : ‖ε • z‖ < δ := by
      rw [norm_smul, Real.norm_of_nonneg hε.le]
      nlinarith [mem_closedBall_zero_iff.1 hz]
    rw [hDd z hz] at h1
    rw [h1, ← hG0 _ h2, hΦdef]
    simp
  -- the planar unknot of the cylinder
  obtain ⟨ψ, σ, hψ, hσ, hψb, hσψ, -, hψ1, -⟩ :=
    Manifold.exists_radialSqueeze (E := ℂ) zero_le_one (b := 2) (by norm_num)
  have hψi : Injective ψ := fun w w' e => (hσψ w).symm.trans ((congrArg σ e).trans (hσψ w'))
  have hψd : ∀ w, Injective (fderiv ℝ ψ w) := fun w => injective_fderiv_of_leftInverse
    ((hσ.contDiffAt (isOpen_ball.mem_nhds (mem_ball_zero_iff.2 (hψb w)))).differentiableAt
      (by simp)) (hψ.differentiable (by simp) w) (Eventually.of_forall hσψ)
  have hΦl : MapsTo Φ unknotDomain {x | h x = 0} := fun p hp => (hGl _ (hmaps p hp)).1
  have hΦC : ∀ p ∈ unknotDomain, Φ p ∉ C := fun p hp => (hGl _ (hmaps p hp)).2
  have hP := isTubeSystem_planar hT i₀ hΦ hΦi hΦd hΦl
    (fun i hi p ⟨q, hq, e⟩ => hΦC q hq (e ▸ hTC i hi p)) hψ hψb hψi hψd
  set P := update T i₀ fun p => Φ (planarTube p.1 (ψ p.2)) with hPdef
  have hP0 : ∀ s w, P i₀ (s, w) = Φ (planarTube s (ψ w)) := fun s w => by rw [hPdef, update_self]
  have hP1 : ∀ i, i ≠ i₀ → P i = T i := fun i hi => update_of_ne hi ..
  -- the framing of the disc points inwards, that of the plane outwards
  have hP' : IsTubeSystem {x | h x = 0} fun i p => P i (p.1, if i = i₀ then -p.2 else p.2) :=
    (areIsotopicTubes_neg hP i₀).right
  have hiso := hgT m T hT
  have hold : ∀ i, i ≠ i₀ → ∀ p, g (T i p) = P i (p.1, if i = i₀ then -p.2 else p.2) :=
    fun i hi p => by
      rw [if_neg hi, hP1 i hi]
      exact hgC _ fun h => h (hTC i hi p)
  have hcoreP : ∀ i t, g (T i (t, 0)) = P i (t, if i = i₀ then -0 else 0) := fun i t => by
    rcases eq_or_ne i i₀ with rfl | hi
    · rw [hcore, hgd _ (by simp), if_pos rfl, neg_zero, hP0, hψ1 0 (by simp)]
      simp [planarTube]
    · exact hold i hi (t, 0)
  have hframeP : ∀ i t, ∃ᶠ u : ℝ in 𝓝[>] 0, ∃ s x : ℝ, 0 ≤ x ∧
      g (T i (t, u)) = P i (s, if i = i₀ then -(x : ℂ) else x) := fun i t => by
    refine Eventually.frequently ?_
    rcases eq_or_ne i i₀ with rfl | hi
    · have hcl : IsClosed (d '' closedBall 0 (7 / 8)) :=
        ((isCompact_closedBall _ _).image hd.continuous).isClosed
      have hcont : Continuous fun u : ℝ => T i (t, u) := (hT.contMDiff i).continuous.comp
        (continuous_const.prodMk Complex.continuous_ofReal)
      have hfar : T i (t, (0 : ℝ)) ∉ d '' closedBall 0 (7 / 8) := fun ⟨z, hz, e⟩ => by
        rw [Complex.ofReal_zero, hcore] at e
        have hz' := mem_closedBall_zero_iff.1 hz
        have := hdi (mem_closedBall_zero_iff.2 (hz'.trans (by norm_num))) (by simp) e
        rw [this, Circle.norm_coe] at hz'
        norm_num at hz'
      filter_upwards [hframe t, nhdsWithin_le_nhds (hcont.continuousAt.preimage_mem_nhds
        (hcl.isOpen_compl.mem_nhds hfar))] with u ⟨z, hz, e⟩ hu
      have hz1 := mem_closedBall_zero_iff.1 hz
      have hz2 : 7 / 8 < ‖z‖ := not_le.1 fun hle => hu ⟨z, mem_closedBall_zero_iff.2 hle, e⟩
      refine ⟨Complex.arg z, 8 * (1 - ‖z‖), by linarith, ?_⟩
      have hx : ‖-((8 * (1 - ‖z‖) : ℝ) : ℂ)‖ ≤ 1 := by
        rw [norm_neg, Complex.norm_real, Real.norm_of_nonneg (by linarith)]
        linarith
      rw [← e, hgd z hz, if_pos rfl, hP0, hψ1 _ hx]
      refine congrArg Φ (Prod.ext ?_ (by simp [planarTube]))
      simp only [planarTube, Complex.neg_re, Complex.ofReal_re, Circle.coe_exp]
      rw [show 1 + -(8 * (1 - ‖z‖)) / 8 = ‖z‖ by ring, Complex.norm_mul_exp_arg_mul_I]
    · filter_upwards [self_mem_nhdsWithin] with u hu
      exact ⟨t, u, (mem_Ioi.1 hu).le, hold i hi (t, u)⟩
  obtain ⟨τ, hτ⟩ := exists_areIsotopicTubes_of_framing hh hreg hP' hiso.right hcoreP hframeP
  have hPτ := areIsotopicTubes_neg (isTubeSystem_reflection hP τ) i₀
  refine ⟨Φ, hΦ, hΦi, hΦd, hΦl, hΦC, P, hP, hP1, fun s w hw => by rw [hP0, hψ1 w hw], τ,
    (hiso.trans hτ).trans ?_⟩
  have e : ∀ i (w : ℂ), reflection (τ i) (if i = i₀ then -w else w) =
      if i = i₀ then -reflection (τ i) w else reflection (τ i) w := fun i w => by
    split_ifs
    exacts [map_neg _ _, rfl]
  simp only [e] at hPτ
  exact hPτ.symm

end Links5.Cerf
