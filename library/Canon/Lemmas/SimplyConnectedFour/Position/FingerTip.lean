/-
The tip of a finger from one surface brought onto another, and the chart along it.
-/
import Canon.Lemmas.Manifold.DenseComplImage
import Canon.Lemmas.Manifold.DiffeomorphComp
import Canon.Lemmas.Manifold.ImplantOn
import Canon.Lemmas.SimplyConnectedFour.Position.CrossedPlanes
import Canon.Lemmas.SimplyConnectedFour.Position.FingerStraighten
import Canon.Lemmas.SimplyConnectedFour.Position.PathDrag

/-!
# The chart along a finger

Given plane charts of two surfaces `A` and `B` and a family supported off both which takes the
point `(1, 0)` of the first chart to that of the second, the radial segment of the first chart is
carried to an arc from `A` to the point beside `B`.  In the second chart a segment from that point
to `B` is chosen to miss the arc, and a thin translation along it pulls the end of the arc onto
`B`, transversally.  Straightened, this arc is the axis of a chart in which `A` and `B` are the
planes `x = y = 0` and `x = 1, z = 0`, a product chart of `A` near `A`.

## Main results

* `SimplyConnectedFour.Finger.exists_bump`: the translation along a segment.
* `SimplyConnectedFour.Finger.exists_shear`: the segment which misses the arc.
* `SimplyConnectedFour.Finger.exists_tipChart`: the chart.
-/

open Set Function Filter Topology Metric
open scoped Manifold ContDiff

noncomputable section

namespace SimplyConnectedFour.Finger

/-- **The translation along the segment**: it takes the plane `z₁ = 0` into the set
`y = x ℓ(z₂)`, and is `z₂ ↦ (1 + i ℓ(z₂), z₂)` on it near the origin. -/
theorem exists_bump {F : Set (ℂ × ℂ)} (hF : IsClosed F)
    (hσ : ∀ s ∈ Icc (0 : ℝ) 1, (((s : ℂ), 0) : ℂ × ℂ) ∉ F) (ℓ : ℂ →L[ℝ] ℝ) :
    ∃ (C : Set (ℂ × ℂ)) (Θ : ℝ → ℂ × ℂ → ℂ × ℂ), IsCompact C ∧ C ⊆ Fᶜ ∧
      ContDiff ℝ ∞ (fun p : ℝ × (ℂ × ℂ) => Θ p.1 p.2) ∧ (∀ x, Θ 0 x = x) ∧
      (∀ s t x, Θ (s + t) x = Θ s (Θ t x)) ∧ (∀ t, ∀ x ∉ C, Θ t x = x) ∧
      (∀ u, (Θ 1 (0, u)).1.im = (Θ 1 (0, u)).1.re * ℓ (Θ 1 (0, u)).2) ∧
      ∀ᶠ u in 𝓝 0, Θ 1 (0, u) = (⟨1, ℓ u⟩, u) := by
  have hcx : Continuous fun s : ℝ => (((s : ℂ), 0) : ℂ × ℂ) := by fun_prop
  obtain ⟨ε, hε, hεF⟩ := (isCompact_Icc.image hcx).exists_thickening_subset_open
    hF.isOpen_compl (image_subset_iff.2 hσ)
  set δ := ε / (2 * (‖ℓ‖ + 1)) with hδdef
  have hδ : 0 < δ := by positivity
  let ρ : ContDiffBump (0 : ℂ) := ⟨δ / 2, δ, by positivity, by linarith⟩
  set w : ℂ × ℂ → ℂ × ℂ := fun p => (ρ p.2 • (⟨1, ℓ p.2⟩ : ℂ), 0)
  have hw : ContDiff ℝ ∞ w := by
    have hm : ContDiff ℝ ∞ fun p : ℂ × ℂ => ((1 : ℝ), ℓ p.2) :=
      contDiff_const.prodMk (ℓ.contDiff.comp contDiff_snd)
    exact ((ρ.contDiff.comp contDiff_snd).smul
      (Complex.equivRealProdCLM.symm.contDiff.comp hm)).prodMk contDiff_const
  have hseg : ∀ z ∈ ({(0 : ℂ)} ×ˢ closedBall (0 : ℂ) δ : Set (ℂ × ℂ)), ∀ r ∈ Icc (0 : ℝ) 1,
      z + r • w z ∈ Fᶜ := by
    rintro ⟨a, u⟩ ⟨ha, hu⟩ r hr
    obtain rfl : a = 0 := ha
    refine hεF (mem_thickening_iff.2 ⟨(((r * ρ u : ℝ) : ℂ), 0), mem_image_of_mem _
      ⟨mul_nonneg hr.1 ρ.nonneg, mul_le_one₀ hr.2 ρ.nonneg ρ.le_one⟩, ?_⟩)
    have hu' : ‖u‖ ≤ δ := by simpa using hu
    have h1 : (‖ℓ‖ + 1) * δ = ε / 2 := by
      rw [hδdef]
      field_simp
    have h2 : ‖(0 : ℂ) + r • (ρ u • (⟨1, ℓ u⟩ : ℂ)) - ((r * ρ u : ℝ) : ℂ)‖ ≤ ‖ℓ‖ * δ := by
      rw [show (0 : ℂ) + r • (ρ u • (⟨1, ℓ u⟩ : ℂ)) - ((r * ρ u : ℝ) : ℂ) =
        ((r * ρ u * ℓ u : ℝ) : ℂ) * Complex.I by simp [Complex.ext_iff, mul_assoc]]
      rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul]
      refine (mul_le_of_le_one_left (abs_nonneg _) ?_).trans ((ℓ.le_opNorm u).trans
        (mul_le_mul_of_nonneg_left hu' (norm_nonneg _)))
      rw [abs_of_nonneg (mul_nonneg hr.1 ρ.nonneg)]
      exact mul_le_one₀ hr.2 ρ.nonneg ρ.le_one
    rw [dist_eq_norm, Prod.norm_def]
    refine max_lt (lt_of_le_of_lt h2 ?_) (lt_of_le_of_lt (b := δ) ?_ ?_)
    · nlinarith [norm_nonneg ℓ]
    · simpa [w] using hu'
    · nlinarith [norm_nonneg ℓ]
  obtain ⟨C, Θ, hC, hCF, hΘ, h0, hadd, hfix, htr, hzero⟩ :=
    DiscEmbedding.exists_translationFlow hw (isCompact_singleton.prod (isCompact_closedBall 0 δ))
      hF.isOpen_compl hseg fun z _ r _ => by simp [w]
  have hplane : ∀ u, Θ 1 (0, u) = (ρ u • (⟨1, ℓ u⟩ : ℂ), u) := fun u => by
    by_cases hu : u ∈ closedBall (0 : ℂ) δ
    · rw [htr (0, u) ⟨rfl, hu⟩ 1 (right_mem_Icc.2 zero_le_one)]
      simp [w]
    · have h : ρ u = 0 := ρ.zero_of_le_dist (le_of_lt (not_le.1 hu))
      rw [hzero 1 (0, u) (by simp [w, h]), h, zero_smul]
  refine ⟨C, Θ, hC, hCF, hΘ, h0, hadd, hfix, fun u => by simp [hplane], ?_⟩
  filter_upwards [ball_mem_nhds (0 : ℂ) (show 0 < δ / 2 by positivity)] with u hu
  rw [hplane, ρ.one_of_mem_closedBall (ball_subset_closedBall hu), one_smul]

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The inverse of an injective local diffeomorphism of `ℂ × ℂ` is smooth on its range. -/
theorem contMDiffAt_invFunOn {q : ℂ × ℂ → M} (hq : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ q)
    (hinj : Injective q) (z : ℂ × ℂ) :
    ContMDiffAt I 𝓘(ℝ, ℂ × ℂ) ∞ (invFunOn q univ) (q z) :=
  (Manifold.isLocalDiffeomorphAt_invFunOn isOpen_univ hinj.injOn (mem_univ z) (hq z)).contMDiffAt

omit [TopologicalSpace M] in
/-- A point of the range is the image of the inverse. -/
theorem invFunOn_apply {q : ℂ × ℂ → M} (hinj : Injective q) (z : ℂ × ℂ) :
    invFunOn q univ (q z) = z :=
  hinj.injOn.leftInvOn_invFunOn (mem_univ z)

variable {f g : ℂ × ℂ → M} {h : M ≃ₘ⟮I, I⟯ M}

/-- A moved chart in the coordinates of another chart is smooth where it lands in it. -/
theorem contDiffAt_coords (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ f)
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ g) (hginj : Injective g) {p : ℂ × ℂ}
    (hp : h (f p) ∈ range g) :
    ContDiffAt ℝ ∞ (fun p => invFunOn g univ (h (f p))) p := by
  obtain ⟨q, hq⟩ := hp
  have hi := contMDiffAt_invFunOn hg hginj q
  rw [hq] at hi
  exact contMDiffAt_iff_contDiffAt.1
    (hi.comp (f := fun p => h (f p)) p (h.contMDiff.contMDiffAt.comp p (hf.contMDiff p)))

/-- The first chart's radial segment has nonzero velocity in the second chart. -/
theorem fderiv_coords_ne_zero (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ f) (hfinj : Injective f)
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ g) (hginj : Injective g)
    (hend : h (f (1, 0)) = g (1, 0)) :
    fderiv ℝ (fun p => invFunOn g univ (h (f p))) (1, 0) (1, 0) ≠ 0 := by
  set R := fun p => invFunOn g univ (h (f p))
  have hR : ContDiffAt ℝ ∞ R (1, 0) := contDiffAt_coords hf hg hginj ⟨_, hend.symm⟩
  have hR1 : R (1, 0) = (1, 0) := by simp only [R, hend, invFunOn_apply hginj]
  set Q := fun p => invFunOn f univ (h.symm (g p))
  have hQ : ContDiffAt ℝ ∞ Q (R (1, 0)) := by
    rw [hR1]
    exact contDiffAt_coords hg hf hfinj ⟨(1, 0), by rw [← hend, h.symm_apply_apply]⟩
  have hev : Q ∘ R =ᶠ[𝓝 (1, 0)] id := by
    have ho : IsOpen ((fun p => h (f p)) ⁻¹' range g) :=
      hg.isLocalHomeomorph.isOpenMap.isOpen_range.preimage
        (h.continuous.comp hf.contMDiff.continuous)
    filter_upwards [ho.mem_nhds (show ((1, 0) : ℂ × ℂ) ∈ _ from ⟨_, hend.symm⟩)] with p hp
    obtain ⟨q, hq⟩ := hp
    simp only at hq
    show invFunOn f univ (h.symm (g (invFunOn g univ (h (f p))))) = p
    rw [← hq, invFunOn_apply hginj, hq, h.symm_apply_apply, invFunOn_apply hfinj]
  intro h0
  have := congrArg (fun L : ℂ × ℂ →L[ℝ] ℂ × ℂ => L (1, 0)) (hev.fderiv_eq (𝕜 := ℝ))
  simp only [fderiv_comp _ (hQ.differentiableAt (by simp)) (hR.differentiableAt (by simp)),
    fderiv_id, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply, h0, map_zero] at this
  exact one_ne_zero (congrArg Prod.fst this).symm

/-- The shear which fixes `(1, 0)` and takes the origin to `(0, u₀)`. -/
def endShear (u₀ : ℂ) : (ℂ × ℂ) ≃ₘ⟮𝓘(ℝ, ℂ × ℂ), 𝓘(ℝ, ℂ × ℂ)⟯ (ℂ × ℂ) where
  toFun p := (p.1, p.2 + (1 - p.1.re) • u₀)
  invFun p := (p.1, p.2 - (1 - p.1.re) • u₀)
  left_inv p := by simp
  right_inv p := by simp
  contMDiff_toFun := contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_snd.add
    ((contDiff_const.sub (Complex.reCLM.contDiff.comp contDiff_fst)).smul contDiff_const)))
  contMDiff_invFun := contMDiff_iff_contDiff.2 (contDiff_fst.prodMk (contDiff_snd.sub
    ((contDiff_const.sub (Complex.reCLM.contDiff.comp contDiff_fst)).smul contDiff_const)))

theorem endShear_apply (u₀ : ℂ) (p : ℂ × ℂ) :
    endShear u₀ p = (p.1, p.2 + (1 - p.1.re) • u₀) := rfl

/-- **A segment which misses the arc**: sheared, the second chart has its segment meet the arc
in its end only, and the arc does not run along it there. -/
theorem exists_shear (hf : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ f) (hfinj : Injective f)
    (hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ g) (hginj : Injective g)
    (hend : h (f (1, 0)) = g (1, 0)) :
    ∃ u₀ : ℂ, (∀ r : ℝ, ∀ s ∈ Icc (0 : ℝ) 1, h (f ((r : ℂ), 0)) = g (endShear u₀ ((s : ℂ), 0)) →
        r = 1) ∧
      ∀ d, d = fderiv ℝ (fun p => invFunOn (g ∘ endShear u₀) univ (h (f p))) (1, 0) (1, 0) →
        d.1.im ≠ 0 ∨ d.2 ≠ 0 := by
  set R := fun p => invFunOn g univ (h (f p))
  set κ : ℝ → ℂ × ℂ := fun r => R ((r : ℂ), 0)
  set d₀ := fderiv ℝ R (1, 0) (1, 0)
  have hd₀ : d₀ ≠ 0 := fderiv_coords_ne_zero hf hfinj hg hginj hend
  have hline : ContDiff ℝ ∞ fun r : ℝ => (((r : ℂ), 0) : ℂ × ℂ) :=
    Complex.ofRealCLM.contDiff.prodMk contDiff_const
  set D₁ : Set ℝ := (fun r : ℝ => h (f ((r : ℂ), 0))) ⁻¹' range g
  have hD₁ : IsOpen D₁ := hg.isLocalHomeomorph.isOpenMap.isOpen_range.preimage
    (h.continuous.comp (hf.contMDiff.continuous.comp hline.continuous))
  have hκ : ∀ r ∈ D₁, ContDiffAt ℝ ∞ κ r := fun r hr =>
    ContDiffAt.comp (g := R) r (contDiffAt_coords hf hg hginj (p := ((r : ℂ), 0)) hr)
      hline.contDiffAt
  set D := D₁ ∩ {r | (κ r).1.re < 1}
  have hD : IsOpen D :=
    ContinuousOn.isOpen_inter_preimage (f := fun r => (κ r).1.re) (fun r hr =>
      (Complex.continuous_re.comp continuous_fst).continuousAt.comp_continuousWithinAt
        (hκ r hr).continuousAt.continuousWithinAt) hD₁ (isOpen_Iio (a := 1))
  set F : ℝ → ℂ := fun r => (1 - (κ r).1.re)⁻¹ • (κ r).2
  have hFs : ContMDiffOn 𝓘(ℝ, ℝ) 𝓘(ℝ, ℂ) 1 F D := by
    refine contMDiffOn_iff_contDiffOn.2 fun r hr => ContDiffAt.contDiffWithinAt ?_
    have h1 : ContDiffAt ℝ 1 κ r := (hκ r hr.1).of_le (by simp)
    exact ((contDiffAt_const.sub (Complex.reCLM.contDiff.contDiffAt.comp r
      (contDiff_fst.contDiffAt.comp r h1))).inv (sub_ne_zero.2 (ne_of_gt hr.2))).smul
        (contDiff_snd.contDiffAt.comp r h1)
  obtain ⟨u₀, hu₀, hne⟩ := ((Manifold.dense_compl_image_of_contMDiffOn hD hFs
    (by simp [Complex.finrank_real_complex])).sdiff_singleton
      (-((d₀.1.re)⁻¹ • d₀.2))).nonempty
  refine ⟨u₀, fun r s hs hrs => ?_, fun d hd => ?_⟩
  · rcases hs.2.lt_or_eq with hs1 | rfl
    · refine absurd ⟨r, ⟨⟨_, hrs.symm⟩, ?_⟩, ?_⟩ hu₀
      · show (R _).1.re < 1
        simpa [R, hrs, invFunOn_apply hginj, endShear_apply] using hs1
      · show (1 - (R _).1.re)⁻¹ • (R _).2 = u₀
        simp only [R, hrs, invFunOn_apply hginj, endShear_apply, Complex.ofReal_re, zero_add,
          smul_smul]
        rw [inv_mul_cancel₀ (sub_ne_zero.2 (ne_of_gt hs1)), one_smul]
    · have e : h (f ((r : ℂ), 0)) = h (f (1, 0)) := by
        rw [hrs, hend]
        simp [endShear_apply]
      simpa using congrArg Prod.fst (hfinj (h.injective e))
  · set g' := g ∘ endShear u₀
    have hg' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ g' :=
      (endShear u₀).isLocalDiffeomorph_comp_diffeomorph_iff.2 hg
    have hg'inj : Injective g' := hginj.comp (endShear u₀).injective
    set R' := fun p => invFunOn g' univ (h (f p))
    have h1' : h (f (1, 0)) ∈ range g' := ⟨(1, 0), by simp [g', endShear_apply, hend]⟩
    have hR' : ContDiffAt ℝ ∞ R' (1, 0) := contDiffAt_coords hf hg' hg'inj h1'
    have hev : R =ᶠ[𝓝 (1, 0)] fun p => endShear u₀ (R' p) := by
      filter_upwards [(hg'.isLocalHomeomorph.isOpenMap.isOpen_range.preimage
        (h.continuous.comp hf.contMDiff.continuous)).mem_nhds h1'] with p ⟨q, hq⟩
      simp only [R, R', Function.comp_apply] at hq ⊢
      rw [← hq, invFunOn_apply hg'inj]
      exact invFunOn_apply hginj _
    let L : ℂ × ℂ →L[ℝ] ℂ × ℂ := (ContinuousLinearMap.fst ℝ ℂ ℂ).prod
      (ContinuousLinearMap.snd ℝ ℂ ℂ -
        (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).smulRight u₀)
    have hΛ : ∀ p, HasFDerivAt (endShear u₀) L p := fun p => by
      have : (endShear u₀ : ℂ × ℂ → ℂ × ℂ) = fun p => L p + (0, u₀) := funext fun p => by
        simp only [endShear_apply, L, sub_smul, one_smul]
        simp
        ring
      rw [this]
      exact L.hasFDerivAt.add_const _
    have hd' : d₀ = L d := by
      rw [hd]
      show fderiv ℝ R (1, 0) (1, 0) = _
      rw [hev.fderiv_eq, show (fun p => endShear u₀ (R' p)) = endShear u₀ ∘ R' from rfl,
        ((hΛ _).comp _ (hR'.differentiableAt (by simp)).hasFDerivAt).fderiv]
      rfl
    by_contra! hc
    have e1 : d₀.1 = d.1 := by rw [hd']; simp [L]
    have e2 : d₀.2 = -(d.1.re • u₀) := by rw [hd']; simp [L, hc.2]
    by_cases hre : d.1.re = 0
    · exact hd₀ (Prod.ext (e1.trans (Complex.ext hre hc.1)) (by simp [e2, hre]))
    · refine hne ?_
      show u₀ = -((d₀.1.re)⁻¹ • d₀.2)
      rw [e1, e2, smul_neg, neg_neg, smul_smul, inv_mul_cancel₀ hre, one_smul]

variable [T2Space M] {A B : Set M}
  {fA fB : ℂ × ℂ → M}

/-- **The chart along the finger.**  A family `Ξ` supported in the second chart pulls the end of
the arc `r ↦ Φ₁ (fA (r, 0))` onto `B` and leaves it in place up to `r₁`, from where the arc stays
in that chart. -/
theorem exists_tipChart (hB : IsClosed B) (hfA : IsPlaneChart A B fA)
    (hfA' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ fA) (hfB : IsPlaneChart B A fB)
    (hfB' : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ fB) {Φ : ℝ → M ≃ₘ⟮I, I⟯ M}
    (hΦ : Manifold.IsSupportedIn (A ∪ B)ᶜ Φ) (hend : Φ 1 (fA (1, 0)) = fB (1, 0)) :
    ∃ (Ξ : ℝ → M ≃ₘ⟮I, I⟯ M) (G : ℂ × ℂ → ℂ × ℂ) (a b c : ℝ → ℝ) (u : ℂ) (r₁ : ℝ),
      Manifold.IsSupportedIn (range fB) Ξ ∧
      IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ (fun p => (Ξ 1).symm (Φ 1 (fA (G p)))) ∧ Injective G ∧
      (∀ p, (Ξ 1).symm (Φ 1 (fA (G p))) ∈ A ↔ p.1 = 0) ∧
      (∀ p, (Ξ 1).symm (Φ 1 (fA (G p))) ∈ B ↔ p ∈ plane) ∧
      StrictMono a ∧ StrictMono b ∧ StrictMono c ∧ a 0 = 0 ∧ a 1 = 1 ∧ b 0 = 0 ∧ c 0 = 0 ∧
      (∀ x : ℝ, G ((x : ℂ), 0) = ((a x : ℂ), 0)) ∧ ‖u‖ = 1 ∧
      (∀ p, p.1.re < 1 / 2 → G p = (⟨a p.1.re, b p.1.im⟩, u * ⟨c p.2.re, c p.2.im⟩)) ∧
      r₁ ∈ Ioo 0 1 ∧ (∀ r ∈ Icc 0 r₁, ∀ t, Ξ t (Φ 1 (fA ((r : ℂ), 0))) = Φ 1 (fA ((r : ℂ), 0))) ∧
      ∀ r ∈ Icc r₁ 1, Φ 1 (fA ((r : ℂ), 0)) ∈ range fB := by
  have hAinj := hfA.isOpenEmbedding.injective
  obtain ⟨u₀, hseg, hdir⟩ := exists_shear (h := Φ 1) hfA' hAinj hfB' hfB.isOpenEmbedding.injective
    hend
  set g := fB ∘ endShear u₀
  have hg : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ g :=
    (endShear u₀).isLocalDiffeomorph_comp_diffeomorph_iff.2 hfB'
  have hginj : Injective g := hfB.isOpenEmbedding.injective.comp (endShear u₀).injective
  have hrange : range g = range fB := (endShear u₀).surjective.range_comp fB
  have hgo : IsOpen (range g) := hg.isLocalHomeomorph.isOpenMap.isOpen_range
  have hgB : ∀ p, g p ∈ B ↔ p.1 = 0 := fun p => hfB.mem_iff _
  have hgA : ∀ p, g p ∉ A := fun p => hfB.notMem _
  have hend' : Φ 1 (fA (1, 0)) = g (1, 0) := by simp [g, endShear_apply, hend]
  set R := fun p => invFunOn g univ (Φ 1 (fA p))
  set d := fderiv ℝ R (1, 0) (1, 0)
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : ℂ →L[ℝ] ℝ, d.1.im ≠ ℓ d.2 := by
    by_cases him : d.1.im = 0
    · have hne : d.2 ≠ 0 := (hdir d rfl).resolve_left (not_not_intro him)
      refine ⟨Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (starRingEnd ℂ d.2)), ?_⟩
      have : 0 < Complex.normSq d.2 := Complex.normSq_pos.2 hne
      rw [him]
      simp [Complex.normSq_apply] at this ⊢
      linarith
    · exact ⟨0, by simpa using him⟩
  -- off the second chart's segment the arc is away from `B`
  set α : ℝ → M := fun r => Φ 1 (fA ((r : ℂ), 0))
  have hline : ContDiff ℝ ∞ fun r : ℝ => (((r : ℂ), 0) : ℂ × ℂ) :=
    Complex.ofRealCLM.contDiff.prodMk contDiff_const
  have hα : Continuous α :=
    (Φ 1).continuous.comp (hfA'.contMDiff.continuous.comp hline.continuous)
  set φ : ℝ → ℝ := fun r => (R ((r : ℂ), 0)).1.im - (R ((r : ℂ), 0)).1.re * ℓ (R ((r : ℂ), 0)).2
  have hR1 : R (1, 0) = (1, 0) := by simp only [R, hend', invFunOn_apply hginj]
  have hR : ContDiffAt ℝ ∞ R (1, 0) := contDiffAt_coords hfA' hg hginj ⟨_, hend'.symm⟩
  have hφ : HasDerivAt φ (d.1.im - ℓ d.2) 1 := by
    have hl : HasDerivAt (fun r : ℝ => (((r : ℂ), 0) : ℂ × ℂ)) (1, 0) (1 : ℝ) :=
      HasDerivAt.prodMk (by simpa using (hasDerivAt_id (1 : ℝ)).ofReal_comp)
        (hasDerivAt_const (1 : ℝ) (0 : ℂ))
    have hκ : HasDerivAt (fun r : ℝ => R ((r : ℂ), 0)) d 1 := by
      refine HasFDerivAt.comp_hasDerivAt (l := R) (f := fun r : ℝ => (((r : ℂ), 0) : ℂ × ℂ)) 1 ?_ hl
      simpa using (hR.differentiableAt (by simp)).hasFDerivAt
    have h1 : HasDerivAt (fun r : ℝ => (R ((r : ℂ), 0)).1.im) d.1.im 1 :=
      (Complex.imCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 1 hκ
    have h2 : HasDerivAt (fun r : ℝ => (R ((r : ℂ), 0)).1.re) d.1.re 1 :=
      (Complex.reCLM.comp (ContinuousLinearMap.fst ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 1 hκ
    have h3 : HasDerivAt (fun r : ℝ => ℓ (R ((r : ℂ), 0)).2) (ℓ d.2) 1 :=
      (ℓ.comp (ContinuousLinearMap.snd ℝ ℂ ℂ)).hasFDerivAt.comp_hasDerivAt 1 hκ
    have := h1.sub (h2.mul h3)
    simpa [φ, hR1, Pi.sub_def, Pi.mul_def] using this
  have hφ1 : φ 1 = 0 := by simp [φ, hR1]
  have hev : ∀ᶠ r in 𝓝 (1 : ℝ), α r ∈ range g ∧ (r ≠ 1 → φ r ≠ 0) := by
    refine ((hgo.preimage hα).eventually_mem ⟨(1, 0), by simp [α, hend']⟩).and ?_
    exact eventually_nhdsWithin_iff.1 (hφ.eventually_ne (by simpa using sub_ne_zero.2 hℓ))
  obtain ⟨τ, hτ, hτev⟩ := Metric.eventually_nhds_iff.1 hev
  obtain ⟨r₁, hr₁, hr₁τ⟩ : ∃ r₁ ∈ Ioo (0 : ℝ) 1, 1 - τ < r₁ :=
    ⟨max (1 / 2) (1 - τ / 2), ⟨lt_max_of_lt_left (by norm_num), max_lt (by norm_num) (by linarith)⟩,
      lt_max_of_lt_right (by linarith)⟩
  have hlate : ∀ r ∈ Icc r₁ 1, α r ∈ range g ∧ (r ≠ 1 → φ r ≠ 0) := fun r hr =>
    hτev (by rw [Real.dist_eq, abs_sub_lt_iff]; constructor <;> linarith [hr.1, hr.2])
  -- the translation along the segment
  set F : Set (ℂ × ℂ) := g ⁻¹' (α '' Icc 0 r₁)
  have hF : IsClosed F := (isCompact_Icc.image hα).isClosed.preimage hg.contMDiff.continuous
  obtain ⟨C, Θ, hC, hCF, hΘ, h0, hadd, hfix, him, hnear⟩ := exists_bump hF
    (fun s hs ⟨r, hr, hrs⟩ => by linarith [hseg r s hs hrs, hr.2, hr₁.2]) ℓ
  obtain ⟨Ξ, hΞ, hΞ0, hΞq, hΞfix⟩ := Manifold.exists_diffeomorph_family_implant hginj hg hC
    (k := Θ) (l := fun s => Θ (-s))
    (hΘ.comp_contMDiff (contMDiff_fst.prodMk_space contMDiff_snd))
    ((hΘ.comp (contDiff_fst.neg.prodMk contDiff_snd)).comp_contMDiff
      (contMDiff_fst.prodMk_space contMDiff_snd))
    (fun s x => by rw [← hadd, add_neg_cancel, h0]) (fun s x => by rw [← hadd, neg_add_cancel, h0])
    h0 hfix
  have hΞs : Manifold.IsSupportedIn (range fB) Ξ := ⟨hΞ, hΞ0, g '' C,
    hC.image hg.contMDiff.continuous, hrange ▸ image_subset_range g C, hΞfix⟩
  have hearly : ∀ r ∈ Icc 0 r₁, ∀ t, Ξ t (α r) = α r := fun r hr t => hΞfix t _ fun ⟨p, hp, hpe⟩ =>
    hCF hp ⟨r, hr, hpe.symm⟩
  set k := Ξ 1
  have hkA : ∀ {x}, x ∈ A → k x = x := fun {x} hx => hΞs.eq_of_notMem 1 fun ⟨p, hp⟩ =>
    hfB.notMem p (hp ▸ hx)
  have hhA : ∀ {x}, x ∈ A → Φ 1 x = x := fun {x} hx => hΦ.eq_of_notMem 1 fun hc => hc (Or.inl hx)
  have hkA' : ∀ x, k.symm x ∈ A ↔ x ∈ A := fun x =>
    ⟨fun hx => by
      have e := hkA hx
      rw [k.apply_symm_apply] at e
      rwa [← e] at hx, fun hx => by
      rwa [show k.symm x = x from (congrArg k.symm (hkA hx)).symm.trans (k.symm_apply_apply x)]⟩
  have hhA' : ∀ x, Φ 1 x ∈ A ↔ x ∈ A := fun x =>
    ⟨fun hx => by rwa [← (Φ 1).injective (hhA hx)], fun hx => by rwa [hhA hx]⟩
  set G₀ : ℂ × ℂ → M := fun p => k.symm (Φ 1 (fA p))
  have hG₀ : IsLocalDiffeomorph 𝓘(ℝ, ℂ × ℂ) I ∞ G₀ :=
    k.symm.isLocalDiffeomorph_diffeomorph_comp_iff.2
      ((Φ 1).isLocalDiffeomorph_diffeomorph_comp_iff.2 hfA')
  have hG₀inj : Injective G₀ := k.symm.injective.comp ((Φ 1).injective.comp hAinj)
  have hkg : ∀ p, k.symm (g (Θ 1 p)) = g p := fun p => by
    rw [← hΞq 1 p]
    exact k.symm_apply_apply _
  set S := G₀ ⁻¹' B
  have hG1 : G₀ (1, 0) = g (0, 0) := by
    show k.symm (Φ 1 (fA (1, 0))) = _
    rw [hend', ← hkg (0, 0), hnear.self_of_nhds, map_zero]
    rfl
  have haxis : ∀ x ∈ Icc (0 : ℝ) 1, ((((x : ℂ), 0) : ℂ × ℂ) ∈ S ↔ x = 1) := by
    intro x hx
    refine ⟨fun hxS => by_contra fun hne => ?_, fun hx1 => ?_⟩
    swap
    · subst hx1
      show G₀ (((1 : ℝ) : ℂ), 0) ∈ B
      simpa [hG1] using (hgB (0, 0)).2 rfl
    have hxS' : k.symm (α x) ∈ B := hxS
    by_cases hx0 : x ≤ r₁
    · rw [show k.symm (α x) = α x from (congrArg k.symm (hearly x ⟨hx.1, hx0⟩ 1)).symm.trans
        (k.symm_apply_apply _)] at hxS'
      have e := hΦ.eq_of_notMem 1 (x := α x) fun hc => hc (Or.inr hxS')
      have e' : α x = fA ((x : ℂ), 0) := (Φ 1).injective e
      exact hfA.notMem _ (e' ▸ hxS')
    obtain ⟨⟨q, hq⟩, hφx⟩ := hlate x ⟨(not_le.1 hx0).le, hx.2⟩
    have hq' : k.symm (g q) = g (Θ (-1) q) := by
      conv_lhs => rw [show q = Θ 1 (Θ (-1) q) by rw [← hadd, add_neg_cancel, h0]]
      exact hkg _
    rw [← hq, hq', hgB] at hxS'
    have hqe : q = Θ 1 (0, (Θ (-1) q).2) := by
      conv_lhs => rw [show q = Θ 1 (Θ (-1) q) by rw [← hadd, add_neg_cancel, h0],
        show Θ (-1) q = (0, (Θ (-1) q).2) from Prod.ext hxS' rfl]
    have hRx : R ((x : ℂ), 0) = q := by
      show invFunOn g univ (α x) = q
      rw [← hq, invFunOn_apply hginj]
    refine hφx hne ?_
    simp only [φ, hRx]
    rw [hqe, him]
    ring
  -- the surface in the chart
  set Ψ : ℂ → ℂ × ℂ := fun w => invFunOn G₀ univ (g (0, w))
  set U : Set ℂ := (fun w => g (0, w)) ⁻¹' range G₀
  have hcg : ContMDiff 𝓘(ℝ, ℂ) I ∞ fun w => g (0, w) :=
    hg.contMDiff.comp (contMDiff_iff_contDiff.2 (contDiff_const.prodMk contDiff_id))
  have hU : IsOpen U :=
    hG₀.isLocalHomeomorph.isOpenMap.isOpen_range.preimage hcg.continuous
  have h0U : (0 : ℂ) ∈ U := ⟨(1, 0), hG1⟩
  have hGΨ : ∀ w ∈ U, G₀ (Ψ w) = g (0, w) := fun w ⟨q, hq⟩ => by
    simp only at hq
    show G₀ (invFunOn G₀ univ (g (0, w))) = _
    rw [← hq, invFunOn_apply hG₀inj]
  have hΨs : ContDiffOn ℝ ∞ Ψ U := fun w ⟨q, hq⟩ => ContDiffAt.contDiffWithinAt <|
    contMDiffAt_iff_contDiffAt.1
      (ContMDiffAt.comp w (hq ▸ contMDiffAt_invFunOn hG₀ hG₀inj q) (hcg w))
  have hΨ0 : Ψ 0 = (1, 0) := by simp only [Ψ, ← hG1, invFunOn_apply hG₀inj]
  have hcomp : (R ∘ Ψ) =ᶠ[𝓝 0] fun w => (⟨1, ℓ w⟩, w) := by
    filter_upwards [hU.mem_nhds h0U, hnear] with w hw hw'
    show invFunOn g univ (Φ 1 (fA (Ψ w))) = _
    have e : Φ 1 (fA (Ψ w)) = k (g (0, w)) := by
      rw [← hGΨ w hw]
      exact (k.apply_symm_apply _).symm
    rw [e, hΞq, invFunOn_apply hginj, hw']
  have hD : ∀ ζ, fderiv ℝ R (1, 0) (fderiv ℝ Ψ 0 ζ) = ((ℓ ζ : ℂ) * Complex.I, ζ) := by
    have e : (fun w : ℂ => ((⟨1, ℓ w⟩ : ℂ), w)) = fun w => ((1 : ℂ), (0 : ℂ)) +
        ((Complex.ofRealCLM.comp ℓ).smulRight Complex.I).prod (ContinuousLinearMap.id ℝ ℂ) w := by
      funext w
      refine Prod.ext (Complex.ext ?_ ?_) ?_ <;> simp
    have h1 := hcomp.fderiv_eq (𝕜 := ℝ)
    rw [fderiv_comp _ (hΨ0 ▸ hR.differentiableAt (by simp))
      ((hΨs.contDiffAt (hU.mem_nhds h0U)).differentiableAt (by simp)), e,
      ((ContinuousLinearMap.hasFDerivAt _).const_add _).fderiv, hΨ0] at h1
    intro ζ
    simpa using congrArg (fun L : ℂ →L[ℝ] ℂ × ℂ => L ζ) h1
  obtain ⟨G, a, b, c, u, hG, hGinj, hGS, hG0, ha, hb, hc, ha0, ha1, hb0, hc0, hGax, hu, hGprod⟩ :=
    exists_straightening (S := S) (hB.preimage hG₀.contMDiff.continuous) haxis hU h0U hΨs hΨ0
      (fun ζ η hζη => by simpa [hD] using congrArg (fun v => (fderiv ℝ R (1, 0) v).2) hζη)
      (by
        rintro ⟨ζ, hζ⟩
        have h1 := hD ζ
        rw [hζ] at h1
        exact hℓ (by rw [show d = _ from h1]; simp))
      (by
        rintro _ ⟨w, hw, rfl⟩
        show G₀ (Ψ w) ∈ B
        rw [hGΨ w hw, hgB])
      (fun V hV => by
        obtain ⟨V', hV'V, hV', h0V⟩ := _root_.mem_nhds_iff.1 hV
        refine mem_nhdsWithin.2 ⟨G₀ ⁻¹' (g '' (univ ×ˢ V')),
          (hg.isLocalHomeomorph.isOpenMap _ (isOpen_univ.prod hV')).preimage
            hG₀.contMDiff.continuous, ⟨(0, 0), ⟨trivial, h0V⟩, hG1.symm⟩, ?_⟩
        rintro p ⟨⟨q, hq, hqe⟩, hpS⟩
        have hq0 : q.1 = 0 := (hgB q).1 (hqe ▸ hpS)
        refine ⟨q.2, hV'V hq.2, ?_⟩
        show invFunOn G₀ univ (g (0, q.2)) = p
        rw [show ((0 : ℂ), q.2) = q from Prod.ext hq0.symm rfl, hqe, invFunOn_apply hG₀inj])
  refine ⟨Ξ, G, a, b, c, u, r₁, hΞs, fun p => IsLocalDiffeomorphAt.comp I M (hG p) (hG₀ (G p)),
    hGinj, fun p => ?_, fun p => ?_, ha, hb, hc, ha0, ha1, hb0, hc0, hGax, hu, hGprod, hr₁, hearly,
    fun r hr => hrange ▸ (hlate r hr).1⟩
  · rw [hkA', hhA', hfA.mem_iff, hG0]
  · exact Set.ext_iff.1 hGS p

end SimplyConnectedFour.Finger
