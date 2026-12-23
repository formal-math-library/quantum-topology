/-
Two parametrisations of the same bands are joined by a family of band germs.
-/
import Canon.Lemmas.Skein.CableInvariance
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.Shadow
import Mathlib.Analysis.Calculus.Darboux

/-!
# Joining two parametrisations of the same bands

Two families of bands which sweep out the same subset of a manifold are joined by a smooth
family of band germs which stays inside the bands: the family starts at the first family of
bands and ends at a germ with the cores of the second one, run through with another parameter,
and with the same tangent planes along them (`Skein.Fibred.exists_isGermFamily_sameFraming`).

The family is given by one formula, `Skein.slideFamily`.  Near the lower edge of a band the
circles of constant height of the second parametrisation are graphs over the first variable of
the first one (`Skein.IsBandFamily.exists_fibre_reparam`).  The first third of the family moves
the fibre coordinate of the first parametrisation to the one given by these graphs, so that the
core becomes a circle of constant height `h` of the second parametrisation; the last third
slides the band along the fibres of the second parametrisation by `h`
(`Skein.bandSlide`), which brings this circle to the core of the second parametrisation.

## Main results

* `Skein.IsBandFamily.contMDiff_slideFamily`, `Skein.IsBandFamily.isBandGerm_slideFamily`: the
  family is smooth and consists of band germs.
* `Skein.add_one_or_sub_one_of_lift`: a change of parameter between two simple closed curves
  goes once round, in one of the two directions.
* `Skein.IsBandFamily.exists_reparam_slideFamily_one`: the end of the family has the cores and
  the tangent planes of the second family of bands.
* `Skein.Fibred.exists_isGermFamily_sameFraming`: the statement for two families of bands which
  sweep out the same set.
-/

open Set Filter Topology
open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-! ### Sliding a band along its fibres -/

section slide

variable {M : Type*} {n : ℕ}

open Classical in
/-- The slide of the `i`-th band of the family `b` along its fibres by `c`: the point
`b i (s, t)` of the band goes to `b i (s, t - c)`, and the points outside the band stay in
place. -/
def bandSlide (b : Fin n → ℝ × ℝ → M) (i : Fin n) (c : ℝ) (x : M) : M :=
  if h : x ∈ band b i then b i ((exists_apply_bandHeight h).2.choose, bandHeight b i x - c)
  else x

/-- The slide by `0` moves nothing. -/
theorem bandSlide_zero (b : Fin n → ℝ × ℝ → M) (i : Fin n) (x : M) : bandSlide b i 0 x = x := by
  unfold bandSlide
  split_ifs with h
  · rw [sub_zero]
    exact (exists_apply_bandHeight h).2.choose_spec
  · rfl

/-! ### The two steps in the parameter of the family -/

/-- A smooth step from `0` at `u = 0` to `1` for `u ≥ 1 / 3`. -/
def slideStepFst (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u)

/-- A smooth step from `0` for `u ≤ 2 / 3` to `1` at `u = 1`. -/
def slideStepSnd (u : ℝ) : ℝ :=
  Real.smoothTransition (3 * u - 2)

/-- The first step is smooth. -/
theorem contDiff_slideStepFst : ContDiff ℝ ∞ slideStepFst :=
  Real.smoothTransition.contDiff.comp (contDiff_const.mul contDiff_id)

/-- The second step is smooth. -/
theorem contDiff_slideStepSnd : ContDiff ℝ ∞ slideStepSnd :=
  Real.smoothTransition.contDiff.comp ((contDiff_const.mul contDiff_id).sub contDiff_const)

/-- The first step starts at `0`. -/
theorem slideStepFst_zero : slideStepFst 0 = 0 := by
  simp [slideStepFst]

/-- The first step is over at `u = 1 / 3`. -/
theorem slideStepFst_of_le {u : ℝ} (hu : 1 / 3 ≤ u) : slideStepFst u = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The first step takes its values in `[0, 1]`: lower bound. -/
theorem slideStepFst_nonneg (u : ℝ) : 0 ≤ slideStepFst u :=
  Real.smoothTransition.nonneg _

/-- The first step takes its values in `[0, 1]`: upper bound. -/
theorem slideStepFst_le_one (u : ℝ) : slideStepFst u ≤ 1 :=
  Real.smoothTransition.le_one _

/-- The second step does not start before `u = 2 / 3`. -/
theorem slideStepSnd_of_le {u : ℝ} (hu : u ≤ 2 / 3) : slideStepSnd u = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

/-- The second step ends at `1`. -/
theorem slideStepSnd_one : slideStepSnd 1 = 1 :=
  Real.smoothTransition.one_of_one_le (by norm_num)

/-- The second step takes its values in `[0, 1]`: lower bound. -/
theorem slideStepSnd_nonneg (u : ℝ) : 0 ≤ slideStepSnd u :=
  Real.smoothTransition.nonneg _

/-- The second step takes its values in `[0, 1]`: upper bound. -/
theorem slideStepSnd_le_one (u : ℝ) : slideStepSnd u ≤ 1 :=
  Real.smoothTransition.le_one _

/-! ### The family -/

/-- The family of maps joining the bands `b` to germs along the cores of the bands `b'`: the
fibre coordinate `t` of `b i` is moved to `ψ i (s, t)`, and then the band is slid along the
fibres of `b' i` by `lam i 0`. -/
def slideFamily (b b' : Fin n → ℝ × ℝ → M) (ψ : Fin n → ℝ × ℝ → ℝ) (lam : Fin n → ℝ → ℝ) (u : ℝ)
    (i : Fin n) (p : ℝ × ℝ) : M :=
  bandSlide b' i (slideStepSnd u * lam i 0)
    (b i (p.1, (1 - slideStepFst u) * p.2 + slideStepFst u * ψ i p))

/-- The family starts at the bands `b`. -/
theorem slideFamily_zero (b b' : Fin n → ℝ × ℝ → M) (ψ : Fin n → ℝ × ℝ → ℝ)
    (lam : Fin n → ℝ → ℝ) : slideFamily b b' ψ lam 0 = b := by
  funext i p
  have h2 : slideStepSnd 0 = 0 := slideStepSnd_of_le (by norm_num)
  simp [slideFamily, slideStepFst_zero, h2, bandSlide_zero]

/-- In the first two thirds of the family nothing is slid. -/
theorem slideFamily_of_slideStepSnd_eq_zero (b b' : Fin n → ℝ × ℝ → M) (ψ : Fin n → ℝ × ℝ → ℝ)
    (lam : Fin n → ℝ → ℝ) {u : ℝ} (hu : slideStepSnd u = 0) (i : Fin n) (p : ℝ × ℝ) :
    slideFamily b b' ψ lam u i p
      = b i (p.1, (1 - slideStepFst u) * p.2 + slideStepFst u * ψ i p) := by
  simp [slideFamily, hu, bandSlide_zero]

end slide

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n : ℕ}

/-- The slide of a band in its own parameters: the height drops by `c`. -/
theorem IsBandFamily.bandSlide_apply {b : Fin n → ℝ × ℝ → M} (hb : IsBandFamily I b) (i : Fin n)
    (c : ℝ) {p : ℝ × ℝ} (hp : |p.2| ≤ 1) : bandSlide b i c (b i p) = b i (p.1, p.2 - c) := by
  have hx : b i p ∈ band b i := ⟨p, ⟨mem_univ _, abs_le.1 hp⟩, rfl⟩
  unfold bandSlide
  rw [dif_pos hx]
  have hspec := (exists_apply_bandHeight hx).2.choose_spec
  generalize (exists_apply_bandHeight hx).2.choose = s₀ at hspec ⊢
  rw [hb.bandHeight_apply i hp] at hspec ⊢
  obtain ⟨-, -, k, hk⟩ := hb.2.2.2.1 i i s₀ p.2 p.1 p.2 hp hp hspec
  rw [hk, hb.apply_add_int]

section

variable [IsManifold I ∞ M] [T2Space M] {b b' : Fin n → ℝ × ℝ → M} {ψ : Fin n → ℝ × ℝ → ℝ}
  {lam : Fin n → ℝ → ℝ}

omit [IsManifold I ∞ M] [T2Space M] in
/-- The height in the second band of the point of parameters `(s, ψ i (s, t))` of the first
band is `lam i t`. -/
theorem IsBandFamily.bandHeight_apply_of_level (hb' : IsBandFamily I b')
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (i : Fin n) (s t : ℝ) : bandHeight b' i (b i (s, ψ i (s, t))) = lam i t := by
  have h1 : b i (s, ψ i (s, t)) ∈ range fun s' => b' i (s', lam i t) := by
    rw [← hlevel i t]
    exact mem_range_self s
  obtain ⟨s', hs'⟩ := h1
  rw [← hs']
  exact hb'.bandHeight_apply i (p := (s', lam i t)) (hlam i t)

/-- **The second parametrisation, locally.**  Near each point `(s₀, t₀)` the point
`b i (s, ψ i (s, t))` is `b' i (F (s, t))` for a map `F` of the plane which is smooth at
`(s₀, t₀)` with injective derivative there and has second coordinate `lam i t`. -/
theorem IsBandFamily.exists_local_of_level (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hsub : ∀ i, band b i ⊆ band b' i) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (habs : ∀ i s t, |ψ i (s, t)| ≤ 1) (hder : ∀ i s t, 0 < fderiv ℝ (ψ i) (s, t) (0, 1))
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (i : Fin n) (s₀ t₀ : ℝ) :
    ∃ F : ℝ × ℝ → ℝ × ℝ, ContDiffAt ℝ ∞ F (s₀, t₀) ∧
      Function.Injective (fderiv ℝ F (s₀, t₀)) ∧
      ∀ᶠ q : ℝ × ℝ in 𝓝 (s₀, t₀), (F q).2 = lam i q.2 ∧ b' i (F q) = b i (q.1, ψ i q) := by
  have hp₀ : |((s₀, ψ i (s₀, t₀)) : ℝ × ℝ).2| ≤ 1 := habs i s₀ t₀
  obtain ⟨s', hs'⟩ : ∃ s', b' i (s', lam i t₀) = b i (s₀, ψ i (s₀, t₀)) := by
    have h1 : b i (s₀, ψ i (s₀, t₀)) ∈ range fun s' => b' i (s', lam i t₀) := by
      rw [← hlevel i t₀]
      exact mem_range_self s₀
    exact h1
  obtain ⟨θ, hθ, -, hev, hinj⟩ := hb.exists_transition hb' (hsub i) hp₀
    (p₀' := (s', lam i t₀)) (hlam i t₀) hs'.symm
  have hψd : DifferentiableAt ℝ (ψ i) (s₀, t₀) := (hψ i).differentiable (by simp) _
  have hg : DifferentiableAt ℝ (fun q : ℝ × ℝ => (q.1, ψ i q)) (s₀, t₀) :=
    differentiableAt_fst.prodMk hψd
  refine ⟨fun q => θ (q.1, ψ i q), ?_, ?_, ?_⟩
  · exact hθ.comp (s₀, t₀) (contDiffAt_fst.prodMk (hψ i).contDiffAt)
  · have h1 : fderiv ℝ (fun q : ℝ × ℝ => θ (q.1, ψ i q)) (s₀, t₀)
        = (fderiv ℝ θ (s₀, ψ i (s₀, t₀))).comp
          (fderiv ℝ (fun q : ℝ × ℝ => (q.1, ψ i q)) (s₀, t₀)) :=
      fderiv_comp (s₀, t₀) (hθ.differentiableAt (by simp)) hg
    rw [h1]
    exact hinj.comp (injective_fderiv_prodMk_fst hψd (hder i s₀ t₀).ne')
  · have hcont : ContinuousAt (fun q : ℝ × ℝ => (q.1, ψ i q)) (s₀, t₀) := hg.continuousAt
    filter_upwards [hcont.eventually hev] with q hq
    obtain ⟨h1, h2⟩ := hq (habs i q.1 q.2)
    refine ⟨?_, h2⟩
    have h3 := hb'.bandHeight_apply i h1
    rw [h2] at h3
    rw [← h3]
    exact hb'.bandHeight_apply_of_level hlam hlevel i q.1 q.2

/-- **The family is smooth**, jointly in its parameter and the two variables of the band. -/
theorem IsBandFamily.contMDiff_slideFamily (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hsub : ∀ i, band b i ⊆ band b' i) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (habs : ∀ i s t, |ψ i (s, t)| ≤ 1) (hder : ∀ i s t, 0 < fderiv ℝ (ψ i) (s, t) (0, 1))
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (i : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ => slideFamily b b' ψ lam q.1 i q.2 := by
  intro q₀
  rcases lt_or_ge q₀.1 (2 / 3) with hu | hu
  · -- before the slide starts the family is `b` in new fibre coordinates
    have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
        (q.2.1, (1 - slideStepFst q.1) * q.2.2 + slideStepFst q.1 * ψ i q.2) := by
      have h2 := hψ i
      have h3 := contDiff_slideStepFst
      fun_prop
    have h4 : ContMDiff 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ fun q : ℝ × ℝ × ℝ =>
        b i (q.2.1, (1 - slideStepFst q.1) * q.2.2 + slideStepFst q.1 * ψ i q.2) :=
      (hb.1 i).comp h1.contMDiff
    refine (h4 q₀).congr_of_eventuallyEq ?_
    have hopen : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, q.1 < 2 / 3 :=
      (isOpen_lt continuous_fst continuous_const).mem_nhds hu
    filter_upwards [hopen] with q hq
    exact slideFamily_of_slideStepSnd_eq_zero b b' ψ lam (slideStepSnd_of_le hq.le) i q.2
  · -- once the fibre coordinate has been changed the family is a slide of `b'`, locally
    obtain ⟨F, hF, -, hFev⟩ :=
      hb.exists_local_of_level hb' hsub hψ habs hder hlam hlevel i q₀.2.1 q₀.2.2
    have hF' : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ => F q.2) q₀ := hF.comp q₀ contDiffAt_snd
    have h1 : ContDiffAt ℝ ∞ (fun q : ℝ × ℝ × ℝ =>
        ((F q.2).1, (F q.2).2 - slideStepSnd q.1 * lam i 0)) q₀ :=
      (contDiffAt_fst.comp q₀ hF').prodMk ((contDiffAt_snd.comp q₀ hF').sub
        ((contDiff_slideStepSnd.contDiffAt.comp q₀ contDiffAt_fst).mul contDiffAt_const))
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ (fun q : ℝ × ℝ × ℝ =>
        b' i ((F q.2).1, (F q.2).2 - slideStepSnd q.1 * lam i 0)) q₀ :=
      ((hb'.1 i) _).comp q₀ h1.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    have hopen : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀, 1 / 3 < q.1 :=
      (isOpen_lt continuous_const continuous_fst).mem_nhds
        (show (1 : ℝ) / 3 < q₀.1 by linarith)
    have hF2 : ∀ᶠ q : ℝ × ℝ × ℝ in 𝓝 q₀,
        (F q.2).2 = lam i q.2.2 ∧ b' i (F q.2) = b i (q.2.1, ψ i q.2) :=
      continuous_snd.continuousAt.eventually hFev
    filter_upwards [hopen, hF2] with q hq ⟨hq1, hq2⟩
    simp only [slideFamily]
    rw [slideStepFst_of_le hq.le, sub_self, zero_mul, zero_add, one_mul, ← hq2,
      hb'.bandSlide_apply i _ (by rw [hq1]; exact hlam i _)]

omit [IsManifold I ∞ M] [T2Space M] in
/-- Once the fibre coordinate has been changed, the core of the family is a circle of constant
height of the second band. -/
theorem IsBandFamily.exists_slideFamily_core (hb' : IsBandFamily I b')
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    {u : ℝ} (hu : slideStepFst u = 1) (i : Fin n) (s : ℝ) :
    ∃ s', b i (s, ψ i (s, 0)) = b' i (s', lam i 0) ∧
      slideFamily b b' ψ lam u i (s, 0) = b' i (s', lam i 0 - slideStepSnd u * lam i 0) := by
  have h1 : b i (s, ψ i (s, 0)) ∈ range fun s' => b' i (s', lam i 0) := by
    rw [← hlevel i 0]
    exact mem_range_self s
  obtain ⟨s', hs'⟩ := h1
  refine ⟨s', hs'.symm, ?_⟩
  simp only [slideFamily]
  rw [hu, sub_self, zero_mul, zero_add, one_mul, ← hs',
    hb'.bandSlide_apply i _ (p := (s', lam i 0)) (hlam i 0)]

/-- The core of a band after a change of the fibre coordinate stays in the strip. -/
theorem abs_slideStepFst_mul_le {x : ℝ} (hx : |x| ≤ 1) (u : ℝ) :
    |(1 - slideStepFst u) * 0 + slideStepFst u * x| ≤ 1 := by
  rw [mul_zero, zero_add, abs_mul, abs_of_nonneg (slideStepFst_nonneg u)]
  exact mul_le_one₀ (slideStepFst_le_one u) (abs_nonneg x) hx

/-- The core of a band during the slide stays in the strip. -/
theorem abs_sub_slideStepSnd_mul_le {x : ℝ} (hx : |x| ≤ 1) (u : ℝ) :
    |x - slideStepSnd u * x| ≤ 1 := by
  have h1 : x - slideStepSnd u * x = (1 - slideStepSnd u) * x := by ring
  rw [h1, abs_mul, abs_of_nonneg (sub_nonneg.2 (slideStepSnd_le_one u))]
  exact mul_le_one₀ (by linarith [slideStepSnd_nonneg u]) (abs_nonneg x) hx

/-- **The maps of the family are band germs.** -/
theorem IsBandFamily.isBandGerm_slideFamily (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (hsub : ∀ i, band b i ⊆ band b' i) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (habs : ∀ i s t, |ψ i (s, t)| ≤ 1) (hder : ∀ i s t, 0 < fderiv ℝ (ψ i) (s, t) (0, 1))
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (u : ℝ) : IsBandGerm I (slideFamily b b' ψ lam u) := by
  have hcases : slideStepSnd u = 0 ∨ slideStepFst u = 1 := by
    rcases le_or_gt u (2 / 3) with h | h
    · exact Or.inl (slideStepSnd_of_le h)
    · exact Or.inr (slideStepFst_of_le (by linarith))
  have hψd : ∀ i, Differentiable ℝ (ψ i) := fun i => (hψ i).differentiable (by simp)
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s => ?_, fun i j s s' h => ?_, fun i s => ?_⟩
  · have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ × ℝ) ∞ fun p : ℝ × ℝ => (u, p) :=
      (contDiff_const.prodMk contDiff_id).contMDiff
    exact (hb.contMDiff_slideFamily hb' hsub hψ habs hder hlam hlevel i).comp h1
  · simp only [slideFamily]
    rw [hper i s t, hb.2.1 i s]
  · rcases hcases with hB | hA
    · have hfun : slideFamily b b' ψ lam u i = fun q : ℝ × ℝ =>
          b i ((fun q : ℝ × ℝ => (q.1, (1 - slideStepFst u) * q.2 + slideStepFst u * ψ i q)) q) :=
        funext fun q => slideFamily_of_slideStepSnd_eq_zero b b' ψ lam hB i q
      rw [hfun]
      have hd : HasFDerivAt (fun q : ℝ × ℝ => (1 - slideStepFst u) * q.2 + slideStepFst u * ψ i q)
          ((1 - slideStepFst u) • ContinuousLinearMap.snd ℝ ℝ ℝ
            + slideStepFst u • fderiv ℝ (ψ i) (s, 0)) (s, 0) :=
        (hasFDerivAt_snd.const_mul _).add ((hψd i _).hasFDerivAt.const_mul _)
      refine injective_mfderiv_comp_of_injective (hb.1 i) (s, 0)
        (differentiableAt_fst.prodMk hd.differentiableAt) ?_
        (injective_fderiv_prodMk_fst hd.differentiableAt ?_)
      · exact hb.2.2.1 i s _ (abs_slideStepFst_mul_le (habs i s 0) u)
      · rw [hd.fderiv]
        simp only [add_apply, smul_apply, ContinuousLinearMap.coe_snd', smul_eq_mul, mul_one]
        have h1 := hder i s 0
        have h2 := slideStepFst_nonneg u
        have h3 := slideStepFst_le_one u
        rcases h2.eq_or_lt with h4 | h4
        · rw [← h4]
          norm_num
        · have h5 := mul_pos h4 h1
          linarith
    · obtain ⟨F, hF, hFinj, hFev⟩ :=
        hb.exists_local_of_level hb' hsub hψ habs hder hlam hlevel i s 0
      have heq : slideFamily b b' ψ lam u i =ᶠ[𝓝 (s, 0)] fun q : ℝ × ℝ =>
          b' i ((fun q : ℝ × ℝ => F q - (0, slideStepSnd u * lam i 0)) q) := by
        filter_upwards [hFev] with q hq
        obtain ⟨hq1, hq2⟩ := hq
        simp only [slideFamily]
        rw [hA, sub_self, zero_mul, zero_add, one_mul, ← hq2,
          hb'.bandSlide_apply i _ (by rw [hq1]; exact hlam i _)]
        congr 1
        ext <;> simp
      rw [heq.mfderiv_eq]
      have hT : HasFDerivAt (fun q : ℝ × ℝ => F q - (0, slideStepSnd u * lam i 0))
          (fderiv ℝ F (s, 0)) (s, 0) :=
        (hF.differentiableAt (by simp)).hasFDerivAt.sub_const _
      refine injective_mfderiv_comp_of_injective (hb'.1 i) (s, 0) hT.differentiableAt ?_
        (by rw [hT.fderiv]; exact hFinj)
      have h1 := hFev.self_of_nhds.1
      have h2 : F (s, 0) - (0, slideStepSnd u * lam i 0)
          = ((F (s, 0)).1, lam i 0 - slideStepSnd u * lam i 0) := by
        ext
        · simp
        · simp [h1]
      rw [h2]
      exact hb'.2.2.1 i _ _ (abs_sub_slideStepSnd_mul_le (hlam i 0) u)
  · rcases hcases with hB | hA
    · rw [slideFamily_of_slideStepSnd_eq_zero b b' ψ lam hB,
        slideFamily_of_slideStepSnd_eq_zero b b' ψ lam hB] at h
      obtain ⟨hij, -, k, hk⟩ := hb.2.2.2.1 i j s _ s' _
        (abs_slideStepFst_mul_le (habs i s 0) u) (abs_slideStepFst_mul_le (habs j s' 0) u) h
      exact ⟨hij, k, hk⟩
    · obtain ⟨σ, hσ1, hσ2⟩ := hb'.exists_slideFamily_core hlam hlevel hA i s
      obtain ⟨σ', hσ'1, hσ'2⟩ := hb'.exists_slideFamily_core hlam hlevel hA j s'
      rw [hσ2, hσ'2] at h
      obtain ⟨hij, -, k, hk⟩ := hb'.2.2.2.1 i j σ _ σ' _
        (abs_sub_slideStepSnd_mul_le (hlam i 0) u) (abs_sub_slideStepSnd_mul_le (hlam j 0) u) h
      subst hij
      refine ⟨rfl, ?_⟩
      have h3 : b i (s, ψ i (s, 0)) = b i (s', ψ i (s', 0)) := by
        rw [hσ1, hσ'1, hk, hb'.apply_add_int]
      obtain ⟨-, -, k', hk'⟩ := hb.2.2.2.1 i i s _ s' _ (habs i s 0) (habs i s' 0) h3
      exact ⟨k', hk'⟩
  · rcases hcases with hB | hA
    · rw [slideFamily_of_slideStepSnd_eq_zero b b' ψ lam hB]
      exact hb.2.2.2.2 i s _ (abs_slideStepFst_mul_le (habs i s 0) u)
    · obtain ⟨σ, -, hσ2⟩ := hb'.exists_slideFamily_core hlam hlevel hA i s
      rw [hσ2]
      exact hb'.2.2.2.2 i σ _ (abs_sub_slideStepSnd_mul_le (hlam i 0) u)

end

/-! ### The degree of a change of parameter -/

section lift

variable {M : Type*}

/-- **The degree of a lift.**  Let `f` be a map of the line which takes the same value exactly
at the parameters differing by an integer, and let `ρ` be a differentiable lift through `f`,
with nowhere vanishing derivative, of a closed curve `c` of period `1` which takes the same
value only at parameters differing by an integer.  Then `ρ` raises the parameter by `1`, or
lowers it by `1`, along each period. -/
theorem add_one_or_sub_one_of_lift {f c : ℝ → M} {ρ : ℝ → ℝ}
    (hf : ∀ x y, f x = f y → ∃ k : ℤ, y = x + k) (hfper : ∀ (x : ℝ) (k : ℤ), f (x + k) = f x)
    (hcper : ∀ s, c (s + 1) = c s) (hc : ∀ s s', c s = c s' → ∃ k : ℤ, s' = s + k)
    (hρ : Differentiable ℝ ρ) (hρ0 : ∀ s, deriv ρ s ≠ 0) (hlift : ∀ s, f (ρ s) = c s) :
    (∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1 := by
  have hint : ∀ s, ∃ k : ℤ, ρ (s + 1) = ρ s + k := fun s =>
    hf (ρ s) (ρ (s + 1)) (by rw [hlift, hlift, hcper])
  -- strictly inside a period the lift does not move by an integer
  have hkey : ∀ s y : ℝ, (ρ s < y ∧ y < ρ (s + 1) ∨ ρ (s + 1) < y ∧ y < ρ s) →
      ∀ m : ℤ, y ≠ ρ s + m := by
    intro s y hy m hym
    have h4 : y ∈ ρ '' uIcc s (s + 1) := by
      apply intermediate_value_uIcc hρ.continuous.continuousOn
      rw [mem_uIcc]
      rcases hy with ⟨h2, h3⟩ | ⟨h2, h3⟩
      · exact Or.inl ⟨h2.le, h3.le⟩
      · exact Or.inr ⟨h2.le, h3.le⟩
    obtain ⟨x, hx, hxy⟩ := h4
    rw [uIcc_of_le (by linarith)] at hx
    have hx0 : x ≠ s := by
      rintro rfl
      rcases hy with ⟨h2, -⟩ | ⟨-, h3⟩ <;> linarith
    have hx1 : x ≠ s + 1 := by
      rintro rfl
      rcases hy with ⟨-, h3⟩ | ⟨h2, -⟩ <;> linarith
    have h5 : c s = c x := by
      rw [← hlift, ← hlift, hxy, hym, hfper]
    obtain ⟨j, hj⟩ := hc s x h5
    have h6 : (0 : ℝ) < j := by
      have h := lt_of_le_of_ne hx.1 (Ne.symm hx0)
      linarith
    have h7 : (j : ℝ) < 1 := by
      have h := lt_of_le_of_ne hx.2 hx1
      linarith
    have h8 : (0 : ℤ) < j := by exact_mod_cast h6
    have h9 : j < 1 := by exact_mod_cast h7
    omega
  -- the derivative of the lift has a constant sign
  rcases hasDerivWithinAt_forall_lt_or_forall_gt_of_forall_ne (s := univ) convex_univ
    (fun x _ => (hρ x).hasDerivAt.hasDerivWithinAt) (fun x _ => hρ0 x) with hneg | hpos
  · right
    have hanti : StrictAnti ρ := strictAnti_of_deriv_neg fun x => hneg x (mem_univ x)
    intro s
    obtain ⟨k, hk⟩ := hint s
    have h1 : ρ (s + 1) < ρ s := hanti (by linarith)
    have hk1 : (k : ℝ) < 0 := by linarith
    have hk2 : k < 0 := by exact_mod_cast hk1
    have hk3 : k = -1 := by
      by_contra hne
      have hk4 : k ≤ -2 := by omega
      have hk5 : (k : ℝ) ≤ -2 := by exact_mod_cast hk4
      exact hkey s (ρ s - 1) (Or.inr ⟨by linarith, by linarith⟩) (-1) (by push_cast; ring)
    rw [hk, hk3]
    push_cast
    ring
  · left
    have hmono : StrictMono ρ := strictMono_of_deriv_pos fun x => hpos x (mem_univ x)
    intro s
    obtain ⟨k, hk⟩ := hint s
    have h1 : ρ s < ρ (s + 1) := hmono (by linarith)
    have hk1 : (0 : ℝ) < k := by linarith
    have hk2 : (0 : ℤ) < k := by exact_mod_cast hk1
    have hk3 : k = 1 := by
      by_contra hne
      have hk4 : (2 : ℤ) ≤ k := by omega
      have hk5 : (2 : ℝ) ≤ k := by exact_mod_cast hk4
      exact hkey s (ρ s + 1) (Or.inl ⟨by linarith, by linarith⟩) 1 (by push_cast; ring)
    rw [hk, hk3]
    push_cast
    ring

end lift

/-! ### Tangent planes -/

section tangent

/-- The image of the differential at `p` of a map `f` of the plane into `M`, as a subspace of
the model vector space: the tangent plane at `f p` of the surface swept out by `f`, where the
differential is injective. -/
def tangentRange (I : ModelWithCorners ℝ E H) (f : ℝ × ℝ → M) (p : ℝ × ℝ) : Submodule ℝ E :=
  LinearMap.range (mfderiv 𝓘(ℝ, ℝ × ℝ) I f p).toLinearMap

/-- Maps which agree near a point have the same image of the differential there. -/
theorem tangentRange_congr_of_eventuallyEq {f₁ f : ℝ × ℝ → M} {p : ℝ × ℝ} (h : f₁ =ᶠ[𝓝 p] f) :
    tangentRange I f₁ p = tangentRange I f p :=
  congrArg (fun L : ℝ × ℝ →L[ℝ] E => LinearMap.range L.toLinearMap) h.mfderiv_eq

/-- The image of the differential of a composite `f ∘ g` is the image of the differential of `f`
where the derivative of the map `g` of the plane is injective. -/
theorem tangentRange_comp_of_injective {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    {g : ℝ × ℝ → ℝ × ℝ} (p : ℝ × ℝ) (hg : DifferentiableAt ℝ g p)
    (h2 : Function.Injective (fderiv ℝ g p)) :
    tangentRange I (fun q => f (g q)) p = tangentRange I f (g p) := by
  have hA : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) g p := hg.mdifferentiableAt
  have hf' : MDifferentiableAt 𝓘(ℝ, ℝ × ℝ) I f (g p) := hf.mdifferentiableAt (by simp)
  have hcomp : mfderiv 𝓘(ℝ, ℝ × ℝ) I (fun q => f (g q)) p =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (g p)).comp (fderiv ℝ g p) := by
    have := mfderiv_comp p hf' hA
    rw [mfderiv_eq_fderiv] at this
    exact this
  obtain ⟨A, hA'⟩ := exists_continuousLinearEquiv_of_injective _ h2
  have h3 : ∀ w, fderiv ℝ g p (A.symm w) = w := fun w => by
    rw [← hA']
    exact A.apply_symm_apply w
  unfold tangentRange
  rw [hcomp]
  ext v
  constructor
  · rintro ⟨w, rfl⟩
    exact ⟨fderiv ℝ g p w, rfl⟩
  · rintro ⟨w, rfl⟩
    exact ⟨A.symm w, congrArg (mfderiv 𝓘(ℝ, ℝ × ℝ) I f (g p)) (h3 w)⟩

/-- The differential of a smooth map of the strip with period `1` in the first variable has the
same image at two parameters with the same second coordinate and first coordinates differing by
an integer. -/
theorem tangentRange_eq_of_periodic {f : ℝ × ℝ → M} (hf : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ f)
    (hper : ∀ s t, f (s + 1, t) = f (s, t)) {p q : ℝ × ℝ} (k : ℤ) (h1 : q.1 = p.1 + k)
    (h2 : q.2 = p.2) : tangentRange I f q = tangentRange I f p := by
  have hd : HasFDerivAt (fun x : ℝ × ℝ => x + ((k : ℝ), (0 : ℝ)))
      (ContinuousLinearMap.id ℝ (ℝ × ℝ)) p := (hasFDerivAt_id p).add_const _
  have e : (fun x : ℝ × ℝ => f (x + ((k : ℝ), (0 : ℝ)))) = f := by
    funext x
    have hx : x + ((k : ℝ), (0 : ℝ)) = (x.1 + k, x.2) := Prod.ext rfl (add_zero x.2)
    rw [hx]
    exact apply_add_int_of_periodic hper k x.1 x.2
  have h3 := tangentRange_comp_of_injective hf (g := fun x : ℝ × ℝ => x + ((k : ℝ), (0 : ℝ))) p
    hd.differentiableAt (by rw [hd.fderiv]; exact fun a b hab => hab)
  have hq : q = p + ((k : ℝ), (0 : ℝ)) := Prod.ext h1 (by rw [h2]; exact (add_zero p.2).symm)
  rw [e] at h3
  rw [hq, h3]

end tangent

/-! ### The end of the family -/

section

variable [IsManifold I ∞ M]

omit [IsManifold I ∞ M] in
/-- The cores of a band germ form a core system. -/
theorem IsBandGerm.isCoreSystem {g : Fin n → ℝ × ℝ → M} (hg : IsBandGerm I g) :
    Fibred.IsCoreSystem I fun i s => g i (s, 0) := by
  obtain ⟨hsm, hper, hinj, hsep, hint⟩ := hg
  have hι : ContMDiff 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) ∞ fun s : ℝ => ((s, 0) : ℝ × ℝ) :=
    (contDiff_id.prodMk contDiff_const).contMDiff
  refine ⟨fun i => (hsm i).comp hι, fun i s => hper i s 0, fun i s => ?_, hsep, hint⟩
  have h1 : mfderiv 𝓘(ℝ, ℝ) I (fun s : ℝ => g i (s, 0)) s =
      (mfderiv 𝓘(ℝ, ℝ × ℝ) I (g i) (s, 0)).comp
        (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s) :=
    mfderiv_comp s ((hsm i).mdifferentiableAt (by simp)) (hι.mdifferentiableAt (by simp))
  rw [h1]
  have h2 : mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) (fun s : ℝ => ((s, 0) : ℝ × ℝ)) s =
      (ContinuousLinearMap.id ℝ ℝ).prod (0 : ℝ →L[ℝ] ℝ) := by
    rw [mfderiv_eq_fderiv]
    exact ((hasFDerivAt_id s).prodMk (hasFDerivAt_const (0 : ℝ) s)).fderiv
  rw [h2]
  refine (hinj i s).comp ?_
  intro x y hxy
  exact congrArg Prod.fst hxy

variable [T2Space M] {b b' : Fin n → ℝ × ℝ → M} {ψ : Fin n → ℝ × ℝ → ℝ} {lam : Fin n → ℝ → ℝ}

/-- **The end of the family.**  The core of the `i`-th germ at the end of the family is the core
of the band `b' i`, run through with a parameter `ρ` which goes once round the circle in one of
the two directions, and the germ has the tangent planes of the band `b' i` along it. -/
theorem IsBandFamily.exists_reparam_slideFamily_one (hb : IsBandFamily I b)
    (hb' : IsBandFamily I b') (hsub : ∀ i, band b i ⊆ band b' i) (hψ : ∀ i, ContDiff ℝ ∞ (ψ i))
    (hper : ∀ i s t, ψ i (s + 1, t) = ψ i (s, t))
    (habs : ∀ i s t, |ψ i (s, t)| ≤ 1) (hder : ∀ i s t, 0 < fderiv ℝ (ψ i) (s, t) (0, 1))
    (hlam : ∀ i t, |lam i t| ≤ 1)
    (hlevel : ∀ i t, (range fun s => b i (s, ψ i (s, t))) = range fun s => b' i (s, lam i t))
    (i : Fin n) :
    ∃ ρ : ℝ → ℝ, ContDiff ℝ ∞ ρ ∧ (∀ s, deriv ρ s ≠ 0) ∧
      ((∀ s, ρ (s + 1) = ρ s + 1) ∨ ∀ s, ρ (s + 1) = ρ s - 1) ∧
      ∀ s, b' i (ρ s, 0) = slideFamily b b' ψ lam 1 i (s, 0) ∧
        tangentRange I (b' i) (ρ s, 0) = tangentRange I (slideFamily b b' ψ lam 1 i) (s, 0) := by
  have hA : slideStepFst 1 = 1 := slideStepFst_of_le (by norm_num)
  have hgerm : IsBandGerm I (slideFamily b b' ψ lam 1) :=
    hb.isBandGerm_slideFamily hb' hsub hψ hper habs hder hlam hlevel 1
  have hc' : Fibred.IsCoreSystem I fun i s => b' i (s, 0) := hb'.isBandGerm.isCoreSystem
  have hc : Fibred.IsCoreSystem I fun i s => slideFamily b b' ψ lam 1 i (s, 0) :=
    hgerm.isCoreSystem
  have hf : ∀ x y : ℝ, b' i (x, 0) = b' i (y, 0) → ∃ k : ℤ, y = x + k := fun x y h =>
    (hc'.2.2.2.1 i i x y h).2
  have hfper : ∀ (x : ℝ) (k : ℤ), b' i (x + k, 0) = b' i (x, 0) := fun x k =>
    hb'.apply_add_int i x 0 k
  -- the core at the end of the family lies on the core of `b' i`
  have hrange : (range fun s => slideFamily b b' ψ lam 1 i (s, 0))
      ⊆ range fun s => b' i (s, 0) := by
    rintro x ⟨s, rfl⟩
    obtain ⟨s', -, hs'⟩ := hb'.exists_slideFamily_core hlam hlevel hA i s
    rw [slideStepSnd_one, one_mul, sub_self] at hs'
    exact ⟨s', hs'.symm⟩
  -- so it is the core of `b' i` in another parameter
  obtain ⟨ρ, hρc, hρ⟩ := Fibred.exists_continuous_lift (hc'.1 i).continuous (hc'.2.1 i) hf
    (hc.1 i).continuous hrange
  have hρs : ContDiff ℝ ∞ ρ :=
    Fibred.contDiff_of_comp_eq (hc'.1 i) (hc'.2.2.1 i) (hc.1 i) hρc hρ
  have hρ0 : ∀ s, deriv ρ s ≠ 0 := fun s =>
    Fibred.deriv_ne_zero_of_comp_eq (hc'.1 i) hρs hρ (hc.2.2.1 i s)
  refine ⟨ρ, hρs, hρ0, ?_, fun s₀ => ⟨(hρ s₀).symm, ?_⟩⟩
  · exact add_one_or_sub_one_of_lift hf hfper (hc.2.1 i)
      (fun s s' h => (hc.2.2.2.1 i i s s' h).2) (hρs.differentiable (by simp)) hρ0
      fun s => (hρ s).symm
  · -- near the point of the core the germ is `b' i` after a local change of parameters
    obtain ⟨F, hF, hFinj, hFev⟩ :=
      hb.exists_local_of_level hb' hsub hψ habs hder hlam hlevel i s₀ 0
    have hFeq : slideFamily b b' ψ lam 1 i =ᶠ[𝓝 (s₀, 0)]
        fun q : ℝ × ℝ => b' i (F q - (0, lam i 0)) := by
      filter_upwards [hFev] with q hq
      obtain ⟨hq1, hq2⟩ := hq
      simp only [slideFamily]
      rw [hA, slideStepSnd_one, sub_self, zero_mul, zero_add, one_mul, one_mul, ← hq2,
        hb'.bandSlide_apply i _ (by rw [hq1]; exact hlam i _)]
      congr 1
      ext <;> simp
    have hT : HasFDerivAt (fun q : ℝ × ℝ => F q - (0, lam i 0)) (fderiv ℝ F (s₀, 0)) (s₀, 0) :=
      (hF.differentiableAt (by simp)).hasFDerivAt.sub_const _
    rw [tangentRange_congr_of_eventuallyEq hFeq,
      tangentRange_comp_of_injective (hb'.1 i) (g := fun q : ℝ × ℝ => F q - (0, lam i 0))
        (s₀, 0) hT.differentiableAt (by rw [hT.fderiv]; exact hFinj)]
    have h2 : (F (s₀, 0)).2 = lam i 0 := hFev.self_of_nhds.1
    -- the two parameters of this point of the core of `b' i` differ by an integer
    have h3 : b' i ((F (s₀, 0) - (0, lam i 0)).1, 0) = b' i (ρ s₀, 0) := by
      have h4 : slideFamily b b' ψ lam 1 i (s₀, 0) = b' i (F (s₀, 0) - (0, lam i 0)) :=
        hFeq.self_of_nhds
      have h5 : slideFamily b b' ψ lam 1 i (s₀, 0) = b' i (ρ s₀, 0) := hρ s₀
      rw [← h5, h4]
      congr 1
      ext
      · simp
      · simp [h2]
    obtain ⟨k, hk⟩ := hf _ _ h3
    refine tangentRange_eq_of_periodic (hb'.1 i) (hb'.2.1 i) k hk ?_
    simp [h2]

end

end Skein

namespace Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- Two families of bands which sweep out the same set are joined, up to the framing relation,
by a family of band germs inside the bands: the family starts at the first family of bands, and
its last germ has the cores of the second family, with the same tangent planes along them. -/
theorem exists_isGermFamily_sameFraming [T2Space M] {n n' : ℕ} {b : Fin n → ℝ × ℝ → M}
    {b' : Fin n' → ℝ × ℝ → M} (hb : IsBandFamily I b) (hb' : IsBandFamily I b')
    (h : bandSet b = bandSet b') :
    ∃ G : ℝ → Fin n → ℝ × ℝ → M, IsGermFamily I G ∧ G 0 = b ∧ SameFraming I (G 1) b' := by
  -- match the bands of the two families
  obtain ⟨e, he⟩ : ∃ e : Fin n ≃ Fin n', ∀ i, band b i = band b' (e i) := by
    rw [bandSet_eq_iUnion, bandSet_eq_iUnion] at h
    exact FinitePieces.exists_equiv hb.isConnected_band
      (fun i => (hb.isCompact_band i).isClosed) hb.pairwise_disjoint_band hb'.isConnected_band
      (fun i => (hb'.isCompact_band i).isClosed) hb'.pairwise_disjoint_band h
  have hb₁ : IsBandFamily I fun i => b' (e i) := hb'.reindex e.injective
  -- reflect the bands of the second family whose lower edge is the upper edge of the first
  have hε : ∀ i, ∃ ε : ℝ, (ε = 1 ∨ ε = -1) ∧
      ∀ s, bandHeight (fun i => b' (e i)) i (b i (s, -1)) = -ε := by
    intro i
    rcases hb.bandHeight_edges hb₁ (he i) with h1 | h1
    · exact ⟨1, Or.inl rfl, fun s => (h1 s).1⟩
    · exact ⟨-1, Or.inr rfl, fun s => by rw [(h1 s).1, neg_neg]⟩
  choose ε hε1 hε2 using hε
  have hε0 : ∀ i, ε i ≠ 0 := fun i => by
    rcases hε1 i with h | h <;> rw [h] <;> norm_num
  have hb₂ : IsBandFamily I fun i p => b' (e i) (p.1, ε i * p.2) := hb₁.comp_sign hε1
  have hband : ∀ i, band b i = band (fun i p => b' (e i) (p.1, ε i * p.2)) i := fun i =>
    (he i).trans (band_comp_sign (fun i => b' (e i)) hε1 i).symm
  have hbot : ∀ i s,
      bandHeight (fun i p => b' (e i) (p.1, ε i * p.2)) i (b i (s, -1)) = -1 := by
    intro i s
    have hx : b i (s, -1) ∈ band (fun i => b' (e i)) i :=
      he i ▸ ⟨(s, -1), ⟨mem_univ _, by simp⟩, rfl⟩
    obtain ⟨-, s', hs'⟩ := exists_apply_bandHeight hx
    rw [hε2 i s] at hs'
    have h1 : (fun i p => b' (e i) (p.1, ε i * p.2)) i (s', -1) = b i (s, -1) := by
      show b' (e i) (s', ε i * -1) = b i (s, -1)
      rw [mul_neg_one]
      exact hs'
    rw [← h1]
    exact hb₂.bandHeight_apply i (p := (s', -1)) (by simp)
  have hex := fun i => hb.exists_fibre_reparam hb₂ (hband i) (hbot i)
  choose ψ lam hψ hψper hψabs hψder hlamc hlamm hlamabs hlevel using hex
  have hsub : ∀ i, band b i ⊆ band (fun i p => b' (e i) (p.1, ε i * p.2)) i := fun i =>
    (hband i).subset
  refine ⟨slideFamily b (fun i p => b' (e i) (p.1, ε i * p.2)) ψ lam,
    ⟨fun i => hb.contMDiff_slideFamily hb₂ hsub hψ hψabs hψder hlamabs hlevel i,
      fun u _ => hb.isBandGerm_slideFamily hb₂ hsub hψ hψper hψabs hψder hlamabs hlevel u⟩,
    slideFamily_zero _ _ _ _, ?_⟩
  have hρ := fun i =>
    hb.exists_reparam_slideFamily_one hb₂ hsub hψ hψper hψabs hψder hlamabs hlevel i
  choose ρ hρ1 hρ2 hρ3 hρ4 using hρ
  refine ⟨e, ρ, fun i => ⟨hρ1 i, hρ2 i, hρ3 i, fun s => ?_⟩⟩
  obtain ⟨h1, h2⟩ := hρ4 i s
  constructor
  · rw [← h1]
    show b' (e i) (ρ i s, 0) = b' (e i) (ρ i s, ε i * 0)
    rw [mul_zero]
  · have hd : HasFDerivAt (fun p : ℝ × ℝ => ε i * p.2) (ε i • ContinuousLinearMap.snd ℝ ℝ ℝ)
        (ρ i s, 0) := hasFDerivAt_snd.const_mul (ε i)
    have h3 : tangentRange I (fun p : ℝ × ℝ => b' (e i) (p.1, ε i * p.2)) (ρ i s, 0)
        = tangentRange I (b' (e i)) (ρ i s, ε i * 0) :=
      tangentRange_comp_of_injective (hb'.1 (e i))
        (g := fun p : ℝ × ℝ => (p.1, ε i * p.2)) (ρ i s, 0)
        (differentiableAt_fst.prodMk hd.differentiableAt)
        (injective_fderiv_prodMk_fst hd.differentiableAt (by rw [hd.fderiv]; simpa using hε0 i))
    rw [mul_zero] at h3
    exact h3.symm.trans h2

end Skein.Fibred
