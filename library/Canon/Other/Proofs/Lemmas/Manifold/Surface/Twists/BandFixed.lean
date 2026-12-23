import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement

/-!
# Diffeomorphisms fixing the core of a band

A diffeomorphism which fixes the core of a band and one of its fibres is the identity near the
core after following it by a map isotopic to the identity inside a thin strip. That map fixes
every fibre whose part in the strip the diffeomorphism fixes.

The change of parameters is undone in three steps: a shear, a stretching normal to the core, and
a displacement which vanishes with its derivative on the core. Each of them vanishes on the fixed
fibres.

## Main results

* `IsAnnularBand.exists_isIsotopicToIdIn_fixing`: the normal form.
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

/-- A continuous function on a preconnected set whose values differ from a continuous one by
integers differs from it by one integer. -/
theorem eq_add_of_exists_int {s : Set ℝ} (hs : IsPreconnected s) {u v : ℝ → ℝ}
    (hu : ContinuousOn u s) (hv : ContinuousOn v s) (h : ∀ x ∈ s, ∃ m : ℤ, u x = v x + m)
    {x y : ℝ} (hx : x ∈ s) (hy : y ∈ s) : u y - v y = u x - v x := by
  have hsub : (fun x => u x - v x) '' s ⊆ range ((↑) : ℤ → ℝ) := by
    rintro _ ⟨z, hz, rfl⟩
    obtain ⟨m, hm⟩ := h z hz
    exact ⟨m, by simp [hm]⟩
  exact hs.constant_of_mapsTo Int.isClosedEmbedding_coe_real.isInducing.isDiscrete_range
    (hu.sub hv) (mapsTo_iff_image_subset.2 hsub) hy hx

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e : ℝ × ℝ → M}

/-- A diffeomorphism fixing the core of a band and the fibre at no turn is undone near the core
by a map isotopic to the identity inside a given strip, which fixes each fibre whose part in the
strip is fixed. -/
theorem IsAnnularBand.exists_isIsotopicToIdIn_fixing (he : IsAnnularBand I e)
    (φ : M ≃ₘ⟮I, I⟯ M) (hcore : ∀ x : ℝ, φ (e (x, 0)) = e (x, 0)) {r : ℝ} (hr : 0 < r)
    (hfibre : ∀ t, |t| ≤ r → φ (e (0, t)) = e (0, t)) :
    ∃ g, IsIsotopicToIdIn I (e '' {q | |q.2| ≤ r}) g ∧
      (∀ x : ℝ, ∀ᶠ z in 𝓝 (e (x, 0)), g (φ z) = z) ∧
      ∀ x : ℝ, (∀ t, |t| ≤ r → φ (e (x, t)) = e (x, t)) → ∀ t, g (e (x, t)) = e (x, t) := by
  have he' : IsAnnularBand I (φ ∘ e) :=
    { contMDiff := φ.contMDiff.comp he.contMDiff
      periodic := fun x s => congrArg φ (he.periodic x s)
      injective_mod := fun p q h => he.injective_mod p q (φ.injective h)
      bijective_mfderiv := fun q => by
        rw [mfderiv_comp q (φ.contMDiff.mdifferentiable (by simp) _)
          ((he.contMDiff.mdifferentiable (by simp)) q)]
        exact (φ.mfderivToContinuousLinearEquiv (by simp) (e q)).bijective.comp
          (he.bijective_mfderiv q) }
  obtain ⟨f₀, δ₀, hδ₀, k, hfs₀, hef₀, hfp₀, -, hfb₀⟩ :=
    he'.exists_transition he (congrArg range (funext fun x => hcore x))
  obtain ⟨δ, hδ, hδle, hδr⟩ : ∃ δ > (0 : ℝ), δ ≤ δ₀ ∧ δ ≤ r :=
    ⟨min δ₀ r, lt_min hδ₀ hr, min_le_left _ _, min_le_right _ _⟩
  set S : Set (ℝ × ℝ) := {q | |q.2| < δ}
  have hop : IsOpen S := isOpen_lt continuous_snd.abs continuous_const
  have hmem : ∀ x : ℝ, (x, (0 : ℝ)) ∈ S := fun x => by simp [S, hδ]
  have hS₀ : S ⊆ {q | |q.2| < δ₀} := fun q hq => lt_of_lt_of_le hq hδle
  -- the transition, normalised to fix the axis
  have hcont₀ : Continuous fun x : ℝ => (f₀ (x, 0)).1 :=
    ((hfs₀.continuousOn.comp_continuous (by fun_prop) fun x => hS₀ (hmem x))).fst
  obtain ⟨m, hm⟩ : ∃ m : ℤ, ∀ x : ℝ, f₀ (x, 0) = (x + m, 0) := by
    have h1 : ∀ x : ℝ, (f₀ (x, 0)).2 = 0 ∧ ∃ m : ℤ, (f₀ (x, 0)).1 = x + m := fun x => by
      obtain ⟨h2, m, hm⟩ := he.injective_mod (x, 0) (f₀ (x, 0))
        ((hef₀ (x, 0) (hS₀ (hmem x))).trans (hcore x)).symm
      exact ⟨h2.symm, m, hm⟩
    obtain ⟨m, hm⟩ := (h1 0).2
    refine ⟨m, fun x => Prod.ext ?_ (h1 x).1⟩
    have h := eq_add_of_exists_int isPreconnected_univ hcont₀.continuousOn
      continuous_id.continuousOn (fun x _ => (h1 x).2) (mem_univ 0) (mem_univ x)
    simp only [id_eq, hm] at h
    change (f₀ (x, 0)).1 = x + m
    linarith
  set f : ℝ × ℝ → ℝ × ℝ := fun q => f₀ q - ((m : ℝ), 0) with hf
  have hfs : ContDiffOn ℝ ∞ f S := (hfs₀.mono hS₀).sub contDiffOn_const
  have hef : ∀ q : ℝ × ℝ, |q.2| < δ → e (f q) = φ (e q) := fun q hq => by
    rw [show f q = ((f₀ q).1 + ((-m : ℤ) : ℝ), (f₀ q).2) by ext <;> simp [hf, sub_eq_add_neg],
      he.apply_add_int]
    exact hef₀ q (hS₀ hq)
  have hf0 : ∀ x : ℝ, f (x, 0) = (x, 0) := fun x => by simp [hf, hm]
  have hfp : ∀ q : ℝ × ℝ, f (q + (1, 0)) = f q + (1, 0) := by
    have hk : (k : ℝ) = 1 := by
      have h := congrArg Prod.fst (hfp₀ (0, 0))
      simp [hm] at h
      linarith
    intro q
    simp only [hf, hfp₀, hk]
    abel
  have hfib : ∀ x : ℝ, (∀ t, |t| ≤ r → φ (e (x, t)) = e (x, t)) →
      ∀ t, |t| < δ → f (x, t) = (x, t) := fun x hx t ht => by
    have h1 : ∀ s, |s| < δ → (f (x, s)).2 = s ∧ ∃ m : ℤ, (f (x, s)).1 = x + m := fun s hs => by
      obtain ⟨h2, m, hm⟩ := he.injective_mod (x, s) (f (x, s))
        ((hef (x, s) hs).trans (hx s (hs.le.trans hδr))).symm
      exact ⟨h2.symm, m, hm⟩
    refine Prod.ext ?_ (h1 t ht).1
    have h := eq_add_of_exists_int (u := fun s => (f (x, s)).1) (v := fun _ => x)
      (isPreconnected_Ioo (a := -δ) (b := δ))
      (hfs.continuousOn.comp (by fun_prop) fun s hs => abs_lt.2 hs).fst
      continuousOn_const (fun s hs => (h1 s (abs_lt.2 hs)).2)
      (show (0 : ℝ) ∈ Ioo (-δ) δ from ⟨by linarith, hδ⟩) (abs_lt.1 ht)
    simp only [hf0] at h
    change (f (x, t)).1 = x
    linarith
  have hfd : ∀ x : ℝ, HasFDerivAt f (fderiv ℝ f (x, 0)) (x, 0) := fun x =>
    ((hfs.contDiffAt (hop.mem_nhds (hmem x))).differentiableAt (by simp)).hasFDerivAt
  have h10 : ∀ x : ℝ, fderiv ℝ f (x, 0) (1, 0) = (1, 0) := fun x => by
    have h := (hfd x).comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x
      (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ)))
    simp only [comp_def, hf0] at h
    exact h.unique (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ)))
  -- the two functions on the core
  set b : ℝ → ℝ := fun x => (fderiv ℝ f (x, 0) (0, 1)).2 with hb
  set c : ℝ → ℝ := fun x => (fderiv ℝ f (x, 0) (0, 1)).1 / b x with hc
  have hax : ContDiff ℝ ∞ fun x : ℝ => ((x, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hDs : ContDiff ℝ ∞ fun x : ℝ => fderiv ℝ f (x, 0) (0, 1) :=
    ((hfs.fderiv_of_isOpen hop (by simp)).comp_contDiff hax hmem).clm_apply contDiff_const
  have hbs : ContDiff ℝ ∞ b := hDs.snd
  have hbfix : ∀ x : ℝ, (∀ t, |t| ≤ r → φ (e (x, t)) = e (x, t)) → b x = 1 ∧ c x = 0 :=
    fun x hx => by
    have h : HasDerivAt (fun t => f (x, t)) (fderiv ℝ f (x, 0) (0, 1)) 0 :=
      (hfd x).comp_hasDerivAt (f := fun t : ℝ => ((x, t) : ℝ × ℝ)) 0
        (HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x) (hasDerivAt_id 0))
    have he0 : (fun t => f (x, t)) =ᶠ[𝓝 0] fun t => (x, t) := by
      filter_upwards [Metric.ball_mem_nhds (0 : ℝ) hδ] with t ht
      exact hfib x hx t (by simpa using ht)
    have hD := h.unique ((HasDerivAt.prodMk (hasDerivAt_const (0 : ℝ) x)
      (hasDerivAt_id 0)).congr_of_eventuallyEq he0)
    exact ⟨by simp [hb, hD], by simp [hc, hD]⟩
  have hbne : ∀ x, b x ≠ 0 := fun x h => by
    obtain ⟨⟨u, v⟩, huv⟩ := (hfb₀ (x, 0) (hS₀ (hmem x))).2 (0, 1)
    have hfe : fderiv ℝ f (x, 0) = fderiv ℝ f₀ (x, 0) := fderiv_sub_const _
    rw [← hfe, show ((u, v) : ℝ × ℝ) = u • (1, 0) + v • (0, 1) by simp, map_add, map_smul,
      map_smul, h10] at huv
    have h2 := congrArg Prod.snd huv
    simp only [hb] at h
    simp [h] at h2
  have hbpos : ∀ x, 0 < b x := fun x => by
    by_contra hx
    obtain ⟨z, -, hz⟩ := isPreconnected_univ.intermediate_value (mem_univ x) (mem_univ (0 : ℝ))
      hbs.continuous.continuousOn
      (show (0 : ℝ) ∈ Icc (b x) (b 0) from ⟨not_lt.1 hx, by simp [(hbfix 0 hfibre).1]⟩)
    exact hbne z hz
  have hcs : ContDiff ℝ ∞ c := hDs.fst.div hbs hbne
  have hDp : ∀ x : ℝ, fderiv ℝ f (x + 1, 0) = fderiv ℝ f (x, 0) := fun x => by
    have h : fderiv ℝ (fun q => f (q + (1, 0))) (x, 0) =
        fderiv ℝ (fun q => f q + (1, 0)) (x, 0) := by simp only [hfp]
    rw [fderiv_comp_add_right, fderiv_add_const, Prod.mk_add_mk, add_zero] at h
    exact h
  have hbp : Periodic b 1 := fun x => by simp [hb, hDp]
  have hcp : Periodic c 1 := fun x => by simp [hc, hb, hDp]
  have hmulfd : ∀ (u h : ℝ → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ h → ∀ q v : ℝ × ℝ,
      fderiv ℝ (fun q : ℝ × ℝ => u q.1 * h q.2) q v =
        deriv u q.1 * h q.2 * v.1 + u q.1 * deriv h q.2 * v.2 := fun u h hu hh q v => by
    have h1 := ((hu.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).mul ((hh.differentiable (by simp) q.2).hasDerivAt
        |>.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    rw [show (fun q : ℝ × ℝ => u q.1 * h q.2) = (u ∘ Prod.fst) * (h ∘ Prod.snd) from rfl, h1.fderiv]
    simp
    ring
  -- the shear
  obtain ⟨C₀, hC₀⟩ := exists_forall_norm_le_of_periodic hcs.continuous hcp
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_le_of_periodic (hcs.continuous_deriv (by simp))
    (fun x => by
      rw [← deriv_comp_add_const, show (fun y => c (y + 1)) = c from funext hcp])
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  set r₂ := min r (1 / (2 * (C₁ + 1))) with hr₂
  obtain ⟨h₂, hh₂s, hh₂0, hh₂z, hh₂b, -⟩ := exists_thin_linear_profile one_pos
    (show 0 < r₂ from lt_min hr (by positivity))
  set w₂ : ℝ × ℝ → ℝ := fun q => c q.1 * h₂ q.2 with hw₂
  have hw₂s : ContDiff ℝ ∞ w₂ := (hcs.comp contDiff_fst).mul (hh₂s.comp contDiff_snd)
  have hw₂pos : ∀ q, 0 < 1 + fderiv ℝ w₂ q (1, 0) := fun q => by
    rw [hw₂, hmulfd c h₂ hcs hh₂s]
    simp only [mul_one, mul_zero, add_zero]
    have h1 : |deriv c q.1 * h₂ q.2| ≤ C₁ * (1 / (2 * (C₁ + 1))) := by
      rw [abs_mul]
      exact mul_le_mul (hC₁ _) ((hh₂b _).trans (min_le_right _ _)) (abs_nonneg _) hC₁0
    have h2 : C₁ * (1 / (2 * (C₁ + 1))) < 1 := by
      rw [mul_one_div, div_lt_one (by positivity)]
      linarith
    linarith [(abs_le.1 h1).1]
  obtain ⟨T₂, U₂, h₂'⟩ := exists_isotopy_along hw₂s (B := C₀ * r₂) (fun q => by
    rw [hw₂, abs_mul]
    exact mul_le_mul (hC₀ _) (hh₂b _) (abs_nonneg _) ((norm_nonneg _).trans (hC₀ 0))) (1, 0) hw₂pos
  -- the stretching normal to the core
  obtain ⟨B₀, hB₀⟩ := exists_forall_norm_le_of_periodic (g := fun x => b x - 1)
    (hbs.continuous.sub continuous_const) (fun x => by simp [hbp x])
  have hB₀0 : 0 ≤ B₀ := (norm_nonneg _).trans (hB₀ 0)
  obtain ⟨h₃, hh₃s, hh₃0, hh₃z, hh₃b, hh₃d⟩ :=
    exists_thin_linear_profile (show 0 < 1 / (2 * (B₀ + 1)) by positivity) hr
  set w₃ : ℝ × ℝ → ℝ := fun q => (b q.1 - 1) * h₃ q.2 with hw₃
  have hw₃s : ContDiff ℝ ∞ w₃ :=
    ((hbs.sub contDiff_const).comp contDiff_fst).mul (hh₃s.comp contDiff_snd)
  have hw₃pos : ∀ q, 0 < 1 + fderiv ℝ w₃ q (0, 1) := fun q => by
    rw [hw₃, hmulfd (fun x => b x - 1) h₃ (hbs.sub contDiff_const) hh₃s]
    simp only [mul_zero, zero_add, mul_one]
    obtain ⟨hlo, hhi⟩ := hh₃d q.2
    rcases le_or_gt 1 (b q.1) with h | h
    · have h1 : b q.1 - 1 ≤ B₀ := (le_abs_self _).trans (hB₀ q.1)
      have h2 : (b q.1 - 1) * (1 / (2 * (B₀ + 1))) < 1 := by
        rw [mul_one_div, div_lt_one (by positivity)]
        linarith
      nlinarith
    · nlinarith [hbpos q.1]
  obtain ⟨T₃, U₃, h₃'⟩ := exists_isotopy_along hw₃s (B := B₀ * r) (fun q => by
    rw [hw₃, abs_mul]
    exact mul_le_mul (hB₀ _) (hh₃b _) (abs_nonneg _) hB₀0) (0, 1) hw₃pos
  have hX₂ : ∀ q : ℝ × ℝ, w₂ (q + (1, 0)) • ((1 : ℝ), (0 : ℝ)) = w₂ q • ((1 : ℝ), (0 : ℝ)) :=
    fun q => by simp [hw₂, hcp q.1]
  have hX₃ : ∀ q : ℝ × ℝ, w₃ (q + (1, 0)) • ((0 : ℝ), (1 : ℝ)) = w₃ q • ((0 : ℝ), (1 : ℝ)) :=
    fun q => by simp [hw₃, hbp q.1]
  have hV : ∀ x s, |s| ≤ r → e (x, s) ∈ e '' {q : ℝ × ℝ | |q.2| ≤ r} := fun x s hs =>
    ⟨(x, s), hs, rfl⟩
  obtain ⟨g₂, hg₂, hg₂e⟩ := he.exists_isIsotopicToIdIn_apply_eq_add hX₂ (r := r)
    (fun q hq => by simp [hw₂, hh₂z q.2 ((min_le_left _ _).trans hq)]) ⟨T₂, U₂, h₂'⟩ hV
  obtain ⟨g₃, hg₃, hg₃e⟩ := he.exists_isIsotopicToIdIn_apply_eq_add hX₃ (r := r)
    (fun q hq => by simp [hw₃, hh₃z q.2 hq]) ⟨T₃, U₃, h₃'⟩ hV
  obtain ⟨-, hU₂, hUT₂, hTU₂, -, hT₂1, -⟩ := h₂'
  obtain ⟨-, hU₃, hUT₃, hTU₃, -, hT₃1, -⟩ := h₃'
  -- the composite of the two steps and its expression near the core
  set G : ℝ × ℝ → ℝ × ℝ := fun q => T₂ 1 (T₃ 1 q) with hG
  set R : ℝ × ℝ → ℝ × ℝ := fun q => U₃ 1 (U₂ 1 (f q)) with hR
  have hGR : ∀ q, G (R q) = f q := fun q => by simp [hG, hR, hTU₂, hTU₃]
  have hRG : ∀ q, U₃ 1 (U₂ 1 (G q)) = q := fun q => by simp [hG, hUT₂, hUT₃]
  have hGp : ∀ q, G (q + (1, 0)) = G q + (1, 0) := fun q => by
    have hTp : ∀ (T : ℝ × ℝ → ℝ × ℝ) (X : ℝ × ℝ → ℝ × ℝ), (∀ q, T q = q + X q) →
        (∀ q, X (q + (1, 0)) = X q) → ∀ q, T (q + (1, 0)) = T q + (1, 0) := fun T X hTX hX q => by
      rw [hTX, hTX, hX]
      abel
    simp only [hG, hTp _ _ hT₃1 hX₃, hTp _ _ hT₂1 hX₂]
  have hRp : ∀ q, R (q + (1, 0)) = R q + (1, 0) := fun q => by
    have h : G (R (q + (1, 0))) = G (R q + (1, 0)) := by rw [hGR, hGp, hGR, hfp]
    simpa [hRG] using congrArg (fun z => U₃ 1 (U₂ 1 z)) h
  set ψ : ℝ × ℝ → ℝ × ℝ := fun q => (q.1 + c q.1 * (b q.1 * q.2), b q.1 * q.2) with hψ
  have hGψ : ∀ x : ℝ, G =ᶠ[𝓝 (x, 0)] ψ := fun x => by
    have hs : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (x, 0)) (𝓝 0) :=
      continuous_snd.tendsto (x, (0 : ℝ))
    have hbq : Tendsto (fun q : ℝ × ℝ => b q.1 * q.2) (𝓝 (x, 0)) (𝓝 0) :=
      ((hbs.continuous.comp continuous_fst).mul continuous_snd).tendsto' _ _ (by simp)
    filter_upwards [hs.eventually hh₃0, hbq.eventually hh₂0] with q h3 h2
    have e3 : T₃ 1 q = (q.1, b q.1 * q.2) := by
      rw [hT₃1, hw₃]
      simp only [h3]
      ext <;> simp
      ring
    change T₂ 1 (T₃ 1 q) = ψ q
    rw [e3, hT₂1, hw₂, hψ]
    simp only [h2]
    ext <;> simp
  have hR0 : ∀ x : ℝ, R (x, 0) = (x, 0) := fun x => by
    have h : G (x, 0) = f (x, 0) := by
      rw [(hGψ x).self_of_nhds, hψ, hf0]
      simp
    change U₃ 1 (U₂ 1 (f (x, 0))) = (x, 0)
    rw [← h, hRG]
  have hRs : ContDiffOn ℝ ∞ R S := by
    have hs : ∀ {U : ℝ → ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ (uncurry U) → ContDiff ℝ ∞ (U 1) :=
      fun hU => hU.comp (contDiff_const.prodMk contDiff_id)
    exact ((hs hU₃).comp (hs hU₂)).comp_contDiffOn hfs
  have hRd : ∀ x : ℝ, HasFDerivAt R (ContinuousLinearMap.id ℝ (ℝ × ℝ)) (x, 0) := fun x => by
    have hRx : HasFDerivAt R (fderiv ℝ R (x, 0)) (x, 0) :=
      ((hRs.contDiffAt (hop.mem_nhds (hmem x))).differentiableAt (by simp)).hasFDerivAt
    have hm : HasFDerivAt (fun q : ℝ × ℝ => q.1 + c q.1 * (b q.1 * q.2))
        (ContinuousLinearMap.fst ℝ ℝ ℝ + (c x * b x) • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, 0) := by
      have h1 := (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ))).add
        ((((hcs.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt ((x, 0) : ℝ × ℝ)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ))))).mul
            (((hbs.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt ((x, 0) : ℝ × ℝ)
              (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ)))).mul
                (hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ)))))
      refine h1.congr_fderiv ?_
      ext <;> simp
    have hb2 : HasFDerivAt (fun q : ℝ × ℝ => b q.1 * q.2)
        (b x • ContinuousLinearMap.snd ℝ ℝ ℝ) (x, 0) := by
      have h1 := ((hbs.differentiable (by simp) x).hasDerivAt.comp_hasFDerivAt ((x, 0) : ℝ × ℝ)
          (hasFDerivAt_fst (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ)))).mul
            (hasFDerivAt_snd (𝕜 := ℝ) (p := ((x, 0) : ℝ × ℝ)))
      refine h1.congr_fderiv ?_
      ext <;> simp
    have hGd : HasFDerivAt G (fderiv ℝ f (x, 0)) (x, 0) := by
      refine ((hm.prodMk hb2).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq (hGψ x)
      obtain ⟨u, s⟩ := v
      rw [show ((u, s) : ℝ × ℝ) = u • (1, 0) + s • (0, 1) by simp, map_add, map_add, map_smul,
        map_smul, map_smul, map_smul, h10]
      have hc' : c x * b x = (fderiv ℝ f (x, 0) (0, 1)).1 := div_mul_cancel₀ _ (hbne x)
      (ext <;> simp [hc']); simp [hb]
    have hcomp : (fderiv ℝ f (x, 0)).comp (fderiv ℝ R (x, 0)) = fderiv ℝ f (x, 0) :=
      (((show HasFDerivAt G (fderiv ℝ f (x, 0)) (R (x, 0)) from (hR0 x).symm ▸ hGd).comp
        ((x, 0) : ℝ × ℝ) hRx).congr_of_eventuallyEq
          (.of_forall fun q => (hGR q).symm)).unique (hfd x)
    have hinj : Injective (fderiv ℝ f (x, 0)) := by
      have := (hfb₀ (x, 0) (hS₀ (hmem x))).1
      rwa [show fderiv ℝ f (x, 0) = fderiv ℝ f₀ (x, 0) from fderiv_sub_const _]
    exact hRx.congr_fderiv (ContinuousLinearMap.ext fun v =>
      hinj (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) hcomp))
  -- the displacement flat on the core
  obtain ⟨Y, hYs, hYp, hYz, hYd, hYX, ε, hε, hYR⟩ := exists_cutoff_of_flat
    (X := fun q => R q - q) hδ
    (hRs.sub contDiffOn_id) (fun q => by simp only [hRp]; abel) (fun x => by simp [hR0])
    (fun x => ((hRd x).sub (hasFDerivAt_id _)).fderiv.trans (sub_self _)) hδ
  obtain ⟨g₄, hg₄, hg₄e⟩ := he.exists_isIsotopicToIdIn_apply_eq_add hYp hYz
    (exists_displacement_isotopy hYs hYd) fun x s hs => hV x s (hs.trans hδr)
  obtain ⟨g, hg, hgl, -⟩ := (hg₂.comp (hg₃.comp hg₄)).exists_inverse
  refine ⟨g, hg, fun x => ?_, fun x hx t => ?_⟩
  · have hmap : map e (𝓝 (x, 0)) = 𝓝 (e (x, 0)) :=
      le_antisymm he.contMDiff.continuous.continuousAt ((Band.isOpenMap_band he).nhds_le _)
    rw [← hmap]
    refine eventually_map.2 ?_
    filter_upwards [(isOpen_lt continuous_snd.abs continuous_const).mem_nhds
      (show |((x, (0 : ℝ)) : ℝ × ℝ).2| < min ε δ by simp [hε, hδ])] with q hq
    have hK : g₂ (g₃ (g₄ (e q))) = φ (e q) := by
      rw [hg₄e, hYR q (lt_of_lt_of_le hq (min_le_left _ _)), add_sub_cancel, hg₃e, ← hT₃1,
        hg₂e, ← hT₂1, show T₂ 1 (T₃ 1 (R q)) = f q from hGR q,
        hef q (lt_of_lt_of_le hq (min_le_right _ _))]
    rw [← hK]
    exact hgl (e q)
  · obtain ⟨hb1, hc0⟩ := hbfix x hx
    have h3 : g₃ (e (x, t)) = e (x, t) := by rw [hg₃e]; simp [hw₃, hb1]
    have h2 : g₂ (e (x, t)) = e (x, t) := by rw [hg₂e]; simp [hw₂, hc0]
    have hY0 : Y (x, t) = 0 := by
      rcases lt_or_ge |t| δ with ht | ht
      · refine hYX _ ?_
        have hG : G (x, t) = (x, t) := by
          simp [hG, hT₃1, hT₂1, hw₂, hw₃, hb1, hc0]
        have h1 : R (x, t) = (x, t) := by
          change U₃ 1 (U₂ 1 (f (x, t))) = (x, t)
          rw [hfib x hx t ht, ← hG, hRG]
          exact hG.symm
        simp [h1]
      · exact hYz _ ht
    have h4 : g₄ (e (x, t)) = e (x, t) := by rw [hg₄e, hY0, add_zero]
    conv_lhs => rw [show e (x, t) = g₂ (g₃ (g₄ (e (x, t)))) by rw [h4, h3, h2]]
    exact hgl _

end Canon

end
