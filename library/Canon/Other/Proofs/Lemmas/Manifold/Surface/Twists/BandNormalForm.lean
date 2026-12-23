import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.BandDisplacements
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Twists.LineDisplacement

/-!
# Bands with the same core

Two bands with the same core are carried to one another near it, up to signs of the two
parameters, by a map isotopic to the identity inside any neighbourhood of the core. In particular
a diffeomorphism carrying curves to themselves is isotopic to one which is linear in given bands
about them.

The change of parameters is undone in four steps: a motion along the core, a shear, a stretching
normal to the core, and a displacement which vanishes with its derivative on the core.

## Main results

* `IsAnnularBand.exists_isIsotopicToIdIn_linear`: one pair of bands;
* `exists_isIsotopicToIdIn_linear`: finitely many pairs with disjoint cores;
-/

noncomputable section

open Set Function Filter
open scoped Manifold ContDiff Topology

namespace Canon

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [I.Boundaryless]
  {M : Type*} [TopologicalSpace M] [T2Space M] [ChartedSpace H M] [IsManifold I ∞ M]
  {e e' : ℝ × ℝ → M} {V : Set M}

namespace IsAnnularBand

/-- Two bands with the same core are carried to one another near it, up to signs, by a map
isotopic to the identity inside any neighbourhood of the core. -/
theorem exists_isIsotopicToIdIn_linear (he : IsAnnularBand I e) (he' : IsAnnularBand I e')
    (hcore : range (fun x : ℝ => e (x, 0)) = range fun x : ℝ => e' (x, 0)) (hV : IsOpen V)
    (hcV : ∀ x : ℝ, e' (x, 0) ∈ V) :
    ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧ ∃ g, IsIsotopicToIdIn I V g ∧
      ∃ ε > 0, ∀ q : ℝ × ℝ, |q.2| < ε → g (e q) = e' (σ * q.1, τ * q.2) := by
  obtain ⟨σ, τ, hσ, hτ, f, δ, hδ, hfs, hef, hfp, hf0, hapos, hbpos⟩ :=
    he.exists_oriented_transition he' hcore
  obtain ⟨r₀, hr₀, hrV⟩ := he'.exists_pos_forall_strip_mem hV hcV
  set S : Set (ℝ × ℝ) := {q | |q.2| < δ}
  have hop : IsOpen S := isOpen_lt continuous_snd.abs continuous_const
  have hmem : ∀ x : ℝ, (x, (0 : ℝ)) ∈ S := fun x => by simp [S, hδ]
  have hfd : ∀ x : ℝ, HasFDerivAt f (fderiv ℝ f (x, 0)) (x, 0) := fun x =>
    ((hfs.contDiffAt (hop.mem_nhds (hmem x))).differentiableAt (by simp)).hasFDerivAt
  have hDp : ∀ x : ℝ, fderiv ℝ f (x + 1, 0) = fderiv ℝ f (x, 0) := fun x => by
    have h : fderiv ℝ (fun q => f (q + (1, 0))) (x, 0) =
        fderiv ℝ (fun q => f q + (1, 0)) (x, 0) := by simp only [hfp]
    rw [fderiv_comp_add_right, fderiv_add_const, Prod.mk_add_mk, add_zero] at h
    exact h
  -- the four functions on the core
  set a : ℝ → ℝ := fun x => (f (x, 0)).1 with ha
  set a' : ℝ → ℝ := fun x => (fderiv ℝ f (x, 0) (1, 0)).1 with ha'
  set b : ℝ → ℝ := fun x => (fderiv ℝ f (x, 0) (0, 1)).2 with hb
  set c : ℝ → ℝ := fun x => (fderiv ℝ f (x, 0) (0, 1)).1 / (a' x * b x) with hc
  have hax : ContDiff ℝ ∞ fun x : ℝ => ((x, 0) : ℝ × ℝ) := contDiff_id.prodMk contDiff_const
  have hDs : ∀ v : ℝ × ℝ, ContDiff ℝ ∞ fun x : ℝ => fderiv ℝ f (x, 0) v := fun v =>
    ((hfs.fderiv_of_isOpen hop (by simp)).comp_contDiff hax hmem).clm_apply contDiff_const
  have has : ContDiff ℝ ∞ a := (hfs.comp_contDiff hax hmem).fst
  have hbs : ContDiff ℝ ∞ b := (hDs _).snd
  have hcs : ContDiff ℝ ∞ c := (hDs _).fst.div ((hDs _).fst.mul hbs) fun x =>
    (mul_pos (hapos x) (hbpos x)).ne'
  have hap : ∀ x, a (x + 1) = a x + 1 := fun x => by
    simpa [ha] using congrArg Prod.fst (hfp (x, 0))
  have hbp : Periodic b 1 := fun x => by simp [hb, hDp]
  have hcp : Periodic c 1 := fun x => by simp [hc, ha', hb, hDp]
  have had : ∀ x, HasDerivAt a (a' x) x := fun x =>
    hasFDerivAt_fst.comp_hasDerivAt (f := fun y => f (y, 0)) x
      ((hfd x).comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x
        (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ))))
  -- the motion along the core
  set p : ℝ → ℝ := fun x => a x - x with hp
  have hps : ContDiff ℝ ∞ p := has.sub contDiff_id
  have hpp : Periodic p 1 := fun x => by simp [hp, hap]
  obtain ⟨P₀, hP₀⟩ := exists_forall_norm_le_of_periodic hps.continuous hpp
  let χ : ContDiffBump (0 : ℝ) := ⟨r₀ / 2, r₀, half_pos hr₀, half_lt_self hr₀⟩
  set w₁ : ℝ × ℝ → ℝ := fun q => p q.1 * χ q.2 with hw₁
  have hw₁s : ContDiff ℝ ∞ w₁ := (hps.comp contDiff_fst).mul (χ.contDiff.comp contDiff_snd)
  have hmulfd : ∀ (u h : ℝ → ℝ), ContDiff ℝ ∞ u → ContDiff ℝ ∞ h → ∀ q v : ℝ × ℝ,
      fderiv ℝ (fun q : ℝ × ℝ => u q.1 * h q.2) q v =
        deriv u q.1 * h q.2 * v.1 + u q.1 * deriv h q.2 * v.2 := fun u h hu hh q v => by
    have h1 := ((hu.differentiable (by simp) q.1).hasDerivAt.comp_hasFDerivAt q
      (hasFDerivAt_fst (𝕜 := ℝ) (p := q))).mul ((hh.differentiable (by simp) q.2).hasDerivAt
        |>.comp_hasFDerivAt q (hasFDerivAt_snd (𝕜 := ℝ) (p := q)))
    rw [show (fun q : ℝ × ℝ => u q.1 * h q.2) = (u ∘ Prod.fst) * (h ∘ Prod.snd) from rfl, h1.fderiv]
    simp
    ring
  have hw₁pos : ∀ q, 0 < 1 + fderiv ℝ w₁ q (1, 0) := fun q => by
    rw [hw₁, hmulfd p χ hps χ.contDiff]
    simp only [mul_one, mul_zero, add_zero]
    rw [show deriv p q.1 = a' q.1 - 1 from ((had q.1).sub (hasDerivAt_id q.1)).deriv]
    have h1 : 0 ≤ χ q.2 := χ.nonneg
    have h2 : χ q.2 ≤ 1 := χ.le_one
    have h3 : 0 < a' q.1 := hapos q.1
    rcases h1.eq_or_lt with h | h
    · simp [← h]
    · nlinarith [mul_pos h h3]
  obtain ⟨T₁, U₁, h₁⟩ := exists_isotopy_along hw₁s (B := P₀) (fun q => by
    rw [hw₁, abs_mul, abs_of_nonneg (χ.nonneg (x := q.2))]
    exact (mul_le_of_le_one_right (abs_nonneg _) χ.le_one).trans (hP₀ _)) (1, 0) hw₁pos
  -- the shear
  obtain ⟨C₀, hC₀⟩ := exists_forall_norm_le_of_periodic hcs.continuous hcp
  obtain ⟨C₁, hC₁⟩ := exists_forall_norm_le_of_periodic (hcs.continuous_deriv (by simp))
    (fun x => by
      rw [← deriv_comp_add_const, show (fun y => c (y + 1)) = c from funext hcp])
  have hC₁0 : 0 ≤ C₁ := (norm_nonneg _).trans (hC₁ 0)
  set r₂ := min r₀ (1 / (2 * (C₁ + 1))) with hr₂
  obtain ⟨h₂, hh₂s, hh₂0, hh₂z, hh₂b, -⟩ := exists_thin_linear_profile one_pos
    (show 0 < r₂ from lt_min hr₀ (by positivity))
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
    exists_thin_linear_profile (show 0 < 1 / (2 * (B₀ + 1)) by positivity) hr₀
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
  obtain ⟨T₃, U₃, h₃'⟩ := exists_isotopy_along hw₃s (B := B₀ * r₀) (fun q => by
    rw [hw₃, abs_mul]
    exact mul_le_mul (hB₀ _) (hh₃b _) (abs_nonneg _) hB₀0) (0, 1) hw₃pos
  have hX₁ : ∀ q : ℝ × ℝ, w₁ (q + (1, 0)) • ((1 : ℝ), (0 : ℝ)) = w₁ q • ((1 : ℝ), (0 : ℝ)) :=
    fun q => by simp [hw₁, hpp q.1]
  have hX₂ : ∀ q : ℝ × ℝ, w₂ (q + (1, 0)) • ((1 : ℝ), (0 : ℝ)) = w₂ q • ((1 : ℝ), (0 : ℝ)) :=
    fun q => by simp [hw₂, hcp q.1]
  have hX₃ : ∀ q : ℝ × ℝ, w₃ (q + (1, 0)) • ((0 : ℝ), (1 : ℝ)) = w₃ q • ((0 : ℝ), (1 : ℝ)) :=
    fun q => by simp [hw₃, hbp q.1]
  obtain ⟨g₁, hg₁, hg₁e⟩ := he'.exists_isIsotopicToIdIn_apply_eq_add hX₁ (r := r₀)
    (fun q hq => by
      simp [hw₁, χ.zero_of_le_dist (x := q.2) (by rwa [Real.dist_eq, sub_zero])])
    ⟨T₁, U₁, h₁⟩ hrV
  obtain ⟨g₂, hg₂, hg₂e⟩ := he'.exists_isIsotopicToIdIn_apply_eq_add hX₂ (r := r₀)
    (fun q hq => by simp [hw₂, hh₂z q.2 ((min_le_left _ _).trans hq)]) ⟨T₂, U₂, h₂'⟩ hrV
  obtain ⟨g₃, hg₃, hg₃e⟩ := he'.exists_isIsotopicToIdIn_apply_eq_add hX₃ (r := r₀)
    (fun q hq => by simp [hw₃, hh₃z q.2 hq]) ⟨T₃, U₃, h₃'⟩ hrV
  obtain ⟨hT₁, hU₁, hUT₁, hTU₁, -, hT₁1, -⟩ := h₁
  obtain ⟨hT₂, hU₂, hUT₂, hTU₂, -, hT₂1, -⟩ := h₂'
  obtain ⟨hT₃, hU₃, hUT₃, hTU₃, -, hT₃1, -⟩ := h₃'
  have hTp : ∀ (T : ℝ × ℝ → ℝ × ℝ) (X : ℝ × ℝ → ℝ × ℝ), (∀ q, T q = q + X q) →
      (∀ q, X (q + (1, 0)) = X q) → ∀ q, T (q + (1, 0)) = T q + (1, 0) := fun T X hTX hX q => by
    rw [hTX, hTX, hX]
    abel
  -- the composite of the three steps and its expression near the core
  set G : ℝ × ℝ → ℝ × ℝ := fun q => T₁ 1 (T₂ 1 (T₃ 1 q)) with hG
  set R : ℝ × ℝ → ℝ × ℝ := fun q => U₃ 1 (U₂ 1 (U₁ 1 (f q))) with hR
  have hGR : ∀ q, G (R q) = f q := fun q => by simp [hG, hR, hTU₁, hTU₂, hTU₃]
  have hRG : ∀ q, U₃ 1 (U₂ 1 (U₁ 1 (G q))) = q := fun q => by simp [hG, hUT₁, hUT₂, hUT₃]
  have hGp : ∀ q, G (q + (1, 0)) = G q + (1, 0) := fun q => by
    simp only [hG, hTp _ _ hT₃1 hX₃, hTp _ _ hT₂1 hX₂, hTp _ _ hT₁1 hX₁]
  have hRp : ∀ q, R (q + (1, 0)) = R q + (1, 0) := fun q => by
    have h : G (R (q + (1, 0))) = G (R q + (1, 0)) := by rw [hGR, hGp, hGR, hfp]
    simpa [hRG] using congrArg (fun z => U₃ 1 (U₂ 1 (U₁ 1 z))) h
  set φ : ℝ × ℝ → ℝ × ℝ := fun q =>
    (a (q.1 + c q.1 * (b q.1 * q.2)), b q.1 * q.2) with hφ
  have hGφ : ∀ x : ℝ, G =ᶠ[𝓝 (x, 0)] φ := fun x => by
    have hs : Tendsto (fun q : ℝ × ℝ => q.2) (𝓝 (x, 0)) (𝓝 0) :=
      continuous_snd.tendsto (x, (0 : ℝ))
    have hbq : Tendsto (fun q : ℝ × ℝ => b q.1 * q.2) (𝓝 (x, 0)) (𝓝 0) :=
      ((hbs.continuous.comp continuous_fst).mul continuous_snd).tendsto' _ _ (by simp)
    have hχ : ∀ᶠ y in 𝓝 (0 : ℝ), χ y = 1 := χ.eventuallyEq_one
    filter_upwards [hs.eventually hh₃0, hbq.eventually hh₂0, hbq.eventually hχ] with q h3 h2 h1
    have e3 : T₃ 1 q = (q.1, b q.1 * q.2) := by
      rw [hT₃1, hw₃]
      simp only [h3]
      ext <;> simp
      ring
    have e2 : T₂ 1 (q.1, b q.1 * q.2) = (q.1 + c q.1 * (b q.1 * q.2), b q.1 * q.2) := by
      rw [hT₂1, hw₂]
      simp only [h2]
      ext <;> simp
    change T₁ 1 (T₂ 1 (T₃ 1 q)) = φ q
    rw [e3, e2, hT₁1, hw₁, hφ]
    simp only [h1]
    ext <;> simp [hp]
  have hR0 : ∀ x : ℝ, R (x, 0) = (x, 0) := fun x => by
    have h : G (x, 0) = f (x, 0) := by
      rw [(hGφ x).self_of_nhds, hφ]
      simp only [mul_zero, add_zero, ha]
      exact Prod.ext rfl (hf0 x).symm
    change U₃ 1 (U₂ 1 (U₁ 1 (f (x, 0)))) = (x, 0)
    rw [← h, hRG]
  have hRs : ContDiffOn ℝ ∞ R S := by
    have hs : ∀ {U : ℝ → ℝ × ℝ → ℝ × ℝ}, ContDiff ℝ ∞ (uncurry U) → ContDiff ℝ ∞ (U 1) :=
      fun hU => hU.comp (contDiff_const.prodMk contDiff_id)
    exact ((hs hU₃).comp ((hs hU₂).comp (hs hU₁))).comp_contDiffOn hfs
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
    have hA : HasDerivAt a (a' x)
        ((fun q : ℝ × ℝ => q.1 + c q.1 * (b q.1 * q.2)) (x, 0)) := by
      simp only [mul_zero, add_zero]
      exact had x
    have h10 : (fderiv ℝ f (x, 0) (1, 0)).2 = 0 := by
      have h := hasFDerivAt_snd.comp_hasDerivAt (f := fun y => f (y, 0)) x
        ((hfd x).comp_hasDerivAt (f := fun y : ℝ => ((y, 0) : ℝ × ℝ)) x
          (HasDerivAt.prodMk (hasDerivAt_id x) (hasDerivAt_const x (0 : ℝ))))
      simp only [comp_def, hf0] at h
      exact h.unique (hasDerivAt_const x 0)
    have ha0 : a' x ≠ 0 := (hapos x).ne'
    have hb0 : b x ≠ 0 := (hbpos x).ne'
    have hGd : HasFDerivAt G (fderiv ℝ f (x, 0)) (x, 0) := by
      refine (((hA.comp_hasFDerivAt (f := fun q : ℝ × ℝ => q.1 + c q.1 * (b q.1 * q.2))
        ((x, 0) : ℝ × ℝ) hm).prodMk hb2).congr_fderiv
        (ContinuousLinearMap.ext fun v => ?_)).congr_of_eventuallyEq (hGφ x)
      obtain ⟨u, s⟩ := v
      rw [show ((u, s) : ℝ × ℝ) = u • (1, 0) + s • (0, 1) by simp, map_add, map_add, map_smul,
        map_smul, map_smul, map_smul]
      have hc' : a' x * (c x * b x) = (fderiv ℝ f (x, 0) (0, 1)).1 := by
        simp only [hc]
        field_simp
      ext
      · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.fst_add, Prod.smul_fst,
          smul_eq_mul]
        linear_combination s * hc'
      · simp only [ContinuousLinearMap.prod_apply, FunLike.coe_smul, Pi.smul_apply, add_apply,
          ContinuousLinearMap.coe_fst', ContinuousLinearMap.coe_snd', Prod.snd_add, Prod.smul_snd,
          smul_eq_mul, h10, hb]
        ring
    have hcomp : (fderiv ℝ f (x, 0)).comp (fderiv ℝ R (x, 0)) = fderiv ℝ f (x, 0) :=
      (((show HasFDerivAt G (fderiv ℝ f (x, 0)) (R (x, 0)) from (hR0 x).symm ▸ hGd).comp
        ((x, 0) : ℝ × ℝ) hRx).congr_of_eventuallyEq
          (.of_forall fun q => (hGR q).symm)).unique (hfd x)
    have hinj : Injective (fderiv ℝ f (x, 0)) := by
      refine (injective_iff_map_eq_zero _).2 fun v hv => ?_
      obtain ⟨u, s⟩ := v
      rw [show ((u, s) : ℝ × ℝ) = u • (1, 0) + s • (0, 1) by simp, map_add, map_smul, map_smul]
        at hv
      obtain ⟨h2, h3⟩ := Prod.ext_iff.1 hv
      simp only [Prod.fst_add, Prod.snd_add, Prod.smul_fst, Prod.smul_snd, smul_eq_mul, h10,
        mul_zero, zero_add, Prod.fst_zero, Prod.snd_zero] at h2 h3
      have hs0 : s = 0 := (mul_eq_zero.1 h3).resolve_right hb0
      rw [hs0, zero_mul, add_zero] at h2
      rw [hs0, (mul_eq_zero.1 h2).resolve_right ha0]
      rfl
    exact hRx.congr_fderiv (ContinuousLinearMap.ext fun v =>
      hinj (congrArg (fun L : ℝ × ℝ →L[ℝ] ℝ × ℝ => L v) hcomp))
  -- the displacement flat on the core
  obtain ⟨Y, hYs, hYp, hYz, hYd, -, ε, hε, hYR⟩ := exists_cutoff_of_flat (X := fun q => R q - q) hδ
    (hRs.sub contDiffOn_id) (fun q => by simp only [hRp]; abel) (fun x => by simp [hR0])
    (fun x => ((hRd x).sub (hasFDerivAt_id _)).fderiv.trans (sub_self _)) hr₀
  obtain ⟨g₄, hg₄, hg₄e⟩ := he'.exists_isIsotopicToIdIn_apply_eq_add hYp hYz
    (exists_displacement_isotopy hYs hYd) hrV
  obtain ⟨k, hk, hkl, -⟩ := (hg₁.comp (hg₂.comp (hg₃.comp hg₄))).exists_inverse
  refine ⟨σ, τ, hσ, hτ, k, hk, min ε δ, lt_min hε hδ, fun q hq => ?_⟩
  set q' : ℝ × ℝ := (σ * q.1, τ * q.2) with hq'
  have hq2 : |q'.2| = |q.2| := by rcases hτ with h | h <;> simp [hq', h]
  have hsq : (σ * q'.1, τ * q'.2) = q := by
    rcases hσ with h | h <;> rcases hτ with h' | h' <;> simp [hq', h, h']
  have hK : g₁ (g₂ (g₃ (g₄ (e' q')))) = e q := by
    rw [hg₄e, hYR q' (hq2 ▸ hq.trans_le (min_le_left _ _)), add_sub_cancel, hg₃e, ← hT₃1, hg₂e,
      ← hT₂1, hg₁e, ← hT₁1, show T₁ 1 (T₂ 1 (T₃ 1 (R q'))) = f q' from hGR q',
      hef q' (hq2 ▸ hq.trans_le (min_le_right _ _)), hsq]
  change k (e q) = e' q'
  rw [← hK]
  exact hkl (e' q')

end IsAnnularBand

/-- Finitely many bands are carried near their disjoint cores to bands with the same cores, up to
signs, by one map isotopic to the identity inside any neighbourhood of the cores. -/
theorem exists_isIsotopicToIdIn_linear {ι : Type*} [Finite ι] {e e' : ι → ℝ × ℝ → M}
    (he : ∀ i, IsAnnularBand I (e i)) (he' : ∀ i, IsAnnularBand I (e' i))
    (hcore : ∀ i, range (fun x : ℝ => e i (x, 0)) = range fun x : ℝ => e' i (x, 0))
    (hdisj : Pairwise fun i j =>
      Disjoint (range fun x : ℝ => e' i (x, 0)) (range fun x : ℝ => e' j (x, 0)))
    (hV : IsOpen V) (hcV : ∀ i, ∀ x : ℝ, e' i (x, 0) ∈ V) :
    ∃ g, IsIsotopicToIdIn I V g ∧ ∃ ε > 0, ∀ i, ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
      ∀ q : ℝ × ℝ, |q.2| < ε → g (e i q) = e' i (σ * q.1, τ * q.2) := by
  classical
  have := Fintype.ofFinite ι
  suffices h : ∀ s : Finset ι, ∃ g, IsIsotopicToIdIn I
      (V ∩ (⋃ j ∈ (↑s : Set ι)ᶜ, range fun x : ℝ => e' j (x, 0))ᶜ) g ∧
      ∀ i ∈ s, ∃ ε > 0, ∃ σ τ : ℝ, (σ = 1 ∨ σ = -1) ∧ (τ = 1 ∨ τ = -1) ∧
        ∀ q : ℝ × ℝ, |q.2| < ε → g (e i q) = e' i (σ * q.1, τ * q.2) by
    obtain ⟨g, hg, hgi⟩ := h Finset.univ
    choose ε hε σ τ hσ hτ hlin using fun i => hgi i (Finset.mem_univ i)
    obtain ⟨ε₀, hε₀, hle⟩ : ∃ ε₀ > (0 : ℝ), ∀ i, ε₀ ≤ ε i := by
      rcases isEmpty_or_nonempty ι with h | h
      · exact ⟨1, one_pos, fun i => (h.false i).elim⟩
      · exact ⟨Finset.univ.inf' Finset.univ_nonempty ε, (Finset.lt_inf'_iff _).2 fun i _ => hε i,
          fun i => Finset.inf'_le _ (Finset.mem_univ i)⟩
    exact ⟨g, hg.mono inter_subset_left, ε₀, hε₀, fun i =>
      ⟨σ i, τ i, hσ i, hτ i, fun q hq => hlin i q (hq.trans_le (hle i))⟩⟩
  have hK : ∀ j, IsClosed (range fun x : ℝ => e' j (x, 0)) := fun j => by
    have h : range (fun x : ℝ => e' j (x, 0)) = (fun x : ℝ => e' j (x, 0)) '' Icc 0 1 :=
      Subset.antisymm (by
        rintro - ⟨x, rfl⟩
        exact ⟨Int.fract x, ⟨Int.fract_nonneg x, (Int.fract_lt_one x).le⟩, (he' j).apply_fract x 0⟩)
        (image_subset_range _ _)
    rw [h]
    exact (isCompact_Icc.image ((he' j).contMDiff.continuous.comp
      (continuous_id.prodMk continuous_const))).isClosed
  intro s
  induction s using Finset.induction with
  | empty => exact ⟨id, .id, by simp⟩
  | insert i s hi ih =>
    obtain ⟨g, hg, hgs⟩ := ih
    set N : Set M := V ∩ (⋃ j ∈ ({i} : Set ι)ᶜ, range fun x : ℝ => e' j (x, 0))ᶜ with hN
    have hNo : IsOpen N :=
      hV.inter ((Set.toFinite _).isClosed_biUnion fun j _ => hK j).isOpen_compl
    have hiN : ∀ x : ℝ, e' i (x, 0) ∈ N := fun x => ⟨hcV i x, by
      simp only [mem_compl_iff, mem_iUnion, not_exists]
      exact fun j hj h => Set.disjoint_left.1 (hdisj hj) h ⟨x, rfl⟩⟩
    obtain ⟨σ, τ, hσ, hτ, g', hg', ε, hε, hlin⟩ :=
      (he i).exists_isIsotopicToIdIn_linear (he' i) (hcore i) hNo hiN
    have hgV : IsIsotopicToIdIn I
        (V ∩ (⋃ j ∈ (↑(insert i s) : Set ι)ᶜ, range fun x : ℝ => e' j (x, 0))ᶜ) g :=
      hg.mono (inter_subset_inter_right _ (compl_subset_compl.2 (biUnion_subset_biUnion_left
        (compl_subset_compl.2 (by simp)))))
    have hg'V : IsIsotopicToIdIn I
        (V ∩ (⋃ j ∈ (↑(insert i s) : Set ι)ᶜ, range fun x : ℝ => e' j (x, 0))ᶜ) g' :=
      hg'.mono (inter_subset_inter_right _ (compl_subset_compl.2 (biUnion_subset_biUnion_left
        (compl_subset_compl.2 (by simp)))))
    refine ⟨g' ∘ g, hg'V.comp hgV, fun j hj => ?_⟩
    rcases Finset.mem_insert.1 hj with rfl | hj
    · -- near the new core the previous map moves nothing
      have hW : ∀ x : ℝ, ∀ᶠ y in 𝓝 (e j (x, 0)), g y = y := fun x => by
        obtain ⟨z, hz⟩ := (hcore j).le ⟨x, rfl⟩
        refine hg.eventually_eq_self fun h => h.2 (mem_biUnion (x := j) (by simpa using hi) ?_)
        exact ⟨z, hz⟩
      obtain ⟨W, hWo, hWx, hWg⟩ : ∃ W, IsOpen W ∧ (∀ x : ℝ, e j (x, 0) ∈ W) ∧ ∀ y ∈ W, g y = y :=
        ⟨interior {y | g y = y}, isOpen_interior, fun x => mem_interior_iff_mem_nhds.2 (hW x),
          fun y hy => (interior_subset hy : y ∈ {y | g y = y})⟩
      obtain ⟨r, hr, hrW⟩ := (he j).exists_pos_forall_strip_mem hWo hWx
      refine ⟨min ε r, lt_min hε hr, σ, τ, hσ, hτ, fun q hq => ?_⟩
      rw [comp_apply, hWg _ (hrW q.1 q.2 (hq.trans_le (min_le_right _ _)).le)]
      exact hlin q (hq.trans_le (min_le_left _ _))
    · have hji : j ≠ i := fun h => hi (h ▸ hj)
      obtain ⟨ε', hε', σ', τ', hσ', hτ', hlin'⟩ := hgs j hj
      have hW : ∀ x : ℝ, ∀ᶠ y in 𝓝 (e' j (x, 0)), g' y = y := fun x =>
        hg'.eventually_eq_self fun h => h.2 (mem_biUnion (x := j) (by simpa using hji) ⟨x, rfl⟩)
      obtain ⟨W, hWo, hWx, hWg⟩ : ∃ W, IsOpen W ∧ (∀ x : ℝ, e' j (x, 0) ∈ W) ∧
          ∀ y ∈ W, g' y = y :=
        ⟨interior {y | g' y = y}, isOpen_interior, fun x => mem_interior_iff_mem_nhds.2 (hW x),
          fun y hy => (interior_subset hy : y ∈ {y | g' y = y})⟩
      obtain ⟨r, hr, hrW⟩ := (he' j).exists_pos_forall_strip_mem hWo hWx
      refine ⟨min ε' r, lt_min hε' hr, σ', τ', hσ', hτ', fun q hq => ?_⟩
      rw [comp_apply, hlin' q (hq.trans_le (min_le_left _ _))]
      refine hWg _ (hrW _ _ ?_)
      rcases hτ' with h | h <;> simp [h, (hq.trans_le (min_le_right _ _)).le]

variable {N : Type*} [TopologicalSpace N] [ChartedSpace H N]

omit [I.Boundaryless] [T2Space M] [FiniteDimensional ℝ E] [IsManifold I ∞ M] in
/-- The image of a band under a diffeomorphism of manifolds is a band. -/
theorem IsAnnularBand.diffeomorph_comp {f : ℝ × ℝ → N} (hf : IsAnnularBand I f)
    (ψ : N ≃ₘ⟮I, I⟯ M) : IsAnnularBand I (ψ ∘ f) where
  contMDiff := ψ.contMDiff.comp hf.contMDiff
  periodic x s := congrArg ψ (hf.periodic x s)
  injective_mod p q h := hf.injective_mod p q (ψ.injective h)
  bijective_mfderiv q := by
    rw [mfderiv_comp q (ψ.contMDiff.mdifferentiable (by simp) _)
      ((hf.contMDiff.mdifferentiable (by simp)) q)]
    exact (ψ.mfderivToContinuousLinearEquiv (by simp) (f q)).bijective.comp (hf.bijective_mfderiv q)

end Canon
