import Canon.Other.Proofs.Lemmas.Manifold.Surface.CircleLevel
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CurveSides
import Canon.Other.Proofs.Lemmas.Manifold.Surface.CutAndCap
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bands about the circles of a regular fibre

A map of a closed oriented surface to the circle is close to a smooth one with a regular value
near minus one, and a regular fibre has disjoint bands about its circles in which the angle off
the value has the sign of the second coordinate.

## Main results

* `Canon.exists_regularValue_offValue`, `Canon.exists_regularValue_near_neg_one`
* `Canon.exists_fibreBands`
-/

noncomputable section

open Set Filter Function Topology Metric
open scoped Manifold ContDiff Real ComplexConjugate

namespace Canon

variable (S : ClosedOrientedManifold 2)

/-- The smooth map of norm one that reads a map to the circle off a value at angle `2πβ`. -/
def offValue {X : Type*} (θ : X → Circle) (β : ℝ) (x : X) : ℂ :=
  (θ x / Circle.exp (2 * π * β) : Circle)

lemma offValue_eq {X : Type*} (θ : X → Circle) (β : ℝ) :
    offValue θ β = fun x => (θ x : ℂ) * (Circle.exp (-(2 * π * β)) : ℂ) := by
  funext x
  rw [offValue, div_eq_mul_inv, ← Circle.exp_neg, Circle.coe_mul]

lemma offValue_eq_one_iff {X : Type*} {θ : X → Circle} {β : ℝ} {x : X} :
    offValue θ β x = 1 ↔ θ x = Circle.exp (2 * π * β) := by
  rw [offValue, ← Circle.coe_one, Circle.coe_inj, div_eq_one]

/-- A smooth map to the circle has a regular value near minus one. -/
theorem exists_regularValue_offValue {θ : C(S.carrier, Circle)}
    (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (θ x : ℂ)) :
    ∃ β : ℝ, |β - 1 / 2| ≤ 1 / 16 ∧
      ∀ x, θ x = Circle.exp (2 * π * β) →
        mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (offValue θ β y).im) x ≠ 0 := by
  -- a regular value near minus one
  obtain ⟨t, ⟨ht0, ht1⟩, htreg⟩ := exists_regularValue (f := fun x => 8 * (-(θ x : ℂ).im))
    (contMDiff_const.mul ((Complex.imCLM.contDiff.contMDiff.comp hθ).neg))
  set a := Real.arcsin (t / 8) with ha
  have hsin : Real.sin a = t / 8 := Real.sin_arcsin (by linarith) (by linarith)
  have ha0 : 0 ≤ a := Real.arcsin_nonneg.2 (by linarith)
  have ha1 : 2 / π * a ≤ t / 8 :=
    hsin ▸ Real.mul_le_sin ha0 (Real.arcsin_le_pi_div_two _)
  refine ⟨1 / 2 + a / (2 * π), ?_, fun x hx h0 => ?_⟩
  · rw [add_sub_cancel_left, abs_of_nonneg (by positivity), div_le_iff₀ Real.two_pi_pos]
    rw [div_mul_eq_mul_div, div_le_iff₀ Real.pi_pos] at ha1
    nlinarith [Real.pi_pos]
  have hβ : 2 * π * (1 / 2 + a / (2 * π)) = π + a := by field_simp
  have heq : 8 * (-(θ x : ℂ).im) = t := by
    rw [hx, hβ, Circle.coe_exp, Complex.exp_ofReal_mul_I_im, add_comm, Real.sin_add_pi, hsin]
    ring
  obtain ⟨z, hxz, hz⟩ := htreg x heq
  set e := chartAt (EuclideanSpace ℝ (Fin 2)) z
  set p := e x
  have hp : e.symm p = x := e.left_inv hxz
  have hpt : p ∈ e.target := e.map_source hxz
  set c : ℂ := (Circle.exp (-(2 * π * (1 / 2 + a / (2 * π)))) : ℂ)
  have hws : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (offValue θ (1 / 2 + a / (2 * π))) := by
    rw [offValue_eq]
    exact ((contDiff_id (𝕜 := ℝ) (E := ℂ)).mul contDiff_const).contMDiff.comp hθ
  set G : EuclideanSpace ℝ (Fin 2) → ℂ :=
    fun y => offValue θ (1 / 2 + a / (2 * π)) (e.symm y) with hG
  have hGd : ContDiffAt ℝ ∞ G p := (contMDiffOn_iff_contDiffOn.1
    (hws.comp_contMDiffOn contMDiffOn_chart_symm)).contDiffAt (e.open_target.mem_nhds hpt)
  have hGf := (hGd.differentiableAt (by simp)).hasFDerivAt
  have hre0 : Complex.reCLM.comp (fderiv ℝ G p) = 0 := by
    refine IsLocalMax.hasFDerivAt_eq_zero (f := fun y => (G y).re) (a := p) ?_
      (Complex.reCLM.hasFDerivAt.comp p hGf)
    refine .of_forall fun y => ?_
    show (G y).re ≤ (G p).re
    rw [show G p = 1 by rw [hG]; simp only [hp]; exact offValue_eq_one_iff.2 hx]
    exact (Complex.re_le_norm _).trans_eq (Circle.norm_coe _)
  have him0 : Complex.imCLM.comp (fderiv ℝ G p) = 0 := by
    have h1 : MDifferentiableAt (𝓡 2) (𝓡 2) e.symm p :=
      mdifferentiableAt_atlas_symm (chart_mem_atlas _ z) hpt
    have h2 : HasMFDerivAt (𝓡 2) 𝓘(ℝ) (fun y => (offValue θ (1 / 2 + a / (2 * π)) y).im)
        (e.symm p) (mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (offValue θ (1 / 2 + a / (2 * π)) y).im)
          (e.symm p)) :=
      ((Complex.imCLM.contDiff.contMDiff.comp hws).mdifferentiable (by simp) _).hasMFDerivAt
    rw [hp, h0, ← hp] at h2
    have h3 := h2.comp p h1.hasMFDerivAt
    refine (Complex.imCLM.hasFDerivAt.comp p hGf).unique ?_
    refine (hasMFDerivAt_iff_hasFDerivAt.1 h3).congr_fderiv ?_
    ext v
    rfl
  have hzero : fderiv ℝ G p = 0 := ContinuousLinearMap.ext fun v =>
    Complex.ext (DFunLike.congr_fun hre0 v) (DFunLike.congr_fun him0 v)
  refine hz ?_
  have hcc : conj c * c = 1 := by
    rw [mul_comm, Complex.mul_conj, Complex.normSq_eq_norm_sq, Circle.norm_coe]; norm_num
  have heq' : (fun x => 8 * (-(θ x : ℂ).im)) ∘ e.symm = fun y => -8 * (G y * conj c).im :=
    funext fun y => by
      simp only [comp_apply, hG, offValue_eq]
      rw [mul_assoc (θ _ : ℂ), mul_comm c, hcc, mul_one]
      ring
  rw [heq']
  have hF := (Complex.imCLM.hasFDerivAt.comp p (hGf.mul_const (conj c))).const_mul (-8 : ℝ)
  refine hF.fderiv.trans ?_
  refine ContinuousLinearMap.ext fun v => ?_
  show (-8 : ℝ) * (conj c * fderiv ℝ G p v).im = 0
  rw [hzero, show (0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℂ) v = 0 from rfl, mul_zero,
    Complex.zero_im, mul_zero]

/-- A map to the circle is close to a smooth one with a regular value near minus one. -/
theorem exists_regularValue_near_neg_one (f : C(S.carrier, Circle)) {ε : ℝ} (hε : 0 < ε) :
    ∃ (θ : C(S.carrier, Circle)) (β : ℝ),
      ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ (fun x => (θ x : ℂ)) ∧ |β - 1 / 2| ≤ 1 / 16 ∧
      (∀ x, |Complex.arg (f x / θ x : Circle)| < ε) ∧
      ∀ x, θ x = Circle.exp (2 * π * β) →
        mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (offValue θ β y).im) x ≠ 0 := by
  obtain ⟨δ, hδ, hδε⟩ := Metric.continuousAt_iff.1
    (Complex.continuousAt_arg (x := 1) Complex.one_mem_slitPlane) ε hε
  have hδ' : 0 < min (δ / 3) (1 / 2) := lt_min (by linarith) (by norm_num)
  obtain ⟨h, hh, -⟩ := (continuous_subtype_val.comp f.continuous).exists_contMDiff_approx
    (𝓡 2) (⊤ : ℕ∞) (continuous_const (y := min (δ / 3) (1 / 2))) fun _ => hδ'
  have hclose : ∀ x, ‖h x - (f x : ℂ)‖ < min (δ / 3) (1 / 2) := fun x => by
    have := hh x
    rwa [dist_eq_norm] at this
  have hne : ∀ x, h x ≠ 0 := fun x h0 => by
    have := hclose x
    rw [h0, zero_sub, norm_neg, Circle.norm_coe] at this
    linarith [min_le_right (δ / 3) (1 / 2 : ℝ)]
  have hgs : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => ((‖h x‖⁻¹ : ℝ) : ℂ) * h x := fun x =>
    (((((contDiffAt_norm ℝ (hne x)).inv (norm_ne_zero_iff.2 (hne x)) :
      ContDiffAt ℝ ∞ (fun z : ℂ => ‖z‖⁻¹) (h x)).continuousLinearMap_comp
      Complex.ofRealCLM).mul contDiffAt_id).contMDiffAt.comp x (h.contMDiff x))
  let θ : C(S.carrier, Circle) :=
    ⟨fun x => ⟨((‖h x‖⁻¹ : ℝ) : ℂ) * h x, mem_sphere_zero_iff_norm.2 (by simp [hne x])⟩,
      hgs.continuous.subtype_mk _⟩
  have hgs' : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (θ x : ℂ) := hgs
  have hfθ : ∀ x, |Complex.arg (f x / θ x : Circle)| < ε := fun x => by
    refine (?_ : |Complex.arg ((f x / θ x : Circle) : ℂ)| < ε)
    rw [← sub_zero (Complex.arg _), ← Complex.arg_one, ← Real.dist_eq]
    refine hδε ?_
    have h1 : ‖(θ x : ℂ) - h x‖ = |1 - ‖h x‖| := by
      rw [show (θ x : ℂ) - h x = ((‖h x‖⁻¹ - 1 : ℝ) : ℂ) * h x by
        show ((‖h x‖⁻¹ : ℝ) : ℂ) * h x - h x = _
        push_cast
        ring, norm_mul, Complex.norm_real, Real.norm_eq_abs]
      rw [show |‖h x‖⁻¹ - 1| * ‖h x‖ = |(‖h x‖⁻¹ - 1) * ‖h x‖| by
          rw [abs_mul, abs_of_nonneg (norm_nonneg (h x))],
        show (‖h x‖⁻¹ - 1) * ‖h x‖ = 1 - ‖h x‖ by
          rw [sub_mul, one_mul, inv_mul_cancel₀ (norm_ne_zero_iff.2 (hne x))]]
    have h2 : |1 - ‖h x‖| ≤ ‖h x - f x‖ := by
      rw [show (1 : ℝ) = ‖(f x : ℂ)‖ from (Circle.norm_coe _).symm, abs_sub_comm]
      exact abs_norm_sub_norm_le _ _
    have h3 : dist ((f x / θ x : Circle) : ℂ) 1 = ‖(f x : ℂ) - θ x‖ := by
      rw [dist_eq_norm, Circle.coe_div, div_sub_one (Circle.coe_ne_zero _), norm_div,
        Circle.norm_coe, div_one]
    rw [h3]
    calc ‖(f x : ℂ) - θ x‖ ≤ ‖(f x : ℂ) - h x‖ + ‖(θ x : ℂ) - h x‖ := by
          rw [norm_sub_rev (θ x : ℂ)]; exact norm_sub_le_norm_sub_add_norm_sub _ _ _
      _ < δ := by
          rw [norm_sub_rev, h1]
          linarith [hclose x, min_le_left (δ / 3) (1 / 2 : ℝ)]
  obtain ⟨β, hβ, hreg⟩ := exists_regularValue_offValue S hgs'
  exact ⟨θ, β, hgs', hβ, hfθ, hreg⟩

variable {S}

/-- A regular fibre has disjoint bands about its circles inside any neighbourhood of it, in which
the angle off the value is small and has the sign of the second coordinate. -/
theorem exists_fibreBands {θ : C(S.carrier, Circle)}
    (hθ : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ fun x => (θ x : ℂ)) {β : ℝ}
    (hreg : ∀ x, θ x = Circle.exp (2 * π * β) →
      mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (offValue θ β y).im) x ≠ 0)
    {O : Set S.carrier} (hO : IsOpen O) (hfib : ∀ x, θ x = Circle.exp (2 * π * β) → x ∈ O) :
    ∃ (n : ℕ) (e : Fin n → ℝ × ℝ → S.carrier), (∀ c, IsAnnularBand (𝓡 2) (e c)) ∧
      Pairwise (Disjoint on fun c => range (e c)) ∧ (∀ c, range (e c) ⊆ O) ∧
      (∀ x, θ x = Circle.exp (2 * π * β) ↔ ∃ c t, e c (t, 0) = x) ∧
      ∀ c q, ∃ s : ℝ, |s - β| < 1 / 4 ∧ θ (e c q) = Circle.exp (2 * π * s) ∧
        (0 < q.2 → β < s) ∧ (q.2 < 0 → s < β) := by
  set w := offValue θ β
  have hws : ContMDiff (𝓡 2) 𝓘(ℝ, ℂ) ∞ w := by
    rw [show w = _ from offValue_eq θ β]
    exact ((contDiff_id (𝕜 := ℝ) (E := ℂ)).mul contDiff_const).contMDiff.comp hθ
  have hw1 : ∀ x, ‖w x‖ = 1 := fun x => Circle.norm_coe _
  obtain ⟨n, γ, hdis, hfibre⟩ := exists_fibreCurves S hws hw1
    fun x hx => hreg x (offValue_eq_one_iff.1 hx)
  -- disjoint neighbourhoods of the curves
  have hK : ∀ c, IsCompact (γ c).range := fun c => (γ c).isCompact_range
  have hU : ∀ c, ∃ U : Set S.carrier, IsOpen U ∧ (γ c).range ⊆ U ∧ ∀ d, d ≠ c →
      ∀ x ∈ (γ d).range, x ∉ closure U := by
    intro c
    obtain ⟨U, V, hUo, hVo, hcU, hdV, hUV⟩ := SeparatedNhds.of_isCompact_isCompact (hK c)
        (isCompact_iUnion fun d : {d // d ≠ c} => hK d.1) (disjoint_left.2 fun x hx hx' => by
          obtain ⟨⟨d, hd⟩, hxd⟩ := mem_iUnion.1 hx'
          exact hd (hdis c d x hx hxd).symm)
    exact ⟨U, hUo, hcU, fun d hd x hx hcl => (hUV.closure_left hVo).notMem_of_mem_left hcl
      (hdV (mem_iUnion.2 ⟨⟨d, hd⟩, hx⟩))⟩
  choose U hUo hcU hUd using hU
  let W : Fin n → Set S.carrier := fun c =>
    ((U c ∩ ⋂ d ∈ ({d | d ≠ c} : Set (Fin n)), (closure (U d))ᶜ) ∩ O) ∩ {x | 0 < (w x).re}
  have hWo : ∀ c, IsOpen (W c) := fun c =>
    (((hUo c).inter ((Set.toFinite _).isOpen_biInter fun d _ =>
      isClosed_closure.isOpen_compl)).inter hO).inter
      (isOpen_lt continuous_const (Complex.continuous_re.comp hws.continuous))
  have hWc : ∀ c, (γ c).range ⊆ W c := fun c x hx => by
    have h1 := (hfibre x).2 ⟨c, hx⟩
    exact ⟨⟨⟨hcU c hx, mem_iInter₂.2 fun d hd => hUd d c (Ne.symm hd) x hx⟩,
      hfib x (offValue_eq_one_iff.1 h1)⟩, by simp [h1]⟩
  choose b hb hbcore hbW using fun c => (γ c).exists_band_subset S.orientation (hWo c) (hWc c)
  -- the sign of the angle in a band
  have hsign : ∀ c, ∃ e : ℝ × ℝ → S.carrier, IsAnnularBand (𝓡 2) e ∧ (∀ t, e (t, 0) = γ c t) ∧
      range e ⊆ W c ∧ (∀ q : ℝ × ℝ, 0 < q.2 → 0 < (w (e q)).im) ∧
      ∀ q : ℝ × ℝ, q.2 < 0 → (w (e q)).im < 0 := by
    intro c
    have he := hb c
    set e := b c
    have hre : ∀ q, 0 < (w (e q)).re := fun q => (hbW c (mem_range_self q)).2
    have hone : ∀ q, (w (e q)).im = 0 → q.2 = 0 := fun q hq => by
      have h1 : w (e q) = 1 := by
        refine Complex.ext ?_ hq
        have h := hw1 (e q)
        rw [Complex.norm_def, Complex.normSq_apply, hq, mul_zero, add_zero,
          Real.sqrt_mul_self (hre q).le] at h
        exact h
      obtain ⟨d, t, ht⟩ := (hfibre _).1 h1
      rcases eq_or_ne d c with rfl | hdc
      · exact ((he.injective_mod (t, 0) q ((hbcore d t).trans ht)).1).symm
      · exact absurd (hcU d ⟨t, ht⟩)
          (fun h => mem_iInter₂.1 (hbW c (mem_range_self q)).1.1.2 d hdc (subset_closure h))
    have hpre : ∀ J : Set ℝ, Convex ℝ J → (0 : ℝ) ∉ J →
        (∀ q : ℝ × ℝ, q.2 ∈ J → 0 < (w (e q)).im) ∨ ∀ q : ℝ × ℝ, q.2 ∈ J → (w (e q)).im < 0 := by
      intro J hJ hJ0
      have hcon : IsPreconnected ((univ : Set ℝ) ×ˢ J) := (convex_univ.prod hJ).isPreconnected
      have himc : Continuous fun q => (w (e q)).im :=
        Complex.continuous_im.comp (hws.continuous.comp he.contMDiff.continuous)
      by_contra! h
      obtain ⟨⟨q₁, hq₁, h₁⟩, q₂, hq₂, h₂⟩ := h
      obtain ⟨q, hq, hq0⟩ := hcon.intermediate_value (a := q₁) (b := q₂) ⟨mem_univ _, hq₁⟩
        ⟨mem_univ _, hq₂⟩ himc.continuousOn ⟨h₁, h₂⟩
      exact hJ0 (hone q hq0 ▸ hq.2)
    -- across the core the sign changes, as the differential does not vanish
    have hd : HasMFDerivAt 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ) (fun q => (w (e q)).im) (0, 0)
        ((mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) (e (0, 0))).comp
          (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0))) :=
      HasMFDerivAt.comp (g := fun y => (w y).im) (f := e) (0, 0)
        ((Complex.imCLM.contDiff.contMDiff.comp hws).mdifferentiable (by simp) _).hasMFDerivAt
        (he.contMDiff.mdifferentiable (by simp) _).hasMFDerivAt
    rw [hasMFDerivAt_iff_hasFDerivAt] at hd
    set L : (ℝ × ℝ) →L[ℝ] ℝ := (mfderiv (𝓡 2) 𝓘(ℝ) (fun y => (w y).im) (e (0, 0))).comp
      (mfderiv 𝓘(ℝ, ℝ × ℝ) (𝓡 2) e (0, 0))
    have hax : ∀ x, (w (e (x, 0))).im = 0 := fun x => by
      rw [(hfibre _).2 ⟨c, x, (hbcore c x).symm⟩, Complex.one_im]
    have hL0 : L (1, 0) = 0 := by
      have h1 : HasDerivAt (fun x : ℝ => (w (e (x, 0))).im) (L (1, 0)) 0 :=
        hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).prodMk (hasDerivAt_const 0 0))
          rfl
      simp only [hax] at h1
      exact h1.unique (hasDerivAt_const 0 0)
    have hL1 : L (0, 1) ≠ 0 := fun h1 => by
      refine hreg (e (0, 0)) (offValue_eq_one_iff.1 ((hfibre _).2 ⟨c, 0, (hbcore c 0).symm⟩)) ?_
      refine ContinuousLinearMap.ext fun v => ?_
      obtain ⟨(u : ℝ × ℝ), rfl⟩ := (he.bijective_mfderiv (0, 0)).2 v
      show L u = 0
      rw [show u = u.1 • ((1 : ℝ), (0 : ℝ)) + u.2 • ((0 : ℝ), (1 : ℝ)) from
        Prod.ext (by simp) (by simp), map_add, map_smul, map_smul, hL0, h1, smul_zero, smul_zero,
        add_zero]
    have hdu : HasDerivAt (fun u : ℝ => (w (e (0, u))).im) (L (0, 1)) 0 :=
      hd.comp_hasDerivAt_of_eq (0 : ℝ) ((hasDerivAt_const 0 (0 : ℝ)).prodMk (hasDerivAt_id 0)) rfl
    have hnot : ¬((∀ q : ℝ × ℝ, q.2 ∈ Ioi (0 : ℝ) → 0 < (w (e q)).im) ↔
        ∀ q : ℝ × ℝ, q.2 ∈ Iio (0 : ℝ) → 0 < (w (e q)).im) := fun hiff => by
      refine hL1 ?_
      rcases hpre (Ioi 0) (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with h | h
      · refine IsLocalMin.hasDerivAt_eq_zero (.of_forall fun u => ?_) hdu
        show (w (e (0, 0))).im ≤ (w (e (0, u))).im
        rw [hax]
        rcases lt_trichotomy u 0 with hu | hu | hu
        · exact (hiff.1 h (0, u) hu).le
        · rw [hu, hax]
        · exact (h (0, u) hu).le
      · refine IsLocalMax.hasDerivAt_eq_zero (.of_forall fun u => ?_) hdu
        show (w (e (0, u))).im ≤ (w (e (0, 0))).im
        rw [hax]
        rcases lt_trichotomy u 0 with hu | hu | hu
        · rcases hpre (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ)) with h' | h'
          · exact absurd (hiff.2 (fun q hq => h' q hq) (0, 1) (mem_Ioi.2 one_pos))
              (h (0, 1) (mem_Ioi.2 one_pos)).le.not_gt
          · exact (h' (0, u) hu).le
        · rw [hu, hax]
        · exact (h (0, u) hu).le
    rcases hpre (Ioi 0) (convex_Ioi 0) (lt_irrefl (0 : ℝ)) with hp | hp <;>
      rcases hpre (Iio 0) (convex_Iio 0) (lt_irrefl (0 : ℝ)) with hn | hn
    · exact absurd ⟨fun _ => hn, fun _ => hp⟩ hnot
    · exact ⟨e, he, hbcore c, hbW c, hp, hn⟩
    · refine ⟨fun q => e (q.1, -q.2), he.flip, fun t => by simpa using hbcore c t, ?_,
        fun q hq => hn _ (neg_lt_zero.2 hq), fun q hq => hp _ (neg_pos.2 hq)⟩
      rintro _ ⟨q, rfl⟩
      exact hbW c ⟨_, rfl⟩
    · exact absurd ⟨fun h => absurd (h (0, 1) (mem_Ioi.2 one_pos))
          (hp (0, 1) (mem_Ioi.2 one_pos)).le.not_gt,
        fun h => absurd (h (0, -1) (mem_Iio.2 neg_one_lt_zero))
          (hn (0, -1) (mem_Iio.2 neg_one_lt_zero)).le.not_gt⟩ hnot
  choose e he hecore heW hpos hneg using hsign
  refine ⟨n, e, he, fun c d hcd => disjoint_left.2 fun x hx hx' => ?_,
    fun c => (heW c).trans fun x hx => hx.1.2, fun x => ?_, fun c q => ?_⟩
  · exact mem_iInter₂.1 (heW c hx).1.1.2 d (Ne.symm hcd) (subset_closure (heW d hx').1.1.1)
  · rw [← offValue_eq_one_iff, hfibre]
    exact exists_congr fun c => exists_congr fun t => by rw [hecore]
  · have hre : 0 < (w (e c q)).re := (heW c (mem_range_self q)).2
    set a := Complex.arg (w (e c q))
    have ha : |a| < π / 2 := Complex.abs_arg_lt_pi_div_two_iff.2 (.inl hre)
    refine ⟨β + a / (2 * π), ?_, ?_, fun hq => ?_, fun hq => ?_⟩
    · rw [add_sub_cancel_left, abs_div, abs_of_pos Real.two_pi_pos, div_lt_iff₀ Real.two_pi_pos]
      linarith
    · rw [mul_add, mul_div_cancel₀ _ Real.two_pi_pos.ne', Circle.exp_add,
        show Circle.exp a = θ (e c q) / Circle.exp (2 * π * β) from Circle.exp_arg _,
        mul_div_cancel]
    · have : 0 < a := (Complex.arg_nonneg_iff.2 (hpos c q hq).le).lt_of_ne fun h => by
        have := (Complex.arg_eq_zero_iff.1 h.symm).2
        exact (hpos c q hq).ne' this
      have : 0 < a / (2 * π) := by positivity
      linarith
    · have : a < 0 := Complex.arg_neg_iff.2 (hneg c q hq)
      have : a / (2 * π) < 0 := div_neg_of_neg_of_pos this Real.two_pi_pos
      linarith

end Canon
