/-
Moving a monotone arc of a core system inside a chart.
-/
import Canon.Lemmas.Skein.Homotopy.EventStep
import Canon.Lemmas.Skein.Homotopy.MeetingGeneric
import Canon.Lemmas.Skein.Homotopy.MonotoneReparam

/-!
# Moving a monotone arc of a core system

Let `c` and `c'` be core systems of an oriented three-manifold which differ only on a window of
one curve, where they are arcs `ψ ∘ α` and `ψ ∘ β` in one chart `ψ : ℝ³ → M`, equal near the ends
of the window, and let a linear form `ℓ` of `ℝ³` increase along both arcs.  Then `c` and `c'`
are related by every core relation (`Skein.Homotopy.rel_of_monotone_arc'`): the rest of the
system may run through the chart, and the arc may pass through it.

If `ℓ ∘ β = ℓ ∘ α` (`Skein.Homotopy.rel_of_monotone_arc`), slide `α` to `β` along
`D = β - α + λ w`, where `λ` is a bump on the window and `w` is a small vector of the kernel of
`ℓ`.  For almost every `w` all meetings of the slid arc with the rest of the system are
transversal, so that the system is related to its slide by the amount `1`; this is `c'`
with its arc pushed by `λ w`, which for small `w` is isotopic to `c'` through core systems.  The
general case follows by a change of the parameter of `β`.

## Main results

* `Skein.Homotopy.exists_linearIndependent_ker`: two independent vectors in the kernel of a
  nonzero linear form of `ℝ³`.
* `Skein.Homotopy.exists_pos_forall_add_ne_of_window`: a window of a core system, moved a little
  in a chart, misses the rest of the system.
* `Skein.Homotopy.rel_of_monotone_arc`, `Skein.Homotopy.rel_of_monotone_arc'`: moving a
  monotone arc.
-/

open scoped Manifold ContDiff Topology

open Set Function MeasureTheory

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M]

/-- The kernel of a nonzero linear form of `ℝ³` contains two linearly independent vectors. -/
theorem exists_linearIndependent_ker {ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ} (hℓ : ℓ ≠ 0) :
    ∃ e₁ e₂ : EuclideanSpace ℝ (Fin 3), ℓ e₁ = 0 ∧ ℓ e₂ = 0 ∧ LinearIndependent ℝ ![e₁, e₂] := by
  have hsurj : Function.Surjective (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ) := by
    obtain ⟨v, hv⟩ : ∃ v, ℓ v ≠ 0 := by
      by_contra hcon
      refine hℓ (ContinuousLinearMap.ext fun v => ?_)
      by_contra hv
      exact hcon ⟨v, hv⟩
    intro r
    refine ⟨(r / ℓ v) • v, ?_⟩
    rw [map_smul, ContinuousLinearMap.coe_coe, smul_eq_mul, div_mul_cancel₀ r hv]
  have hrank :
      Module.finrank ℝ (LinearMap.ker (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)) = 2 := by
    have h1 := LinearMap.finrank_range_add_finrank_ker (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)
    rw [LinearMap.range_eq_top.2 hsurj, finrank_top, Module.finrank_self,
      finrank_euclideanSpace, Fintype.card_fin] at h1
    omega
  let b := Module.finBasisOfFinrankEq ℝ _ hrank
  refine ⟨b 0, b 1, LinearMap.mem_ker.1 (b 0).2, LinearMap.mem_ker.1 (b 1).2, ?_⟩
  have h2 := b.linearIndependent.map'
    (LinearMap.ker (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)).subtype (Submodule.ker_subtype _)
  have h3 : ![(b 0 : EuclideanSpace ℝ (Fin 3)), (b 1 : EuclideanSpace ℝ (Fin 3))] =
      (LinearMap.ker (ℓ : EuclideanSpace ℝ (Fin 3) →ₗ[ℝ] ℝ)).subtype ∘ b := by
    funext i
    fin_cases i <;> rfl
  rw [h3]
  exact h2

omit [IsManifold I ∞ M] in
/-- **A window moved a little misses the rest.**  Let a window of a curve of a core system be
the arc `ψ ∘ β`, for a continuous map `ψ : ℝ³ → M`.  Then the points `ψ (β s + v)`, for `s` in a
smaller closed window and `v` small, are not points of the system at parameters outside the
window. -/
theorem exists_pos_forall_add_ne_of_window [T2Space M] {n : ℕ} {c : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : Continuous ψ) {i₀ : Fin n}
    {m ρ ρ'' : ℝ} (hρ : ρ'' < ρ) {β : ℝ → EuclideanSpace ℝ (Fin 3)} (hβ : Continuous β)
    (hcβ : ∀ s, |s - m| < ρ → c i₀ s = ψ (β s)) :
    ∃ d > 0, ∀ (s : ℝ) (v : EuclideanSpace ℝ (Fin 3)), |s - m| ≤ ρ'' → ‖v‖ < d → ∀ j t,
      ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) → ψ (β s + v) ≠ c j t := by
  set K : Set (EuclideanSpace ℝ (Fin 3)) := β '' Metric.closedBall m ρ'' with hK
  have hKc : IsCompact K := (isCompact_closedBall m ρ'').image hβ
  set Rest : Set M := {x | ∃ j t, ¬(j = i₀ ∧ ∃ k : ℤ, |t + k - m| < ρ) ∧ c j t = x} with hRest
  have hRcl : IsClosed Rest := (hc.isCompact_setOf_not_window i₀ m ρ).isClosed
  have hUo : IsOpen (ψ ⁻¹' Rest)ᶜ := (hRcl.preimage hψ).isOpen_compl
  have hKU : K ⊆ (ψ ⁻¹' Rest)ᶜ := by
    rintro _ ⟨s, hs, rfl⟩ ⟨j, t, hw, heq⟩
    rw [Metric.mem_closedBall, Real.dist_eq] at hs
    have hs' : |s - m| < ρ := hs.trans_lt hρ
    rw [← hcβ s hs'] at heq
    obtain ⟨hj, k, hk⟩ := hc.2.2.2.1 j i₀ t s heq
    exact hw ⟨hj, k, by rw [← hk]; exact hs'⟩
  obtain ⟨d, hd, hthick⟩ := hKc.exists_thickening_subset_open hUo hKU
  refine ⟨d, hd, fun s v hs hv j t hw heq => ?_⟩
  have hmem : β s + v ∈ Metric.thickening d K :=
    Metric.mem_thickening_iff.2 ⟨β s, ⟨s, by rwa [Metric.mem_closedBall, Real.dist_eq], rfl⟩,
      by rwa [dist_eq_norm, add_sub_cancel_left]⟩
  exact hthick hmem ⟨j, t, hw, heq.symm⟩

/-- **Moving a monotone arc with a common parameter.**  Let `c` and `c'` be core systems of an
oriented three-manifold `M` which agree outside the window `|s - m| < ρ`, `ρ < 1 / 2`, of the
`i₀`-th curve, and let these windows be the arcs `ψ ∘ α` and `ψ ∘ β` in a smooth injective
orientation-preserving chart `ψ : ℝ³ → M`, where `α` and `β` agree at distance at least
`ρ' < ρ` from `m`.  If a linear form `ℓ` has the same values on `α` and `β` and increases along
`α` on the window, then `c` and `c'` are related by every core relation. -/
theorem rel_of_monotone_arc [T2Space M] {o : Manifold.Orientation I M}
    (r : CoreRelation o) {n : ℕ} {c c' : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψi : Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    (i₀ : Fin n) {m ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hcα : ∀ s, |s - m| < ρ → c i₀ s = ψ (α s)) (hcβ : ∀ s, |s - m| < ρ → c' i₀ s = ψ (β s))
    (hends : ∀ s, ρ' ≤ |s - m| → β s = α s) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hℓ : ∀ s, ℓ (β s) = ℓ (α s))
    (hmono : ∀ s, |s - m| < ρ → 0 < deriv (fun s => ℓ (α s)) s)
    (hout : ∀ j s, ¬(j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) :
    r.Rel c c' := by
  -- a window between the two given ones, and a bump on it
  set ρ'' : ℝ := (ρ' + ρ) / 2 with hρ''
  have hρ''pos : 0 < ρ'' := by rw [hρ'']; linarith
  have h1 : ρ' < ρ'' := by rw [hρ'']; linarith
  have h2 : ρ'' < ρ := by rw [hρ'']; linarith
  set D : ℝ → EuclideanSpace ℝ (Fin 3) := fun s => β s - α s with hD
  have hDs : ContDiff ℝ ∞ D := hβ.sub hα
  have hD0 : ∀ s, ρ' ≤ |s - m| → D s = 0 := fun s hs => by
    simp only [hD]
    rw [hends s hs, sub_self]
  have hℓD : ∀ s, ℓ (D s) = 0 := fun s => by
    simp only [hD]
    rw [map_sub, hℓ, sub_self]
  set lam : ℝ → ℝ := fun s => hill ((s - m) / ρ'') with hlam
  have hlams : ContDiff ℝ ∞ lam :=
    contDiff_hill.comp ((contDiff_id.sub contDiff_const).div_const _)
  have hlam0 : ∀ s, ρ'' ≤ |s - m| → lam s = 0 := fun s hs =>
    hill_of_one_le (by rwa [abs_div, abs_of_pos hρ''pos, le_div_iff₀ hρ''pos, one_mul])
  have hlampos : ∀ s, |s - m| < ρ'' → lam s ≠ 0 := fun s hs => by
    have h3 : |(s - m) / ρ''| < 1 := by
      rwa [abs_div, abs_of_pos hρ''pos, div_lt_one hρ''pos]
    have h4 := abs_lt.1 h3
    exact (hill_pos (by nlinarith [h4.1, h4.2])).ne'
  have hlam1 : ∀ s, |lam s| ≤ 1 := fun s => by
    rw [abs_of_nonneg (hill_nonneg _)]
    exact hill_le_one _
  -- two independent directions in the kernel of the linear form
  have hℓ0 : ℓ ≠ 0 := by
    rintro rfl
    have h3 := hmono m (by rw [sub_self, abs_zero]; linarith)
    simp at h3
  obtain ⟨e₁, e₂, he₁, he₂, he⟩ := exists_linearIndependent_ker hℓ0
  set w : ℝ × ℝ → EuclideanSpace ℝ (Fin 3) := fun p => p.1 • e₁ + p.2 • e₂ with hw
  have hℓw : ∀ p, ℓ (w p) = 0 := fun p => by
    simp only [hw]
    rw [map_add, map_smul, map_smul, he₁, he₂, smul_zero, smul_zero, add_zero]
  -- the slide of `α` along `D + lam • w`, and the slide of `β` along `lam • w`
  have hslide : ∀ p, IsSlide o c ψ i₀ m ρ ρ'' α (fun s => D s + lam s • w p) ℓ := fun p =>
    ⟨hc, hψ, hψi, hψo, h2, hρ2, hα, hDs.add (hlams.smul contDiff_const), hcα,
      fun s hs => by rw [hD0 s (h1.le.trans hs), hlam0 s hs, zero_smul, add_zero],
      fun s => by rw [map_add, hℓD, map_smul, hℓw, smul_zero, add_zero], hmono⟩
  have hslide' : ∀ p, IsSlide o c' ψ i₀ m ρ ρ'' β (fun s => lam s • w p) ℓ := fun p =>
    ⟨hc', hψ, hψi, hψo, h2, hρ2, hβ, hlams.smul contDiff_const, hcβ,
      fun s hs => by rw [hlam0 s hs, zero_smul],
      fun s => by rw [map_smul, hℓw, smul_zero],
      fun s hs => by
        rw [show (fun s => ℓ (β s)) = fun s => ℓ (α s) from funext hℓ]
        exact hmono s hs⟩
  -- for small `w` the arc `β` pushed by `lam • w` misses the rest
  obtain ⟨d, hd, hsmall⟩ :=
    exists_pos_forall_add_ne_of_window hc' hψ.continuous h2 hβ.continuous hcβ
  have hmiss : ∀ p, ‖w p‖ < d → ∀ u ∈ Icc (0 : ℝ) 1, ∀ s,
      (s, u) ∉ meetingSet c' ψ i₀ m ρ β (fun s => lam s • w p) := by
    intro p hp u hu s hmem
    have hs'' := (hslide' p).abs_sub_lt_of_mem_meetingSet hmem
    obtain ⟨-, j, t, hwin, heq⟩ := hmem
    refine hsmall s (u • lam s • w p) hs''.le ?_ j t hwin heq
    rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hu.1]
    have h3 : u * (|lam s| * ‖w p‖) ≤ 1 * (1 * ‖w p‖) :=
      mul_le_mul hu.2 (mul_le_mul_of_nonneg_right (hlam1 s) (norm_nonneg _))
        (mul_nonneg (abs_nonneg _) (norm_nonneg _)) zero_le_one
    linarith
  -- for almost every `w` the meetings of the slide of `α` are transversal
  have hgen : ∀ᵐ p : ℝ × ℝ, ∀ j, ∀ s ∈ Metric.ball m ρ'', ∀ τ : ℝ, τ ≠ 0 →
      ∀ t ∈ {t | c j t ∈ range ψ},
      α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂)) = fibreInv ψ (c j t) →
      LinearIndependent ℝ ![deriv α s + τ • (deriv D s + deriv lam s • (p.1 • e₁ + p.2 • e₂)),
        D s + lam s • (p.1 • e₁ + p.2 • e₂), deriv (fun t' => fibreInv ψ (c j t')) t] := by
    rw [ae_all_iff]
    intro j
    refine ae_linearIndependent_meeting hα hDs hlams ℓ hℓD he₁ he₂ he Metric.isOpen_ball
      (fun s hs => ?_) (fun s hs => hlampos s (by rwa [Metric.mem_ball, Real.dist_eq] at hs))
      ((isOpen_range_of_preserves hψ hψo).preimage (hc.1 j).continuous)
      (contDiffOn_fibreInv_comp hψ hψi hψo (hc.1 j))
    rw [Metric.mem_ball, Real.dist_eq] at hs
    rw [← deriv_clm_comp ℓ (hα.differentiable (by simp))]
    exact (hmono s (hs.trans h2)).ne'
  -- a small generic `w`
  obtain ⟨p, hpgen, hpsmall⟩ : ∃ p : ℝ × ℝ, (∀ j, ∀ s ∈ Metric.ball m ρ'', ∀ τ : ℝ, τ ≠ 0 →
      ∀ t ∈ {t | c j t ∈ range ψ},
      α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂)) = fibreInv ψ (c j t) →
      LinearIndependent ℝ ![deriv α s + τ • (deriv D s + deriv lam s • (p.1 • e₁ + p.2 • e₂)),
        D s + lam s • (p.1 • e₁ + p.2 • e₂), deriv (fun t' => fibreInv ψ (c j t')) t]) ∧
      ‖w p‖ < d := by
    have hopen : IsOpen {p : ℝ × ℝ | ‖w p‖ < d} :=
      isOpen_lt ((continuous_fst.smul continuous_const).add
        (continuous_snd.smul continuous_const)).norm continuous_const
    have hne : ({p : ℝ × ℝ | ‖w p‖ < d}).Nonempty := ⟨0, by simpa [hw] using hd⟩
    have hpos := hopen.measure_pos volume hne
    by_contra hcon
    exact hpos.ne' (measure_mono_null (fun p hp hg => hcon ⟨p, hg, hp⟩) (ae_iff.1 hgen))
  -- no meeting of the slide of `α` with the amount one
  have hone : ∀ s, α s + (1 : ℝ) • (D s + lam s • w p) = β s + (1 : ℝ) • (lam s • w p) :=
    fun s => by
      simp only [hD, one_smul]
      abel
  have h1meet : ∀ s, (s, (1 : ℝ)) ∉ meetingSet c ψ i₀ m ρ α (fun s => D s + lam s • w p) := by
    rintro s ⟨hs, j, t, hwin, heq⟩
    refine hmiss p hpsmall 1 ⟨zero_le_one, le_rfl⟩ s ⟨hs, j, t, hwin, ?_⟩
    rw [hout j t hwin, ← heq]
    exact congrArg ψ (hone s).symm
  -- the system `c` is related to its slide by the amount one
  have hstep1 : r.Rel c (slide c ψ i₀ m ρ α (fun s => D s + lam s • w p) fun _ => 1) := by
    refine (hslide p).rel_slide_one r (fun s τ hs hτ j t hwin heq => ?_) h1meet
    have hmem : (s, τ) ∈ meetingSet c ψ i₀ m ρ α (fun s => D s + lam s • w p) :=
      ⟨hs, j, t, hwin, heq⟩
    have hs'' : |s - m| < ρ'' := (hslide p).abs_sub_lt_of_mem_meetingSet hmem
    have hτ0 : τ ≠ 0 := by
      rintro rfl
      exact (hslide p).zero_notMem_meetingSet s hmem
    have hY : α s + τ • (D s + lam s • (p.1 • e₁ + p.2 • e₂)) = fibreInv ψ (c j t) := by
      rw [← heq, fibreInv_apply_of_injective hψi]
    have hderiv : deriv (fun s => D s + lam s • w p) s = deriv D s + deriv lam s • w p :=
      ((hDs.differentiable (by simp) s).hasDerivAt.add
        ((hlams.differentiable (by simp) s).hasDerivAt.smul_const (w p))).deriv
    rw [hderiv]
    exact hpgen j s (by rwa [Metric.mem_ball, Real.dist_eq]) τ hτ0 t ⟨_, heq⟩ hY
  -- the system `c'` is related to the same system
  have hstep2 : r.Rel c' (slide c' ψ i₀ m ρ β (fun s => lam s • w p) fun _ => 1) := by
    have h3 := (hslide' p).rel_slide_of_segment r (θ₀ := fun _ => 0) (θ₁ := fun _ => 1)
      contDiff_const contDiff_const (fun u hu s => by simpa using hmiss p hpsmall u hu s)
    rwa [(hslide' p).slide_zero] at h3
  have hsame : slide c ψ i₀ m ρ α (fun s => D s + lam s • w p) (fun _ => 1) =
      slide c' ψ i₀ m ρ β (fun s => lam s • w p) fun _ => 1 := by
    funext j s
    by_cases hwin : j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ
    · obtain ⟨hj, k, hk⟩ := hwin
      rw [hj, (hslide p).slide_of_abs_add_lt _ hk, (hslide' p).slide_of_abs_add_lt _ hk]
      exact congrArg ψ (hone _)
    · rw [slide_of_not _ hwin, slide_of_not _ hwin, hout j s hwin]
  have hmid : IsCoreSystem I (slide c' ψ i₀ m ρ β (fun s => lam s • w p) fun _ => 1) :=
    (hslide' p).isCoreSystem_slide contDiff_const fun s =>
      hmiss p hpsmall 1 ⟨zero_le_one, le_rfl⟩ s
  rw [hsame] at hstep1
  exact r.trans hmid hstep1 (r.symm hstep2)

/-- **Moving a monotone arc.**  Let `c` and `c'` be core systems of an oriented three-manifold
`M` which agree outside the window `|s - m| < ρ`, `ρ < 1 / 2`, of the `i₀`-th curve, and let
these windows be the arcs `ψ ∘ α` and `ψ ∘ β` in a smooth injective orientation-preserving
chart `ψ : ℝ³ → M`, where `α` and `β` agree at distance at least `ρ' < ρ` from `m`.  If a linear
form `ℓ` increases along both arcs on the window, then `c` and `c'` are related by every core relation. -/
theorem rel_of_monotone_arc' [T2Space M] {o : Manifold.Orientation I M}
    (r : CoreRelation o) {n : ℕ} {c c' : Fin n → ℝ → M}
    (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψi : Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ)
    (i₀ : Fin n) {m ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hcα : ∀ s, |s - m| < ρ → c i₀ s = ψ (α s)) (hcβ : ∀ s, |s - m| < ρ → c' i₀ s = ψ (β s))
    (hends : ∀ s, ρ' ≤ |s - m| → β s = α s) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hmonoα : ∀ s, |s - m| < ρ → 0 < ℓ (deriv α s))
    (hmonoβ : ∀ s, |s - m| < ρ → 0 < ℓ (deriv β s))
    (hout : ∀ j s, ¬(j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) :
    r.Rel c c' :=
  rel_of_monotone_arc_of r
    (@fun _ _ hc hc' _ hψ hψi hψo i₀ _ _ _ hρ' hρ hρ2 _ _ hα hβ hcα hcβ hends ℓ hℓ hmono hout =>
      rel_of_monotone_arc r hc hc' hψ hψi hψo i₀ hρ' hρ hρ2 hα hβ hcα hcβ hends ℓ hℓ
        hmono hout)
    hc hc' hψ hψi hψo i₀ hρ' hρ hρ2 hα hβ hcα hcβ hends ℓ hmonoα hmonoβ hout

end Skein.Homotopy
