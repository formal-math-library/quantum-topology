/-
Turning one band about its core: simple zeros of the twist function, parameter by parameter.
-/
import Canon.Lemmas.Skein.Fibred.Shear

/-!
# Turning one band about its core, parameter by parameter

Let `p : M → F` be a fibred map from an oriented three-manifold to a surface, `β` a smooth band
with a thickening `Φ` and `lam` a nonnegative smooth function on the core.  The band is turned
about its core by passing to the slice `(s, t) ↦ Φ (s, t, θ₀ lam(s) t)`.
`Skein.Fibred.exists_null_forall_isRegularGerm` shows that almost every `θ₀` gives a regular band
germ, if the shadows of all cores are regular and the zeros of the twist function of the given
germ are simple wherever `lam` vanishes.  Here the same is shown parameter by parameter, for one
band which need not be closed: for almost every `θ₀` the zero of the twist function of the
turned band at a parameter `s` is simple as soon as the shadow of the core has nonzero velocity
at `s` and, if `lam s = 0`, the zero of the twist function of `β` at `s` is simple
(`Skein.Fibred.exists_null_forall_deriv_twistDet_ne_zero_of_shear`).  This is what is needed to
turn a band over a part of its core only, where nothing is known of the rest.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Fibred

open SurfaceDiagram Diagram Reidemeister

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {F : Type*} [TopologicalSpace F]
  {o : Manifold.Orientation I M} {p : M → F}

/-- **Almost every slope makes the zeros of the twist function of a turned band simple,
parameter by parameter.**  Let `β` be a smooth band with interior core and a thickening `Φ` with
positive determinant along the core, and let `lam` be a nonnegative smooth function.  Then for
almost every `θ₀`, every smooth band `g` which along its core is the slice
`(s, t) ↦ Φ (s, t, θ₀ * lam s * t)` has the following property at every parameter `s` at which
the shadow of the core of `β` has nonzero velocity and at which, if `lam s = 0`, the zero of the
twist function of `β` is simple: the zero of the twist function of `g` at `s` is simple, in
every fibre chart. -/
theorem exists_null_forall_deriv_twistDet_ne_zero_of_shear [T2Space F] (hp : IsFibred o p)
    {β : ℝ × ℝ → M} (hβ : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ β)
    (hint : ∀ s, I.IsInteriorPoint (β (s, 0)))
    {Φ : ℝ × ℝ × ℝ → M} {δ : ℝ} (hδ : 0 < δ)
    (hΦsm : ∀ s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s, 0, 0))
    (hΦzero : ∀ s t, |t| < δ → Φ (s, t, 0) = β (s, t))
    (hΦdet : ∀ s e ψ, IsFibreChart o p e ψ → β (s, 0) ∈ range ψ →
      0 < tripleDet (fun x => fibreInv ψ (Φ x)) (s, 0, 0))
    {lam : ℝ → ℝ} (hlam : ContDiff ℝ ∞ lam) (hlam0 : ∀ s, 0 ≤ lam s) :
    ∃ N : Set ℝ, MeasureTheory.volume N = 0 ∧ ∀ θ₀ ∉ N, ∀ g : ℝ × ℝ → M,
      ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ g →
      (∀ s, g =ᶠ[𝓝 (s, 0)] fun q => Φ (q.1, q.2, θ₀ * lam q.1 * q.2)) →
      ∀ s, (∀ e ψ, IsFibreChart o p e ψ → p (β (s, 0)) ∈ e.source →
          deriv (fun s => e (p (β (s, 0)))) s ≠ 0) →
        (lam s = 0 → ∀ e ψ, IsFibreChart o p e ψ → p (β (s, 0)) ∈ e.source →
          twistDet p e (fun _ : Fin 1 => β) 0 s = 0 →
          deriv (twistDet p e (fun _ : Fin 1 => β) 0) s ≠ 0) →
        ∀ e ψ, IsFibreChart o p e ψ → p (β (s, 0)) ∈ e.source →
          twistDet p e (fun _ : Fin 1 => g) 0 s = 0 →
          deriv (twistDet p e (fun _ : Fin 1 => g) 0) s ≠ 0 := by
  have h0δ : |(0 : ℝ)| < δ := by simpa using hδ
  have hΦcore : ∀ s, Φ (s, 0, 0) = β (s, 0) := fun s => hΦzero s 0 h0δ
  have hbshear : ∀ s, β =ᶠ[𝓝 ((s, 0) : ℝ × ℝ)] fun q => Φ (q.1, q.2, 0 * q.2) := by
    intro s
    have hmem : {q : ℝ × ℝ | |q.2| < δ} ∈ 𝓝 ((s, 0) : ℝ × ℝ) :=
      (isOpen_lt (continuous_abs.comp continuous_snd) continuous_const).mem_nhds
        (by simpa using hδ)
    filter_upwards [hmem] with q hq
    rw [zero_mul, hΦzero q.1 q.2 hq]
  -- fibre charts along the core
  choose e ψ hch hsrc using fun a : ℝ => hp (β (a, 0)) (hint a)
  have hι : Continuous fun s : ℝ => ((s, 0) : ℝ × ℝ) := by fun_prop
  set U : ℝ → Set ℝ := fun a => {s | β (s, 0) ∈ range (ψ a)} with hU
  have hUopen : ∀ a, IsOpen (U a) := fun a =>
    (hch a).isOpen_range.preimage (hβ.continuous.comp hι)
  have hUmem : ∀ a, a ∈ U a := fun a => (hch a).mem_range _ (hint a) (hsrc a)
  obtain ⟨S, hScount, hScover⟩ :=
    TopologicalSpace.countable_cover_nhds fun a => (hUopen a).mem_nhds (hUmem a)
  have hΦU : ∀ a s, s ∈ U a → Φ (s, 0, 0) ∈ range (ψ a) := fun a s hs => by
    rw [hΦcore]
    exact hs
  have hdA : ∀ a s, s ∈ U a → ∀ w, DifferentiableAt ℝ (twistCoeff (ψ a) Φ w) s :=
    fun a s hs w => (hch a).differentiableAt_twistCoeff (hΦsm s) (hΦU a s hs) w
  have hdlam : ∀ s, DifferentiableAt ℝ lam s := fun s =>
    (hlam.differentiable (by simp)).differentiableAt
  -- the slopes for which some zero of the twist function is not simple
  set Bad : ℝ → Set ℝ := fun a => {θ | ∃ s ∈ {s | s ∈ U a ∧
      (twistCoeff (ψ a) Φ (0, 1, 0) s ≠ 0 ∨ lam s * twistCoeff (ψ a) Φ (0, 0, 1) s ≠ 0)},
    twistCoeff (ψ a) Φ (0, 1, 0) s + θ * (lam s * twistCoeff (ψ a) Φ (0, 0, 1) s) = 0 ∧
    deriv (twistCoeff (ψ a) Φ (0, 1, 0)) s +
      θ * deriv (fun s => lam s * twistCoeff (ψ a) Φ (0, 0, 1) s) s = 0} with hBad
  have hBad0 : ∀ a, MeasureTheory.volume (Bad a) = 0 := fun a =>
    MeasureTheory.volume_setOf_exists_double_zero
      (a := twistCoeff (ψ a) Φ (0, 1, 0))
      (b := fun s => lam s * twistCoeff (ψ a) Φ (0, 0, 1) s)
      (fun s hs => hdA a s hs.1 _) (fun s hs => (hdlam s).mul (hdA a s hs.1 _))
      (fun s hs => hs.2)
  refine ⟨⋃ a ∈ S, Bad a, (MeasureTheory.measure_biUnion_null_iff hScount).2 fun a _ => hBad0 a,
    fun θ₀ hθ₀ g hg hgs s hvel hout e' ψ' h' hsrc' h0' => ?_⟩
  have hgcore : ∀ s, g (s, 0) = β (s, 0) := by
    intro s
    have h1 : g (s, 0) = Φ (s, 0, θ₀ * lam s * 0) := (hgs s).self_of_nhds
    rw [h1, mul_zero, hΦcore]
  have hgsys : ∀ _ : Fin 1, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ((fun _ : Fin 1 => g) 0) := fun _ => hg
  have hβsys : ∀ _ : Fin 1, ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ ((fun _ : Fin 1 => β) 0) := fun _ => hβ
  have hs' : g (s, 0) ∈ range ψ' := h'.mem_range _ (by rw [hgcore]; exact hint s) (by
    rw [hgcore]
    exact hsrc')
  obtain ⟨a, haS, hsU⟩ : ∃ a ∈ S, s ∈ U a := by
    have h1 : s ∈ ⋃ a ∈ S, U a := by
      rw [hScover]
      exact mem_univ s
    simpa only [mem_iUnion, exists_prop] using h1
  have hs : g (s, 0) ∈ range (ψ a) := by
    rw [hgcore]
    exact hsU
  refine (hch a).deriv_twistDet_ne_zero_of_isFibreChart h' (g := fun _ : Fin 1 => g) hgsys 0 hs
    hs' (fun hz hd => ?_) h0'
  have hshear : ∀ᶠ s' in 𝓝 s, ContMDiffAt 𝓘(ℝ, ℝ × ℝ × ℝ) I ∞ Φ (s', 0, 0) ∧
      Φ (s', 0, 0) ∈ range (ψ a) ∧ DifferentiableAt ℝ (fun s => θ₀ * lam s) s' ∧
      (fun _ : Fin 1 => g) 0 =ᶠ[𝓝 (s', 0)]
        fun q => Φ (q.1, q.2, (fun s => θ₀ * lam s) q.1 * q.2) := by
    filter_upwards [(hUopen a).mem_nhds hsU] with s' hs'U
    exact ⟨hΦsm s', hΦU a s' hs'U, (hdlam s').const_mul θ₀, hgs s'⟩
  obtain ⟨hval, hder⟩ := (hch a).deriv_twistDet_eq_of_shear (g := fun _ : Fin 1 => g) hgsys 0
    hshear
  have hdl : deriv (fun s => θ₀ * lam s) s = θ₀ * deriv lam s :=
    ((hdlam s).hasDerivAt.const_mul θ₀).deriv
  rw [hz] at hval
  rw [hder, hdl] at hd
  by_cases hcase : twistCoeff (ψ a) Φ (0, 1, 0) s ≠ 0 ∨
      lam s * twistCoeff (ψ a) Φ (0, 0, 1) s ≠ 0
  · apply hθ₀
    refine mem_iUnion₂.2 ⟨a, haS, s, ⟨hsU, hcase⟩, ?_, ?_⟩
    · linear_combination -hval
    · have hprod : deriv (fun s => lam s * twistCoeff (ψ a) Φ (0, 0, 1) s) s =
          deriv lam s * twistCoeff (ψ a) Φ (0, 0, 1) s +
            lam s * deriv (twistCoeff (ψ a) Φ (0, 0, 1)) s :=
        ((hdlam s).hasDerivAt.mul (hdA a s hsU _).hasDerivAt).deriv
      rw [hprod]
      linear_combination hd
  · push Not at hcase
    obtain ⟨hA0, hlB⟩ := hcase
    have hsa : p (β (s, 0)) ∈ (e a).source := ((hch a).mem_range_iff (hint s)).1 hsU
    have hvel' : shadowL (fderiv ℝ (fun x => fibreInv (ψ a) (Φ x)) (s, 0, 0) (1, 0, 0)) ≠ 0 := by
      rw [(hch a).shadowL_fderiv_thickening hβ hδ hΦzero (hΦsm s) hsU]
      exact hvel (e a) (ψ a) (hch a) hsa
    have hB : twistCoeff (ψ a) Φ (0, 0, 1) s ≠ 0 := by
      rcases twistCoeff_ne_zero_or (hΦdet s _ _ (hch a) hsU).ne' hvel' with h | h
      · exact absurd hA0 h
      · exact h
    have hl0 : lam s = 0 := (mul_eq_zero.1 hlB).resolve_right hB
    have hdl0 : deriv lam s = 0 :=
      IsLocalMin.deriv_eq_zero (Eventually.of_forall fun t => by rw [hl0]; exact hlam0 t)
    have hA' : deriv (twistCoeff (ψ a) Φ (0, 1, 0)) s = 0 := by
      rw [hdl0, hl0] at hd
      linear_combination hd
    have hAb : twistCoeff (ψ a) Φ (0, 1, 0) =ᶠ[𝓝 s]
        twistDet p (e a) (fun _ : Fin 1 => β) 0 := by
      filter_upwards [(hUopen a).mem_nhds hsU] with s' hs'U
      have h1 := (hch a).twistDet_eq_twistCoeff (g := fun _ : Fin 1 => β) hβsys 0 (hΦsm s')
        (hΦU a s' hs'U) (ϑ := fun _ => 0) (differentiableAt_const _) (hbshear s')
      rw [h1]
      simp
    refine hout hl0 (e a) (ψ a) (hch a) hsa ?_ ?_
    · rw [← hAb.self_of_nhds]
      exact hA0
    · rw [← hAb.deriv_eq]
      exact hA'

end Skein.Fibred
