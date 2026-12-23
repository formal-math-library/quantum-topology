/-
Supported families of the pairs (radius, place) lifted to the shell.
-/
import Canon.Models.StatementNotions.Shapes.Basic
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff
import Mathlib.LinearAlgebra.Complex.FiniteDimensional

/-!
# Lifting families of maps of the pairs

For every component of a framed link let a family of diffeomorphisms of the pairs `(ρ, z)` be
given, supported in an open set of pairs with positive radius.  Acting by it on
`ρ • T i (t, z)` and keeping `t` gives a supported family of `ℝ⁴`, since the tube parametrises
the points of these coordinates injectively up to the period.

## Main results

* `Lasagna.exists_shellLift`: the lifted family.
-/

open scoped Manifold ContDiff Topology
open Metric Set Function Filter

noncomputable section

namespace Lasagna

/-- The space `ℝ⁴` of the diagrams. -/
private abbrev E4 : Type := EuclideanSpace ℝ (Fin 4)

variable {m : ℕ} {L : Knot.Link (𝓡 3) (sphere (0 : E4) 1) m} (T : Knot.Tube L)

/-- The coordinates of a point of positive radius are unique up to the period. -/
theorem eq_of_shellMap_eq {i j : Fin m} {q q' : ℝ × ℝ × ℂ} (hq : 0 < q.1) (hq' : 0 < q'.1)
    (h : shellMap T i q = shellMap T j q') :
    i = j ∧ q.1 = q'.1 ∧ q.2.2 = q'.2.2 ∧ ∃ n : ℤ, q.2.1 = q'.2.1 + n * (2 * Real.pi) := by
  have h1 := congrArg norm h
  simp only [shellMap, norm_smul, BraidShell.norm_chart, mul_one, Real.norm_eq_abs,
    abs_of_pos hq, abs_of_pos hq'] at h1
  rw [shellMap, shellMap, h1] at h
  obtain ⟨hi, hz, n, hn⟩ := T.injective (Subtype.ext (smul_right_injective E4 hq'.ne' h))
  exact ⟨hi, h1, hz, n, by linarith⟩

/-- The shell coordinates are periodic. -/
theorem shellMap_periodic (i : Fin m) (ρ t : ℝ) (z : ℂ) (n : ℤ) :
    shellMap T i (ρ, t + n * (2 * Real.pi), z) = shellMap T i (ρ, t, z) :=
  congrArg (ρ • ·) ((Function.Periodic.int_mul (f := fun u => BraidShell.chart T i (u, z))
    (fun u => BraidShell.chart_periodic T i u z) n) t)

/-- Near every point of positive radius the shell coordinates have a smooth inverse. -/
theorem exists_shellMap_inverse (i : Fin m) {q : ℝ × ℝ × ℂ} (hq : 0 < q.1) :
    ∃ g : E4 → ℝ × ℝ × ℂ, ContDiffAt ℝ ∞ g (shellMap T i q) ∧ g (shellMap T i q) = q ∧
      ∀ᶠ y in 𝓝 (shellMap T i q), shellMap T i (g y) = y := by
  have hinj := injective_fderiv_shellMap T i hq.ne'
  have hdim : Module.finrank ℝ (ℝ × ℝ × ℂ) = Module.finrank ℝ E4 := by
    simp [Complex.finrank_real_complex]
  let e : (ℝ × ℝ × ℂ) ≃L[ℝ] E4 :=
    (LinearEquiv.ofBijective (fderiv ℝ (shellMap T i) q : ℝ × ℝ × ℂ →ₗ[ℝ] E4)
      ⟨hinj, (LinearMap.injective_iff_surjective_of_finrank_eq_finrank hdim).1
        hinj⟩).toContinuousLinearEquiv
  have hd : HasFDerivAt (shellMap T i) (e : (ℝ × ℝ × ℂ) →L[ℝ] E4) q := by
    exact ((contDiff_shellMap T i).differentiable (by simp) q).hasFDerivAt.congr_fderiv
      (ContinuousLinearMap.ext fun v => rfl)
  have hs := (contDiff_shellMap T i).contDiffAt (x := q)
  refine ⟨hs.localInverse hd (by simp), hs.to_localInverse hd (by simp),
    hs.localInverse_apply_image hd (by simp), ?_⟩
  exact HasStrictFDerivAt.eventually_right_inverse (hs.hasStrictFDerivAt' hd (by simp))

variable {T}

/-- **The lift of families of the pairs.** -/
theorem exists_shellLift {O : Fin m → Set (ℝ × ℂ)} (hO : ∀ i, IsOpen (O i))
    (hpos : ∀ i, ∀ p ∈ O i, 0 < p.1) {Φ : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ}
    (hΦ : ∀ i, Manifold.IsSupportedFamily (O i) (Φ i)) (T : Knot.Tube L) :
    ∃ Θ : ℝ → E4 → E4,
      Manifold.IsSupportedFamily
        {x | ∃ i, ∃ p ∈ O i, ∃ t, x = shellMap T i (p.1, t, p.2)} Θ ∧
      ∀ (τ : ℝ) (i : Fin m) (p : ℝ × ℂ) (t : ℝ), 0 < p.1 →
        Θ τ (shellMap T i (p.1, t, p.2)) = shellMap T i ((Φ i τ p).1, t, (Φ i τ p).2) := by
  classical
  choose h1 h2 h3 C hC hCO hid using hΦ
  choose Φ' hΦ'1 hΦ'2 using h3
  set G : Set E4 := {x | ∃ i, ∃ p ∈ O i, ∃ t, x = shellMap T i (p.1, t, p.2)} with hG
  have hmaps : ∀ i τ, MapsTo (Φ i τ) (O i) (O i) := fun i =>
    (show Manifold.IsSupportedFamily (O i) (Φ i) from
      ⟨h1 i, h2 i, ⟨Φ' i, hΦ'1 i, hΦ'2 i⟩, C i, hC i, hCO i, hid i⟩).mapsTo
  have hid' : ∀ i τ, ∀ p ∉ C i, Φ' i τ p = p := fun i τ p hp => by
    simpa [hid i τ p hp] using (hΦ'2 i τ p).1
  have hmaps' : ∀ i τ, MapsTo (Φ' i τ) (O i) (O i) := fun i τ p hp => by
    by_contra h
    have e := (hΦ'2 i τ p).2
    rw [hid i τ _ fun h' => h (hCO i h')] at e
    exact h (e.symm ▸ hp)
  -- a family of maps of the pairs acting on the image
  let act : (Fin m → ℝ → ℝ × ℂ → ℝ × ℂ) → ℝ → E4 → E4 := fun F τ x =>
    if h : x ∈ G then
      shellMap T h.choose ((F h.choose τ h.choose_spec.choose).1,
        h.choose_spec.choose_spec.2.choose, (F h.choose τ h.choose_spec.choose).2)
    else x
  have hact : ∀ F τ i p t, p ∈ O i → act F τ (shellMap T i (p.1, t, p.2)) =
      shellMap T i ((F i τ p).1, t, (F i τ p).2) := fun F τ i p t hp => by
    have h : shellMap T i (p.1, t, p.2) ∈ G := ⟨i, p, hp, t, rfl⟩
    have key : ∀ j p' t', p' ∈ O j → shellMap T i (p.1, t, p.2) = shellMap T j (p'.1, t', p'.2) →
        shellMap T j ((F j τ p').1, t', (F j τ p').2) =
          shellMap T i ((F i τ p).1, t, (F i τ p).2) := by
      intro j p' t' hp' e
      obtain ⟨rfl, hρ, hz, n, hn⟩ := eq_of_shellMap_eq T (hpos i p hp) (hpos j p' hp') e
      obtain rfl : p = p' := Prod.ext hρ hz
      simp only at hn
      rw [hn, shellMap_periodic]
    simp only [act, dif_pos h]
    exact key _ _ _ h.choose_spec.choose_spec.1 h.choose_spec.choose_spec.2.choose_spec
  -- outside the compact supports it is the identity
  let K : Set E4 := ⋃ i, (fun q : (ℝ × ℂ) × ℝ => shellMap T i (q.1.1, q.2, q.1.2)) ''
    (C i ×ˢ Icc 0 (2 * Real.pi))
  have hK : IsCompact K := isCompact_iUnion fun i =>
    ((hC i).prod isCompact_Icc).image ((contDiff_shellMap T i).continuous.comp (by fun_prop))
  have hKG : K ⊆ G := iUnion_subset fun i => by
    rintro _ ⟨⟨p, t⟩, ⟨hp, -⟩, rfl⟩
    exact ⟨i, p, hCO i hp, t, rfl⟩
  have hout : ∀ F : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ, (∀ i τ, ∀ p ∉ C i, F i τ p = p) →
      ∀ τ, ∀ x ∉ K, act F τ x = x := by
    intro F hF τ x hx
    by_cases h : x ∈ G
    · obtain ⟨i, p, hp, t, rfl⟩ := h
      rw [hact F τ i p t hp]
      by_cases hpC : p ∈ C i
      · have hI : t + ((-⌊t / (2 * Real.pi)⌋ : ℤ) : ℝ) * (2 * Real.pi) ∈
            Icc 0 (2 * Real.pi) := by
          have h2π := Real.two_pi_pos
          have e1 := Int.floor_le (t / (2 * Real.pi))
          have e2 := Int.lt_floor_add_one (t / (2 * Real.pi))
          rw [le_div_iff₀ h2π] at e1
          rw [div_lt_iff₀ h2π] at e2
          push_cast
          constructor <;> linarith
        refine absurd ?_ hx
        simp only [K, mem_iUnion]
        exact ⟨i, ⟨(p, _), ⟨hpC, hI⟩, shellMap_periodic T i p.1 t p.2 _⟩⟩
      · rw [hF i τ p hpC]
    · exact dif_neg h
  have hsmooth : ∀ F : Fin m → ℝ → ℝ × ℂ → ℝ × ℂ, (∀ i, ContDiff ℝ ∞ (uncurry (F i))) →
      (∀ i τ, ∀ p ∉ C i, F i τ p = p) → ContDiff ℝ ∞ (uncurry (act F)) := by
    intro F hF hFC
    rw [contDiff_iff_contDiffAt]
    rintro ⟨τ, x⟩
    by_cases hx : x ∈ G
    · obtain ⟨i, p, hp, t, rfl⟩ := hx
      obtain ⟨g, hg, hg0, hev⟩ := exists_shellMap_inverse T i
        (q := (p.1, t, p.2)) (hpos i p hp)
      have hg' : ContDiffAt ℝ ∞ (fun q : ℝ × E4 => g q.2) (τ, shellMap T i (p.1, t, p.2)) :=
        ContDiffAt.comp (g := g) (τ, shellMap T i (p.1, t, p.2)) hg contDiffAt_snd
      have hin : ∀ᶠ y in 𝓝 (shellMap T i (p.1, t, p.2)), ((g y).1, (g y).2.2) ∈ O i := by
        refine (hg.continuousAt.fst.prodMk hg.continuousAt.snd.snd).eventually_mem ?_
        rw [hg0]
        exact (hO i).mem_nhds hp
      have hFg : ContDiffAt ℝ ∞ (fun q : ℝ × E4 => F i q.1 ((g q.2).1, (g q.2).2.2))
          (τ, shellMap T i (p.1, t, p.2)) :=
        (hF i).contDiffAt.comp (τ, shellMap T i (p.1, t, p.2))
          (contDiffAt_fst.prodMk (hg'.fst.prodMk hg'.snd.snd))
      refine ((contDiff_shellMap T i).contDiffAt.comp _
        (hFg.fst.prodMk (hg'.snd.fst.prodMk hFg.snd))).congr_of_eventuallyEq ?_
      filter_upwards [continuous_snd.continuousAt.eventually (hev.and hin)] with q hq
      show act F q.1 q.2 = _
      conv_lhs => rw [← hq.1]
      exact hact F q.1 i ((g q.2).1, (g q.2).2.2) _ hq.2
    · refine contDiffAt_snd.congr_of_eventuallyEq ?_
      filter_upwards [(hK.isClosed.isOpen_compl.preimage continuous_snd).mem_nhds
        fun h => hx (hKG h)] with q hq
      exact hout F hFC q.1 q.2 hq
  refine ⟨act Φ, ⟨hsmooth Φ h1 hid, fun x => ?_, ⟨act Φ', hsmooth Φ' hΦ'1 hid', fun τ x => ?_⟩,
    K, hK, hKG, hout Φ hid⟩, fun τ i p t hp => ?_⟩
  · by_cases h : x ∈ G
    · obtain ⟨i, p, hp, t, rfl⟩ := h
      rw [hact Φ 0 i p t hp, h2]
    · exact dif_neg h
  · by_cases h : x ∈ G
    · obtain ⟨i, p, hp, t, rfl⟩ := h
      rw [hact Φ τ i p t hp, hact Φ' τ i p t hp, hact Φ τ i _ t (hmaps' i τ hp),
        hact Φ' τ i _ t (hmaps i τ hp), (hΦ'2 i τ p).1, (hΦ'2 i τ p).2]
      exact ⟨rfl, rfl⟩
    · have e : ∀ F, act F τ x = x := fun F => dif_neg h
      simp only [e, and_self]
  · by_cases h : p ∈ O i
    · exact hact Φ τ i p t h
    · rw [hid i τ p fun h' => h (hCO i h'), hout Φ hid τ _ fun hK' => ?_]
      obtain ⟨j, ⟨p', t'⟩, ⟨hp', -⟩, e⟩ := mem_iUnion.1 hK'
      obtain ⟨hi, hρ, hz, -⟩ := eq_of_shellMap_eq T (hpos j p' (hCO j hp')) hp e
      exact h (hi ▸ (Prod.ext hρ hz : p' = p) ▸ hCO j hp')

end Lasagna

end
