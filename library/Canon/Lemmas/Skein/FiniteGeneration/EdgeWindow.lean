/-
Changing a simple closed curve of a surface inside one window of its parameter.
-/
import Canon.Lemmas.Skein.FiniteGeneration.CutTransport
import Canon.Lemmas.Skein.FiniteGeneration.CellContraction

/-!
# Changing a simple closed curve inside a window

Let `K` be a simple closed curve of a surface `F`, of period `1`, and let `ε` be a plane chart
of `F`.  Around a parameter `s₀` the curve is changed inside the chart: for `|r - s₀ - m| < ρ`,
with `m` an integer, the new curve is `ε (W u (r - m))`, where `W u` are arcs of the plane
depending on a time `u`, and elsewhere it is `K`.  This file shows that the new curves are
simple closed curves, forming a smooth family, as soon as the arcs `W u` are injective
immersions which give back `K` near the ends of the window and miss the rest of `K`.  The span
of the classes of the framed links whose core is the curve, read at the height `0` of the
thickened surface, is then the same at the two ends of the family.

## Main definitions

* `Skein.Fibred.windowFamily ε K s₀ ρ W`: the family of the changed curves.

## Main results

* `Skein.Fibred.isCoreFamily_windowFamily`: the changed curves are a family of simple closed
  curves.
* `Skein.Fibred.exists_window_step`: a change inside one window, through arcs which rise or
  fall across the axis of the chart, gives a simple closed curve spanning the same classes of
  framed links and meeting a cut locus at the same parameters.
-/

open scoped Manifold ContDiff Topology
open Set

noncomputable section

namespace Skein.Fibred

/-- A real number at distance less than `1 / 2` from an integer is rounded to it. -/
theorem round_eq_of_abs_sub_lt {x : ℝ} {m : ℤ} (h : |x - m| < 1 / 2) : round x = m := by
  have h1 := round_le x m
  have h2 : |((round x - m : ℤ) : ℝ)| < 1 := by
    have h3 : ((round x - m : ℤ) : ℝ) = (x - m) - (x - round x) := by
      push_cast
      ring
    rw [h3]
    calc |x - m - (x - round x)| ≤ |x - m| + |x - round x| := abs_sub _ _
      _ < 1 := by linarith
  have h4 : |round x - m| < 1 := by exact_mod_cast h2
  have h5 := Int.abs_lt_one_iff.1 h4
  omega

/-- The family of curves obtained from the curve `K` of period `1` by replacing it, for
`|r - s₀ - m| < ρ` with `m` an integer, by the arc `r ↦ ε (W u (r - m))` of the chart `ε`. -/
def windowFamily {F : Type*} (ε : ℝ × ℝ → F) (K : ℝ → F) (s₀ ρ : ℝ) (W : ℝ → ℝ → ℝ × ℝ)
    (u r : ℝ) : F :=
  if |r - s₀ - round (r - s₀)| < ρ then ε (W u (r - round (r - s₀))) else K r

section Values

variable {F : Type*} {ε : ℝ × ℝ → F} {K : ℝ → F} {s₀ ρ : ℝ} {W : ℝ → ℝ → ℝ × ℝ}

/-- Inside the window the changed curve is the arc of the chart. -/
theorem windowFamily_of_abs_lt (hρ : ρ ≤ 1 / 2) (u : ℝ) {r : ℝ} {m : ℤ}
    (h : |r - s₀ - m| < ρ) : windowFamily ε K s₀ ρ W u r = ε (W u (r - m)) := by
  have hm : round (r - s₀) = m := round_eq_of_abs_sub_lt (lt_of_lt_of_le h hρ)
  unfold windowFamily
  rw [hm, if_pos h]

/-- Inside the window around `s₀` itself the changed curve is the arc of the chart. -/
theorem windowFamily_of_abs_lt_zero (hρ : ρ ≤ 1 / 2) (u : ℝ) {r : ℝ} (h : |r - s₀| < ρ) :
    windowFamily ε K s₀ ρ W u r = ε (W u r) := by
  have h' : |r - s₀ - ((0 : ℤ) : ℝ)| < ρ := by simpa using h
  have := windowFamily_of_abs_lt (ε := ε) (K := K) (W := W) hρ u h'
  simpa using this

/-- Outside the window the changed curve is the curve `K`. -/
theorem windowFamily_of_forall_le (u : ℝ) {r : ℝ} (h : ∀ m : ℤ, ρ ≤ |r - s₀ - m|) :
    windowFamily ε K s₀ ρ W u r = K r := by
  unfold windowFamily
  rw [if_neg (not_lt.2 (h _))]

/-- Where the arcs of the chart give back the curve `K`, near the ends of the window, the
changed curve is `K`. -/
theorem windowFamily_of_forall_le' (hKper : ∀ r, K (r + 1) = K r) {ρ' : ℝ}
    (hWK : ∀ u r, ρ' ≤ |r - s₀| → |r - s₀| < ρ → ε (W u r) = K r) (u : ℝ) {r : ℝ}
    (h : ∀ m : ℤ, ρ' ≤ |r - s₀ - m|) : windowFamily ε K s₀ ρ W u r = K r := by
  unfold windowFamily
  split_ifs with h1
  · have e : r - (round (r - s₀) : ℝ) - s₀ = r - s₀ - round (r - s₀) := by ring
    rw [hWK u _ (by rw [e]; exact h _) (by rw [e]; exact h1)]
    have h2 := apply_add_int_of_periodic_curve hKper (-round (r - s₀)) r
    rw [← h2]
    push_cast
    ring_nf
  · rfl

/-- The changed curves have period `1`. -/
theorem windowFamily_add_one (hKper : ∀ r, K (r + 1) = K r) (u r : ℝ) :
    windowFamily ε K s₀ ρ W u (r + 1) = windowFamily ε K s₀ ρ W u r := by
  unfold windowFamily
  have e : r + 1 - s₀ = r - s₀ + 1 := by ring
  rw [e, round_add_one]
  push_cast
  rw [show r - s₀ + 1 - ((round (r - s₀) : ℝ) + 1) = r - s₀ - round (r - s₀) by ring,
    show r + 1 - ((round (r - s₀) : ℝ) + 1) = r - round (r - s₀) by ring, hKper]

/-- A parameter outside the window, or inside: the distance to the nearest integer translate of
`s₀` decides for all translates. -/
theorem forall_le_abs_sub_of_le_round {r : ℝ} (h : ρ ≤ |r - s₀ - round (r - s₀)|) (m : ℤ) :
    ρ ≤ |r - s₀ - m| :=
  h.trans (round_le (r - s₀) m)

end Values

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {F : Type*} [TopologicalSpace F] [ChartedSpace H F]

/-- The changed curves depend smoothly on the time and the parameter. -/
theorem contMDiff_windowFamily {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) {K : ℝ → F}
    (hK : ContMDiff 𝓘(ℝ, ℝ) I ∞ K) (hKper : ∀ r, K (r + 1) = K r) {s₀ ρ ρ' : ℝ}
    (hρρ' : ρ' < ρ) (hρ : ρ ≤ 1 / 2) {W : ℝ → ℝ → ℝ × ℝ}
    (hW : ContDiff ℝ ∞ (fun q : ℝ × ℝ => W q.1 q.2))
    (hWK : ∀ u r, ρ' ≤ |r - s₀| → |r - s₀| < ρ → ε (W u r) = K r) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => windowFamily ε K s₀ ρ W q.1 q.2) := by
  rintro ⟨u₀, r₀⟩
  by_cases h : |r₀ - s₀ - round (r₀ - s₀)| < ρ
  · -- inside the window: the formula in the chart
    set m : ℤ := round (r₀ - s₀)
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => ε (W q.1 (q.2 - m))) := by
      have h2 : ContDiff ℝ ∞ (fun q : ℝ × ℝ => W q.1 (q.2 - m)) :=
        hW.comp (contDiff_fst.prodMk (contDiff_snd.sub contDiff_const))
      exact hε.2.contMDiff.comp h2.contMDiff
    refine (h1 (u₀, r₀)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | |q.2 - s₀ - m| < ρ} :=
      isOpen_lt (continuous_abs.comp ((continuous_snd.sub continuous_const).sub continuous_const))
        continuous_const
    filter_upwards [hopen.mem_nhds (show (u₀, r₀) ∈ {q : ℝ × ℝ | |q.2 - s₀ - m| < ρ} from h)]
      with q hq
    exact windowFamily_of_abs_lt hρ q.1 hq
  · -- outside the window: the curve `K`
    rw [not_lt] at h
    have h1 : ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => K q.2) :=
      hK.comp contDiff_snd.contMDiff
    refine (h1 (u₀, r₀)).congr_of_eventuallyEq ?_
    have hopen : IsOpen {q : ℝ × ℝ | |q.2 - r₀| < ρ - ρ'} :=
      isOpen_lt (continuous_abs.comp (continuous_snd.sub continuous_const)) continuous_const
    have hmem : (u₀, r₀) ∈ {q : ℝ × ℝ | |q.2 - r₀| < ρ - ρ'} := by
      show |r₀ - r₀| < ρ - ρ'
      rw [sub_self, abs_zero]
      linarith
    filter_upwards [hopen.mem_nhds hmem] with q hq
    refine windowFamily_of_forall_le' hKper hWK q.1 fun m => ?_
    have h2 := forall_le_abs_sub_of_le_round h m
    have h3 : |r₀ - s₀ - m| ≤ |q.2 - s₀ - m| + |q.2 - r₀| := by
      have e : r₀ - s₀ - m = (q.2 - s₀ - m) - (q.2 - r₀) := by ring
      rw [e]
      exact abs_sub _ _
    have hq' : |q.2 - r₀| < ρ - ρ' := hq
    linarith

/-- **Changing a simple closed curve inside a window.**  Let `K` be a simple closed curve of the
surface `F`, let `ε` be a plane chart and `W u` arcs of the plane, depending smoothly on a time
`u`, such that for `0 ≤ u ≤ 1`: the arc `ε ∘ W u` gives back `K` at the parameters `r` with
`ρ' ≤ |r - s₀| < ρ`; the arc `W u` is immersed and injective on the window `|r - s₀| < ρ`; and
its part with `|r - s₀| < ρ'` misses, in `F`, the part of `K` outside the windows
`|r - s₀ - m| < ρ`.  Then the curves which are `ε ∘ W u` on these windows, up to the period,
and `K` elsewhere form a smooth family of simple closed curves. -/
theorem isCoreFamily_windowFamily {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) {K : ℝ → F}
    (hK : IsCoreSystem I (fun _ : Fin 1 => K)) {s₀ ρ ρ' : ℝ} (hρρ' : ρ' < ρ) (hρ : ρ ≤ 1 / 2)
    {W : ℝ → ℝ → ℝ × ℝ} (hW : ContDiff ℝ ∞ (fun q : ℝ × ℝ => W q.1 q.2))
    (hWK : ∀ u r, ρ' ≤ |r - s₀| → |r - s₀| < ρ → ε (W u r) = K r)
    (hder : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, |r - s₀| < ρ → deriv (W u) r ≠ 0)
    (hinj : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r r', |r - s₀| < ρ → |r' - s₀| < ρ → W u r = W u r' →
      r = r')
    (havoid : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, |r - s₀| < ρ' → ∀ r', (∀ m : ℤ, ρ ≤ |r' - s₀ - m|) →
      ε (W u r) ≠ K r') :
    IsCoreFamily I (fun u (_ : Fin 1) => windowFamily ε K s₀ ρ W u) := by
  obtain ⟨hKsm, hKper, hKimm, hKinj, hKint⟩ := hK
  have hjoint := contMDiff_windowFamily hε (hKsm 0) (hKper 0) hρρ' hρ hW hWK
  refine ⟨fun _ => hjoint, fun u hu => ⟨fun _ => ?_, fun _ r => windowFamily_add_one (hKper 0) u r,
    fun _ r₀ => ?_, fun _ _ r r' hrr' => ⟨Subsingleton.elim _ _, ?_⟩, fun _ r => ?_⟩⟩
  · -- smooth
    have h1 : ContDiff ℝ ∞ (fun r : ℝ => ((u, r) : ℝ × ℝ)) := contDiff_const.prodMk contDiff_id
    exact hjoint.comp h1.contMDiff
  · -- immersed
    by_cases h : |r₀ - s₀ - round (r₀ - s₀)| < ρ
    · set m : ℤ := round (r₀ - s₀)
      set γ : ℝ → ℝ × ℝ := fun r => W u (r - m) with hγdef
      have hγ : ContDiff ℝ ∞ γ :=
        hW.comp (contDiff_const.prodMk (contDiff_id.sub contDiff_const))
      have hev : windowFamily ε K s₀ ρ W u =ᶠ[𝓝 r₀] fun r => ε (γ r) := by
        have hopen : IsOpen {r : ℝ | |r - s₀ - m| < ρ} :=
          isOpen_lt (continuous_abs.comp ((continuous_id.sub continuous_const).sub
            continuous_const)) continuous_const
        filter_upwards [hopen.mem_nhds (show r₀ ∈ {r : ℝ | |r - s₀ - m| < ρ} from h)] with r hr
        exact windowFamily_of_abs_lt hρ u hr
      have h1 : mfderiv 𝓘(ℝ, ℝ) I (windowFamily ε K s₀ ρ W u) r₀ =
          mfderiv 𝓘(ℝ, ℝ) I (fun r => ε (γ r)) r₀ := hev.mfderiv_eq
      have h2 : mfderiv 𝓘(ℝ, ℝ) I (fun r => ε (γ r)) r₀ =
          (mfderiv 𝓘(ℝ, ℝ × ℝ) I ε (γ r₀)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ r₀) :=
        mfderiv_comp r₀ (hε.2.mdifferentiable (by simp) (γ r₀))
          (hγ.differentiable (by simp) r₀).mdifferentiableAt
      have h3 : Function.Injective (mfderiv 𝓘(ℝ, ℝ × ℝ) I ε (γ r₀)) := by
        rw [← (hε.2 (γ r₀)).mfderivToContinuousLinearEquiv_coe (by simp)]
        exact ContinuousLinearEquiv.injective _
      have h4 : Function.Injective (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ × ℝ) γ r₀) := by
        rw [mfderiv_eq_fderiv]
        refine (injective_iff_map_eq_zero (fderiv ℝ γ r₀)).2 fun t ht => ?_
        rw [fderiv_eq_smul_deriv] at ht
        have h5 : deriv γ r₀ ≠ 0 := by
          rw [hγdef, deriv_comp_sub_const]
          exact hder u hu _ (by rw [show r₀ - (m : ℝ) - s₀ = r₀ - s₀ - m by ring]; exact h)
        exact (smul_eq_zero.1 ht).resolve_right h5
      rw [h1, h2]
      exact h3.comp h4
    · rw [not_lt] at h
      have hev : windowFamily ε K s₀ ρ W u =ᶠ[𝓝 r₀] K := by
        have hopen : IsOpen {r : ℝ | |r - r₀| < ρ - ρ'} :=
          isOpen_lt (continuous_abs.comp (continuous_id.sub continuous_const)) continuous_const
        have hmem : r₀ ∈ {r : ℝ | |r - r₀| < ρ - ρ'} := by
          show |r₀ - r₀| < ρ - ρ'
          rw [sub_self, abs_zero]
          linarith
        filter_upwards [hopen.mem_nhds hmem] with r hr
        refine windowFamily_of_forall_le' (hKper 0) hWK u fun m => ?_
        have h2 := forall_le_abs_sub_of_le_round h m
        have h3 : |r₀ - s₀ - m| ≤ |r - s₀ - m| + |r - r₀| := by
          have e : r₀ - s₀ - m = (r - s₀ - m) - (r - r₀) := by ring
          rw [e]
          exact abs_sub _ _
        have hr' : |r - r₀| < ρ - ρ' := hr
        linarith
      rw [hev.mfderiv_eq]
      exact hKimm 0 r₀
  · -- injective up to the period
    have key : ∀ r r' : ℝ, |r - s₀ - round (r - s₀)| < ρ → ρ ≤ |r' - s₀ - round (r' - s₀)| →
        ε (W u (r - round (r - s₀))) = K r' → ∃ k : ℤ, r' = r + k := by
      intro r r' h h' he
      set m : ℤ := round (r - s₀)
      have hm : |r - (m : ℝ) - s₀| < ρ := by
        rw [show r - (m : ℝ) - s₀ = r - s₀ - m by ring]
        exact h
      by_cases h1 : |r - (m : ℝ) - s₀| < ρ'
      · exact absurd he (havoid u hu _ h1 r' (forall_le_abs_sub_of_le_round h'))
      · rw [not_lt] at h1
        rw [hWK u _ h1 hm] at he
        obtain ⟨-, k, hk⟩ := hKinj 0 0 _ _ he
        exact ⟨k - m, by push_cast; linarith⟩
    replace hrr' : windowFamily ε K s₀ ρ W u r = windowFamily ε K s₀ ρ W u r' := hrr'
    by_cases h : |r - s₀ - round (r - s₀)| < ρ <;>
      by_cases h' : |r' - s₀ - round (r' - s₀)| < ρ
    · rw [windowFamily_of_abs_lt hρ u h, windowFamily_of_abs_lt hρ u h'] at hrr'
      have h1 := hinj u hu _ _
        (by rw [show r - (round (r - s₀) : ℝ) - s₀ = r - s₀ - round (r - s₀) by ring]; exact h)
        (by rw [show r' - (round (r' - s₀) : ℝ) - s₀ = r' - s₀ - round (r' - s₀) by ring]
            exact h')
        (hε.1 hrr')
      exact ⟨round (r' - s₀) - round (r - s₀), by push_cast; linarith⟩
    · rw [not_lt] at h'
      rw [windowFamily_of_abs_lt hρ u h,
        windowFamily_of_forall_le u (forall_le_abs_sub_of_le_round h')] at hrr'
      exact key r r' h h' hrr'
    · rw [not_lt] at h
      rw [windowFamily_of_forall_le u (forall_le_abs_sub_of_le_round h),
        windowFamily_of_abs_lt hρ u h'] at hrr'
      obtain ⟨k, hk⟩ := key r' r h' h hrr'.symm
      exact ⟨-k, by push_cast; linarith⟩
    · rw [not_lt] at h h'
      rw [windowFamily_of_forall_le u (forall_le_abs_sub_of_le_round h),
        windowFamily_of_forall_le u (forall_le_abs_sub_of_le_round h')] at hrr'
      exact (hKinj 0 0 _ _ hrr').2
  · -- interior points
    show I.IsInteriorPoint (windowFamily ε K s₀ ρ W u r)
    unfold windowFamily
    split_ifs
    · exact hε.isInteriorPoint _
    · exact hKint 0 r

/-! ### The spans along a family of simple closed curves of the surface -/

/-- A smooth family of systems of disjoint simple closed curves of the surface, read at the
height `0` of the thickened surface, is a smooth family of core systems. -/
theorem IsCoreFamily.prodMk_zero {n : ℕ} {C : ℝ → Fin n → ℝ → F} (hC : IsCoreFamily I C) :
    IsCoreFamily (I.prod 𝓘(ℝ, ℝ)) (fun u i r => (C u i r, (0 : ℝ))) :=
  ⟨fun i => (hC.1 i).prodMk contMDiff_const, fun u hu =>
    IsCoreSystem.prodMk (hC.2 u hu) (h := fun _ _ => 0) (fun _ => contDiff_const) fun _ _ => rfl⟩

/-- Along a smooth family of simple closed curves of the surface, the span of the classes of
the framed links whose core is the curve at the height `0` is the same at the two ends. -/
theorem coreSpan_eq_of_isCoreFamily_prodMk_zero [T2Space F] [IsManifold I ∞ F]
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {n : ℕ} {C : ℝ → Fin n → ℝ → F} (hC : IsCoreFamily I C) :
    coreSpan o R A (fun i r => (C 0 i r, (0 : ℝ))) =
      coreSpan o R A (fun i r => (C 1 i r, (0 : ℝ))) :=
  coreSpan_eq_of_isCoreFamily o R A hC.prodMk_zero

/-! ### Arcs of the plane which rise or fall -/

/-- The derivative of the second coordinate of a curve of the plane. -/
theorem deriv_snd_comp {f : ℝ → ℝ × ℝ} {x : ℝ} (hf : DifferentiableAt ℝ f x) :
    deriv (fun r => (f r).2) x = (deriv f x).2 :=
  ((hasFDerivAt_snd (𝕜 := ℝ) (E := ℝ) (F := ℝ) (p := f x)).comp_hasDerivAt x hf.hasDerivAt).deriv

/-- A smooth arc of the plane whose second coordinate has a derivative of constant sign on an
open interval takes every value of the second coordinate at most once there. -/
theorem eq_of_snd_eq_of_deriv_snd {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {s₀ ρ sg : ℝ}
    (hmono : ∀ r, |r - s₀| < ρ → 0 < sg * deriv (fun r => (γ r).2) r) {r r' : ℝ}
    (hr : |r - s₀| < ρ) (hr' : |r' - s₀| < ρ) (h : (γ r).2 = (γ r').2) : r = r' := by
  have hy : ContDiff ℝ ∞ (fun r => sg * (γ r).2) := contDiff_const.mul (contDiff_snd.comp hγ)
  have hyd : ∀ x, deriv (fun r => sg * (γ r).2) x = sg * deriv (fun r => (γ r).2) x := fun x =>
    deriv_const_mul sg ((contDiff_snd.comp hγ).differentiable (by simp) x)
  have hmem : ∀ {x : ℝ}, |x - s₀| < ρ ↔ x ∈ Ioo (s₀ - ρ) (s₀ + ρ) := fun {x} => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hsm : StrictMonoOn (fun r => sg * (γ r).2) (Ioo (s₀ - ρ) (s₀ + ρ)) :=
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hy.continuous.continuousOn fun x hx => by
      rw [interior_Ioo] at hx
      rw [hyd]
      exact hmono x (hmem.2 hx)
  exact hsm.injOn (hmem.1 hr) (hmem.1 hr') (by show sg * (γ r).2 = sg * (γ r').2; rw [h])

/-- A smooth arc of the plane whose second coordinate has nonvanishing derivative at a parameter
has nonvanishing velocity there. -/
theorem deriv_ne_zero_of_deriv_snd {γ : ℝ → ℝ × ℝ} (hγ : ContDiff ℝ ∞ γ) {r sg : ℝ}
    (h : 0 < sg * deriv (fun r => (γ r).2) r) : deriv γ r ≠ 0 := by
  intro h0
  rw [deriv_snd_comp (hγ.differentiable (by simp) r), h0] at h
  simp at h

/-! ### One step: a change inside a window which keeps the crossings with a cut locus -/

/-- **A change inside one window.**  Let `K` be a simple closed curve of the surface `F`, `ε` a
plane chart, `Γ` a subset of `F` (a cut locus), and `W u` arcs of the plane depending smoothly
on the time `u`, with `ε ∘ W 0 = K` on the window `|r - s₀| < ρ` and `ε ∘ W u = K` at the
parameters with `ρ' ≤ |r - s₀| < ρ`.  Suppose that for `0 ≤ u ≤ 1` the second coordinate of
`W u` vanishes at `s₀` and has a derivative of the sign of `sg` on the window, and that the
points `W u r` with `|r - s₀| < ρ'` lie in a set `Q` of the plane in which `Γ` is the axis
`y = 0` and which the part of `K` outside the windows `|r - s₀ - m| < ρ` misses.  Suppose that
`s₀` is the only parameter of the window at which `K` meets `Γ`.  Then the curve `K'` which is
`ε ∘ W 1` on the windows and `K` elsewhere is a simple closed curve, it spans the same classes
of framed links as `K`, and it meets `Γ` at the same parameters as `K`. -/
theorem exists_window_step [T2Space F] [IsManifold I ∞ F]
    (o : Manifold.Orientation (I.prod 𝓘(ℝ, ℝ)) (F × ℝ)) (R : Type*) [CommRing R] (A : Rˣ)
    {ε : ℝ × ℝ → F} (hε : IsPlaneChart I ε) (Γ : Set F) {K : ℝ → F}
    (hK : IsCoreSystem I (fun _ : Fin 1 => K)) {s₀ ρ ρ' : ℝ} (hρρ' : ρ' < ρ) (hρ : ρ ≤ 1 / 2)
    {W : ℝ → ℝ → ℝ × ℝ} (hW : ContDiff ℝ ∞ (fun q : ℝ × ℝ => W q.1 q.2))
    (hW0 : ∀ r, |r - s₀| < ρ → ε (W 0 r) = K r)
    (hWK : ∀ u r, ρ' ≤ |r - s₀| → |r - s₀| < ρ → ε (W u r) = K r) {sg : ℝ}
    (hmono : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, |r - s₀| < ρ →
      0 < sg * deriv (fun r => (W u r).2) r)
    (hzero : ∀ u ∈ Icc (0 : ℝ) 1, (W u s₀).2 = 0) {Q : Set (ℝ × ℝ)}
    (hQ : ∀ u ∈ Icc (0 : ℝ) 1, ∀ r, |r - s₀| < ρ' → W u r ∈ Q)
    (hQΓ : ∀ q ∈ Q, (ε q ∈ Γ ↔ q.2 = 0))
    (hQK : ∀ q ∈ Q, ∀ r', (∀ m : ℤ, ρ ≤ |r' - s₀ - m|) → ε q ≠ K r')
    (hKΓ : ∀ r, |r - s₀| < ρ' → (K r ∈ Γ ↔ r = s₀)) :
    ∃ K' : ℝ → F, IsCoreSystem I (fun _ : Fin 1 => K') ∧
      coreSpan o R A (fun (_ : Fin 1) r => (K' r, (0 : ℝ))) =
        coreSpan o R A (fun (_ : Fin 1) r => (K r, (0 : ℝ))) ∧
      (∀ r, K' r ∈ Γ ↔ K r ∈ Γ) ∧ (∀ r, |r - s₀| < ρ → K' r = ε (W 1 r)) ∧
      ∀ r, (∀ m : ℤ, ρ' ≤ |r - s₀ - m|) → K' r = K r := by
  have hKper : ∀ r, K (r + 1) = K r := hK.2.1 0
  have hWu : ∀ u, ContDiff ℝ ∞ (W u) := fun u =>
    hW.comp (contDiff_const.prodMk contDiff_id)
  have hfam : IsCoreFamily I (fun u (_ : Fin 1) => windowFamily ε K s₀ ρ W u) :=
    isCoreFamily_windowFamily hε hK hρρ' hρ hW hWK
      (fun u hu r hr => deriv_ne_zero_of_deriv_snd (hWu u) (hmono u hu r hr))
      (fun u hu r r' hr hr' h =>
        eq_of_snd_eq_of_deriv_snd (hWu u) (hmono u hu) hr hr' (congrArg Prod.snd h))
      (fun u hu r hr r' hr' => hQK _ (hQ u hu r hr) r' hr')
  have h0 : windowFamily ε K s₀ ρ W 0 = K := by
    funext r
    by_cases h : |r - s₀ - round (r - s₀)| < ρ
    · rw [windowFamily_of_abs_lt hρ 0 h,
        hW0 _ (by rw [show r - (round (r - s₀) : ℝ) - s₀ = r - s₀ - round (r - s₀) by ring]
                  exact h)]
      have h2 := apply_add_int_of_periodic_curve hKper (-round (r - s₀)) r
      rw [← h2]
      push_cast
      ring_nf
    · rw [not_lt] at h
      exact windowFamily_of_forall_le 0 (forall_le_abs_sub_of_le_round h)
  have hspan := coreSpan_eq_of_isCoreFamily_prodMk_zero o R A hfam
  have hone : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  refine ⟨windowFamily ε K s₀ ρ W 1, hfam.2 1 hone, ?_, fun r => ?_,
    fun r hr => windowFamily_of_abs_lt_zero hρ 1 hr,
    fun r hr => windowFamily_of_forall_le' hKper hWK 1 hr⟩
  · rw [← hspan]
    show coreSpan o R A (fun (_ : Fin 1) r => (windowFamily ε K s₀ ρ W 0 r, (0 : ℝ))) = _
    rw [h0]
  · by_cases h : ∃ m : ℤ, |r - s₀ - m| < ρ'
    · obtain ⟨m, hm⟩ := h
      have hm' : |r - (m : ℝ) - s₀| < ρ' := by
        rw [show r - (m : ℝ) - s₀ = r - s₀ - m by ring]
        exact hm
      rw [windowFamily_of_abs_lt hρ 1 (hm.trans hρρ'), hQΓ _ (hQ 1 hone _ hm')]
      have hKr : K r = K (r - m) := by
        have h2 := apply_add_int_of_periodic_curve hKper (-m) r
        rw [← h2]
        push_cast
        ring_nf
      rw [hKr, hKΓ _ hm']
      constructor
      · intro h1
        have hs₀ : |s₀ - s₀| < ρ := by
          rw [sub_self, abs_zero]
          exact lt_of_le_of_lt (abs_nonneg _) (hm.trans hρρ')
        exact eq_of_snd_eq_of_deriv_snd (hWu 1) (hmono 1 hone) (hm'.trans hρρ') hs₀
          (h1.trans (hzero 1 hone).symm)
      · intro h1
        rw [h1]
        exact hzero 1 hone
    · rw [not_exists] at h
      rw [windowFamily_of_forall_le' hKper hWK 1 fun m => not_lt.1 (h m)]

end Skein.Fibred
