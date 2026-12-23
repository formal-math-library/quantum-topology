/-
Replacing a window of a core curve of a core system by another arc.
-/
import Canon.Lemmas.Skein.Fibred.Crossings
import Canon.Lemmas.Skein.Fibred.RoundShift

/-!
# Splicing an arc into a core system

Let `c` be a system of closed curves of period `1` in a manifold `M`.  `Skein.Homotopy.splice`
replaces the arc of the `i`-th curve at the parameters within `ρ` of `m`, and at their translates
by integers, by an arc `γ`; all other points are kept.  If `γ` agrees with the old arc near the two
ends of the window, is an embedded arc and does not meet the rest of the system, the new curves
form a core system again; a smooth family of such arcs gives a smooth family of core systems.

## Main definitions and results

* `Skein.Homotopy.splice`: the system of curves with a window replaced.
* `Skein.Homotopy.splice_of_abs_add_lt`, `Skein.Homotopy.splice_of_not`,
  `Skein.Homotopy.splice_add_one`: the two branches of the definition and its period.
* `Skein.Homotopy.splice_of_forall_le`, `Skein.Homotopy.eventuallyEq_splice`: off the inner part
  of the window the new curves are the old ones.
* `Skein.Homotopy.contMDiff_splice`: the new curves depend smoothly on a parameter and on the
  position, if the new arcs do.
* `Skein.Homotopy.isCoreSystem_splice`, `Skein.Homotopy.isCoreFamily_splice`: the new curves form
  a core system, respectively a smooth family of core systems.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- The system of curves `c` with a window of its `i`-th curve replaced: at the parameters within
`ρ` of `m`, and at their translates by integers, the new `i`-th curve is the arc `γ`, read at the
translate of the parameter which lies within `ρ` of `m`; all other points are kept. -/
def splice {n : ℕ} (c : Fin n → ℝ → M) (i : Fin n) (m ρ : ℝ) (γ : ℝ → M) : Fin n → ℝ → M :=
  fun j s =>
    open Classical in
    if j = i ∧ |s - round (s - m) - m| < ρ then γ (s - round (s - m)) else c j s

/-! ### The two branches of the definition -/

omit [TopologicalSpace M] in
/-- At a translate of the window the new curve is the new arc. -/
theorem splice_of_abs_add_lt {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {m ρ : ℝ}
    (hρ : ρ ≤ 1 / 2) {γ : ℝ → M} {s : ℝ} {k : ℤ} (hk : |s + k - m| < ρ) :
    splice c i m ρ γ i s = γ (s + k) := by
  have harg : s - round (s - m) = s + k := by
    rw [round_sub_eq_neg hρ hk]
    push_cast
    ring
  have hwin : |s - round (s - m) - m| < ρ := by rwa [harg]
  rw [splice, if_pos ⟨rfl, hwin⟩, harg]

omit [TopologicalSpace M] in
/-- In the window the new curve is the new arc. -/
theorem splice_of_abs_lt {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {m ρ : ℝ}
    (hρ : ρ ≤ 1 / 2) {γ : ℝ → M} {s : ℝ} (hs : |s - m| < ρ) :
    splice c i m ρ γ i s = γ s := by
  have h := splice_of_abs_add_lt (c := c) (i := i) (γ := γ) hρ (k := 0) (s := s)
    (by simpa using hs)
  simpa using h

omit [TopologicalSpace M] in
/-- Away from the translates of the window, and on the other curves, nothing is changed. -/
theorem splice_of_not {n : ℕ} {c : Fin n → ℝ → M} {i : Fin n} {m ρ : ℝ} {γ : ℝ → M}
    {j : Fin n} {s : ℝ} (h : ¬ (j = i ∧ ∃ k : ℤ, |s + k - m| < ρ)) :
    splice c i m ρ γ j s = c j s := by
  rw [splice, if_neg]
  rintro ⟨hj, hs⟩
  refine h ⟨hj, -round (s - m), ?_⟩
  have h1 : s + ((-round (s - m) : ℤ) : ℝ) - m = s - round (s - m) - m := by
    push_cast
    ring
  rwa [h1]

omit [TopologicalSpace M] in
/-- The new curves have period `1` if the old ones have. -/
theorem splice_add_one {n : ℕ} {c : Fin n → ℝ → M} (hc : ∀ j s, c j (s + 1) = c j s)
    {i : Fin n} {m ρ : ℝ} {γ : ℝ → M} (j : Fin n) (s : ℝ) :
    splice c i m ρ γ j (s + 1) = splice c i m ρ γ j s := by
  have h1 : s + 1 - m = s - m + 1 := by ring
  have h2 : s + 1 - ((round (s - m) + 1 : ℤ) : ℝ) = s - round (s - m) := by
    push_cast
    ring
  simp only [splice, h1, round_add_one, h2, hc]

omit [TopologicalSpace M] in
/-- Where the new arc is the old one, the new curve is the old one: this holds at every parameter
no translate of which lies within less than `ρ'` of `m`, if the new arc is the old one at the
parameters of the window at distance at least `ρ'` from `m`. -/
theorem splice_of_forall_le {n : ℕ} {c : Fin n → ℝ → M}
    (hper : ∀ j s (k : ℤ), c j (s + k) = c j s) {i : Fin n} {m ρ' ρ : ℝ} (hρ2 : ρ ≤ 1 / 2)
    {γ : ℝ → M} (hγe : ∀ s, ρ' ≤ |s - m| → |s - m| < ρ → γ s = c i s) (j : Fin n) {s : ℝ}
    (hs : j = i → ∀ k : ℤ, ρ' ≤ |s + k - m|) : splice c i m ρ γ j s = c j s := by
  by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - m| < ρ
  · obtain ⟨rfl, k, hk⟩ := hwin
    rw [splice_of_abs_add_lt hρ2 hk, hγe _ (hs rfl k) hk, hper]
  · exact splice_of_not hwin

omit [TopologicalSpace M] in
/-- Splicing in the old arc changes nothing. -/
theorem splice_eq_self {n : ℕ} {c : Fin n → ℝ → M}
    (hper : ∀ j s (k : ℤ), c j (s + k) = c j s) {i : Fin n} {m ρ : ℝ} (hρ2 : ρ ≤ 1 / 2)
    {γ : ℝ → M} (hγ : ∀ s, |s - m| < ρ → γ s = c i s) : splice c i m ρ γ = c := by
  funext j s
  exact splice_of_forall_le hper (ρ' := 0) hρ2 (fun t _ ht => hγ t ht) j fun _ k => abs_nonneg _

omit [TopologicalSpace M] in
/-- Near every parameter no translate of which lies within `ρ'` of `m` the new curve is the old
one, if the new arc is the old one at the parameters of the window at distance at least `ρ'`
from `m`. -/
theorem eventuallyEq_splice {n : ℕ} {c : Fin n → ℝ → M}
    (hper : ∀ j s (k : ℤ), c j (s + k) = c j s) {i : Fin n} {m ρ' ρ : ℝ} (hρ : ρ' < ρ)
    (hρ2 : ρ < 1 / 2) {γ : ℝ → M} (hγe : ∀ s, ρ' ≤ |s - m| → |s - m| < ρ → γ s = c i s)
    (j : Fin n) {s : ℝ} (hs : j = i → ∀ k : ℤ, ρ' < |s + k - m|) :
    splice c i m ρ γ j =ᶠ[𝓝 s] c j := by
  by_cases hj : j = i
  · subst hj
    by_cases hwin : ∃ k : ℤ, |s + k - m| < ρ
    · -- an outer parameter of the window: so are the parameters nearby
      obtain ⟨k, hk⟩ := hwin
      have h1 : IsOpen {t : ℝ | ρ' < |t + k - m|} := isOpen_lt continuous_const (by fun_prop)
      have h2 : IsOpen {t : ℝ | |t + k - m| < ρ} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [(h1.inter h2).mem_nhds ⟨hs rfl k, hk⟩] with t ht
      refine splice_of_forall_le hper hρ2.le hγe j fun _ k' => ?_
      by_cases hkk : k' = k
      · rw [hkk]
        exact ht.1.le
      · have h1 : (1 : ℝ) ≤ |(k' : ℝ) - k| := by
          have h2 : (1 : ℤ) ≤ |k' - k| := Int.one_le_abs (sub_ne_zero.2 hkk)
          exact_mod_cast h2
        have h3 : (k' : ℝ) - k = (t + k' - m) - (t + k - m) := by ring
        rw [h3] at h1
        have h4 := abs_sub (t + k' - m) (t + k - m)
        have h5 : |t + k - m| < ρ := ht.2
        linarith
    · -- a parameter off the window: the parameters nearby are off the inner window
      have hfar : ∀ k : ℤ, ρ ≤ |s + k - m| := fun k => not_lt.1 fun hk => hwin ⟨k, hk⟩
      have hopen : IsOpen {t : ℝ | |t - s| < ρ - ρ'} := isOpen_lt (by fun_prop) continuous_const
      filter_upwards [hopen.mem_nhds (by simpa using sub_pos.2 hρ)] with t ht
      refine splice_of_forall_le hper hρ2.le hγe j fun _ k => ?_
      have h1 : s + k - m = (t + k - m) - (t - s) := by ring
      have h2 := hfar k
      rw [h1] at h2
      have h3 := abs_sub (t + k - m) (t - s)
      have h4 : |t - s| < ρ - ρ' := ht
      linarith
  · exact Eventually.of_forall fun t => splice_of_not fun h => hj h.1

/-! ### Smoothness -/

/-- **The curves with a window replaced depend smoothly on a parameter and on the position**, if
the new arcs do on the window and are the old arc near its two ends. -/
theorem contMDiff_splice {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n)
    {m ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2) {γ : ℝ → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry γ) (univ ×ˢ Metric.ball m ρ))
    (hγe : ∀ u s, ρ' ≤ |s - m| → |s - m| < ρ → γ u s = c i s) (j : Fin n) :
    ContMDiff 𝓘(ℝ, ℝ × ℝ) I ∞ fun q : ℝ × ℝ => splice c i m ρ (γ q.1) j q.2 := by
  intro q₀
  by_cases hwin : j = i ∧ ∃ k : ℤ, |q₀.2 + k - m| < ρ
  · -- near a parameter of the window the new curve is the new arc
    obtain ⟨rfl, k, hk⟩ := hwin
    have hopen : IsOpen {q : ℝ × ℝ | |q.2 + k - m| < ρ} :=
      isOpen_lt (by fun_prop) continuous_const
    have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2 + k - m| < ρ := hopen.mem_nhds hk
    have hmap : ContMDiff 𝓘(ℝ, ℝ × ℝ) 𝓘(ℝ, ℝ × ℝ) ∞
        fun q : ℝ × ℝ => (q.1, q.2 + (k : ℝ)) :=
      (contDiff_fst.prodMk (contDiff_snd.add contDiff_const)).contMDiff
    have hin : (q₀.1, q₀.2 + (k : ℝ)) ∈ (univ : Set ℝ) ×ˢ Metric.ball m ρ :=
      ⟨mem_univ _, by rwa [Metric.mem_ball, Real.dist_eq]⟩
    have h1 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry γ) (q₀.1, q₀.2 + (k : ℝ)) :=
      hγ.contMDiffAt ((isOpen_univ.prod Metric.isOpen_ball).mem_nhds hin)
    have h2 : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => γ q.1 (q.2 + k)) q₀ :=
      h1.comp q₀ hmap.contMDiffAt
    refine h2.congr_of_eventuallyEq ?_
    filter_upwards [hev] with q hq
    exact splice_of_abs_add_lt hρ2.le hq
  · -- elsewhere the new curve is the old one nearby
    have hcj : ContMDiffAt 𝓘(ℝ, ℝ × ℝ) I ∞ (fun q : ℝ × ℝ => c j q.2) q₀ :=
      ((hc.1 j).comp contDiff_snd.contMDiff) q₀
    refine hcj.congr_of_eventuallyEq ?_
    by_cases hj : j = i
    · subst hj
      have hfar : ∀ k : ℤ, ρ ≤ |q₀.2 + k - m| := fun k =>
        not_lt.1 fun hk => hwin ⟨rfl, k, hk⟩
      have hopen : IsOpen {q : ℝ × ℝ | |q.2 - q₀.2| < ρ - ρ'} :=
        isOpen_lt (by fun_prop) continuous_const
      have hev : ∀ᶠ q : ℝ × ℝ in 𝓝 q₀, |q.2 - q₀.2| < ρ - ρ' :=
        hopen.mem_nhds (by simpa using sub_pos.2 hρ)
      filter_upwards [hev] with q hq
      refine splice_of_forall_le hc.apply_add_intCast hρ2.le (hγe q.1) j fun _ k => ?_
      have h1 : q₀.2 + k - m = (q.2 + k - m) - (q.2 - q₀.2) := by ring
      have h2 := hfar k
      rw [h1] at h2
      have h3 := abs_sub (q.2 + k - m) (q.2 - q₀.2)
      linarith
    · exact Eventually.of_forall fun q => splice_of_not fun h => hj h.1

/-- A curve read at a translate of the parameter has injective differential where the curve
has. -/
theorem injective_mfderiv_comp_add {γ : ℝ → M} {s : ℝ} (a : ℝ)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (s + a))
    (h : Injective (mfderiv 𝓘(ℝ, ℝ) I γ (s + a))) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => γ (t + a)) s) := by
  have h1 : MDifferentiableAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + a) s :=
    (differentiableAt_id.add_const a).mdifferentiableAt
  have h2 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ fun t : ℝ => t + a) s =
      (mfderiv 𝓘(ℝ, ℝ) I γ (s + a)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + a) s) :=
    mfderiv_comp s hγ h1
  have h3 : ∀ v : TangentSpace 𝓘(ℝ, ℝ) s,
      mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (fun t : ℝ => t + a) s v = v := by
    intro v
    rw [mfderiv_eq_fderiv, fderiv_add_const]
    simp
    rfl
  intro v w hvw
  have h4 : (fun t => γ (t + a)) = γ ∘ fun t : ℝ => t + a := rfl
  rw [h4, h2] at hvw
  have h5 := h hvw
  exact (h3 v).symm.trans (h5.trans (h3 w))

/-! ### The core system with a window replaced -/

/-- **The core system with a window replaced.**  Let `c` be a core system and `γ` an arc which is
smooth on the window `|s - m| < ρ`, where `ρ < 1/2`, is the arc of the `i`-th curve of `c` near
the two ends of the window (`ρ' ≤ |s - m|`), has injective differential, is injective, consists
of interior points, and meets the curves of `c` only at parameters of the window.  Then the
curves with the window replaced by `γ` form a core system. -/
theorem isCoreSystem_splice {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n)
    {m ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2) {γ : ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) I ∞ γ (Metric.ball m ρ))
    (hγe : ∀ s, ρ' ≤ |s - m| → |s - m| < ρ → γ s = c i s)
    (hγd : ∀ s, |s - m| < ρ → Injective (mfderiv 𝓘(ℝ, ℝ) I γ s))
    (hγi : InjOn γ (Metric.ball m ρ)) (hγint : ∀ s, |s - m| < ρ → I.IsInteriorPoint (γ s))
    (hoff : ∀ s, |s - m| < ρ → ∀ j s', γ s = c j s' → j = i ∧ ∃ k : ℤ, |s' + k - m| < ρ) :
    IsCoreSystem I (splice c i m ρ γ) := by
  have hball : ∀ {s : ℝ}, |s - m| < ρ → s ∈ Metric.ball m ρ := fun {s} hs => by
    rwa [Metric.mem_ball, Real.dist_eq]
  refine ⟨fun j => ?_, splice_add_one hc.2.1, fun j s => ?_, ?_, fun j s => ?_⟩
  · -- smoothness
    have h := contMDiff_splice hc i hρ hρ2 (γ := fun _ => γ)
      (hγ.comp contDiff_snd.contMDiff.contMDiffOn fun q hq => hq.2) (fun _ => hγe) j
    exact h.comp (contDiff_const (c := (0 : ℝ))|>.prodMk contDiff_id).contMDiff
  · -- the differential
    by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - m| < ρ
    · obtain ⟨rfl, k, hk⟩ := hwin
      have hopen : IsOpen {t : ℝ | |t + k - m| < ρ} := isOpen_lt (by fun_prop) continuous_const
      have hev : splice c j m ρ γ j =ᶠ[𝓝 s] fun t => γ (t + k) := by
        filter_upwards [hopen.mem_nhds hk] with t ht
        exact splice_of_abs_add_lt hρ2.le ht
      rw [hev.mfderiv_eq]
      have hγs : ContMDiffAt 𝓘(ℝ, ℝ) I ∞ γ (s + k) :=
        hγ.contMDiffAt (Metric.isOpen_ball.mem_nhds (hball hk))
      exact injective_mfderiv_comp_add (k : ℝ) (hγs.mdifferentiableAt (by simp)) (hγd _ hk)
    · have hev : splice c i m ρ γ j =ᶠ[𝓝 s] c j :=
        eventuallyEq_splice hc.apply_add_intCast hρ hρ2 hγe j fun hj k =>
          hρ.trans_le (not_lt.1 fun hk => hwin ⟨hj, k, hk⟩)
      rw [hev.mfderiv_eq]
      exact hc.2.2.1 j s
  · -- injectivity
    have hoff' : ∀ j j' s s', ¬ (j' = i ∧ ∃ k : ℤ, |s' + k - m| < ρ) →
        splice c i m ρ γ j s = splice c i m ρ γ j' s' →
        ¬ (j = i ∧ ∃ k : ℤ, |s + k - m| < ρ) ∧ c j s = c j' s' := by
      intro j j' s s' hnot heq
      rw [splice_of_not hnot] at heq
      by_cases hin : j = i ∧ ∃ k : ℤ, |s + k - m| < ρ
      · obtain ⟨rfl, k, hk⟩ := hin
        rw [splice_of_abs_add_lt hρ2.le hk] at heq
        exact absurd (hoff _ hk j' s' heq) hnot
      · rw [splice_of_not hin] at heq
        exact ⟨hin, heq⟩
    intro j j' s s' heq
    by_cases hwin' : j' = i ∧ ∃ k : ℤ, |s' + k - m| < ρ
    · by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - m| < ρ
      · -- both on the window
        obtain ⟨rfl, k, hk⟩ := hwin
        obtain ⟨rfl, k', hk'⟩ := hwin'
        rw [splice_of_abs_add_lt hρ2.le hk, splice_of_abs_add_lt hρ2.le hk'] at heq
        have h2 : s + k = s' + k' := hγi (hball hk) (hball hk') heq
        refine ⟨rfl, k - k', ?_⟩
        push_cast
        linarith
      · obtain ⟨hnot, h⟩ := hoff' j' j s' s hwin heq.symm
        exact absurd hwin' hnot
    · obtain ⟨-, h⟩ := hoff' j j' s s' hwin' heq
      exact hc.2.2.2.1 j j' s s' h
  · -- interior points
    by_cases hwin : j = i ∧ ∃ k : ℤ, |s + k - m| < ρ
    · obtain ⟨rfl, k, hk⟩ := hwin
      rw [splice_of_abs_add_lt hρ2.le hk]
      exact hγint _ hk
    · rw [splice_of_not hwin]
      exact hc.2.2.2.2 j s

/-- **Splicing a smooth family of arcs into a core system.**  Let `c` be a core system and
`γ u`, for real `u`, arcs which depend smoothly on `u` and on the parameter of the window
`|s - m| < ρ`, where `ρ < 1/2`, and are the arc of the `i`-th curve of `c` near the two ends of
the window.  If for `0 ≤ u ≤ 1` the arc `γ u` has injective differential, is injective, consists
of interior points and meets the curves of `c` only at parameters of the window, then the curves
with the window replaced by `γ u` form a smooth family of core systems. -/
theorem isCoreFamily_splice {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c) (i : Fin n)
    {m ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2) {γ : ℝ → ℝ → M}
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ × ℝ) I ∞ (Function.uncurry γ) (univ ×ˢ Metric.ball m ρ))
    (hγe : ∀ u s, ρ' ≤ |s - m| → |s - m| < ρ → γ u s = c i s)
    (hγd : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| < ρ → Injective (mfderiv 𝓘(ℝ, ℝ) I (γ u) s))
    (hγi : ∀ u ∈ Icc (0 : ℝ) 1, InjOn (γ u) (Metric.ball m ρ))
    (hγint : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| < ρ → I.IsInteriorPoint (γ u s))
    (hoff : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| < ρ → ∀ j s', γ u s = c j s' →
      j = i ∧ ∃ k : ℤ, |s' + k - m| < ρ) :
    IsCoreFamily I fun u => splice c i m ρ (γ u) :=
  ⟨contMDiff_splice hc i hρ hρ2 hγ hγe, fun u hu =>
    isCoreSystem_splice hc i hρ hρ2
      (hγ.comp (f := fun s : ℝ => (u, s))
        (contDiff_const.prodMk contDiff_id).contMDiff.contMDiffOn fun _ hs => ⟨mem_univ _, hs⟩)
      (hγe u) (hγd u hu) (hγi u hu) (hγint u hu) (hoff u hu)⟩

end Skein.Homotopy
