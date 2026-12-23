/-
Two arcs which are monotone for one linear functional can be given a common parametrisation.
-/
import Canon.Lemmas.Skein.Homotopy.CoreRelation
import Canon.Lemmas.Skein.Homotopy.Splice
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.InverseFunctionTheorem.ContDiff

/-!
# A common parametrisation of two monotone arcs

Let `a` and `b` be smooth real functions which have positive derivative on a window
`|s - m| < ρ` and agree near its two ends, at `ρ' ≤ |s - m|`.  Then `b ∘ θ = a` on the window for
a diffeomorphism `θ` of the line which is the identity where `ρ' ≤ |s - m|`: on the window `θ` is
the inverse of `b` after `a`.

For two arcs `α`, `β` of `ℝ³` which agree near the ends of the window and are both increasing
for one linear functional `ℓ`, this gives a parametrisation `β ∘ θ` of the second arc with
`ℓ (β (θ s)) = ℓ (α s)`, the form in which the monotone arc replacement is proved.

A window of a core system read through the changes of parameter between the identity and such a
`θ` gives a family of core systems, so the monotone arc replacement for two arcs with a common
parametrisation implies the replacement for any two arcs which are increasing for one linear
functional.

## Main results

* `Skein.Homotopy.exists_contDiff_reparam`: the diffeomorphism `θ` for real functions.
* `Skein.Homotopy.exists_contDiff_reparam_arc`: the diffeomorphism `θ` for two arcs and a linear
  functional.
* `Skein.Homotopy.isCoreFamily_splice_reparam`: a window of a core system read through the
  changes of parameter between the identity and `θ`.
* `Skein.Homotopy.rel_of_monotone_arc_of`: the monotone arc replacement without a common
  parametrisation, from the replacement with a common parametrisation, for every core relation.
-/

open Set Filter Topology Function
open scoped Manifold ContDiff

noncomputable section

namespace Skein.Homotopy

/-- **A common parametrisation.**  Let `a`, `b` be smooth real functions with positive derivative
on the window `|s - m| < ρ` which agree where `ρ' ≤ |s - m|`, for some `ρ' < ρ`.  Then there is
a smooth function `θ` with positive derivative which is the identity where `ρ' ≤ |s - m|`, maps
the window onto itself, and satisfies `b (θ s) = a s` on the window. -/
theorem exists_contDiff_reparam {a b : ℝ → ℝ} (ha : ContDiff ℝ ∞ a) (hb : ContDiff ℝ ∞ b)
    {m ρ' ρ : ℝ} (hρ : ρ' < ρ) (hab : ∀ s, ρ' ≤ |s - m| → b s = a s)
    (ha' : ∀ s, |s - m| < ρ → 0 < deriv a s) (hb' : ∀ s, |s - m| < ρ → 0 < deriv b s) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, ρ' ≤ |s - m| → θ s = s) ∧ (∀ s, 0 < deriv θ s) ∧
      (∀ s, |s - m| < ρ → |θ s - m| < ρ) ∧ (∀ u, |u - m| < ρ → ∃ s, |s - m| < ρ ∧ θ s = u) ∧
      ∀ s, |s - m| < ρ → b (θ s) = a s := by
  classical
  have hW : ∀ s : ℝ, |s - m| < ρ ↔ s ∈ Ioo (m - ρ) (m + ρ) := fun s => by
    rw [abs_lt, mem_Ioo]
    constructor <;> rintro ⟨h1, h2⟩ <;> constructor <;> linarith
  have hopenW : IsOpen {s : ℝ | |s - m| < ρ} := isOpen_lt (by fun_prop) continuous_const
  have hmono : ∀ {f : ℝ → ℝ}, ContDiff ℝ ∞ f → (∀ s, |s - m| < ρ → 0 < deriv f s) →
      StrictMonoOn f (Ioo (m - ρ) (m + ρ)) := fun {f} hf hf' =>
    strictMonoOn_of_deriv_pos (convex_Ioo _ _) hf.continuous.continuousOn
      fun x hx => hf' x ((hW x).2 (interior_subset hx))
  have hamono := hmono ha ha'
  have hbmono := hmono hb hb'
  -- inside the inner window the value `a s` is taken by `b`
  have hex : ∀ s, ¬ ρ' ≤ |s - m| → ∃ u, |u - m| < ρ' ∧ b u = a s := by
    intro s hs
    rw [not_le] at hs
    have hρ'pos : 0 < ρ' := lt_of_le_of_lt (abs_nonneg _) hs
    have hlo : ρ' ≤ |m - ρ' - m| := by
      rw [show m - ρ' - m = -ρ' by ring, abs_neg, abs_of_pos hρ'pos]
    have hhi : ρ' ≤ |m + ρ' - m| := by
      rw [show m + ρ' - m = ρ' by ring, abs_of_pos hρ'pos]
    have hsW : s ∈ Ioo (m - ρ) (m + ρ) := (hW s).1 (hs.trans hρ)
    have hloW : m - ρ' ∈ Ioo (m - ρ) (m + ρ) := ⟨by linarith, by linarith⟩
    have hhiW : m + ρ' ∈ Ioo (m - ρ) (m + ρ) := ⟨by linarith, by linarith⟩
    rw [abs_lt] at hs
    have h1 : a (m - ρ') < a s := hamono hloW hsW (by linarith)
    have h2 : a s < a (m + ρ') := hamono hsW hhiW (by linarith)
    have hmem : a s ∈ Ioo (b (m - ρ')) (b (m + ρ')) := by
      rw [hab _ hlo, hab _ hhi]
      exact ⟨h1, h2⟩
    obtain ⟨u, hu, hbu⟩ :=
      intermediate_value_Ioo (by linarith) hb.continuous.continuousOn hmem
    refine ⟨u, ?_, hbu⟩
    rw [abs_lt]
    constructor <;> linarith [hu.1, hu.2]
  let θ : ℝ → ℝ := fun s => if h : ρ' ≤ |s - m| then s else Classical.choose (hex s h)
  have hθout : ∀ s, ρ' ≤ |s - m| → θ s = s := fun s hs => dif_pos hs
  have hθin : ∀ s, |s - m| < ρ → |θ s - m| < ρ ∧ b (θ s) = a s := by
    intro s hs
    by_cases h : ρ' ≤ |s - m|
    · rw [hθout s h]
      exact ⟨hs, hab s h⟩
    · have hspec := Classical.choose_spec (hex s h)
      have hθs : θ s = Classical.choose (hex s h) := dif_neg h
      rw [hθs]
      exact ⟨hspec.1.trans hρ, hspec.2⟩
  have hθuniq : ∀ s u, |s - m| < ρ → |u - m| < ρ → b u = a s → θ s = u := by
    intro s u hs hu hbu
    obtain ⟨h1, h2⟩ := hθin s hs
    exact hbmono.injOn ((hW _).1 h1) ((hW _).1 hu) (h2.trans hbu.symm)
  have hθfar : ∀ s₀, ρ' < |s₀ - m| → θ =ᶠ[𝓝 s₀] id := by
    intro s₀ hs₀
    have hopen : IsOpen {s : ℝ | ρ' < |s - m|} := isOpen_lt continuous_const (by fun_prop)
    filter_upwards [hopen.mem_nhds hs₀] with s hs
    exact hθout s (le_of_lt hs)
  -- smoothness
  have hθsmooth : ContDiff ℝ ∞ θ := by
    rw [contDiff_iff_contDiffAt]
    intro s₀
    by_cases hs₀ : |s₀ - m| < ρ
    · obtain ⟨hu₀, hbu₀⟩ := hθin s₀ hs₀
      have hd : HasDerivAt b (deriv b (θ s₀)) (θ s₀) :=
        (hb.differentiable (by simp)).differentiableAt.hasDerivAt
      have hne : deriv b (θ s₀) ≠ 0 := (hb' _ hu₀).ne'
      have hf' := hd.hasFDerivAt_equiv hne
      have hbu : ContDiffAt ℝ ∞ b (θ s₀) := hb.contDiffAt
      have hn : (∞ : WithTop ℕ∞) ≠ 0 := by simp
      let Φ := hbu.toOpenPartialHomeomorph b hf' hn
      have hΦsrc : θ s₀ ∈ Φ.source := hbu.mem_toOpenPartialHomeomorph_source hf' hn
      have hΦtgt : a s₀ ∈ Φ.target := by
        rw [← hbu₀]
        exact hbu.image_mem_toOpenPartialHomeomorph_target hf' hn
      have hg : ContDiffAt ℝ ∞ Φ.symm (a s₀) := by
        rw [← hbu₀]
        exact hbu.to_localInverse hf' hn
      have hgu₀ : Φ.symm (a s₀) = θ s₀ := by
        rw [← hbu₀]
        exact Φ.left_inv hΦsrc
      have hacont : ContinuousAt a s₀ := ha.continuous.continuousAt
      have h1 : ∀ᶠ s in 𝓝 s₀, a s ∈ Φ.target :=
        hacont.preimage_mem_nhds (Φ.open_target.mem_nhds hΦtgt)
      have hcomp : ContinuousAt (fun s => Φ.symm (a s)) s₀ :=
        ContinuousAt.comp (g := Φ.symm) hg.continuousAt hacont
      have h2 : ∀ᶠ s in 𝓝 s₀, |Φ.symm (a s) - m| < ρ :=
        hcomp.preimage_mem_nhds (hopenW.mem_nhds (by
          show |Φ.symm (a s₀) - m| < ρ
          rw [hgu₀]
          exact hu₀))
      have h3 : ∀ᶠ s in 𝓝 s₀, |s - m| < ρ := hopenW.mem_nhds hs₀
      have hev : θ =ᶠ[𝓝 s₀] fun s => Φ.symm (a s) := by
        filter_upwards [h1, h2, h3] with s hs1 hs2 hs3
        exact hθuniq s _ hs3 hs2 (Φ.right_inv hs1)
      have hsm : ContDiffAt ℝ ∞ (fun s => Φ.symm (a s)) s₀ :=
        ContDiffAt.comp s₀ hg ha.contDiffAt
      exact hsm.congr_of_eventuallyEq hev
    · exact contDiffAt_id.congr_of_eventuallyEq (hθfar s₀ (hρ.trans_le (not_lt.1 hs₀)))
  have hθdiff : Differentiable ℝ θ := hθsmooth.differentiable (by simp)
  -- the derivative
  have hθderiv : ∀ s, 0 < deriv θ s := by
    intro s
    by_cases hs : |s - m| < ρ
    · have hev : (fun t => b (θ t)) =ᶠ[𝓝 s] a := by
        filter_upwards [hopenW.mem_nhds hs] with t ht
        exact (hθin t ht).2
      have hchain : deriv (fun t => b (θ t)) s = deriv b (θ s) * deriv θ s :=
        deriv_comp s (hb.differentiable (by simp)).differentiableAt hθdiff.differentiableAt
      have h1 : 0 < deriv b (θ s) * deriv θ s := by
        rw [← hchain, hev.deriv_eq]
        exact ha' s hs
      exact (pos_iff_pos_of_mul_pos h1).1 (hb' _ (hθin s hs).1)
    · rw [(hθfar s (hρ.trans_le (not_lt.1 hs))).deriv_eq, deriv_id]
      exact one_pos
  refine ⟨θ, hθsmooth, hθout, hθderiv, fun s hs => (hθin s hs).1, fun u hu => ?_,
    fun s hs => (hθin s hs).2⟩
  -- the window is covered
  by_cases h : ρ' ≤ |u - m|
  · exact ⟨u, hu, hθout u h⟩
  · rw [not_le] at h
    have hρ'pos : 0 < ρ' := lt_of_le_of_lt (abs_nonneg _) h
    have hlo : θ (m - ρ') = m - ρ' := hθout _ (by
      rw [show m - ρ' - m = -ρ' by ring, abs_neg, abs_of_pos hρ'pos])
    have hhi : θ (m + ρ') = m + ρ' := hθout _ (by
      rw [show m + ρ' - m = ρ' by ring, abs_of_pos hρ'pos])
    rw [abs_lt] at h
    have hmem : u ∈ Ioo (θ (m - ρ')) (θ (m + ρ')) := by
      rw [hlo, hhi]
      constructor <;> linarith
    obtain ⟨s, hs, hθs⟩ :=
      intermediate_value_Ioo (by linarith) hθsmooth.continuous.continuousOn hmem
    refine ⟨s, ?_, hθs⟩
    rw [abs_lt]
    constructor <;> linarith [hs.1, hs.2]

/-- The derivative of a linear functional along a differentiable curve. -/
theorem deriv_clm_comp {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F] (ℓ : F →L[ℝ] ℝ)
    {α : ℝ → F} (hα : Differentiable ℝ α) (s : ℝ) :
    deriv (fun s => ℓ (α s)) s = ℓ (deriv α s) :=
  (ℓ.hasFDerivAt.comp_hasDerivAt s (hα s).hasDerivAt).deriv

/-- **A common parametrisation of two monotone arcs.**  Let `α`, `β` be smooth arcs of a normed
space which agree where `ρ' ≤ |s - m|`, for some `ρ' < ρ`, and `ℓ` a continuous linear
functional which is increasing along both arcs on the window `|s - m| < ρ`.  Then there is a
smooth function `θ` with positive derivative which is the identity where `ρ' ≤ |s - m|`, maps
the window onto itself, and satisfies `ℓ (β (θ s)) = ℓ (α s)` for all `s`. -/
theorem exists_contDiff_reparam_arc {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {α β : ℝ → F} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β) (ℓ : F →L[ℝ] ℝ) {m ρ' ρ : ℝ}
    (hρ : ρ' < ρ) (hends : ∀ s, ρ' ≤ |s - m| → β s = α s)
    (hmonoα : ∀ s, |s - m| < ρ → 0 < ℓ (deriv α s))
    (hmonoβ : ∀ s, |s - m| < ρ → 0 < ℓ (deriv β s)) :
    ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ s, ρ' ≤ |s - m| → θ s = s) ∧ (∀ s, 0 < deriv θ s) ∧
      (∀ s, |s - m| < ρ → |θ s - m| < ρ) ∧ (∀ u, |u - m| < ρ → ∃ s, |s - m| < ρ ∧ θ s = u) ∧
      ∀ s, ℓ (β (θ s)) = ℓ (α s) := by
  obtain ⟨θ, h1, h2, h3, h4, h5, h6⟩ := exists_contDiff_reparam (a := fun s => ℓ (α s))
    (b := fun s => ℓ (β s)) (ℓ.contDiff.comp hα) (ℓ.contDiff.comp hβ) hρ
    (fun s hs => by rw [hends s hs])
    (fun s hs => by rw [deriv_clm_comp ℓ (hα.differentiable (by simp))]; exact hmonoα s hs)
    (fun s hs => by rw [deriv_clm_comp ℓ (hβ.differentiable (by simp))]; exact hmonoβ s hs)
  refine ⟨θ, h1, h2, h3, h4, h5, fun s => ?_⟩
  by_cases hs : |s - m| < ρ
  · exact h6 s hs
  · have hs' : ρ' ≤ |s - m| := hρ.le.trans (not_lt.1 hs)
    rw [h2 s hs', hends s hs']

open Skein.Fibred

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A curve read through a change of parameter with nonzero derivative has injective differential
where the curve has. -/
theorem injective_mfderiv_comp_of_deriv_ne_zero {γ : ℝ → M} {θ : ℝ → ℝ} {s : ℝ}
    (hθ : DifferentiableAt ℝ θ s) (hθ' : deriv θ s ≠ 0)
    (hγ : MDifferentiableAt 𝓘(ℝ, ℝ) I γ (θ s))
    (h : Injective (mfderiv 𝓘(ℝ, ℝ) I γ (θ s))) :
    Injective (mfderiv 𝓘(ℝ, ℝ) I (fun t => γ (θ t)) s) := by
  have h2 : mfderiv 𝓘(ℝ, ℝ) I (γ ∘ θ) s =
      (mfderiv 𝓘(ℝ, ℝ) I γ (θ s)).comp (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s) :=
    mfderiv_comp s hγ hθ.mdifferentiableAt
  have e1 : ∀ v : ℝ, fderiv ℝ θ s v = v * deriv θ s := fun v => fderiv_eq_smul_deriv v
  have e2 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s : ℝ →L[ℝ] ℝ) = fderiv ℝ θ s := mfderiv_eq_fderiv
  have key : ∀ v : ℝ, (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s : ℝ →L[ℝ] ℝ) v = v * deriv θ s :=
    fun v => (congrFun (congrArg DFunLike.coe e2) v).trans (e1 v)
  intro v w hvw
  have h4 : (fun t => γ (θ t)) = γ ∘ θ := rfl
  rw [h4, h2] at hvw
  have h5 : (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s : ℝ →L[ℝ] ℝ) v =
      (mfderiv 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) θ s : ℝ →L[ℝ] ℝ) w := h hvw
  have h7 : @Eq ℝ v w := mul_right_cancel₀ hθ' ((key v).symm.trans (h5.trans (key w)))
  exact h7

/-- **A window of a core system read through changes of parameter.**  Let `c` be a core system
and `θ` a smooth function with positive derivative which is the identity where `ρ' ≤ |s - m|`
and maps the window `|s - m| < ρ` into itself, where `ρ' < ρ < 1/2`.  Then reading the window of
the `i`-th curve through `(1 - u) s + u θ s` gives a family of core systems. -/
theorem isCoreFamily_splice_reparam {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    (i : Fin n) {m ρ' ρ : ℝ} (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθout : ∀ s, ρ' ≤ |s - m| → θ s = s) (hθd : ∀ s, 0 < deriv θ s)
    (hθW : ∀ s, |s - m| < ρ → |θ s - m| < ρ) :
    IsCoreFamily I fun u => splice c i m ρ fun s => c i ((1 - u) * s + u * θ s) := by
  have hθdiff : Differentiable ℝ θ := hθ.differentiable (by simp)
  set T : ℝ → ℝ → ℝ := fun u s => (1 - u) * s + u * θ s with hT
  have hTd : ∀ u s, HasDerivAt (T u) ((1 - u) + u * deriv θ s) s := fun u s =>
    (((hasDerivAt_id s).const_mul (1 - u)).add ((hθdiff s).hasDerivAt.const_mul u)).congr_deriv
      (by ring)
  have hTpos : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, 0 < (1 - u) + u * deriv θ s := by
    intro u hu s
    rcases hu.2.lt_or_eq with h | h
    · nlinarith [mul_nonneg hu.1 (hθd s).le]
    · rw [h]
      simpa using hθd s
  have hTW : ∀ u ∈ Icc (0 : ℝ) 1, ∀ s, |s - m| < ρ → |T u s - m| < ρ := by
    intro u hu s hs
    have h := (convex_ball m ρ) (x := s) (y := θ s) (by rwa [Metric.mem_ball, Real.dist_eq])
      (by rw [Metric.mem_ball, Real.dist_eq]; exact hθW s hs) (a := 1 - u) (b := u)
      (by linarith [hu.2]) hu.1 (by ring)
    rwa [Metric.mem_ball, Real.dist_eq, smul_eq_mul, smul_eq_mul] at h
  have hTc : ContDiff ℝ ∞ fun q : ℝ × ℝ => T q.1 q.2 :=
    ((contDiff_const.sub contDiff_fst).mul contDiff_snd).add
      (contDiff_fst.mul (hθ.comp contDiff_snd))
  refine isCoreFamily_splice hc i hρ hρ2 (γ := fun u s => c i (T u s))
    ((hc.1 i).comp hTc.contMDiff).contMDiffOn (fun u s hs _ => ?_) (fun u hu s _ => ?_)
    (fun u hu s hs s' hs' h => ?_) (fun u _ s _ => hc.2.2.2.2 i (T u s))
    fun u hu s hs j s' h => ?_
  · simp only [hT, hθout s hs]
    ring_nf
  · exact injective_mfderiv_comp_of_deriv_ne_zero (hTd u s).differentiableAt
      ((hTd u s).deriv.symm ▸ (hTpos u hu s).ne') (((hc.1 i) (T u s)).mdifferentiableAt (by simp))
      (hc.2.2.1 i (T u s))
  · -- injectivity on the window
    rw [Metric.mem_ball, Real.dist_eq] at hs hs'
    obtain ⟨-, k, hk⟩ := hc.2.2.2.1 i i (T u s) (T u s') h
    have h1 := abs_lt.1 (hTW u hu s hs)
    have h2 := abs_lt.1 (hTW u hu s' hs')
    have hk0 : k = 0 := by
      have h3 : |(k : ℝ)| < 1 := by
        rw [abs_lt]
        constructor <;> linarith [h1.1, h1.2, h2.1, h2.2]
      have h4 : |k| < 1 := by exact_mod_cast h3
      exact Int.abs_lt_one_iff.1 h4
    rw [hk0, Int.cast_zero, add_zero] at hk
    have hmono : StrictMono (T u) := strictMono_of_deriv_pos fun x => by
      rw [(hTd u x).deriv]
      exact hTpos u hu x
    exact hmono.injective hk.symm
  · -- the new arc meets the curves only on the window
    obtain ⟨hij, k, hk⟩ := hc.2.2.2.1 i j (T u s) s' h
    refine ⟨hij.symm, -k, ?_⟩
    rw [hk]
    push_cast
    rw [show T u s + k + -(k : ℝ) - m = T u s - m by ring]
    exact hTW u hu s hs

variable [IsManifold I ∞ M]

/-- **Monotone arc replacement without a common parametrisation, from the parametrised form.**
Suppose that the monotone arc replacement holds for two arcs with the same parametrisation by a
linear functional (`hMARC`).  Let `c` and `c'` be core systems of an oriented three-manifold
which agree outside a window `|s - m| < ρ` of the `i₀`-th curve, where `ρ < 1/2`.  Suppose that
on the window the two curves are the images of arcs `α` and `β` of `ℝ³` under a smooth injective
orientation-preserving map `ψ`, that `β = α` near the ends of the window (`ρ' ≤ |s - m|`), and
that a linear functional `ℓ` is increasing along both arcs on the window.  Then `c` and `c'` are
related by the core relation `r`. -/
theorem rel_of_monotone_arc_of {o : Manifold.Orientation I M} (r : CoreRelation o) {n : ℕ}
    (hMARC : ∀ {c c' : Fin n → ℝ → M}, IsCoreSystem I c → IsCoreSystem I c' →
      ∀ {ψ : EuclideanSpace ℝ (Fin 3) → M}, ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ →
      Injective ψ → (Manifold.Orientation.euclidean 3).Preserves o ψ →
      ∀ (i₀ : Fin n) {m ρ ρ' : ℝ}, 0 < ρ' → ρ' < ρ → ρ < 1 / 2 →
      ∀ {α β : ℝ → EuclideanSpace ℝ (Fin 3)}, ContDiff ℝ ∞ α → ContDiff ℝ ∞ β →
      (∀ s, |s - m| < ρ → c i₀ s = ψ (α s)) → (∀ s, |s - m| < ρ → c' i₀ s = ψ (β s)) →
      (∀ s, ρ' ≤ |s - m| → β s = α s) → ∀ ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ,
      (∀ s, ℓ (β s) = ℓ (α s)) → (∀ s, |s - m| < ρ → 0 < deriv (fun s => ℓ (α s)) s) →
      (∀ j s, ¬ (j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) → r.Rel c c')
    {c c' : Fin n → ℝ → M} (hc : IsCoreSystem I c) (hc' : IsCoreSystem I c')
    {ψ : EuclideanSpace ℝ (Fin 3) → M} (hψ : ContMDiff 𝓘(ℝ, EuclideanSpace ℝ (Fin 3)) I ∞ ψ)
    (hψi : Injective ψ) (hψo : (Manifold.Orientation.euclidean 3).Preserves o ψ) (i₀ : Fin n)
    {m ρ ρ' : ℝ} (hρ' : 0 < ρ') (hρ : ρ' < ρ) (hρ2 : ρ < 1 / 2)
    {α β : ℝ → EuclideanSpace ℝ (Fin 3)} (hα : ContDiff ℝ ∞ α) (hβ : ContDiff ℝ ∞ β)
    (hcα : ∀ s, |s - m| < ρ → c i₀ s = ψ (α s)) (hcβ : ∀ s, |s - m| < ρ → c' i₀ s = ψ (β s))
    (hends : ∀ s, ρ' ≤ |s - m| → β s = α s) (ℓ : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ)
    (hmonoα : ∀ s, |s - m| < ρ → 0 < ℓ (deriv α s))
    (hmonoβ : ∀ s, |s - m| < ρ → 0 < ℓ (deriv β s))
    (hout : ∀ j s, ¬ (j = i₀ ∧ ∃ k : ℤ, |s + k - m| < ρ) → c' j s = c j s) :
    r.Rel c c' := by
  obtain ⟨θ, hθ, hθout, hθd, hθW, -, hθℓ⟩ :=
    exists_contDiff_reparam_arc hα hβ ℓ hρ hends hmonoα hmonoβ
  have hfam := isCoreFamily_splice_reparam hc' i₀ hρ hρ2 hθ hθout hθd hθW
  have hc'' : IsCoreSystem I (splice c' i₀ m ρ fun s => c' i₀ (θ s)) := by
    simpa using hfam.2 1 (right_mem_Icc.2 zero_le_one)
  have h1 : r.Rel c' (splice c' i₀ m ρ fun s => c' i₀ (θ s)) := by
    have h := r.of_isCoreFamily hfam
    have h0 : (splice c' i₀ m ρ fun s => c' i₀ ((1 - 0) * s + 0 * θ s)) = c' :=
      splice_eq_self hc'.apply_add_intCast hρ2.le fun s _ => by simp
    rw [h0] at h
    simpa using h
  have h2 : r.Rel c (splice c' i₀ m ρ fun s => c' i₀ (θ s)) := by
    refine hMARC hc hc'' hψ hψi hψo i₀ hρ' hρ hρ2 hα (hβ.comp hθ) hcα (fun s hs => ?_)
      (fun s hs => ?_) ℓ hθℓ (fun s hs => ?_) fun j s h => ?_
    · rw [splice_of_abs_lt hρ2.le hs]
      exact hcβ (θ s) (hθW s hs)
    · rw [comp_apply, hθout s hs]
      exact hends s hs
    · rw [deriv_clm_comp ℓ (hα.differentiable (by simp))]
      exact hmonoα s hs
    · rw [splice_of_not h]
      exact hout j s h
  exact r.trans hc'' h2 (r.symm h1)

end Skein.Homotopy
