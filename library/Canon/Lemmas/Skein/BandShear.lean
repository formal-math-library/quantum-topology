/-
Shearing a band along its length.
-/
import Canon.Lemmas.Skein.CoverBand
import Canon.Lemmas.Skein.GridMoves
import Mathlib.Analysis.Calculus.MeanValue

/-!
# Shearing a band along its length

A band `B : ℝ × ℝ → V` can be reparametrised by a shear `(s, t) ↦ (s + t δ s, t)` of the strip
`ℝ × [-1, 1]`, where `δ` is a smooth function of period `1` whose derivative is bounded by a
constant less than `1`.  The shear maps every line `t = const` of the strip bijectively onto
itself, so the sheared band sweeps out the same set, and it is again a band modulo a subgroup if
`B` is.  The shear turns the cross-sections of the band, which is how a band is made to cross a
coordinate cube perpendicularly.

## Main results

* `Skein.shear_strictMono`, `Skein.shear_surjective`: for `|t| ≤ 1` the map `s ↦ s + t δ s` is
  strictly increasing and onto.
* `Skein.bandSet_comp_shear`: the sheared band sweeps out the same set.
* `Skein.IsBandFamilyMod.comp_shear`: the sheared band is a band modulo the subgroup.
-/

open scoped ContDiff
open Set Filter

noncomputable section

namespace Skein

/-- A differentiable function whose derivative is bounded by `K` changes by at most `K` times
the distance. -/
theorem abs_sub_le_of_abs_deriv_le {δ : ℝ → ℝ} (hδ : Differentiable ℝ δ) {K : ℝ}
    (hlip : ∀ s, |deriv δ s| ≤ K) (s s' : ℝ) : |δ s' - δ s| ≤ K * |s' - s| := by
  have h := Convex.norm_image_sub_le_of_norm_deriv_le (f := δ) (C := K) (s := Set.univ)
    (fun x _ => hδ x) (fun x _ => by simpa [Real.norm_eq_abs] using hlip x) convex_univ
    (Set.mem_univ s) (Set.mem_univ s')
  simpa [Real.norm_eq_abs] using h

/-- For a function `δ` whose derivative is bounded by a constant less than `1`, and `|t| ≤ 1`,
the map `s ↦ s + t δ s` is strictly increasing. -/
theorem shear_strictMono {δ : ℝ → ℝ} (hδ : Differentiable ℝ δ) {K : ℝ} (hK : K < 1)
    (hlip : ∀ s, |deriv δ s| ≤ K) {t : ℝ} (ht : |t| ≤ 1) :
    StrictMono fun s : ℝ => s + t * δ s := by
  intro s s' h
  have hL := abs_sub_le_of_abs_deriv_le hδ hlip s s'
  rw [abs_of_pos (sub_pos.2 h)] at hL
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hlip 0)
  have h1 : |t * (δ s' - δ s)| ≤ K * (s' - s) := by
    rw [abs_mul]
    calc |t| * |δ s' - δ s| ≤ 1 * (K * (s' - s)) :=
          mul_le_mul ht hL (abs_nonneg _) zero_le_one
      _ = K * (s' - s) := one_mul _
  have h2 := (abs_le.1 h1).1
  show s + t * δ s < s' + t * δ s'
  nlinarith [sub_pos.2 h]

/-- For a smooth function `δ` whose derivative is bounded by a constant less than `1`, and
`|t| ≤ 1`, the map `s ↦ s + t δ s` is onto. -/
theorem shear_surjective {δ : ℝ → ℝ} (hδ : Differentiable ℝ δ) {K : ℝ} (hK : K < 1)
    (hlip : ∀ s, |deriv δ s| ≤ K) {t : ℝ} (ht : |t| ≤ 1) :
    Function.Surjective fun s : ℝ => s + t * δ s := by
  have hK0 : 0 ≤ K := (abs_nonneg _).trans (hlip 0)
  have hc : Continuous fun s : ℝ => s + t * δ s :=
    continuous_id.add (continuous_const.mul hδ.continuous)
  have hbound : ∀ s : ℝ, |t * (δ s - δ 0)| ≤ K * |s| := by
    intro s
    have hL := abs_sub_le_of_abs_deriv_le hδ hlip 0 s
    rw [sub_zero] at hL
    rw [abs_mul]
    calc |t| * |δ s - δ 0| ≤ 1 * (K * |s|) := mul_le_mul ht hL (abs_nonneg _) zero_le_one
      _ = K * |s| := one_mul _
  refine hc.surjective ?_ ?_
  · refine tendsto_atTop_mono' atTop ?_
      (tendsto_atTop_add_const_right atTop (t * δ 0)
        (Tendsto.const_mul_atTop (sub_pos.2 hK) tendsto_id))
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with s hs
    have h1 := (abs_le.1 (hbound s)).1
    rw [abs_of_nonneg hs] at h1
    show (1 - K) * id s + t * δ 0 ≤ s + t * δ s
    simp only [id]
    nlinarith
  · refine tendsto_atBot_mono' atBot ?_
      (tendsto_atBot_add_const_right atBot (t * δ 0)
        (Tendsto.const_mul_atBot (sub_pos.2 hK) tendsto_id))
    filter_upwards [eventually_le_atBot (0 : ℝ)] with s hs
    have h1 := (abs_le.1 (hbound s)).2
    rw [abs_of_nonpos hs] at h1
    show s + t * δ s ≤ (1 - K) * id s + t * δ 0
    simp only [id]
    nlinarith

/-- A band and its reparametrisation by the shear `(s, t) ↦ (s + t δ s, t)` sweep out the same
set. -/
theorem bandSet_comp_shear {X : Type*} (B : ℝ × ℝ → X) {δ : ℝ → ℝ} (hδ : Differentiable ℝ δ)
    {K : ℝ} (hK : K < 1) (hlip : ∀ s, |deriv δ s| ≤ K) :
    bandSet ![fun p : ℝ × ℝ => B (p.1 + p.2 * δ p.1, p.2)] = bandSet ![B] := by
  rw [bandSet_single, bandSet_single]
  ext x
  constructor
  · rintro ⟨s, t, ht, rfl⟩
    exact ⟨s + t * δ s, t, ht, rfl⟩
  · rintro ⟨u, t, ht, rfl⟩
    obtain ⟨s, hs⟩ := shear_surjective hδ hK hlip ht u
    refine ⟨s, t, ht, ?_⟩
    show B (s + t * δ s, t) = B (u, t)
    rw [← hs]

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- **Shearing a band.**  Let `B` be a band modulo the subgroup `Γ` and let `δ` be a smooth
function of period `1` whose derivative is bounded by a constant less than `1`.  Then the
reparametrisation of `B` by the shear `(s, t) ↦ (s + t δ s, t)` is a band modulo `Γ`. -/
theorem IsBandFamilyMod.comp_shear {Γ : AddSubgroup V} {B : ℝ × ℝ → V}
    (hB : IsBandFamilyMod Γ ![B]) {δ : ℝ → ℝ} (hδ : ContDiff ℝ ∞ δ)
    (hper : ∀ s, δ (s + 1) = δ s) {K : ℝ} (hK : K < 1) (hlip : ∀ s, |deriv δ s| ≤ K) :
    IsBandFamilyMod Γ ![fun p : ℝ × ℝ => B (p.1 + p.2 * δ p.1, p.2)] := by
  obtain ⟨h1, h2, h3, h4⟩ := hB
  have hδd : Differentiable ℝ δ := hδ.differentiable (by simp)
  have hperk : ∀ (s : ℝ) (k : ℤ), δ (s + k) = δ s := by
    intro s k
    have hnat : ∀ (n : ℕ) (s : ℝ), δ (s + n) = δ s := by
      intro n
      induction n with
      | zero => intro s; simp
      | succ n ih =>
        intro s
        push_cast
        rw [← add_assoc, hper, ih]
    obtain ⟨n, rfl | rfl⟩ := Int.eq_nat_or_neg k
    · exact_mod_cast hnat n s
    · have h := hnat n (s + ((-(n : ℤ) : ℤ) : ℝ))
      have h' : s + ((-(n : ℤ) : ℤ) : ℝ) + n = s := by
        push_cast
        ring
      rw [h'] at h
      exact h.symm
  have hψ : ContDiff ℝ ∞ fun p : ℝ × ℝ => (p.1 + p.2 * δ p.1, p.2) :=
    (contDiff_fst.add (contDiff_snd.mul (hδ.comp contDiff_fst))).prodMk contDiff_snd
  refine ⟨fun i => ?_, fun i s t => ?_, fun i s t ht => ?_, fun i j s t s' t' ht ht' hmem => ?_⟩
  · fin_cases i
    exact (h1 0).comp hψ
  · fin_cases i
    show B (s + 1 + t * δ (s + 1), t) - B (s + t * δ s, t) ∈ Γ
    have h := h2 0 (s + t * δ s) t
    have e : s + 1 + t * δ (s + 1) = s + t * δ s + 1 := by
      rw [hper]
      ring
    rw [e]
    exact h
  · fin_cases i
    have hfst : HasFDerivAt (fun p : ℝ × ℝ => p.1) (ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_fst
    have hsnd : HasFDerivAt (fun p : ℝ × ℝ => p.2) (ContinuousLinearMap.snd ℝ ℝ ℝ) (s, t) :=
      hasFDerivAt_snd
    have hδ1 : HasFDerivAt (fun p : ℝ × ℝ => δ p.1)
        (deriv δ s • ContinuousLinearMap.fst ℝ ℝ ℝ) (s, t) :=
      (hδd s).hasDerivAt.comp_hasFDerivAt (s, t) hfst
    have hd : HasFDerivAt (fun p : ℝ × ℝ => (p.1 + p.2 * δ p.1, p.2))
        ((ContinuousLinearMap.fst ℝ ℝ ℝ + (t • (deriv δ s • ContinuousLinearMap.fst ℝ ℝ ℝ) +
          δ s • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)) (s, t) :=
      (hfst.add (hsnd.mul hδ1)).prodMk hsnd
    have hbd : DifferentiableAt ℝ B (s + t * δ s, t) :=
      ((h1 0).differentiable (by simp)).differentiableAt
    have hc : HasFDerivAt (fun p : ℝ × ℝ => B (p.1 + p.2 * δ p.1, p.2))
        ((fderiv ℝ B (s + t * δ s, t)).comp
          ((ContinuousLinearMap.fst ℝ ℝ ℝ + (t • (deriv δ s • ContinuousLinearMap.fst ℝ ℝ ℝ) +
            δ s • ContinuousLinearMap.snd ℝ ℝ ℝ)).prod (ContinuousLinearMap.snd ℝ ℝ ℝ)))
        (s, t) := hbd.hasFDerivAt.comp (s, t) hd
    show Function.Injective (fderiv ℝ (fun p : ℝ × ℝ => B (p.1 + p.2 * δ p.1, p.2)) (s, t))
    rw [hc.fderiv]
    refine (h3 0 (s + t * δ s) t ht).comp ?_
    intro v v' hv
    have hv1 : v.1 + (t * (deriv δ s * v.1) + δ s * v.2) =
        v'.1 + (t * (deriv δ s * v'.1) + δ s * v'.2) := by
      simpa using congrArg Prod.fst hv
    have hv2 : v.2 = v'.2 := by simpa using congrArg Prod.snd hv
    have hpos : 0 < 1 + t * deriv δ s := by
      have h5 : |t * deriv δ s| ≤ K := by
        rw [abs_mul]
        calc |t| * |deriv δ s| ≤ 1 * K := mul_le_mul ht (hlip s) (abs_nonneg _) zero_le_one
          _ = K := one_mul _
      have := (abs_le.1 h5).1
      linarith
    have h6 : (1 + t * deriv δ s) * (v.1 - v'.1) = 0 := by
      rw [hv2] at hv1
      linear_combination hv1
    have h7 : v.1 - v'.1 = 0 := (mul_eq_zero.1 h6).resolve_left hpos.ne'
    exact Prod.ext (sub_eq_zero.1 h7) hv2
  · fin_cases i
    fin_cases j
    have hmem' : B (s + t * δ s, t) - B (s' + t' * δ s', t') ∈ Γ := hmem
    obtain ⟨-, htt, k, hk⟩ := h4 0 0 (s + t * δ s) t (s' + t' * δ s') t' ht ht' hmem'
    subst htt
    refine ⟨rfl, rfl, k, ?_⟩
    refine (shear_strictMono hδd hK hlip ht).injective ?_
    show s' + t * δ s' = s + k + t * δ (s + k)
    rw [hk, hperk]
    ring

end Skein
