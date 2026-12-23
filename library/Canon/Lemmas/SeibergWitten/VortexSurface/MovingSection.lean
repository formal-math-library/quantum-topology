/-
Sections with zeros along a surface that are given for early and for late times.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionEnd
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionExtension
import Canon.Lemmas.SeibergWitten.VortexSurface.SectionSmoothing
import Mathlib.Geometry.Manifold.SmoothApprox

/-!
# The section of a moving surface

Sections with zeros along a surface that are given for early times extend to all times, and sections
that are given for early and for late times can be joined, up to a factor without zeros. On a closed
set they are a given section, which does not move.

## Main results

* `SeibergWitten.VortexSurface.exists_isMovingSectionAt_extension`: extension to all times.
* `SeibergWitten.VortexSurface.exists_isMovingSectionAt_joined`: sections for early and for late
  times are joined.
-/

open Complex Filter Manifold Set Topology
open scoped ContDiff Manifold Matrix Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

open VortexLine

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u : (y : Y) → TangentSpace (𝓡 3) y} {v : ℝ → Y → Fin 3 → ℝ} {ι : Type*} {T : ι → LinearTube e}
  {k : ι → ℕ} {S : Set (ℝ × Y)} {V₀ V : Set Y} {x : Y → ℍ[ℝ]} {σ : ℝ → Y → ℍ[ℝ]} {p : ℝ × Y}

section Joined

variable [T2Space Y] [CompactSpace Y] {G : (ℝ → Y → ℍ[ℝ]) → ℝ × Y → Prop}
  (hG : PrescribesZeros he u G) (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  {W : Set Y} (hV : IsOpen V) (hW : IsClosed W) (hWV : W ⊆ V)
include hG hn1 hV hW hWV

/-- **Extension to later times.** A section that is `x` in `V` for early times extends to one that
is `x` in a smaller set for all times. -/
theorem PrescribesZeros.exists_extension (hx : ∀ p : ℝ × Y, p.2 ∈ V → G (fun _ => x) p) {a : ℝ}
    {σ₁ : ℝ → Y → ℍ[ℝ]} (h₁ : ∀ p : ℝ × Y, p.1 ≤ a → G σ₁ p)
    (h₁x : ∀ t ≤ a, ∀ y ∈ V, σ₁ t y = x y) : ∃ σ : ℝ → Y → ℍ[ℝ], (∀ p, G σ p) ∧
      (∀ t ≤ a - 2, σ t = σ₁ t) ∧ ∀ t, ∀ y ∈ W, σ t y = x y := by
  classical
  obtain ⟨σ', h1, h2⟩ := hG.exists_isComparableAt hn1 (a := a) (σ := σ₁) fun p hp =>
    ⟨σ₁, h₁ p hp, hG.isComparableAt (h₁ p hp) (h₁ p hp)⟩
  set q := sectionQuotient he u σ' fun _ => x
  have hq (p : ℝ × Y) (hp : p.2 ∈ V) : ContinuousAt q p ∧ q p ≠ 0 ∧
      σ' p.1 p.2 = spinorSMul (direction he u p.2) (q p) (x p.2) := by
    obtain ⟨τ, h3, h4⟩ := h1 p
    exact (hG.sectionQuotient_spec hn1 (h4.trans hn1 (hG.isComparableAt h3 (hx p hp)))
      (hx p hp)).self_of_nhds
  have hq1 (p : ℝ × Y) (hp : p.2 ∈ V) (ha : p.1 < a) : q p = 1 := by
    refine eq_of_spinorSMul_eq (τ := fun _ => x) (g' := fun _ => 1) hn1 (hq p hp).1
      continuousAt_const ?_ (hG.frequently_ne_zero (hx p hp))
    filter_upwards [continuousAt_snd.eventually_mem (hV.mem_nhds hp),
      continuousAt_fst.eventually_lt_const ha] with q' h3 h4
    rw [← (hq q' h3).2.2, h2 _ h4.le, h₁x _ h4.le _ h3]
    simp [spinorSMul]
  obtain ⟨U, hU, hWU, hUV⟩ := normal_exists_closure_subset hW hV hWV
  obtain ⟨U', hU', hUU', hU'V⟩ := normal_exists_closure_subset isClosed_closure hV hUV
  obtain ⟨ψ, hψ0, hψ1, -⟩ := exists_continuous_zero_one_of_isClosed hU'.isClosed_compl
    isClosed_closure (disjoint_compl_left_iff_subset.2 hUU')
  -- in `V` the time stops at `a - 1` where `ψ` is one
  set θ : ℝ × Y → ℝ := fun p => p.1 - ψ p.2 * max 0 (p.1 - (a - 1))
  have hθ : Continuous fun p : ℝ × Y => (θ p, p.2) := by fun_prop
  set ρ : ℝ → Y → ℍ[ℝ] := fun t y =>
    if y ∈ V then spinorSMul (direction he u y) (q (θ (t, y), y)) (x y) else σ' t y
  have h3 (t : ℝ) (ht : t ≤ a - 1) (y : Y) : ρ t y = σ₁ t y := by
    rw [← h2 t (by linarith)]
    simp only [ρ]
    split_ifs with h3
    · simp only [θ, max_eq_left (sub_nonpos.2 ht), mul_zero, sub_zero, (hq (t, y) h3).2.2]
    · rfl
  have h4 (t : ℝ) (y : Y) (hy : y ∈ U) : ρ t y = x y := by
    simp only [ρ]
    rw [if_pos (hUV (subset_closure hy)), hq1 _ (hUV (subset_closure hy))]
    · simp [spinorSMul]
    · simp only [θ, hψ1 (subset_closure hy), Pi.one_apply, one_mul]
      linarith [le_max_right 0 (t - (a - 1))]
  have h5 (p : ℝ × Y) : ∃ τ, G τ p ∧ IsComparableAt he u ρ τ p := by
    by_cases hp : p.2 ∈ V
    · refine ⟨fun _ => x, hx p hp, fun p => q (θ p, p.2), ?_⟩
      filter_upwards [continuousAt_snd.eventually_mem (hV.mem_nhds hp)] with p hp
      have h5 := hq (θ p, p.2) hp
      exact ⟨ContinuousAt.comp (f := fun p : ℝ × Y => (θ p, p.2)) h5.1 hθ.continuousAt, h5.2.1,
        if_pos hp⟩
    · obtain ⟨τ, h5, g, hg⟩ := h1 p
      refine ⟨τ, h5, g, ?_⟩
      filter_upwards [hg, continuousAt_snd.eventually_mem
        (isClosed_closure.isOpen_compl.mem_nhds fun h => hp (hU'V h))] with p h6 h7
      refine ⟨h6.1, h6.2.1, Eq.trans ?_ h6.2.2⟩
      simp only [ρ]
      split_ifs with h8
      · have h9 : ψ p.2 = 0 := hψ0 fun h => h7 (subset_closure h)
        simp only [θ, h9, zero_mul, sub_zero, (hq p h8).2.2]
      · rfl
  obtain ⟨σ, h6, h7⟩ := hG.exists_forall hn1 h5 (A := {p | p.1 ≤ a - 2} ∪ {p | p.2 ∈ W})
    ((isClosed_le continuous_fst continuous_const).union (hW.preimage continuous_snd)) <| by
    rintro p ((hp : p.1 ≤ a - 2) | (hp : p.2 ∈ W))
    · refine hG.congr (h₁ p (by linarith)) ?_
      filter_upwards [continuousAt_fst.eventually_lt_const (show p.1 < a - 1 by linarith)] with q hq
        using h3 _ hq.le _
    · refine hG.congr (hx p (hWV hp)) ?_
      filter_upwards [continuousAt_snd.eventually_mem (hU.mem_nhds (hWU hp))] with q hq
        using h4 _ _ hq
  exact ⟨σ, h6, fun t ht => funext fun y => (h7 (t, y) (.inl ht)).trans (h3 t (by linarith) y),
    fun t y hy => (h7 (t, y) (.inr hy)).trans (h4 t y (hWU hy))⟩

/-- **Sections can be joined**, up to a factor without zeros. Where their quotient does not depend
on the time, the first section is not changed. -/
theorem PrescribesZeros.exists_joined {b : ℝ} {σ σ₂ : ℝ → Y → ℍ[ℝ]} (hσ : ∀ p, G σ p)
    (h₂ : ∀ p : ℝ × Y, b ≤ p.1 → G σ₂ p) {f : Y → ℂ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f V)
    (hf0 : ∀ y ∈ V, f y ≠ 0)
    (h₂σ : ∀ t ≥ b, ∀ y ∈ V, σ₂ t y = spinorSMul (direction he u y) (f y) (σ t y)) :
    ∃ g : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ y, g y ≠ 0) ∧
      ∀ h : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h → (∀ y ∈ V, h y = 0) → ∃ σ' : ℝ → Y → ℍ[ℝ],
        (∀ p, G σ' p) ∧ (∀ t ≤ b, σ' t = σ t) ∧ (∀ t, ∀ y ∈ W, σ' t y = σ t y) ∧
          ∀ t ≥ b + 3, ∀ y, σ' t y =
            spinorSMul (direction he u y) (g y * exp (h y)) (σ₂ t y) := by
  classical
  set q := sectionQuotient he u σ σ₂
  have hq (p : ℝ × Y) (hp : b ≤ p.1) : ContinuousAt q p ∧ q p ≠ 0 ∧
      σ p.1 p.2 = spinorSMul (direction he u p.2) (q p) (σ₂ p.1 p.2) :=
    (hG.sectionQuotient_spec hn1 (hG.isComparableAt (hσ p) (h₂ p hp)) (h₂ p hp)).self_of_nhds
  set Q : Y → ℂ := fun y => q (b + 1, y)
  have hQ : Continuous Q := continuous_iff_continuousAt.2 fun y =>
    ContinuousAt.comp (f := fun y => (b + 1, y)) (hq (b + 1, y) (by simp)).1 (by fun_prop)
  have hQ0 (y : Y) : Q y ≠ 0 := (hq (b + 1, y) (by simp)).2.1
  have hfσ (t : ℝ) (ht : b ≤ t) (y : Y) (hy : y ∈ V) :
      σ t y = spinorSMul (direction he u y) (f y)⁻¹ (σ₂ t y) := by
    rw [h₂σ t ht y hy, spinorSMul_spinorSMul (sum_sq_direction hn1 y), mul_inv_cancel₀ (hf0 y hy)]
    simp [spinorSMul]
  have hQf (y : Y) (hy : y ∈ V) : Q y = (f y)⁻¹ := by
    refine eq_of_spinorSMul_eq (p := (b + 1, y)) (τ := σ₂) (g := q) (g' := fun q => (f q.2)⁻¹) hn1
      (hq (b + 1, y) (by simp)).1 ?_ ?_ (hG.frequently_ne_zero (h₂ (b + 1, y) (by simp)))
    · exact ((hf.continuousOn.continuousAt (hV.mem_nhds hy)).comp
        (continuousAt_snd (p := (b + 1, y)))).inv₀ (hf0 y hy)
    · filter_upwards [continuousAt_fst.eventually_const_lt (show b < b + 1 by simp),
        continuousAt_snd.eventually_mem (hV.mem_nhds hy)] with p h3 h4
      rw [← (hq p h3.le).2.2, hfσ _ h3.le _ h4]
  obtain ⟨U, hU, hWU, hUV⟩ := normal_exists_closure_subset hW hV hWV
  obtain ⟨g, hg1, hg2, -⟩ := hQ.exists_contMDiff_approx_and_eqOn (𝓡 3) ⊤ hQ.norm
    (fun y => norm_pos_iff.2 (hQ0 y)) isClosed_closure (hV.mem_nhdsSet.2 hUV) (ContMDiffOn.congr
      (fun y hy => (contDiffAt_inv ℝ (hf0 y hy)).comp_contMDiffWithinAt (hf y hy)) hQf)
  have hg0 (s : ℝ) (hs : s ∈ Icc 0 1) (y : Y) : (1 - s) * Q y + s * g y ≠ 0 := fun h => by
    have h3 := congrArg norm (show (s : ℂ) * (g y - Q y) = -Q y by linear_combination h)
    rw [norm_mul, norm_neg, norm_real, Real.norm_of_nonneg hs.1, ← dist_eq_norm] at h3
    nlinarith [hg1 y, hs.2, dist_nonneg (x := g y) (y := Q y)]
  have hg0' (y : Y) : g y ≠ 0 := by simpa using hg0 1 (by simp) y
  refine ⟨g, g.contMDiff, hg0', fun h hh hh0 => ?_⟩
  set s : ℝ → ℝ := fun t => max 0 (min 1 (t - (b + 1)))
  have hs (t : ℝ) : s t ∈ Icc 0 1 := ⟨le_max_left _ _, max_le zero_le_one (min_le_left _ _)⟩
  -- the factor at the times after `b + 1`
  set M : ℝ × Y → ℂ := fun p => ((1 - s p.1) * Q p.2 + s p.1 * g p.2) * exp (s p.1 * h p.2)
  have hM : Continuous M := by
    have h3 : Continuous g := g.contMDiff.continuous
    have h4 := hh.continuous
    fun_prop
  have hM0 (p : ℝ × Y) : M p ≠ 0 := mul_ne_zero (hg0 _ (hs _) _) (exp_ne_zero _)
  have hMQ (p : ℝ × Y) (hp : p.1 ≤ b + 1) : M p = Q p.2 := by
    have h3 : s p.1 = 0 := max_eq_left ((min_le_right _ _).trans (sub_nonpos.2 hp))
    simp [M, h3]
  set ρ : ℝ → Y → ℍ[ℝ] := fun t y =>
    if t ≤ b + 1 then σ t y else spinorSMul (direction he u y) (M (t, y)) (σ₂ t y)
  have h3 (t : ℝ) (y : Y) (hy : y ∈ U) : ρ t y = σ t y := by
    have h3 := hUV (subset_closure hy)
    simp only [ρ]
    split_ifs with h4
    · rfl
    · rw [hfσ t (by linarith) y h3]
      congr 1
      simp only [M, hg2 (subset_closure hy), hh0 y h3, mul_zero, exp_zero, mul_one, ← hQf y h3]
      ring
  have h4 (t : ℝ) (ht : b + 2 ≤ t) (y : Y) :
      ρ t y = spinorSMul (direction he u y) (g y * exp (h y)) (σ₂ t y) := by
    have h4 : s t = 1 := by
      simp only [s, min_eq_left (show 1 ≤ t - (b + 1) by linarith), max_eq_right zero_le_one]
    refine (if_neg (by linarith)).trans ?_
    simp [M, h4]
  have h5 (p : ℝ × Y) : ∃ τ, G τ p ∧ IsComparableAt he u ρ τ p := by
    rcases lt_or_ge p.1 (b + 1) with hp | hp
    · refine ⟨σ, hσ p, fun _ => 1, ?_⟩
      filter_upwards [continuousAt_fst.eventually_lt_const hp] with p h5
      exact ⟨continuousAt_const, one_ne_zero, (if_pos h5.le).trans (by simp [spinorSMul])⟩
    · refine ⟨σ₂, h₂ p (by linarith), fun p => q (min p.1 (b + 1), p.2) * (M p / Q p.2), ?_⟩
      filter_upwards [continuousAt_fst.eventually_const_lt (show b < p.1 by linarith)] with p hp
      have h5 := hq (min p.1 (b + 1), p.2) (le_min hp.le (by simp))
      refine ⟨?_, mul_ne_zero h5.2.1 (div_ne_zero (hM0 p) (hQ0 _)), ?_⟩
      · exact (ContinuousAt.comp (f := fun p : ℝ × Y => (min p.1 (b + 1), p.2)) h5.1
          (by fun_prop)).mul (hM.div (hQ.comp continuous_snd) fun p => hQ0 _).continuousAt
      · simp only [ρ]
        split_ifs with h6
        · rw [hMQ p h6, div_self (hQ0 _), mul_one, min_eq_left h6]
          exact (hq p hp.le).2.2
        · rw [min_eq_right (not_le.1 h6).le, mul_div_cancel₀ _ (hQ0 _)]
  obtain ⟨σ', h6, h7⟩ := hG.exists_forall hn1 h5
    (A := {p | p.1 ≤ b} ∪ {p | b + 3 ≤ p.1} ∪ {p | p.2 ∈ W})
    (((isClosed_le continuous_fst continuous_const).union
      (isClosed_le continuous_const continuous_fst)).union (hW.preimage continuous_snd)) <| by
    rintro p (((hp : p.1 ≤ b) | (hp : b + 3 ≤ p.1)) | (hp : p.2 ∈ W))
    · refine hG.congr (hσ p) ?_
      filter_upwards [continuousAt_fst.eventually_lt_const (show p.1 < b + 1 by linarith)] with q hq
        using if_pos hq.le
    · refine hG.of_spinorSMul (h₂ p (by linarith)) (a := fun q => g q.2 * exp (h q.2))
        (.of_forall fun q => ?_) (mul_ne_zero (hg0' _) (exp_ne_zero _)) ?_
      · exact (contDiff_fst.mul (contDiff_exp.comp contDiff_snd)).contDiffAt.comp_contMDiffAt
          (f := fun q : ℝ × Y => (g q.2, h q.2))
          (((g.contMDiff.prodMk_space hh).comp contMDiff_snd) q)
      · filter_upwards [continuousAt_fst.eventually_const_lt (show b + 2 < p.1 by linarith)]
          with q hq using h4 _ hq.le _
    · refine hG.congr (hσ p) ?_
      filter_upwards [continuousAt_snd.eventually_mem (hU.mem_nhds (hWU hp))] with q hq
        using h3 _ _ hq
  exact ⟨σ', h6, fun t ht => funext fun y => (h7 (t, y) (.inl (.inl ht))).trans
    (if_pos (by linarith)), fun t y hy => (h7 (t, y) (.inr hy)).trans (h3 t y (hWU hy)),
      fun t ht y => (h7 (t, y) (.inl (.inr ht))).trans (h4 t (by linarith) y)⟩

end Joined

/-- Near `p` the section `σ` is a smooth multiple of `x` without further zeros. -/
def IsMultipleAt (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
    (u : (y : Y) → TangentSpace (𝓡 3) y) (x : Y → ℍ[ℝ]) (σ : ℝ → Y → ℍ[ℝ]) (p : ℝ × Y) : Prop :=
  ∃ φ : ℝ × Y → ℂ, φ p ≠ 0 ∧ ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞ φ q ∧
    σ q.1 q.2 = spinorSMul (direction he u q.2) (φ q) (x q.2)

/-- Sections that are equal to `x` near `p`. -/
theorem isMultipleAt_of_eq (h : ∀ᶠ q in 𝓝 p, σ q.1 q.2 = x q.2) : IsMultipleAt he u x σ p :=
  ⟨1, one_ne_zero, h.mono fun q hq => ⟨contMDiffAt_const, by simp [hq, spinorSMul]⟩⟩

omit [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- If the zeros of a spinor have no interior, this holds in the product, too. -/
private theorem frequently_ne_zero_snd (h : ∃ᶠ z in 𝓝 p.2, x z ≠ 0) : ∃ᶠ q in 𝓝 p, x q.2 ≠ 0 := by
  rwa [← map_snd_nhds, frequently_map] at h

variable [T2Space Y] [CompactSpace Y] [Finite ι]
  (hn : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ (direction he u))
  (hn1 : ∀ y, direction he u y ⬝ᵥ direction he u y = 1)
  (hv : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => v p.1 p.2)
  (hv1 : ∀ t y, v t y ⬝ᵥ v t y = 1)
  (hT : ∀ i t p, ‖p.2‖ < (T i).radius →
    v t (T i p) = ![1, 0, 0] ∧ direction he u (T i p) = ![-1, 0, 0])
  (hV₀ : IsClosed V₀) (hV : IsOpen V) (hV₀V : V₀ ⊆ V) (hx0 : ∀ y ∈ V, ∃ᶠ z in 𝓝 y, x z ≠ 0)
include hn hn1 hv hv1 hT hV₀ hV hV₀V hx0

/-- Sections with zeros along a surface that are multiples of a given section on `V₀`. -/
theorem prescribesZeros_joined
    (hxS : ∀ p : ℝ × Y, p.2 ∈ V \ V₀ → IsMovingSectionAt he u T k S v (fun _ => x) p)
    (hS : ∀ p : ℝ × Y, p.2 ∉ V₀ → ∃ τ, IsMovingSectionAt he u T k S v τ p) :
    PrescribesZeros he u fun σ p => (p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ p) ∧
      (p.2 ∈ V₀ → IsMultipleAt he u x σ p) where
  exists_section p := by
    by_cases hp : p.2 ∈ V₀
    · exact ⟨fun _ => x, fun h => absurd hp h,
        fun _ => isMultipleAt_of_eq (.of_forall fun _ => rfl)⟩
    · exact (hS p hp).imp fun τ h => ⟨fun _ => h, fun h => absurd h hp⟩
  eventually {σ p} h := by
    by_cases hp : p.2 ∈ V₀
    · obtain ⟨φ, h0, hφ⟩ := h.2 hp
      filter_upwards [eventually_eventually_nhds.2 hφ,
        hφ.self_of_nhds.1.continuousAt.eventually_ne h0,
        continuousAt_snd.eventually_mem (hV.mem_nhds (hV₀V hp))] with q h1 h2 h3
      refine ⟨fun h4 => ?_, fun _ => ⟨φ, h2, h1⟩⟩
      exact ((hxS q ⟨h3, h4⟩).spinorSMul hn hn1 hT (a := fun t y => φ (t, y))
        (h1.mono fun q hq => hq.1) h2).congr (h1.mono fun q hq => hq.2)
    · filter_upwards [(h.1 hp).eventually hn hn1 hT ((continuousAt_snd.eventually_mem
        (hV₀.isOpen_compl.mem_nhds hp)).mono fun q hq => hS q hq),
        continuousAt_snd.eventually_mem (hV₀.isOpen_compl.mem_nhds hp)] with q h1 h2
      exact ⟨fun _ => h1, fun h => absurd h h2⟩
  frequently_ne_zero {σ p} h := by
    by_cases hp : p.2 ∈ V₀
    · obtain ⟨φ, h0, hφ⟩ := h.2 hp
      refine ((frequently_ne_zero_snd (hx0 _ (hV₀V hp))).and_eventually (hφ.and
        (hφ.self_of_nhds.1.continuousAt.eventually_ne h0))).mono fun q ⟨h2, h3, h4⟩ => ?_
      rw [h3.2, ← norm_ne_zero_iff, Cylinder.norm_spinorSMul_eq (sum_sq_direction hn1 q.2)]
      exact mul_ne_zero (norm_ne_zero_iff.2 h4) (norm_ne_zero_iff.2 h2)
    · exact (h.1 hp).frequently_ne_zero
  isComparableAt {σ τ p} h h' := by
    by_cases hp : p.2 ∈ V₀
    · obtain ⟨φ, h0, hφ⟩ := h.2 hp
      obtain ⟨ψ, h0', hψ⟩ := h'.2 hp
      refine ⟨fun q => φ q / ψ q, ?_⟩
      filter_upwards [hφ, hψ, hφ.self_of_nhds.1.continuousAt.eventually_ne h0,
        hψ.self_of_nhds.1.continuousAt.eventually_ne h0'] with q h1 h2 h3 h4
      refine ⟨h1.1.continuousAt.div h2.1.continuousAt h4, div_ne_zero h3 h4, ?_⟩
      rw [h1.2, h2.2, spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), mul_div_cancel₀ _ h4]
    · exact (h.1 hp).isComparableAt hn hn1 hv hv1 hT (h'.1 hp)
  of_sum {σ τ p s c ρ} h h' hρ hc hσ := by
    refine ⟨fun hp => (h.1 hp).of_sum hn hn1 hT h' (fun i hi => (hρ i hi).1 hp) hc hσ, fun hp => ?_⟩
    obtain ⟨ψ, h0, hψ⟩ := h.2 hp
    obtain ⟨g, hg⟩ := h'
    choose! φ hφ0 hφ using fun i hi => (hρ i hi).2 hp
    have h1 : ∀ᶠ q in 𝓝 p, ContMDiffAt (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, ℂ) ∞
        (fun q => ∑ i ∈ s, c i q * φ i q) q ∧ σ q.1 q.2 =
          spinorSMul (direction he u q.2) (∑ i ∈ s, c i q * φ i q) (x q.2) := by
      filter_upwards [hσ, (Finset.eventually_all s).2 hc, (Finset.eventually_all s).2 hφ]
        with q h1 h2 h3
      refine ⟨contMDiffAt_finsetSum fun i hi => contDiff_mul.contDiffAt.comp_contMDiffAt
        (f := fun q => (c i q, φ i q)) ((h2 i hi).prodMk_space (h3 i hi).1), ?_⟩
      rw [h1, ← sum_spinorSMul]
      refine Finset.sum_congr rfl fun i hi => ?_
      rw [(h3 i hi).2, spinorSMul_spinorSMul (sum_sq_direction hn1 q.2), mul_comm]
    refine ⟨_, fun h2 => ?_, h1⟩
    have h3 := eq_of_spinorSMul_eq (τ := fun _ => x) (g' := fun q => ψ q * g q) hn1
      h1.self_of_nhds.1.continuousAt (hψ.self_of_nhds.1.continuousAt.mul hg.self_of_nhds.1) ?_
      (frequently_ne_zero_snd (hx0 _ (hV₀V hp)))
    · exact mul_ne_zero h0 hg.self_of_nhds.2.1 (h3.symm.trans h2)
    · filter_upwards [h1, hψ, hg] with q h4 h5 h6
      rw [← h4.2, h6.2.2, h5.2, spinorSMul_spinorSMul (sum_sq_direction hn1 q.2)]

/-- **Extension to later times** of a section with zeros along a surface. -/
theorem exists_isMovingSectionAt_extension
    (hxS : ∀ p : ℝ × Y, p.2 ∈ V \ V₀ → IsMovingSectionAt he u T k S v (fun _ => x) p)
    (hS : ∀ p : ℝ × Y, p.2 ∉ V₀ → ∃ τ, IsMovingSectionAt he u T k S v τ p) {a : ℝ}
    {σ₁ : ℝ → Y → ℍ[ℝ]}
    (h₁ : ∀ p : ℝ × Y, p.1 ≤ a → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ₁ p)
    (h₁x : ∀ t ≤ a, ∀ y ∈ V, σ₁ t y = x y) :
    ∃ σ : ℝ → Y → ℍ[ℝ], (∀ p : ℝ × Y, p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ p) ∧
      (∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ t z = x z) ∧ ∀ t ≤ a - 3, σ t = σ₁ t := by
  obtain ⟨U, hU, hV₀U, hUV⟩ := normal_exists_closure_subset hV₀ hV hV₀V
  obtain ⟨σ, h1, h2, h3⟩ := (prescribesZeros_joined hn hn1 hv hv1 hT hV₀ hV hV₀V hx0 hxS
    hS).exists_extension hn1 hV isClosed_closure hUV (a := a - 1) (σ₁ := σ₁)
    (fun p hp => ⟨fun h => hxS p ⟨hp, h⟩, fun _ => isMultipleAt_of_eq (.of_forall fun _ => rfl)⟩)
    (fun p hp => ⟨h₁ p (by linarith), fun h => isMultipleAt_of_eq (by
      filter_upwards [continuousAt_fst.eventually_lt_const (show p.1 < a by linarith),
        continuousAt_snd.eventually_mem (hV.mem_nhds (hV₀V h))] with q h1 h2
        using h₁x _ h1.le _ h2)⟩) fun t ht => h₁x t (by linarith)
  refine ⟨σ, fun p => (h1 p).1, fun y hy => ?_, fun t ht => h2 t (by linarith)⟩
  filter_upwards [hU.mem_nhds (hV₀U hy)] with z hz t using h3 t z (subset_closure hz)

/-- **The section of a moving surface**: sections that are given for early and for late times can be
joined, up to a factor without zeros. -/
theorem exists_isMovingSectionAt_joined {f : Y → ℂ} (hf : ContMDiffOn (𝓡 3) 𝓘(ℝ, ℂ) ∞ f V)
    (hf0 : ∀ y ∈ V, f y ≠ 0)
    (hxS : ∀ p : ℝ × Y, p.2 ∈ V \ V₀ → IsMovingSectionAt he u T k S v (fun _ => x) p)
    (hS : ∀ p : ℝ × Y, p.2 ∉ V₀ → ∃ τ, IsMovingSectionAt he u T k S v τ p) {a b : ℝ}
    {σ₁ σ₂ : ℝ → Y → ℍ[ℝ]}
    (h₁ : ∀ p : ℝ × Y, p.1 ≤ a → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ₁ p)
    (h₁x : ∀ t ≤ a, ∀ y ∈ V, σ₁ t y = x y)
    (h₂ : ∀ p : ℝ × Y, b ≤ p.1 → p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ₂ p)
    (h₂x : ∀ t ≥ b, ∀ y ∈ V, σ₂ t y = spinorSMul (direction he u y) (f y) (x y)) :
    ∃ g : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ g ∧ (∀ y, g y ≠ 0) ∧
      ∀ h : Y → ℂ, ContMDiff (𝓡 3) 𝓘(ℝ, ℂ) ∞ h → (∀ y ∈ V, h y = 0) →
        ∃ (σ : ℝ → Y → ℍ[ℝ]) (R : ℝ),
          (∀ p : ℝ × Y, p.2 ∉ V₀ → IsMovingSectionAt he u T k S v σ p) ∧
          (∀ y ∈ V₀, ∀ᶠ z in 𝓝 y, ∀ t, σ t z = x z) ∧ (∀ t ≤ -R, σ t = σ₁ t) ∧
          ∀ t ≥ R, ∀ y, σ t y = spinorSMul (direction he u y) (g y * exp (h y)) (σ₂ t y) := by
  obtain ⟨σ, h1, h2, h3⟩ := exists_isMovingSectionAt_extension hn hn1 hv hv1 hT hV₀ hV hV₀V hx0 hxS
    hS (a := min a b) (σ₁ := σ₁) (fun p hp => h₁ p (hp.trans (min_le_left a b)))
    fun t ht => h₁x t (ht.trans (min_le_left a b))
  set U := interior {z | ∀ t, σ t z = x z} ∩ V
  have hU (y : Y) (hy : y ∈ U) (t : ℝ) : σ t y = x y := interior_subset hy.1 t
  obtain ⟨U', hU', hV₀U', hU'U⟩ := normal_exists_closure_subset hV₀ (isOpen_interior.inter hV)
    fun y hy => ⟨mem_interior_iff_mem_nhds.2 (h2 y hy), hV₀V hy⟩
  obtain ⟨g, hg, hg0, H⟩ := (prescribesZeros_joined hn hn1 hv hv1 hT hV₀ hV hV₀V hx0 hxS
    hS).exists_joined hn1 (isOpen_interior.inter hV) isClosed_closure hU'U (b := b + 1) (σ := σ)
    (σ₂ := σ₂) (fun p => ⟨h1 p, fun hp => isMultipleAt_of_eq ((continuousAt_snd.eventually
      (h2 _ hp)).mono fun q hq => hq _)⟩)
    (fun p hp => ⟨h₂ p (by linarith), fun h => ⟨fun q => f q.2, hf0 _ (hV₀V h), by
      filter_upwards [continuousAt_fst.eventually_const_lt (show b < p.1 by linarith),
        continuousAt_snd.eventually_mem (hV.mem_nhds (hV₀V h))] with q h3 h4
      exact ⟨(hf.contMDiffAt (hV.mem_nhds h4)).comp q contMDiffAt_snd, h₂x _ h3.le _ h4⟩⟩⟩)
    (hf.mono inter_subset_right) (fun y hy => hf0 y hy.2)
    fun t ht y hy => by rw [h₂x t (by linarith) y hy.2, hU y hy]
  refine ⟨g, hg, hg0, fun h hh hh0 => ?_⟩
  obtain ⟨σ', h4, h5, h6, h7⟩ := H h hh fun y hy => hh0 y hy.2
  refine ⟨σ', max (3 - min a b) (b + 4), fun p => (h4 p).1, fun y hy => ?_, fun t ht => ?_,
    fun t ht => h7 t (by linarith [le_max_right (3 - min a b) (b + 4)])⟩
  · filter_upwards [hU'.mem_nhds (hV₀U' hy)] with z hz t
    rw [h6 t z (subset_closure hz), hU z (hU'U (subset_closure hz))]
  · have h8 := le_max_left (3 - min a b) (b + 4)
    rw [h5 t (by linarith [min_le_right a b]), h3 t (by linarith)]

end SeibergWitten.VortexSurface
