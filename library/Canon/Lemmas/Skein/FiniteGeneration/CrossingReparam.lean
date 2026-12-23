/-
Reparametrising a closed curve so that finitely many of its parameters become equally spaced.
-/
import Canon.Lemmas.Skein.Fibred.CoreFamilyOps
import Canon.Lemmas.Skein.Fibred.Reparam
import Canon.Lemmas.Skein.Fibred.ShadowReparam

/-!
# Equally spaced crossing parameters

A closed curve of period `1` with `l` marked parameters in one period can be run through by a
change of parameter `θ`, smooth, increasing, commuting with `r ↦ r + 1`, which takes the equally
spaced parameters `t / l` to the marked ones and is affine, with a prescribed slope, near every
`t / l`.  The change of parameter is a sum of smooth staircases.

## Main definitions and results

* `Skein.Fibred.stair l`: the smooth staircase which rises by `1` on every interval
  `[n, n + 1 / l]`, `n` an integer, and is constant on the rest of `[n, n + 1]`.
* `Skein.Fibred.crossTheta l S c`: the change of parameter.
* `Skein.Fibred.crossTheta_apply`: its values near the parameters `t / l`.
* `Skein.Fibred.exists_reparam_equally_spaced`: the change of parameter for `l` marked
  parameters in one period.
* `Skein.Fibred.coreSpan_comp_reparam`: a core system read in a new parameter has the same
  framed links.
-/

open scoped ContDiff Topology Manifold
open Set

noncomputable section

namespace Skein.Fibred

/-- The smooth step is monotone. -/
theorem monotone_step : Monotone step := fun _ _ h =>
  Real.smoothTransition.monotone (by linarith)

/-- The smooth staircase with stairs of width `1 / l`: on `[n, n + 1]`, for an integer `n`, it
rises from `n` to `n + 1` within `[n, n + 1 / l]` and is `n + 1` afterwards. -/
def stair (l : ℕ) (r : ℝ) : ℝ :=
  ⌊r⌋ + step (l * Int.fract r)

/-- The staircase rises by `1` over a period. -/
theorem stair_add_one (l : ℕ) (r : ℝ) : stair l (r + 1) = stair l r + 1 := by
  simp only [stair, Int.floor_add_one, Int.fract_add_one]
  push_cast
  ring

/-- The staircase near an integer `n`, and up to `n + 1`. -/
theorem stair_eq {l : ℕ} (hl : 0 < l) {n : ℤ} {r : ℝ} (h1 : (n : ℝ) - 1 / 4 < r)
    (h2 : r < n + 1) : stair l r = n + step (l * (r - n)) := by
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  rcases lt_or_ge r n with h | h
  · have hfl : ⌊r⌋ = n - 1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract r = r - n + 1 := by
      rw [Int.fract, hfl]
      push_cast
      ring
    rw [stair, hfl, hfr, step_eq_one (by nlinarith), step_eq_zero (by nlinarith)]
    push_cast
    ring
  · have hfl : ⌊r⌋ = n := by
      rw [Int.floor_eq_iff]
      exact ⟨h, h2⟩
    rw [stair, Int.fract, hfl]

/-- The staircase is smooth. -/
theorem contDiff_stair {l : ℕ} (hl : 0 < l) : ContDiff ℝ ∞ (stair l) := by
  rw [contDiff_iff_contDiffAt]
  intro r
  have hsm : ContDiff ℝ ∞ fun x : ℝ => (⌊r⌋ : ℝ) + step (l * (x - ⌊r⌋)) :=
    contDiff_const.add (contDiff_step.comp (contDiff_const.mul (contDiff_id.sub contDiff_const)))
  refine hsm.contDiffAt.congr_of_eventuallyEq ?_
  have hopen : IsOpen (Ioo ((⌊r⌋ : ℝ) - 1 / 4) (⌊r⌋ + 1)) := isOpen_Ioo
  have hmem : r ∈ Ioo ((⌊r⌋ : ℝ) - 1 / 4) (⌊r⌋ + 1) :=
    ⟨by linarith [Int.floor_le r], Int.lt_floor_add_one r⟩
  filter_upwards [hopen.mem_nhds hmem] with x hx
  exact stair_eq hl hx.1 hx.2

/-- The staircase is monotone. -/
theorem monotone_stair (l : ℕ) : Monotone (stair l) := by
  intro r r' h
  have hfl : ⌊r⌋ ≤ ⌊r'⌋ := Int.floor_le_floor h
  rcases hfl.lt_or_eq with hlt | heq
  · have h1 : (⌊r⌋ : ℝ) + 1 ≤ ⌊r'⌋ := by exact_mod_cast hlt
    have h2 := (step_mem_Icc (l * Int.fract r)).2
    have h3 := (step_mem_Icc (l * Int.fract r')).1
    simp only [stair]
    linarith
  · have h1 : Int.fract r ≤ Int.fract r' := by
      rw [Int.fract, Int.fract, heq]
      linarith
    simp only [stair, heq]
    have := monotone_step (mul_le_mul_of_nonneg_left h1 (Nat.cast_nonneg l))
    linarith

/-- The staircase vanishes from `-1 + 3 / (4 l)` to `1 / (4 l)`. -/
theorem stair_eq_zero {l : ℕ} (hl : 0 < l) {r : ℝ} (h1 : -1 + 3 / (4 * (l : ℝ)) ≤ r)
    (h2 : r ≤ 1 / (4 * (l : ℝ))) : stair l r = 0 := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hl1 : (1 : ℝ) ≤ l := by exact_mod_cast hl
  have h3 : 1 / (4 * (l : ℝ)) ≤ 1 / 4 := by
    rw [div_le_div_iff₀ (by positivity) (by norm_num)]
    linarith
  have h4 : 0 < 3 / (4 * (l : ℝ)) := by positivity
  rcases lt_or_ge r 0 with h | h
  · have hfl : ⌊r⌋ = -1 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract r = r + 1 := by
      rw [Int.fract, hfl]
      push_cast
      ring
    have h5 : 3 / 4 ≤ (l : ℝ) * (r + 1) := by
      have : (l : ℝ) * (3 / (4 * (l : ℝ))) = 3 / 4 := by
        field_simp
      nlinarith
    rw [stair, hfl, hfr, step_eq_one h5]
    push_cast
    ring
  · have hfl : ⌊r⌋ = 0 := by
      rw [Int.floor_eq_iff]
      push_cast
      constructor <;> linarith
    have hfr : Int.fract r = r := by
      rw [Int.fract, hfl]
      push_cast
      ring
    have h5 : (l : ℝ) * r ≤ 1 / 4 := by
      have : (l : ℝ) * (1 / (4 * (l : ℝ))) = 1 / 4 := by
        field_simp
      nlinarith
    rw [stair, hfl, hfr, step_eq_zero h5]
    push_cast
    ring

/-- The staircase is `1` from `3 / (4 l)` to `1 + 1 / (4 l)`. -/
theorem stair_eq_one {l : ℕ} (hl : 0 < l) {r : ℝ} (h1 : 3 / (4 * (l : ℝ)) ≤ r)
    (h2 : r ≤ 1 + 1 / (4 * (l : ℝ))) : stair l r = 1 := by
  have h := stair_eq_zero hl (r := r - 1) (by linarith) (by linarith)
  have h3 := stair_add_one l (r - 1)
  rw [sub_add_cancel] at h3
  rw [h3, h, zero_add]

/-! ### The change of parameter -/

/-- The change of parameter which takes the equally spaced parameters `t / l`, `t < l`, to the
values `S t`, with slope `c * l` near them: a line of slope `c * l` plus one staircase, of
height `S (t + 1) - S t - c`, for every `t`. -/
def crossTheta (l : ℕ) (S : ℕ → ℝ) (c : ℝ) (r : ℝ) : ℝ :=
  S 0 + c * l * r + ∑ k ∈ Finset.range l, (S (k + 1) - S k - c) * stair l (r - k / l)

/-- The change of parameter commutes with `r ↦ r + 1` when `S l = S 0 + 1`. -/
theorem crossTheta_add_one {l : ℕ} {S : ℕ → ℝ} (hS : S l = S 0 + 1) (c r : ℝ) :
    crossTheta l S c (r + 1) = crossTheta l S c r + 1 := by
  have h1 : ∀ k : ℕ, stair l (r + 1 - k / l) = stair l (r - k / l) + 1 := fun k => by
    rw [show r + 1 - (k : ℝ) / l = (r - k / l) + 1 by ring, stair_add_one]
  have h2 : ∑ k ∈ Finset.range l, (S (k + 1) - S k - c) = S l - S 0 - l * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  simp only [crossTheta, h1, mul_add, mul_one, Finset.sum_add_distrib, h2, hS]
  ring

/-- The change of parameter is smooth. -/
theorem contDiff_crossTheta {l : ℕ} (hl : 0 < l) (S : ℕ → ℝ) (c : ℝ) :
    ContDiff ℝ ∞ (crossTheta l S c) := by
  change ContDiff ℝ ∞ fun r : ℝ =>
    S 0 + c * l * r + ∑ k ∈ Finset.range l, (S (k + 1) - S k - c) * stair l (r - k / l)
  exact (contDiff_const.add (contDiff_const.mul contDiff_id)).add
    (ContDiff.sum fun k _ => contDiff_const.mul
      ((contDiff_stair hl).comp (contDiff_id.sub contDiff_const)))

/-- **The change of parameter near the equally spaced parameters**: it takes `t / l + x` to
`S t + c * l * x` for `t < l` and `|x| ≤ 1 / (4 l)`. -/
theorem crossTheta_apply {l : ℕ} (hl : 0 < l) (S : ℕ → ℝ) (c : ℝ) {t : ℕ} (ht : t < l) {x : ℝ}
    (hx : |x| ≤ 1 / (4 * (l : ℝ))) : crossTheta l S c (t / l + x) = S t + c * l * x := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  obtain ⟨hx1, hx2⟩ := abs_le.1 hx
  set a : ℝ := 1 / (l : ℝ) with ha
  have ha0 : 0 < a := by positivity
  have hla : (l : ℝ) * a = 1 := by rw [ha]; field_simp
  have h4 : 1 / (4 * (l : ℝ)) = a / 4 := by rw [ha]; field_simp
  have h34 : 3 / (4 * (l : ℝ)) = 3 * a / 4 := by rw [ha]; field_simp
  have hdiv : ∀ k : ℕ, (k : ℝ) / l = k * a := fun k => by rw [ha]; ring
  rw [h4] at hx1 hx2
  have htl : (t : ℝ) + 1 ≤ l := by exact_mod_cast ht
  -- the staircases below `t` are at `1`, the others at `0`
  have hlow : ∀ k ∈ Finset.range t, (S (k + 1) - S k - c) * stair l (t / l + x - k / l) =
      S (k + 1) - S k - c := fun k hk => by
    have hkt : (k : ℝ) + 1 ≤ t := by exact_mod_cast Finset.mem_range.1 hk
    have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
    rw [stair_eq_one hl, mul_one]
    · rw [h34, hdiv, hdiv]
      nlinarith
    · rw [h4, hdiv, hdiv]
      nlinarith
  have hhigh : ∀ k ∈ Finset.Ico t l, (S (k + 1) - S k - c) * stair l (t / l + x - k / l) = 0 :=
    fun k hk => by
    obtain ⟨hk1, hk2⟩ := Finset.mem_Ico.1 hk
    have hkt : (t : ℝ) ≤ k := by exact_mod_cast hk1
    have hkl : (k : ℝ) + 1 ≤ l := by exact_mod_cast hk2
    have ht0 : (0 : ℝ) ≤ t := Nat.cast_nonneg t
    rw [stair_eq_zero hl, mul_zero]
    · rw [h34, hdiv, hdiv]
      nlinarith
    · rw [h4, hdiv, hdiv]
      nlinarith
  have hsum : ∑ k ∈ Finset.range t, (S (k + 1) - S k - c) = S t - S 0 - t * c := by
    rw [Finset.sum_sub_distrib, Finset.sum_range_sub, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
  rw [crossTheta, ← Finset.sum_range_add_sum_Ico _ ht.le, Finset.sum_congr rfl hlow,
    Finset.sum_congr rfl hhigh, hsum, Finset.sum_const_zero, hdiv]
  linear_combination c * t * hla

/-- The change of parameter grows at least with slope `c * l` when the steps of `S` are at least
`c`. -/
theorem crossTheta_sub_le {l : ℕ} {S : ℕ → ℝ} {c : ℝ} (hS : ∀ k < l, c ≤ S (k + 1) - S k)
    {r r' : ℝ} (h : r ≤ r') :
    c * l * (r' - r) ≤ crossTheta l S c r' - crossTheta l S c r := by
  have hsum : ∑ k ∈ Finset.range l, (S (k + 1) - S k - c) * stair l (r - k / l) ≤
      ∑ k ∈ Finset.range l, (S (k + 1) - S k - c) * stair l (r' - k / l) :=
    Finset.sum_le_sum fun k hk => mul_le_mul_of_nonneg_left (monotone_stair l (by linarith))
      (by linarith [hS k (Finset.mem_range.1 hk)])
  simp only [crossTheta]
  linarith

/-- The change of parameter is strictly increasing. -/
theorem strictMono_crossTheta {l : ℕ} (hl : 0 < l) {S : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hS : ∀ k < l, c ≤ S (k + 1) - S k) : StrictMono (crossTheta l S c) := by
  intro r r' h
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have h1 := crossTheta_sub_le hS h.le
  have h2 : 0 < c * l * (r' - r) := mul_pos (mul_pos hc hl0) (sub_pos.2 h)
  linarith

/-- The change of parameter has positive derivative. -/
theorem deriv_crossTheta_pos {l : ℕ} (hl : 0 < l) {S : ℕ → ℝ} {c : ℝ} (hc : 0 < c)
    (hS : ∀ k < l, c ≤ S (k + 1) - S k) (r : ℝ) : 0 < deriv (crossTheta l S c) r := by
  have hl0 : (0 : ℝ) < l := by exact_mod_cast hl
  have hmono : Monotone fun r => crossTheta l S c r - c * l * r := fun r r' h => by
    have h1 := crossTheta_sub_le hS h
    change crossTheta l S c r - c * l * r ≤ crossTheta l S c r' - c * l * r'
    linarith
  have hd : DifferentiableAt ℝ (crossTheta l S c) r :=
    (contDiff_crossTheta hl S c).differentiable (by simp) r
  have h1 : deriv (fun r => crossTheta l S c r - c * l * r) r =
      deriv (crossTheta l S c) r - c * l := by
    rw [deriv_fun_sub hd (by fun_prop), deriv_const_mul_field, deriv_id'', mul_one]
  have h2 := hmono.deriv_nonneg (x := r)
  have h3 : 0 < c * l := mul_pos hc hl0
  linarith

/-- **Equally spaced marked parameters.**  Let `s 0 < … < s (l - 1) < s 0 + 1` be `l ≥ 1` marked
parameters.  For every small slope `c > 0` there is a smooth, strictly increasing change of
parameter `θ` with positive derivative which commutes with `r ↦ r + 1` and takes `t / l + x` to
`s t + c * l * x` for every `t` and `|x| ≤ 1 / (4 l)`. -/
theorem exists_reparam_equally_spaced {l : ℕ} (hl : 0 < l) {s : Fin l → ℝ} (hs : StrictMono s)
    (hs1 : ∀ t t', s t' < s t + 1) :
    ∃ c₀ > 0, ∀ c, 0 < c → c ≤ c₀ → ∃ θ : ℝ → ℝ, ContDiff ℝ ∞ θ ∧ (∀ r, θ (r + 1) = θ r + 1) ∧
      StrictMono θ ∧ (∀ r, 0 < deriv θ r) ∧
      ∀ (t : Fin l) (x : ℝ), |x| ≤ 1 / (4 * (l : ℝ)) → θ (t / l + x) = s t + c * l * x := by
  set S : ℕ → ℝ := fun k => if h : k < l then s ⟨k, h⟩ else s ⟨0, hl⟩ + 1 with hSdef
  have hSl : S l = S 0 + 1 := by
    simp only [hSdef, lt_irrefl, dif_neg, not_false_eq_true, hl, dif_pos]
  have hSt : ∀ t : Fin l, S t = s t := fun t => by
    simp only [hSdef, t.2, dif_pos]
  have hgap : ∀ k ∈ Finset.range l, 0 < S (k + 1) - S k := fun k hk => by
    have hk' : k < l := Finset.mem_range.1 hk
    by_cases hk1 : k + 1 < l
    · simp only [hSdef, hk', hk1, dif_pos]
      exact sub_pos.2 (hs (by simp [Fin.lt_def]))
    · simp only [hSdef, hk', hk1, dif_pos, dif_neg, not_false_eq_true]
      linarith [hs1 ⟨0, hl⟩ ⟨k, hk'⟩]
  have hne : (Finset.range l).Nonempty := ⟨0, Finset.mem_range.2 hl⟩
  refine ⟨(Finset.range l).inf' hne fun k => S (k + 1) - S k,
    (Finset.lt_inf'_iff hne).2 hgap, fun c hc hc₀ => ?_⟩
  have hS : ∀ k < l, c ≤ S (k + 1) - S k := fun k hk =>
    hc₀.trans (Finset.inf'_le (fun k => S (k + 1) - S k) (Finset.mem_range.2 hk))
  refine ⟨crossTheta l S c, contDiff_crossTheta hl S c, crossTheta_add_one hSl c,
    strictMono_crossTheta hl hc hS, deriv_crossTheta_pos hl hc hS, fun t x hx => ?_⟩
  rw [crossTheta_apply hl S c t.2 hx, hSt]

/-! ### Core systems in a new parameter -/

/-- A continuous map of the line which commutes with `r ↦ r + 1` is onto. -/
theorem surjective_of_add_one {θ : ℝ → ℝ} (hθ : Continuous θ) (h1 : ∀ r, θ (r + 1) = θ r + 1) :
    Function.Surjective θ := by
  intro y
  have h0 : ∀ k : ℤ, θ k = θ 0 + k := fun k => by
    have := apply_add_intCast_of_apply_add_one h1 0 k
    rwa [zero_add, mul_one] at this
  refine mem_range_of_exists_le_of_exists_ge hθ ⟨(⌊y - θ 0⌋ : ℝ), ?_⟩ ⟨(⌈y - θ 0⌉ : ℝ), ?_⟩
  · rw [h0]
    linarith [Int.floor_le (y - θ 0)]
  · rw [h0]
    linarith [Int.le_ceil (y - θ 0)]

/-- The parameters taken by `θ` to a translate by an integer of one of the values `θ (z' t)`
are the translates by integers of the parameters `z' t`. -/
theorem exists_eq_add_intCast_comp_iff {θ : ℝ → ℝ} (h1 : ∀ r, θ (r + 1) = θ r + 1)
    (hinj : Function.Injective θ) {ι : Type*} {z z' : ι → ℝ} (hz : ∀ t, θ (z' t) = z t) (r : ℝ) :
    (∃ t, ∃ m : ℤ, θ r = z t + m) ↔ ∃ t, ∃ m : ℤ, r = z' t + m := by
  refine exists_congr fun t => exists_congr fun m => ?_
  have h2 : θ (z' t + m) = z t + m := by
    rw [apply_add_intCast_of_apply_add_one h1, mul_one, hz]
  rw [← h2]
  exact hinj.eq_iff

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- **A change of parameter does not change the span**: the framed links with the cores
`c i ∘ θ` span the same submodule of the skein module as those with the cores `c i`, when the
change of parameter `θ` is smooth with positive derivative and commutes with `r ↦ r + 1`. -/
theorem coreSpan_comp_reparam [IsManifold I ∞ M] [T2Space M] (o : Manifold.Orientation I M)
    (R : Type*) [CommRing R] (A : Rˣ) {n : ℕ} {c : Fin n → ℝ → M} (hc : IsCoreSystem I c)
    {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) (h1 : ∀ r, θ (r + 1) = θ r + 1)
    (hθ' : ∀ r, 0 < deriv θ r) :
    coreSpan o R A (fun i r => c i (θ r)) = coreSpan o R A c := by
  refine coreSpan_eq_of_iUnion_range_eq o R A
    (hc.comp_reparam (ρ := fun _ => θ) (fun _ => hθ) (fun _ => h1) fun _ => hθ') hc ?_
  refine Set.iUnion_congr fun i => ?_
  exact (surjective_of_add_one hθ.continuous h1).range_comp (c i)

end Skein.Fibred
