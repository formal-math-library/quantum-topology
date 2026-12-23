import Canon.NumberTheory.Automorphic.EisensteinCocycle.Shintani
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.MetricSpace.Pseudo.Lemmas
import Mathlib.Topology.Order.DenselyOrdered

open Matrix Filter Topology

namespace Shintani

/-- `c + ε > 0` for every small `ε > 0` exactly when `c ≥ 0`. -/
theorem eventually_nhdsGT_add_pos_iff (c : ℝ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < c + ε) ↔ 0 ≤ c := by
  constructor
  · intro h
    by_contra hc
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < -c :=
      Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    obtain ⟨ε, h1, h2⟩ := (h.and h2).exists
    linarith
  · intro hc
    exact eventually_nhdsWithin_of_forall fun ε (hε : 0 < ε) => by linarith

/-- `c + ε < 0` for every small `ε > 0` exactly when `c < 0`. -/
theorem eventually_nhdsGT_add_neg_iff (c : ℝ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), c + ε < 0) ↔ c < 0 := by
  constructor
  · intro h
    by_contra hc
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε :=
      eventually_nhdsWithin_of_forall fun ε hε => hε
    obtain ⟨ε, h1, h2⟩ := (h.and h2).exists
    linarith
  · intro hc
    have h2 : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ε < -c :=
      Eventually.filter_mono nhdsWithin_le_nhds (eventually_lt_nhds (by linarith))
    exact h2.mono fun ε hε => by linarith

/-- `p + εq > 0` for every small `ε > 0` exactly when `(p, q)` is lexicographically positive. -/
theorem eventually_nhdsGT_lex (p q : ℝ) :
    (∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < p + ε * q) ↔ 0 < p ∨ (p = 0 ∧ 0 < q) := by
  have ht : Tendsto (fun ε : ℝ => p + ε * q) (𝓝[>] 0) (𝓝 p) := by
    have : Tendsto (fun ε : ℝ => p + ε * q) (𝓝 0) (𝓝 (p + 0 * q)) :=
      tendsto_const_nhds.add (tendsto_id.mul tendsto_const_nhds)
    simpa using this.mono_left nhdsWithin_le_nhds
  have hpos : ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 < ε := self_mem_nhdsWithin
  constructor
  · intro h
    rcases lt_trichotomy p 0 with hp | hp | hp
    · obtain ⟨ε, h1, h2⟩ := (h.and (ht.eventually (gt_mem_nhds hp))).exists
      linarith
    · refine Or.inr ⟨hp, ?_⟩
      obtain ⟨ε, h1, h2⟩ := (h.and hpos).exists
      subst hp
      by_contra hq
      nlinarith
    · exact Or.inl hp
  · rintro (hp | ⟨rfl, hq⟩)
    · exact ht.eventually (lt_mem_nhds hp)
    · filter_upwards [hpos] with ε hε
      nlinarith

/-- A rate `r t → 0` along a filter gives `α + (r t)β → α`. -/
theorem tendsto_affine_of_tendsto {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (α β : ℝ) :
    Tendsto (fun t => α + r t * β) l (𝓝 α) := by
  simpa using tendsto_const_nhds.add (hr.mul_const β)

/-- The real `ε` of the point perturbation tends to `0`. -/
theorem tendsto_nhdsGT_id : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
  tendsto_id.mono_left nhdsWithin_le_nhds

/-- The real `ε` of the point perturbation is positive. -/
theorem eventually_nhdsGT_pos : ∀ᶠ ε : ℝ in 𝓝[>] 0, 0 < ε :=
  self_mem_nhdsWithin

/-- A lexicographically positive `(α, β)` makes `α + rβ` positive eventually, for a positive
rate `r → 0`. -/
theorem eventually_pos_of_lex {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hpos : ∀ᶠ t in l, 0 < r t) (α β : ℝ) (h : 0 < α ∨ (α = 0 ∧ 0 < β)) :
    ∀ᶠ t in l, 0 < α + r t * β := by
  rcases h with h | ⟨rfl, h⟩
  · exact (tendsto_affine_of_tendsto hr α β).eventually (lt_mem_nhds h)
  · filter_upwards [hpos] with t ht
    nlinarith

/-- The converse direction of `eventually_pos_of_lex`. -/
theorem eventually_not_pos_of_not_lex {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hpos : ∀ᶠ t in l, 0 < r t) (α β : ℝ)
    (h : ¬(0 < α ∨ (α = 0 ∧ 0 < β))) :
    ∀ᶠ t in l, ¬0 < α + r t * β := by
  push Not at h
  obtain ⟨hα, h⟩ := h
  rcases hα.lt_or_eq with hα | rfl
  · filter_upwards [(tendsto_affine_of_tendsto hr α β).eventually (gt_mem_nhds hα)] with t ht
    exact not_lt.mpr ht.le
  · have hβ := h rfl
    filter_upwards [hpos] with t ht
    push Not
    nlinarith

/-- The rate `δ` of the first position tends to `0`. -/
theorem tendsto_ratCast : Tendsto (fun δ : ℚ => (δ : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  simpa using (Rat.continuous_coe_real.tendsto 0).mono_left nhdsWithin_le_nhds

/-- The rate `δ` of the first position is positive for `δ > 0`. -/
theorem eventually_ratCast_pos : ∀ᶠ δ : ℚ in 𝓝[>] 0, (0 : ℝ) < (δ : ℝ) :=
  eventually_nhdsWithin_of_forall fun δ (hδ : δ ∈ Set.Ioi 0) => by exact_mod_cast hδ

/-- The rate `δ²` of the second position (`δ^{n^1}`, `n = 2`) tends to `0`. -/
theorem tendsto_ratCast_sq : Tendsto (fun δ : ℚ => ((δ ^ 2 : ℚ) : ℝ)) (𝓝[>] 0) (𝓝 0) := by
  have h := ((Rat.continuous_coe_real.comp (continuous_pow 2)).tendsto (0 : ℚ)).mono_left
    (nhdsWithin_le_nhds (s := Set.Ioi 0))
  simpa [Function.comp_def] using h

/-- The rate `δ²` of the second position is positive for `δ > 0`. -/
theorem eventually_ratCast_sq_pos : ∀ᶠ δ : ℚ in 𝓝[>] 0, (0 : ℝ) < ((δ ^ 2 : ℚ) : ℝ) :=
  eventually_nhdsWithin_of_forall fun δ (hδ : δ ∈ Set.Ioi 0) => by
    have : (0 : ℚ) < δ := hδ
    exact_mod_cast pow_pos this 2

/-- A lexicographically positive `(α, β, γ, η)` makes `(α + rβ, γ + rη)` lexicographically
positive eventually, for a positive rate `r → 0`. -/
theorem eventually_lex_of_lex {ι : Type*} {l : Filter ι} {r : ι → ℝ} (hr : Tendsto r l (𝓝 0))
    (hpos : ∀ᶠ t in l, 0 < r t) (α β γ η : ℝ)
    (h : 0 < α ∨ (α = 0 ∧ (0 < β ∨ (β = 0 ∧ (0 < γ ∨ (γ = 0 ∧ 0 < η)))))) :
    ∀ᶠ t in l,
      0 < α + r t * β ∨ (α + r t * β = 0 ∧ 0 < γ + r t * η) := by
  rcases h with h | ⟨rfl, h | ⟨rfl, h | ⟨rfl, h⟩⟩⟩
  · filter_upwards [(tendsto_affine_of_tendsto hr α β).eventually (lt_mem_nhds h)] with δ hδ
    exact Or.inl hδ
  · filter_upwards [hpos] with δ hδ
    exact Or.inl (by nlinarith)
  · filter_upwards [(tendsto_affine_of_tendsto hr γ η).eventually (lt_mem_nhds h)] with δ hδ
    exact Or.inr ⟨by ring, hδ⟩
  · filter_upwards [hpos] with δ hδ
    exact Or.inr ⟨by ring, by nlinarith⟩

/-- The converse direction of `eventually_lex_of_lex`. -/
theorem eventually_not_lex_of_not_lex {ι : Type*} {l : Filter ι} {r : ι → ℝ}
    (hr : Tendsto r l (𝓝 0)) (hpos : ∀ᶠ t in l, 0 < r t) (α β γ η : ℝ)
    (h : ¬(0 < α ∨ (α = 0 ∧ (0 < β ∨ (β = 0 ∧ (0 < γ ∨ (γ = 0 ∧ 0 < η))))))) :
    ∀ᶠ t in l,
      ¬(0 < α + r t * β ∨ (α + r t * β = 0 ∧ 0 < γ + r t * η)) := by
  push Not at h
  obtain ⟨hα, h⟩ := h
  rcases hα.lt_or_eq with hα | rfl
  · filter_upwards [(tendsto_affine_of_tendsto hr α β).eventually (gt_mem_nhds hα)] with δ hδ
    push Not
    exact ⟨hδ.le, fun h => absurd h hδ.ne⟩
  obtain ⟨hβ, h⟩ := h rfl
  rcases hβ.lt_or_eq with hβ | rfl
  · filter_upwards [hpos] with δ hδ
    push Not
    exact ⟨by nlinarith, fun h => by nlinarith⟩
  obtain ⟨hγ, h⟩ := h rfl
  rcases hγ.lt_or_eq with hγ | rfl
  · filter_upwards [(tendsto_affine_of_tendsto hr γ η).eventually (gt_mem_nhds hγ)] with δ hδ
    push Not
    exact ⟨by simp, fun _ => hδ.le⟩
  · have hη := h rfl
    filter_upwards [hpos] with δ hδ
    push Not
    exact ⟨by simp, fun _ => by nlinarith⟩

/-- For `s = ±1` and `sd > 0`, the pair `d · (p, q)` is lexicographically positive exactly when
`s · (p, q)` is. -/
theorem lex_mul_iff {s d p q : ℝ} (hs : s = 1 ∨ s = -1) (hd : 0 < s * d) :
    (0 < d * p ∨ (d * p = 0 ∧ 0 < d * q)) ↔ (0 < s * p ∨ (s * p = 0 ∧ 0 < s * q)) := by
  rcases hs with rfl | rfl
  · have hd' : 0 < d := by simpa using hd
    simp only [one_mul]
    rw [mul_pos_iff_of_pos_left hd', mul_pos_iff_of_pos_left hd', mul_eq_zero,
      or_iff_right hd'.ne']
  · have hd' : d < 0 := by linarith
    constructor
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by nlinarith)
      · rcases mul_eq_zero.mp h1 with h | h
        · exact absurd h hd'.ne
        · exact Or.inr ⟨by simp [h], by nlinarith⟩
    · rintro (h | ⟨h1, h2⟩)
      · exact Or.inl (by nlinarith)
      · have hp : p = 0 := by linarith
        exact Or.inr ⟨by simp [hp], by nlinarith⟩

/-- The three signs of a real number, each with the facts `simp` needs. -/
theorem sign_cases (r : ℝ) :
    (r < 0 ∧ ¬0 < r ∧ r ≠ 0) ∨ r = 0 ∨ (0 < r ∧ ¬r < 0 ∧ r ≠ 0) := by
  rcases lt_trichotomy r 0 with h | h | h
  · exact Or.inl ⟨h, h.not_gt, h.ne⟩
  · exact Or.inr (Or.inl h)
  · exact Or.inr (Or.inr ⟨h, h.not_gt, h.ne'⟩)

/-- Small rational `δ > 0` lie in `(0, 1)`. -/
theorem eventually_lt_one : ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < δ ∧ δ < 1 :=
  Ioo_mem_nhdsGT one_pos

/-- In `ℝ¹` the open cone spanned by `a ≠ 0` is the open half-line of `a`. -/
theorem mem_openCone_fin_one_iff {v : Fin 1 → Fin 1 → ℝ} (hv : v 0 0 ≠ 0)
    (x : Fin 1 → ℝ) :
    x ∈ openCone v ↔ 0 < x 0 / v 0 0 := by
  constructor
  · rintro ⟨t, ht, rfl⟩
    simpa [hv] using ht 0
  · intro h
    refine ⟨fun _ => x 0 / v 0 0, fun _ => h, funext fun i => ?_⟩
    rw [Subsingleton.elim i 0]
    simp [hv]

/-- The lower unipotent matrix `[[1, 0], [1, 1]] ∈ GL_2(ℚ)`: its first column is `(1, 1)`, its
first row `(1, 0)`. -/
def lowerUnipotent : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![1, 0; 1, 1] (by simp [det_fin_two])

/-- The reflection `diag(−1, 1) ∈ GL_2(ℚ)`: its first column is `−e₁`, dependent on `e₁`. -/
def reflection : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![-1, 0; 0, 1] (by simp [det_fin_two])

/-- The swap `[[0, 1], [1, 0]] ∈ GL_2(ℚ)`: its first column is `e₂`. -/
def swap : GL (Fin 2) ℚ :=
  GeneralLinearGroup.mkOfDetNeZero !![0, 1; 1, 0] (by simp [det_fin_two])

/-- The signed perturbed characteristic function takes only the values `1`, `−1`, `0`. -/
theorem perturbedConeIndicator_trichotomy {n : ℕ} (Q : Fin n → ℝ) (v : Fin n → Fin n → ℚ)
    (x : Fin n → ℝ) :
    perturbedConeIndicator Q v x = 1 ∨ perturbedConeIndicator Q v x = -1 ∨
      perturbedConeIndicator Q v x = 0 := by
  unfold perturbedConeIndicator
  by_cases h : x ∈ perturbedCone Q fun i j => (v i j : ℝ)
  · rw [Set.indicator_of_mem h]
    cases SignType.sign (Matrix.of v).det <;> simp
  · simp [Set.indicator_of_notMem h]

/-- The cochain takes the value that the signed open-cone function of Hill's columns takes at
`x + εQ` for all small `δ > 0`, for all small `ε > 0`. -/
theorem cochain_eq_of_eventually {n : ℕ} [NeZero n] {Q : Fin n → ℝ}
    {A : Fin n → GL (Fin n) ℚ} {x : Fin n → ℝ} {c : ℤ} (hc : c = 1 ∨ c = -1 ∨ c = 0)
    (h : ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℚ in 𝓝[>] 0,
      perturbedConeIndicator 0 (fun i => hillColumn (δ ^ n ^ (i : ℕ)) (A i)) (x + ε • Q) = c) :
    cochain Q A x = c := by
  have key : ∀ c' : ℤ, c' ≠ c → ¬ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℚ in 𝓝[>] 0,
      perturbedConeIndicator 0 (fun i => hillColumn (δ ^ n ^ (i : ℕ)) (A i)) (x + ε • Q) = c' := by
    intro c' hne h'
    obtain ⟨ε, h1, h2⟩ := (h.and h').exists
    obtain ⟨δ, h3, h4⟩ := (h1.and h2).exists
    exact hne (h4.symm.trans h3)
  rcases hc with rfl | rfl | rfl
  · simp only [cochain]
    rw [if_pos h]
  · simp only [cochain]
    rw [if_neg (key 1 (by norm_num)), if_pos h]
  · simp only [cochain]
    rw [if_neg (key 1 (by norm_num)), if_neg (key (-1) (by norm_num))]

/-- `Q = 0` gives the signed characteristic function of the open cone. -/
theorem perturbedConeIndicator_zero {n : ℕ} (v : Fin n → Fin n → ℚ) :
    perturbedConeIndicator 0 v = Set.indicator (openCone fun i j => (v i j : ℝ))
      fun _ => ((SignType.sign (Matrix.of v).det : SignType) : ℤ) := by
  simp only [perturbedConeIndicator, perturbedCone, smul_zero, add_zero, eventually_const,
    Set.ofPred_mem_eq]

/-- When Hill's columns do not move with `δ`, the cochain is Colmez's `1_Q` of those columns. -/
theorem cochain_eq_of_const {n : ℕ} [NeZero n] (Q : Fin n → ℝ) (A : Fin n → GL (Fin n) ℚ)
    {w : Fin n → Fin n → ℚ}
    (hw : ∀ δ : ℚ, (fun i : Fin n => hillColumn (δ ^ n ^ (i : ℕ)) (A i)) = w)
    (x : Fin n → ℝ) :
    cochain Q A x = perturbedConeIndicator Q w x := by
  by_cases hx : x ∈ perturbedCone Q fun i j => (w i j : ℝ)
  · rw [perturbedConeIndicator, Set.indicator_of_mem hx]
    refine cochain_eq_of_eventually (by cases SignType.sign (Matrix.of w).det <;> simp) ?_
    filter_upwards [show ∀ᶠ ε : ℝ in 𝓝[>] 0, x + ε • Q ∈ openCone fun i j => (w i j : ℝ)
      from hx] with ε hε
    exact Eventually.of_forall fun δ => by
      rw [hw δ, perturbedConeIndicator_zero, Set.indicator_of_mem hε]
  · have hmem : ∀ c : ℤ, c ≠ 0 → ¬ ∀ᶠ ε : ℝ in 𝓝[>] 0, ∀ᶠ δ : ℚ in 𝓝[>] 0,
        perturbedConeIndicator 0 (fun i => hillColumn (δ ^ n ^ (i : ℕ)) (A i)) (x + ε • Q) =
          c := by
      intro c hc h
      refine hx (h.mono fun ε hε => ?_)
      simp only [hw, eventually_const, perturbedConeIndicator_zero] at hε
      exact Set.mem_of_indicator_ne_zero (hε ▸ hc)
    rw [perturbedConeIndicator, Set.indicator_of_notMem hx]
    simp only [cochain]
    rw [if_neg (hmem 1 one_ne_zero), if_neg (hmem (-1) (by norm_num))]

/-- In `GL_1(ℚ)` Hill's column does not move: it is the entry of the matrix. -/
theorem hillColumn_fin_one (δ : ℚ) (A : GL (Fin 1) ℚ) :
    hillColumn δ A = fun _ => (A : Matrix (Fin 1) (Fin 1) ℚ) 0 0 := by
  funext i
  rw [Subsingleton.elim i 0]
  simp [hillColumn, mulVec, dotProduct]

/-- In `GL_2(ℚ)` Hill's column is the first column plus `δ` times the second. -/
theorem hillColumn_fin_two (δ : ℚ) (A : GL (Fin 2) ℚ) :
    hillColumn δ A = ![(A : Matrix (Fin 2) (Fin 2) ℚ) 0 0 + δ * (A : Matrix (Fin 2) (Fin 2) ℚ) 0 1,
      (A : Matrix (Fin 2) (Fin 2) ℚ) 1 0 + δ * (A : Matrix (Fin 2) (Fin 2) ℚ) 1 1] := by
  funext i
  fin_cases i <;> simp [hillColumn, mulVec, dotProduct, Fin.sum_univ_two] <;> ring

/-- Hill's column of `1`. -/
theorem hillColumn_one (δ : ℚ) : hillColumn δ (1 : GL (Fin 2) ℚ) = ![1, 0] + δ • ![0, 1] := by
  rw [hillColumn_fin_two]; funext i; fin_cases i <;> simp

/-- Hill's column of `−1`. -/
theorem hillColumn_neg_one (δ : ℚ) :
    hillColumn δ (-1 : GL (Fin 2) ℚ) = ![-1, 0] + δ • ![0, -1] := by
  rw [hillColumn_fin_two]; funext i; fin_cases i <;> simp

/-- Hill's column of `diag(−1, 1)`. -/
theorem hillColumn_reflection (δ : ℚ) :
    hillColumn δ reflection = ![-1, 0] + δ • ![0, 1] := by
  rw [hillColumn_fin_two]; funext i; fin_cases i <;> simp [reflection]

/-- Hill's column of the swap. -/
theorem hillColumn_swap (δ : ℚ) : hillColumn δ swap = ![0, 1] + δ • ![1, 0] := by
  rw [hillColumn_fin_two]; funext i; fin_cases i <;> simp [swap]

/-- Hill's column of `[[1, 0], [1, 1]]`. -/
theorem hillColumn_lowerUnipotent (δ : ℚ) :
    hillColumn δ lowerUnipotent = ![1, 1] + δ • ![0, 1] := by
  rw [hillColumn_fin_two]; funext i; fin_cases i <;> simp [lowerUnipotent]

/-- Cramer's rule for the open cone of `ℝ²` spanned by two independent vectors. -/
theorem mem_openCone_fin_two_iff {v : Fin 2 → Fin 2 → ℝ}
    (hd : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ openCone v ↔
      0 < (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (x 0 * v 1 1 - x 1 * v 1 0) ∧
        0 < (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * x 1 - v 0 1 * x 0) := by
  set d := v 0 0 * v 1 1 - v 0 1 * v 1 0 with hd_def
  constructor
  · rintro ⟨t, ht, rfl⟩
    simp only [Fin.sum_univ_two, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    have h0 := ht 0
    have h1 := ht 1
    constructor
    · rw [show d * ((t 0 * v 0 0 + t 1 * v 1 0) * v 1 1 - (t 0 * v 0 1 + t 1 * v 1 1) * v 1 0)
        = t 0 * d ^ 2 by rw [hd_def]; ring]
      positivity
    · rw [show d * (v 0 0 * (t 0 * v 0 1 + t 1 * v 1 1) - v 0 1 * (t 0 * v 0 0 + t 1 * v 1 0))
        = t 1 * d ^ 2 by rw [hd_def]; ring]
      positivity
  · rintro ⟨h1, h2⟩
    have key : ∀ p : ℝ, 0 < d * p → 0 < p / d := fun p hp => by
      rcases mul_pos_iff.mp hp with ⟨a, b⟩ | ⟨a, b⟩
      · exact div_pos b a
      · exact div_pos_of_neg_of_neg b a
    refine ⟨![(x 0 * v 1 1 - x 1 * v 1 0) / d, (v 0 0 * x 1 - v 0 1 * x 0) / d],
      fun i => ?_, ?_⟩
    · fin_cases i
      · exact key _ h1
      · exact key _ h2
    · funext j
      fin_cases j <;>
        · simp only [Fin.sum_univ_two, Finset.sum_apply, Pi.smul_apply, smul_eq_mul]
          simp
          field_simp
          rw [hd_def]
          ring

/-- The `Q`-perturbed cone of `ℝ²`: two sign conditions, each decided lexicographically. -/
theorem mem_perturbedCone_fin_two_iff (Q : Fin 2 → ℝ) {v : Fin 2 → Fin 2 → ℝ}
    (hd : v 0 0 * v 1 1 - v 0 1 * v 1 0 ≠ 0) (x : Fin 2 → ℝ) :
    x ∈ perturbedCone Q v ↔
      (0 < (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (x 0 * v 1 1 - x 1 * v 1 0) ∨
        ((v 0 0 * v 1 1 - v 0 1 * v 1 0) * (x 0 * v 1 1 - x 1 * v 1 0) = 0 ∧
          0 < (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (Q 0 * v 1 1 - Q 1 * v 1 0))) ∧
      (0 < (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * x 1 - v 0 1 * x 0) ∨
        ((v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * x 1 - v 0 1 * x 0) = 0 ∧
          0 < (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * Q 1 - v 0 1 * Q 0))) := by
  have e1 : ∀ ε : ℝ, (v 0 0 * v 1 1 - v 0 1 * v 1 0) *
        ((x + ε • Q) 0 * v 1 1 - (x + ε • Q) 1 * v 1 0) =
      (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (x 0 * v 1 1 - x 1 * v 1 0) +
        ε * ((v 0 0 * v 1 1 - v 0 1 * v 1 0) * (Q 0 * v 1 1 - Q 1 * v 1 0)) := fun ε => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have e2 : ∀ ε : ℝ, (v 0 0 * v 1 1 - v 0 1 * v 1 0) *
        (v 0 0 * (x + ε • Q) 1 - v 0 1 * (x + ε • Q) 0) =
      (v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * x 1 - v 0 1 * x 0) +
        ε * ((v 0 0 * v 1 1 - v 0 1 * v 1 0) * (v 0 0 * Q 1 - v 0 1 * Q 0)) := fun ε => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  simp only [perturbedCone, Set.mem_ofPred_eq, mem_openCone_fin_two_iff hd, e1, e2,
    eventually_and, eventually_nhdsGT_lex]

/-- `1_Q` of the two vectors `a + δa'` and `b + ρb'`, the determinant having sign `s`. -/
theorem perturbedConeIndicator_fin_two_affine (Q : Fin 2 → ℝ) (x : Fin 2 → ℝ)
    {a a' b b' : Fin 2 → ℚ} {s : ℤ} (hs : s = 1 ∨ s = -1) (δ ρ : ℚ)
    (hd : 0 < (s : ℚ) *
      ((a 0 + δ * a' 0) * (b 1 + ρ * b' 1) - (a 1 + δ * a' 1) * (b 0 + ρ * b' 0))) :
    perturbedConeIndicator Q ![a + δ • a', b + ρ • b'] x =
      if (0 < s * (x 0 * b 1 - x 1 * b 0) + ρ * (s * (x 0 * b' 1 - x 1 * b' 0)) ∨
          (s * (x 0 * b 1 - x 1 * b 0) + ρ * (s * (x 0 * b' 1 - x 1 * b' 0)) = 0 ∧
            0 < s * (Q 0 * b 1 - Q 1 * b 0) + ρ * (s * (Q 0 * b' 1 - Q 1 * b' 0)))) ∧
        (0 < s * (a 0 * x 1 - a 1 * x 0) + δ * (s * (a' 0 * x 1 - a' 1 * x 0)) ∨
          (s * (a 0 * x 1 - a 1 * x 0) + δ * (s * (a' 0 * x 1 - a' 1 * x 0)) = 0 ∧
            0 < s * (a 0 * Q 1 - a 1 * Q 0) + δ * (s * (a' 0 * Q 1 - a' 1 * Q 0))))
      then s else 0 := by
  have hs' : (s : ℝ) = 1 ∨ (s : ℝ) = -1 := by rcases hs with rfl | rfl <;> simp
  have hdR : (0 : ℝ) < s * ((a 0 + δ * a' 0) * (b 1 + ρ * b' 1) -
      (a 1 + δ * a' 1) * (b 0 + ρ * b' 0)) := by exact_mod_cast hd
  have hv : (fun i j => ((![a + δ • a', b + ρ • b'] : Fin 2 → Fin 2 → ℚ) i j : ℝ)) =
      ![![(a 0 + δ * a' 0 : ℝ), a 1 + δ * a' 1], ![b 0 + ρ * b' 0, b 1 + ρ * b' 1]] := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp
  have hsign : ((SignType.sign (Matrix.of ![a + δ • a', b + ρ • b']).det : SignType) : ℤ)
      = s := by
    rw [det_fin_two]
    simp only [of_apply, Matrix.cons_val_zero, Matrix.cons_val_one, Pi.add_apply,
      Pi.smul_apply, smul_eq_mul]
    rcases hs with rfl | rfl
    · rw [sign_pos (by simpa using hd)]; rfl
    · rw [sign_neg (by simp at hd; linarith)]; rfl
  have hd0 : ((a 0 + δ * a' 0 : ℝ) * (b 1 + ρ * b' 1) - (a 1 + δ * a' 1) * (b 0 + ρ * b' 0))
      ≠ 0 := by
    intro h
    rw [h, mul_zero] at hdR
    exact lt_irrefl _ hdR
  unfold perturbedConeIndicator
  rw [hv]
  split_ifs with hC
  · rw [Set.indicator_of_mem, hsign]
    rw [mem_perturbedCone_fin_two_iff Q (by simpa using hd0)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [lex_mul_iff hs' hdR, lex_mul_iff hs' hdR]
    convert hC using 4 <;> ring
  · rw [Set.indicator_of_notMem]
    rw [mem_perturbedCone_fin_two_iff Q (by simpa using hd0)]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    rw [lex_mul_iff hs' hdR, lex_mul_iff hs' hdR]
    convert hC using 5 <;> ring

/-- The open-cone case `Q = 0` of `perturbedConeIndicator_fin_two_affine`, at a point `y`. -/
theorem perturbedConeIndicator_zero_fin_two_affine (y : Fin 2 → ℝ)
    {a a' b b' : Fin 2 → ℚ} {s : ℤ} (hs : s = 1 ∨ s = -1) (δ ρ : ℚ)
    (hd : 0 < (s : ℚ) *
      ((a 0 + δ * a' 0) * (b 1 + ρ * b' 1) - (a 1 + δ * a' 1) * (b 0 + ρ * b' 0))) :
    perturbedConeIndicator 0 ![a + δ • a', b + ρ • b'] y =
      if 0 < s * (y 0 * b 1 - y 1 * b 0) + ρ * (s * (y 0 * b' 1 - y 1 * b' 0)) ∧
        0 < s * (a 0 * y 1 - a 1 * y 0) + δ * (s * (a' 0 * y 1 - a' 1 * y 0))
      then s else 0 := by
  rw [perturbedConeIndicator_fin_two_affine 0 y hs δ ρ hd]
  simp only [Pi.zero_apply, zero_mul, mul_zero, sub_self, add_zero, lt_self_iff_false, and_false,
    or_false]

/-- The `GL_2(ℚ)` cochain reads Hill's column of `A` at rate `δ` and that of `B` at rate `δ²`. -/
theorem cochain_fin_two_columns (A B : GL (Fin 2) ℚ) {a a' b b' : Fin 2 → ℚ}
    (hA : ∀ δ : ℚ, hillColumn δ A = a + δ • a') (hB : ∀ δ : ℚ, hillColumn δ B = b + δ • b')
    (δ : ℚ) :
    (fun i : Fin 2 => hillColumn (δ ^ 2 ^ (i : ℕ)) (![A, B] i)) =
      ![a + δ • a', b + δ ^ 2 • b'] := by
  funext i
  fin_cases i
  · simpa using hA δ
  · simpa using hB (δ ^ 2)

/-- The `GL_2(ℚ)` cochain at `(A, B)`, when the determinant of Hill's columns (rates `δ`, `δ²`)
eventually has sign `s`: two lexicographic sign conditions, read in the order of the
infinitesimals: the point `x`, then `Q` (the larger infinitesimal `ε`), then the rate at `x`,
then the rate at `Q`. -/
theorem cochain_fin_two_apply (Q : Fin 2 → ℝ) (A B : GL (Fin 2) ℚ)
    (x : Fin 2 → ℝ) {a a' b b' : Fin 2 → ℚ} (hA : ∀ δ : ℚ, hillColumn δ A = a + δ • a')
    (hB : ∀ δ : ℚ, hillColumn δ B = b + δ • b') {s : ℤ} (hs : s = 1 ∨ s = -1)
    (hd : ∀ᶠ δ : ℚ in 𝓝[>] 0, 0 < (s : ℚ) *
      ((a 0 + δ * a' 0) * (b 1 + δ ^ 2 * b' 1) - (a 1 + δ * a' 1) * (b 0 + δ ^ 2 * b' 0))) :
    cochain Q ![A, B] x =
      if (0 < s * (x 0 * b 1 - x 1 * b 0) ∨ (s * (x 0 * b 1 - x 1 * b 0) = 0 ∧
            (0 < s * (Q 0 * b 1 - Q 1 * b 0) ∨ (s * (Q 0 * b 1 - Q 1 * b 0) = 0 ∧
              (0 < s * (x 0 * b' 1 - x 1 * b' 0) ∨ (s * (x 0 * b' 1 - x 1 * b' 0) = 0 ∧
                0 < s * (Q 0 * b' 1 - Q 1 * b' 0))))))) ∧
          (0 < s * (a 0 * x 1 - a 1 * x 0) ∨ (s * (a 0 * x 1 - a 1 * x 0) = 0 ∧
            (0 < s * (a 0 * Q 1 - a 1 * Q 0) ∨ (s * (a 0 * Q 1 - a 1 * Q 0) = 0 ∧
              (0 < s * (a' 0 * x 1 - a' 1 * x 0) ∨ (s * (a' 0 * x 1 - a' 1 * x 0) = 0 ∧
                0 < s * (a' 0 * Q 1 - a' 1 * Q 0)))))))
      then s else 0 := by
  apply cochain_eq_of_eventually (by split_ifs <;> rcases hs with rfl | rfl <;> simp)
  simp only [cochain_fin_two_columns A B hA hB]
  have inner : ∀ y : Fin 2 → ℝ, ∀ᶠ δ : ℚ in 𝓝[>] 0,
      perturbedConeIndicator 0 ![a + δ • a', b + δ ^ 2 • b'] y =
        if (0 < s * (y 0 * b 1 - y 1 * b 0) ∨ (s * (y 0 * b 1 - y 1 * b 0) = 0 ∧
              0 < s * (y 0 * b' 1 - y 1 * b' 0))) ∧
            (0 < s * (a 0 * y 1 - a 1 * y 0) ∨ (s * (a 0 * y 1 - a 1 * y 0) = 0 ∧
              0 < s * (a' 0 * y 1 - a' 1 * y 0)))
        then s else 0 := by
    intro y
    split_ifs with hC
    · filter_upwards [hd, eventually_pos_of_lex tendsto_ratCast_sq eventually_ratCast_sq_pos
        _ _ hC.1, eventually_pos_of_lex tendsto_ratCast eventually_ratCast_pos _ _ hC.2]
        with δ hδ h1 h2
      rw [perturbedConeIndicator_zero_fin_two_affine y hs δ (δ ^ 2) hδ, if_pos ⟨h1, h2⟩]
    · rcases not_and_or.mp hC with h | h
      · filter_upwards [hd, eventually_not_pos_of_not_lex tendsto_ratCast_sq
          eventually_ratCast_sq_pos _ _ h] with δ hδ h1
        rw [perturbedConeIndicator_zero_fin_two_affine y hs δ (δ ^ 2) hδ,
          if_neg fun h' => h1 h'.1]
      · filter_upwards [hd, eventually_not_pos_of_not_lex tendsto_ratCast eventually_ratCast_pos
          _ _ h] with δ hδ h1
        rw [perturbedConeIndicator_zero_fin_two_affine y hs δ (δ ^ 2) hδ,
          if_neg fun h' => h1 h'.2]
  have l1 : ∀ (u : Fin 2 → ℚ) (ε : ℝ), s * ((x + ε • Q) 0 * u 1 - (x + ε • Q) 1 * u 0) =
      s * (x 0 * u 1 - x 1 * u 0) + ε * (s * (Q 0 * u 1 - Q 1 * u 0)) := fun u ε => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  have l2 : ∀ (u : Fin 2 → ℚ) (ε : ℝ), s * (u 0 * (x + ε • Q) 1 - u 1 * (x + ε • Q) 0) =
      s * (u 0 * x 1 - u 1 * x 0) + ε * (s * (u 0 * Q 1 - u 1 * Q 0)) := fun u ε => by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    ring
  split_ifs with hC
  · filter_upwards [eventually_lex_of_lex tendsto_nhdsGT_id eventually_nhdsGT_pos
      _ _ _ _ hC.1, eventually_lex_of_lex tendsto_nhdsGT_id eventually_nhdsGT_pos
      _ _ _ _ hC.2] with ε h1 h2
    filter_upwards [inner (x + ε • Q)] with δ hδ
    rw [hδ, l1, l1, l2, l2, if_pos ⟨h1, h2⟩]
  · rcases not_and_or.mp hC with h | h
    · filter_upwards [eventually_not_lex_of_not_lex tendsto_nhdsGT_id eventually_nhdsGT_pos
        _ _ _ _ h] with ε h1
      filter_upwards [inner (x + ε • Q)] with δ hδ
      rw [hδ, l1, l1, l2, l2, if_neg fun h' => h1 h'.1]
    · filter_upwards [eventually_not_lex_of_not_lex tendsto_nhdsGT_id eventually_nhdsGT_pos
        _ _ _ _ h] with ε h1
      filter_upwards [inner (x + ε • Q)] with δ hδ
      rw [hδ, l1, l1, l2, l2, if_neg fun h' => h1 h'.2]

/-- The open cone of `ℝ¹` spanned by `1` omits its apex `0` and contains `1`.
Catalogue: nt-def-shintani-cocycle. -/
theorem openCone_fin_one_test :
    (0 : Fin 1 → ℝ) ∉ openCone (fun _ _ => 1) ∧
      (1 : Fin 1 → ℝ) ∈ openCone (fun _ _ => 1) := by
  refine ⟨?_, fun _ => 1, fun _ => one_pos, funext fun i => by simp⟩
  rintro ⟨t, ht, h⟩
  have h0 := congrFun h 0
  simp at h0
  linarith [ht 0]

/-- Perturbed by `Q = 1`, the cone of `ℝ¹` spanned by `1` is the closed half-line
`x ≥ 0`; the apex, on the side `Q` points into, is included.
Catalogue: nt-def-shintani-cocycle. -/
theorem perturbedCone_fin_one_pos :
    perturbedCone (1 : Fin 1 → ℝ) (fun _ _ => 1) = {x | 0 ≤ x 0} := by
  ext x
  simp only [perturbedCone, Set.mem_ofPred_eq,
    mem_openCone_fin_one_iff (v := fun _ _ => (1 : ℝ)) one_ne_zero]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, div_one]
  exact eventually_nhdsGT_add_pos_iff _

/-- Perturbed by `Q = 1`, the cone of `ℝ¹` spanned by `−1` is the open half-line
`x < 0`; the apex, which `Q` pushes out of the cone, is excluded.
Catalogue: nt-def-shintani-cocycle. -/
theorem perturbedCone_fin_one_neg :
    perturbedCone (1 : Fin 1 → ℝ) (fun _ _ => -1) = {x | x 0 < 0} := by
  ext x
  simp only [perturbedCone, Set.mem_ofPred_eq,
    mem_openCone_fin_one_iff (v := fun _ _ => (-1 : ℝ)) (by norm_num)]
  simp only [Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul, mul_one, div_neg, div_one,
    neg_pos]
  exact eventually_nhdsGT_add_neg_iff _

/-- Agreement with `Set.indicator`: in `ℝ¹` with `Q = 1`, `1_Q(1)` is the indicator of `x ≥ 0`.
Catalogue: nt-def-shintani-cocycle. -/
theorem perturbedConeIndicator_fin_one_pos :
    perturbedConeIndicator (1 : Fin 1 → ℝ) (fun _ _ => 1) =
      fun x => Set.indicator (Set.Ici (0 : ℝ)) 1 (x 0) := by
  funext x
  by_cases h : 0 ≤ x 0 <;>
    simp [perturbedConeIndicator, Set.indicator, perturbedCone_fin_one_pos, h]

/-- In `ℝ¹` with `Q = 1`, `1_Q(−1) = −1_{x < 0}`; the value is the sign `−1` of
`det(−1)`, not `1`.
Catalogue: nt-def-shintani-cocycle. -/
theorem perturbedConeIndicator_fin_one_neg :
    perturbedConeIndicator (1 : Fin 1 → ℝ) (fun _ _ => -1) =
      fun x => -Set.indicator (Set.Iio (0 : ℝ)) 1 (x 0) := by
  funext x
  have hs : SignType.sign (-1 : ℚ) = -1 := sign_neg (by norm_num)
  by_cases h : x 0 < 0 <;>
    simp [perturbedConeIndicator, Set.indicator, perturbedCone_fin_one_neg, h, hs]

/-- Hill's column of `[[1, 0], [1, 1]]` at `δ = 1/2` is `(1, 0) + (1/2)(0, 1)`, i.e.
`(1, 3/2)`: first column plus `δ` times the second. The first row would give `(3/2, 1/2)`.
Catalogue: nt-def-shintani-cocycle. -/
theorem hillColumn_lowerUnipotent_half : hillColumn (1 / 2) lowerUnipotent = ![1, 3 / 2] := by
  funext i
  fin_cases i <;> simp [hillColumn, mulVec, dotProduct, Fin.sum_univ_two, lowerUnipotent] <;>
    norm_num

/-- The cochain of `GL_1(ℚ)` at `(1)` reads the cone of `1`. -/
theorem cochain_fin_one_one :
    cochain (1 : Fin 1 → ℝ) (fun _ => 1) = perturbedConeIndicator 1 fun _ _ => 1 := by
  funext x
  exact cochain_eq_of_const _ _ (fun δ => by funext i j; simp [hillColumn_fin_one]) x

/-- The cochain of `GL_1(ℚ)` at `(−1)` reads the cone of `−1`. -/
theorem cochain_fin_one_neg_one :
    cochain (1 : Fin 1 → ℝ) (fun _ => -1) = perturbedConeIndicator 1 fun _ _ => -1 := by
  funext x
  exact cochain_eq_of_const _ _ (fun δ => by funext i j; simp [hillColumn_fin_one]) x

/-- Non-instance: the raw Shintani cochain of `GL_1(ℚ)` is not a cocycle on the nose. With
`Q = 1`, its coboundary at `(−1, 1)`, namely `Φ(1) − Φ(−1) = 1_{x ≥ 0} + 1_{x < 0}`, is the
constant function `1`, not `0`. This is why the cocycle is read modulo constants.
Catalogue: nt-def-shintani-cocycle. -/
theorem cochain_fin_one_coboundary :
    cochain (1 : Fin 1 → ℝ) (fun _ => 1) - cochain 1 (fun _ => -1) = 1 := by
  rw [cochain_fin_one_one, cochain_fin_one_neg_one, perturbedConeIndicator_fin_one_pos,
    perturbedConeIndicator_fin_one_neg]
  funext x
  by_cases h : 0 ≤ x 0
  · simp [Set.indicator, h, not_lt.mpr h]
  · simp [Set.indicator, h, lt_of_not_ge h]

/-- Test (column convention): in `GL_2(ℚ)` with `Q = 0`, the cochain at
`(1, [[1, 0], [1, 1]])` reads the first columns `(1, 0)` and `(1, 1)`, so its value at `(2, 1)`
is `1`. The first rows `(1, 0)` and `(1, 0)` would give `0`.
Catalogue: nt-def-shintani-cocycle. -/
theorem cochain_fin_two_column :
    cochain (0 : Fin 2 → ℝ) ![1, lowerUnipotent] ![2, 1] = 1 := by
  rw [cochain_fin_two_apply _ _ _ _ hillColumn_one hillColumn_lowerUnipotent (s := 1)
    (Or.inl rfl) (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp; nlinarith)]
  norm_num

/-- Degenerate case, resolved: the first columns `e₁` and `−e₁` of `(1, diag(−1, 1))` are
dependent, but Hill's columns `(1, δ)` and `(−1, δ²)` are not; they span the sector above both,
so the cochain is the indicator of the upper half-plane and takes the value `1` at `(0, 1)`, for
every `Q`. Using the dependent first columns alone, without Hill's perturbation, would give `0`.
Catalogue: nt-def-shintani-cocycle. -/
theorem cochain_fin_two_one_reflection (Q : Fin 2 → ℝ) :
    cochain Q ![1, reflection] ![0, 1] = 1 := by
  rw [cochain_fin_two_apply Q _ _ _ hillColumn_one hillColumn_reflection (s := 1) (Or.inl rfl)
    (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp; nlinarith)]
  simp

/-- Degenerate case, resolved by the position-dependent rate: Hill's columns of `(1, −1)` are
`(1, δ)` at rate `δ` and `(−1, −δ²)` at rate `δ²`, independent for `0 < δ < 1` with positive
determinant `δ − δ²`, so the cochain is the indicator of the upper half-plane: `1` at `(0, 1)` and
`0` at `(0, −1)`, for every `Q`. A common rate gives the columns `(1, δ)`, `(−1, −δ)`, dependent
for every `δ`, and the zero function; this is the value the relation at `(1, −1, swap)` rules out.
Catalogue: nt-def-shintani-cocycle. -/
theorem cochain_fin_two_one_neg_one (Q : Fin 2 → ℝ) :
    cochain Q ![1, -1] ![0, 1] = 1 ∧ cochain Q ![1, -1] ![0, -1] = 0 := by
  constructor <;>
  · rw [cochain_fin_two_apply Q _ _ _ hillColumn_one hillColumn_neg_one (s := 1) (Or.inl rfl)
      (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp; nlinarith)]
    norm_num

/-- Colmez's `1_Q` of the columns `e₁, e₂`, through Cramer's rule. -/
theorem perturbedConeIndicator_fin_two_basis (Q x : Fin 2 → ℝ) :
    perturbedConeIndicator Q ![![1, 0], ![0, 1]] x =
      if (0 < x 0 ∨ (x 0 = 0 ∧ 0 < Q 0)) ∧ (0 < x 1 ∨ (x 1 = 0 ∧ 0 < Q 1)) then 1 else 0 := by
  have h := perturbedConeIndicator_fin_two_affine Q x
    (a := ![1, 0]) (a' := 0) (b := ![0, 1]) (b' := 0) (s := 1) (Or.inl rfl) 0 0 (by norm_num)
  have e : (![![1, 0] + (0 : ℚ) • (0 : Fin 2 → ℚ), ![0, 1] + (0 : ℚ) • (0 : Fin 2 → ℚ)] :
      Fin 2 → Fin 2 → ℚ) = ![![1, 0], ![0, 1]] := by simp
  rw [e] at h
  rw [h]
  simp

/-- Boundary convention (Colmez's `Q` decides, not Hill's `δ`): at `(1, swap)`, first columns
`e₁, e₂` (independent), the cochain takes the value `1` at the boundary point `(1, 0)` when
`Q 1 > 0`, as Colmez's `1_Q(e₁, e₂)` does. With the limit in `ε` taken inside the limit in `δ`,
Hill's columns `(1, δ)`, `(δ², 1)` decide the point instead and the value is `0` for every `Q`.
Catalogue: nt-def-shintani-cocycle. -/
theorem cochain_one_swap_boundary (Q : Fin 2 → ℝ) (hQ : 0 < Q 1) :
    cochain Q ![1, swap] ![1, 0] = 1 ∧
      perturbedConeIndicator Q ![![1, 0], ![0, 1]] ![1, 0] = 1 := by
  rw [perturbedConeIndicator_fin_two_basis,
    cochain_fin_two_apply Q _ _ _ hillColumn_one hillColumn_swap (s := 1) (Or.inl rfl)
    (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp
        nlinarith [pow_pos h0 2, pow_pos h0 3])]
  simp [hQ]

/-- Characterisation (agreement with Colmez on independent first columns): the cochain at
`(1, swap)` is Colmez's `Q`-perturbed `1_Q(e₁, e₂)` of the first columns, on all of `ℝ²` and for
every `Q`; Hill's perturbation changes nothing here.
Catalogue: nt-def-shintani-cocycle. -/
theorem cochain_one_swap_eq_colmez (Q : Fin 2 → ℝ) :
    cochain Q ![1, swap] = perturbedConeIndicator Q ![![1, 0], ![0, 1]] := by
  funext x
  rw [perturbedConeIndicator_fin_two_basis,
    cochain_fin_two_apply Q _ _ _ hillColumn_one hillColumn_swap (s := 1) (Or.inl rfl)
    (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp
        nlinarith [pow_pos h0 2, pow_pos h0 3])]
  simp only [Int.cast_one, one_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Rat.cast_zero,
    Rat.cast_one, mul_zero, mul_one, zero_mul, sub_zero, zero_sub, neg_pos, neg_eq_zero]
  rcases sign_cases (x 0) with ⟨_, _, _⟩ | h0 | ⟨_, _, _⟩ <;>
  rcases sign_cases (x 1) with ⟨_, _, _⟩ | h1 | ⟨_, _, _⟩ <;>
  rcases sign_cases (Q 0) with ⟨_, _, _⟩ | h2 | ⟨_, _, _⟩ <;>
  rcases sign_cases (Q 1) with ⟨_, _, _⟩ | h3 | ⟨_, _, _⟩ <;>
  simp [*]

/-- Agreement with `Submodule.Quotient.mk`, and the `0`-cocycle relation for `GL_1(ℚ)`: modulo
constants, `Φ(1)` and the class `Submodule.Quotient.mk Φ(−1)` coincide, i.e. the coboundary at
`(−1, 1)` vanishes.
Catalogue: nt-def-shintani-cocycle. -/
theorem cocycle_fin_one_relation :
    cocycle (1 : Fin 1 → ℝ) (fun _ => 1) = Submodule.Quotient.mk (cochain 1 fun _ => -1) := by
  rw [cocycle, Submodule.Quotient.eq, cochain_fin_one_coboundary]
  exact Submodule.mem_span_singleton_self _

/-- The Shintani cocycle of `GL_1(ℚ)` at `(1)` is not zero: `1_{x ≥ 0}` is not constant.
Catalogue: nt-def-shintani-cocycle. -/
theorem cocycle_fin_one_ne_zero : cocycle (1 : Fin 1 → ℝ) (fun _ => 1) ≠ 0 := by
  rw [cocycle, Ne, Submodule.Quotient.mk_eq_zero, Submodule.mem_span_singleton,
    cochain_fin_one_one, perturbedConeIndicator_fin_one_pos]
  rintro ⟨a, ha⟩
  have h0 : a = 1 := by
    have := congrFun ha 0
    norm_num [Set.indicator, Pi.smul_apply, Pi.one_apply] at this
    linarith
  have h1 : a = 0 := by
    have := congrFun ha fun _ => -1
    norm_num [Set.indicator, Pi.smul_apply, Pi.one_apply] at this
    linarith
  exact one_ne_zero (h0.symm.trans h1)

/-- Characterisation (cocycle relation, `n = 2`, dependent first columns): at
`(A₀, A₁, A₂) = (1, diag(−1, 1), swap)`, first columns `e₁, −e₁, e₂`, the alternating sum
`Φ(A₁, A₂) − Φ(A₀, A₂) + Φ(A₀, A₁)` vanishes modulo constants, for every `Q` (in particular for
`Q` in general position); in fact its representative is `0`. Under a convention that does not
break the ties left by `Q` in this way, it is minus the indicator of the upper half-plane.
Catalogue: nt-def-shintani-cocycle. -/
theorem cocycle_relation_fin_two (Q : Fin 2 → ℝ) :
    cocycle Q ![reflection, swap] - cocycle Q ![1, swap] + cocycle Q ![1, reflection] = 0 := by
  simp only [cocycle, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero]
  convert Submodule.zero_mem _
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  rw [cochain_fin_two_apply Q _ _ x hillColumn_reflection hillColumn_swap (s := -1)
      (Or.inr rfl) (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp
                       nlinarith [pow_pos h0 2, pow_pos h0 3]),
    cochain_fin_two_apply Q _ _ x hillColumn_one hillColumn_swap (s := 1) (Or.inl rfl)
      (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp; nlinarith),
    cochain_fin_two_apply Q _ _ x hillColumn_one hillColumn_reflection (s := 1) (Or.inl rfl)
      (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp; nlinarith)]
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, mul_zero, mul_one, zero_mul,
    sub_zero, zero_sub, neg_neg, neg_pos, neg_eq_zero]
  rcases sign_cases (x 0) with ⟨_, _, _⟩ | h0 | ⟨_, _, _⟩ <;>
  rcases sign_cases (x 1) with ⟨_, _, _⟩ | h1 | ⟨_, _, _⟩ <;>
  rcases sign_cases (Q 0) with ⟨_, _, _⟩ | h2 | ⟨_, _, _⟩ <;>
  rcases sign_cases (Q 1) with ⟨_, _, _⟩ | h3 | ⟨_, _, _⟩ <;>
  simp [*]

/-- Characterisation (cocycle relation, `n = 2`, first columns `±e₁` of `±1`): at
`(A₀, A₁, A₂) = (1, −1, swap)` the alternating sum `Φ(−1, swap) − Φ(1, swap) + Φ(1, −1)` vanishes
modulo constants, for every `Q`; its representative is `0`. With a common rate for both
positions, `Φ(1, −1)` is `0` and the sum is minus the indicator of the upper half-plane, which is
not constant: the relation then fails at this tuple for every `Q`.
Catalogue: nt-def-shintani-cocycle. -/
theorem cocycle_relation_fin_two_one_neg_one (Q : Fin 2 → ℝ) :
    cocycle Q ![-1, swap] - cocycle Q ![1, swap] + cocycle Q ![1, -1] = 0 := by
  simp only [cocycle, ← Submodule.Quotient.mk_sub, ← Submodule.Quotient.mk_add,
    Submodule.Quotient.mk_eq_zero]
  convert Submodule.zero_mem _
  funext x
  simp only [Pi.add_apply, Pi.sub_apply, Pi.zero_apply]
  rw [cochain_fin_two_apply Q _ _ x hillColumn_neg_one hillColumn_swap (s := -1)
      (Or.inr rfl) (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp
                       nlinarith [pow_pos h0 2, pow_pos h0 3]),
    cochain_fin_two_apply Q _ _ x hillColumn_one hillColumn_swap (s := 1) (Or.inl rfl)
      (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp
          nlinarith [pow_pos h0 2, pow_pos h0 3]),
    cochain_fin_two_apply Q _ _ x hillColumn_one hillColumn_neg_one (s := 1) (Or.inl rfl)
      (by filter_upwards [eventually_lt_one] with δ ⟨h0, h1⟩; simp; nlinarith)]
  simp only [Int.cast_one, Int.cast_neg, one_mul, neg_one_mul, Matrix.cons_val_zero,
    Matrix.cons_val_one, Rat.cast_zero, Rat.cast_one, Rat.cast_neg, mul_zero, mul_one, zero_mul,
    sub_zero, zero_sub, neg_neg, neg_pos, neg_eq_zero]
  rcases sign_cases (x 0) with ⟨_, _, _⟩ | h0 | ⟨_, _, _⟩ <;>
  rcases sign_cases (x 1) with ⟨_, _, _⟩ | h1 | ⟨_, _, _⟩ <;>
  rcases sign_cases (Q 0) with ⟨_, _, _⟩ | h2 | ⟨_, _, _⟩ <;>
  rcases sign_cases (Q 1) with ⟨_, _, _⟩ | h3 | ⟨_, _, _⟩ <;>
  simp [*]

end Shintani

