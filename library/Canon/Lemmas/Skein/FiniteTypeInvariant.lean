/-
The order of a finite type invariant of framed links, and invariants of order zero.
-/
import Canon.Skein.FiniteTypeInvariant
import Canon.Lemmas.Skein.VassilievFiltration

/-!
# The order of a finite type invariant

The order of a function on the isotopy classes of framed links is at most `n` exactly when its
linear extension vanishes on `V_{n + 1}(M)`; a function is a finite type invariant exactly when
its order is finite, and then the order is the smallest `n` of this kind.  The functions of
order zero are those that do not change under a change of crossing; the constant functions and
the function that tells the empty link from the other links are of this kind.  The finite type
invariants form a vector space.  In `ℝ³` the Kauffman bracket at `A = 2` is not a finite type
invariant.

## Main results

* `Skein.finiteTypeOrder_le_iff`: the order is at most `n` exactly when `V_{n + 1}(M)` lies in
  the kernel.
* `Skein.isFiniteTypeInvariant_iff`: finite type means finite order.
* `Skein.IsFiniteTypeInvariant.exists_finiteTypeOrder_eq`: the order is the smallest `n`.
* `Skein.finiteTypeOrder_eq_zero_iff`: order zero.
* `Skein.IsFiniteTypeInvariant.add`, `Skein.IsFiniteTypeInvariant.smul`: the vector space.
* `Skein.not_isFiniteTypeInvariant_bracketClass`, `Skein.finiteTypeOrder_bracketClass`: the
  Kauffman bracket at `A = 2` is not of finite type.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

open KauffmanSphere (E3)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [T2Space M] [IsManifold I ∞ M]
  {f g : LinkClass I M → ℂ} {n : ℕ}

/-! ### The order -/

/-- The order of a function is at most `n` exactly when its linear extension vanishes on
`V_{n + 1}(M)`. -/
theorem finiteTypeOrder_le_iff :
    finiteTypeOrder I M f ≤ n ↔
      vassilievFiltration I M (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ f) := by
  constructor
  · intro h
    by_contra hn
    have h1 : ((n + 1 : ℕ) : ℕ∞) ≤ finiteTypeOrder I M f := le_iInf₂ fun m hm => by
      rw [Nat.cast_le]
      by_contra hlt
      exact hn ((vassilievFiltration_antitone I M (by omega : m + 1 ≤ n + 1)).trans hm)
    have h2 := h1.trans h
    rw [Nat.cast_le] at h2
    omega
  · exact fun h => iInf₂_le n h

/-- A function is a finite type invariant exactly when its order is finite. -/
theorem isFiniteTypeInvariant_iff : IsFiniteTypeInvariant I M f ↔ finiteTypeOrder I M f ≠ ⊤ := by
  constructor
  · rintro ⟨n, hn⟩
    exact ne_top_of_le_ne_top (ENat.natCast_ne_top n) (finiteTypeOrder_le_iff.2 hn)
  · intro h
    obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 h
    exact ⟨n, finiteTypeOrder_le_iff.1 hn.symm.le⟩

/-- The order of a finite type invariant is the smallest integer `n` such that its linear
extension vanishes on `V_{n + 1}(M)`. -/
theorem IsFiniteTypeInvariant.exists_finiteTypeOrder_eq (h : IsFiniteTypeInvariant I M f) :
    ∃ n : ℕ, finiteTypeOrder I M f = n ∧
      vassilievFiltration I M (n + 1) ≤ LinearMap.ker (Finsupp.linearCombination ℂ f) ∧
      ∀ m : ℕ, vassilievFiltration I M (m + 1) ≤
        LinearMap.ker (Finsupp.linearCombination ℂ f) → n ≤ m := by
  obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.1 (isFiniteTypeInvariant_iff.1 h)
  refine ⟨n, hn.symm, finiteTypeOrder_le_iff.1 hn.symm.le, fun m hm => ?_⟩
  have h1 := finiteTypeOrder_le_iff.2 hm
  rw [← hn, Nat.cast_le] at h1
  exact h1

/-- A function is of order zero exactly when it does not change under a change of crossing: it
takes the same value on the two resolutions of every singular link with one double point. -/
theorem finiteTypeOrder_eq_zero_iff :
    finiteTypeOrder I M f = 0 ↔
      ∀ K : DecoratedSingularLink I M 1, f (K.resolution fun _ => true).isotopyClass =
        f (K.resolution fun _ => false).isotopyClass := by
  rw [← vassilievFiltration_one_le_ker_iff, ← nonpos_iff_eq_zero]
  exact finiteTypeOrder_le_iff (n := 0)

/-- The constant functions are finite type invariants of order zero. -/
theorem finiteTypeOrder_const (c : ℂ) : finiteTypeOrder I M (fun _ => c) = 0 :=
  finiteTypeOrder_eq_zero_iff.2 fun _ => rfl

open Classical in
/-- The function which is `1` on the empty link and `0` on the other links is a finite type
invariant of order zero: a link with a crossing is not empty. -/
theorem finiteTypeOrder_emptyIndicator :
    finiteTypeOrder I M
      (fun c => if c = (∅ : FramedLink I M).isotopyClass then (1 : ℂ) else 0) = 0 :=
  finiteTypeOrder_eq_zero_iff.2 fun K => by
    rw [if_neg (K.isotopyClass_resolution_ne_empty _),
      if_neg (K.isotopyClass_resolution_ne_empty _)]

/-- Outside dimension three every function is a finite type invariant of order zero. -/
theorem finiteTypeOrder_eq_zero_of_finrank_ne (h : Module.finrank ℝ E ≠ 3)
    (f : LinkClass I M → ℂ) : finiteTypeOrder I M f = 0 :=
  finiteTypeOrder_eq_zero_iff.2 fun K => absurd K.finrank_eq_three h

/-! ### The vector space of finite type invariants -/

/-- The linear extension of a sum of two functions is the sum of their linear extensions. -/
theorem linearCombination_add_apply (f g : LinkClass I M → ℂ) (x : LinkClass I M →₀ ℂ) :
    Finsupp.linearCombination ℂ (f + g) x =
      Finsupp.linearCombination ℂ f x + Finsupp.linearCombination ℂ g x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, map_add, hx, hy]; ring
  | single a c => simp [mul_add]

/-- The linear extension of a multiple of a function is the multiple of its linear
extension. -/
theorem linearCombination_smul_apply (c : ℂ) (f : LinkClass I M → ℂ) (x : LinkClass I M →₀ ℂ) :
    Finsupp.linearCombination ℂ (c • f) x = c * Finsupp.linearCombination ℂ f x := by
  induction x using Finsupp.induction_linear with
  | zero => simp
  | add x y hx hy => rw [map_add, map_add, hx, hy]; ring
  | single a d => simp [mul_left_comm]

/-- The order of a sum of two functions is at most the larger of their orders. -/
theorem finiteTypeOrder_add_le (f g : LinkClass I M → ℂ) :
    finiteTypeOrder I M (f + g) ≤ max (finiteTypeOrder I M f) (finiteTypeOrder I M g) := by
  by_cases hf : finiteTypeOrder I M f = ⊤
  · rw [hf, max_eq_left le_top]
    exact le_top
  by_cases hg : finiteTypeOrder I M g = ⊤
  · rw [hg, max_eq_right le_top]
    exact le_top
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hf
  obtain ⟨b, hb⟩ := ENat.ne_top_iff_exists.1 hg
  have hfa := finiteTypeOrder_le_iff.1 ha.symm.le
  have hgb := finiteTypeOrder_le_iff.1 hb.symm.le
  rcases le_total a b with hab | hab
  · rw [← ha, ← hb, max_eq_right (Nat.cast_le.2 hab), finiteTypeOrder_le_iff]
    intro x hx
    have h1 := vassilievFiltration_antitone I M (by omega : a + 1 ≤ b + 1) hx
    rw [LinearMap.mem_ker, linearCombination_add_apply, LinearMap.mem_ker.1 (hfa h1),
      LinearMap.mem_ker.1 (hgb hx), add_zero]
  · rw [← ha, ← hb, max_eq_left (Nat.cast_le.2 hab), finiteTypeOrder_le_iff]
    intro x hx
    have h2 := vassilievFiltration_antitone I M (by omega : b + 1 ≤ a + 1) hx
    rw [LinearMap.mem_ker, linearCombination_add_apply, LinearMap.mem_ker.1 (hfa hx),
      LinearMap.mem_ker.1 (hgb h2), add_zero]

/-- The order of a multiple of a function is at most the order of the function. -/
theorem finiteTypeOrder_smul_le (c : ℂ) (f : LinkClass I M → ℂ) :
    finiteTypeOrder I M (c • f) ≤ finiteTypeOrder I M f := by
  by_cases hf : finiteTypeOrder I M f = ⊤
  · rw [hf]
    exact le_top
  obtain ⟨a, ha⟩ := ENat.ne_top_iff_exists.1 hf
  have hfa := finiteTypeOrder_le_iff.1 ha.symm.le
  rw [← ha, finiteTypeOrder_le_iff]
  intro x hx
  rw [LinearMap.mem_ker, linearCombination_smul_apply, LinearMap.mem_ker.1 (hfa hx), mul_zero]

/-- The sum of two finite type invariants is a finite type invariant. -/
theorem IsFiniteTypeInvariant.add (hf : IsFiniteTypeInvariant I M f)
    (hg : IsFiniteTypeInvariant I M g) : IsFiniteTypeInvariant I M (f + g) := by
  rw [isFiniteTypeInvariant_iff] at hf hg ⊢
  exact ne_top_of_le_ne_top (max_ne_top hf hg) (finiteTypeOrder_add_le f g)

/-- A multiple of a finite type invariant is a finite type invariant. -/
theorem IsFiniteTypeInvariant.smul (c : ℂ) (hf : IsFiniteTypeInvariant I M f) :
    IsFiniteTypeInvariant I M (c • f) := by
  rw [isFiniteTypeInvariant_iff] at hf ⊢
  exact ne_top_of_le_ne_top hf (finiteTypeOrder_smul_le c f)

/-! ### The Kauffman bracket -/

/-- **The Kauffman bracket at `A = 2` is not a finite type invariant** of the framed links of
`ℝ³`: its linear extension does not vanish on the element of `n` singular kinks side by
side. -/
theorem not_isFiniteTypeInvariant_bracketClass :
    ¬ IsFiniteTypeInvariant 𝓘(ℝ, E3) E3 bracketClass := by
  rintro ⟨n, hn⟩
  obtain ⟨K, hK⟩ := exists_linearCombination_bracketClass_eq_pow (n + 1)
  have h0 := LinearMap.mem_ker.1 (hn K.resolutionSum_mem)
  rw [hK] at h0
  exact pow_ne_zero (n + 1) (by norm_num) h0

/-- The order of the Kauffman bracket at `A = 2` is `⊤`. -/
theorem finiteTypeOrder_bracketClass : finiteTypeOrder 𝓘(ℝ, E3) E3 bracketClass = ⊤ := by
  by_contra h
  exact not_isFiniteTypeInvariant_bracketClass (isFiniteTypeInvariant_iff.2 h)

end Skein
