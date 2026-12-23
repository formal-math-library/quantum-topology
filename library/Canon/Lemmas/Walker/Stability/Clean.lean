/-
Clean zeros of a conjugation-invariant equation on tuples of `SU(2)`.
-/
import Canon.Lemmas.SU2Rep.LiouvilleInvariance
import Canon.Lemmas.Walker.Stability.Isolated

/-!
# Clean zeros

An equation for tuples of matrices of `SU(2)`, with a parameter `t`, is given by a function `E` of
`t` and of the matrix entries.  Its solutions are permuted by conjugation.  A solution is *clean*
when to first order the equation stays solved only in the directions of conjugation.

## Main result

* `ComparisonTheorems.Walker.eventually_not_isIrreducible`: near a clean reducible solution there are only
  reducible ones.
-/

open Matrix Topology Filter Set SU2Rep
open scoped ContDiff

noncomputable section

namespace ComparisonTheorems.Walker

variable {ι : Type*} [Fintype ι] {T V : Type*} [NormedAddCommGroup T] [NormedSpace ℝ T]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

/-- The matrix entries of a tuple. -/
def entries (x : ι → specialUnitaryGroup (Fin 2) ℂ) : ι → Fin 2 → Fin 2 → ℂ :=
  fun i p q => (x i).1 p q

/-- The velocity of the matrix entries at the tuple `x` in the direction `z`, which lists the
coordinates of matrices `Z i` of `su(2)`: the entries of `Z i * x i`. -/
def entryVelocity (x : ι → specialUnitaryGroup (Fin 2) ℂ) (z : ι × Fin 3 → ℝ) :
    ι → Fin 2 → Fin 2 → ℂ :=
  fun i p q => (su2Family ι z i * (x i).1) p q

/-- The equation `E (t, entries y) = 0` is clean at the tuple `x`: the directions in which it stays
solved to first order are those of conjugation. -/
def IsClean (E : T × (ι → Fin 2 → Fin 2 → ℂ) → V) (t : T)
    (x : ι → specialUnitaryGroup (Fin 2) ℂ) : Prop :=
  ∀ z, fderiv ℝ E (t, entries x) (0, entryVelocity x z) = 0 → ∃ ξ, z = orbitVector x ξ

omit [Fintype ι] in
/-- The matrix entries depend continuously on the tuple. -/
theorem continuous_entries : Continuous (entries : (ι → specialUnitaryGroup (Fin 2) ℂ) → _) :=
  continuous_pi fun i => continuous_pi fun p => continuous_pi fun q => by
    have h : Continuous fun x : ι → specialUnitaryGroup (Fin 2) ℂ => (x i).1 :=
      continuous_subtype_val.comp (continuous_apply i)
    exact (continuous_apply q).comp ((continuous_apply p).comp h)

/-- The derivative at `0` of the entries of the tuple with parameter `z`. -/
theorem fderiv_entryFamily (x : ι → specialUnitaryGroup (Fin 2) ℂ) (z : ι × Fin 3 → ℝ) :
    fderiv ℝ (entryFamily x) 0 z = entryVelocity x z := by
  have h := (((contDiff_entryFamily x).differentiable (by simp)) ((0 : ℝ) • z)).hasFDerivAt
  have h1 := h.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_id (0 : ℝ)).smul_const z)
  rw [zero_smul, one_smul] at h1
  exact h1.unique (hasDerivAt_entryFamily x z)

variable {E : T × (ι → Fin 2 → Fin 2 → ℂ) → V} {t₀ : T} {x₀ : ι → specialUnitaryGroup (Fin 2) ℂ}

/-- Near a clean solution all solutions are conjugate to solutions fixed by its stabiliser. -/
theorem eventually_fixed_of_isClean (hE : ContDiff ℝ 1 E)
    (hconj : ∀ t k x, E (t, entries x) = 0 → E (t, entries (conjAll k x)) = 0)
    (hc : IsClean E t₀ x₀) :
    ∀ᶠ q in 𝓝 (t₀, x₀), E (q.1, entries q.2) = 0 →
      ∃ k, ∀ s, conjAll s x₀ = x₀ → conjAll s (conjAll k q.2) = conjAll k q.2 := by
  have h0 : entryFamily x₀ 0 = entries x₀ := by
    funext i p q
    rw [entryFamily, genFamily_zero]
    rfl
  have h1 : HasStrictFDerivAt (fun q : T × (ι × Fin 3 → ℝ) => (q.1, entryFamily x₀ q.2))
      ((ContinuousLinearMap.fst ℝ T (ι × Fin 3 → ℝ)).prod
        ((fderiv ℝ (entryFamily x₀) 0).comp (ContinuousLinearMap.snd ℝ T (ι × Fin 3 → ℝ))))
      (t₀, 0) :=
    hasStrictFDerivAt_fst.prodMk (((contDiff_entryFamily x₀).contDiffAt.hasStrictFDerivAt
      (by simp)).comp (t₀, 0) hasStrictFDerivAt_snd)
  have h2 : HasStrictFDerivAt E (fderiv ℝ E (t₀, entries x₀)) (t₀, entryFamily x₀ 0) := by
    rw [h0]
    exact hE.contDiffAt.hasStrictFDerivAt one_ne_zero
  refine eventually_fixed_of_clean (E := fun t x => E (t, entries x)) (h2.comp (t₀, 0) h1)
    (fun z hz => hc z ?_) hconj
  rw [← fderiv_entryFamily]
  exact hz

omit [Fintype ι] in
/-- A tuple is irreducible exactly when only `1` and `-1` fix it. -/
theorem isIrreducible_lift_iff {x : ι → specialUnitaryGroup (Fin 2) ℂ} :
    IsIrreducible (FreeGroup.lift x) ↔ ∀ h, conjAll h x = x → h.1 = 1 ∨ h.1 = -1 := by
  rw [isIrreducible_iff_forall_conj]
  refine forall_congr' fun h => ⟨fun H hx => H fun w => ?_, fun H hx => H (funext fun i => ?_)⟩
  · rw [← lift_conj]
    exact DFunLike.congr_fun (congrArg FreeGroup.lift hx) w
  · simpa [conjAll] using hx (FreeGroup.of i)

/-- Near a clean reducible solution all solutions are reducible. -/
theorem eventually_not_isIrreducible (hE : ContDiff ℝ 1 E)
    (hconj : ∀ t k x, E (t, entries x) = 0 → E (t, entries (conjAll k x)) = 0)
    (hc : IsClean E t₀ x₀) (hx₀ : ¬IsIrreducible (FreeGroup.lift x₀)) :
    ∀ᶠ q in 𝓝 (t₀, x₀), E (q.1, entries q.2) = 0 → ¬IsIrreducible (FreeGroup.lift q.2) := by
  rw [isIrreducible_lift_iff] at hx₀
  push Not at hx₀
  obtain ⟨h, hh, hne⟩ := hx₀
  filter_upwards [eventually_fixed_of_isClean hE hconj hc] with q hq hq0 hirr
  obtain ⟨k, hk⟩ := hq hq0
  have h1 : conjAll (k⁻¹ * h * k) q.2 = q.2 := by
    rw [conjAll_mul, conjAll_mul, hk h hh, ← conjAll_mul, inv_mul_cancel, conjAll_one]
  have h2 : h.1 = k.1 * (k⁻¹ * h * k).1 * k⁻¹.1 := by
    rw [← Submonoid.coe_mul, ← Submonoid.coe_mul]
    congr 1
    group
  have h3 : k.1 * k⁻¹.1 = 1 := by rw [← Submonoid.coe_mul, mul_inv_cancel, Submonoid.coe_one]
  rcases isIrreducible_lift_iff.1 hirr _ h1 with h4 | h4
  · exact hne.1 (by rw [h2, h4, mul_one, h3])
  · exact hne.2 (by rw [h2, h4, mul_neg, mul_one, neg_mul, h3])

end ComparisonTheorems.Walker
