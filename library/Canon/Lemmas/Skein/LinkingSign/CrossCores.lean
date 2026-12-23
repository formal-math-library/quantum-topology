/-
No centre line of a band stays inside the box of a crossing.
-/
import Canon.Lemmas.Skein.GridAnalysis
import Canon.Lemmas.Skein.LinkingSign.CrossGlue
import Canon.Lemmas.Skein.LinkingSign.Defs

/-!
# No centre line of a band stays inside the box of a crossing

Let `φ` be an oriented coordinate ball of a three-manifold and `b` a family of bands whose
centre lines are, inside the image of the open cube of half-side `3`, the image of the cores of
the standard crossing or of one of its two smoothings.  Then every centre line of `b` leaves the
image of the box of half-side `5/2` (`Skein.IsOrientedBall.exists_core_notMem_image_crossBox`):
the cores of a standard picture are two arcs, and a closed curve without double points cannot
lie on an arc.

The arcs are told apart by the sign of a function `g` and on each of them a function `f` is
injective; a closed curve on them would give a continuous function on the circle without double
values, which the intermediate value theorem excludes
(`Skein.not_injective_mod_one_of_separated`).
-/

open Set Topology
open scoped Manifold ContDiff

namespace Skein

open KauffmanSphere

/-- **A closed curve without double points does not lie on arcs.**  Let `q` be a curve of period
`1` whose values at two parameters agree only if the parameters differ by an integer.  There are
no functions `f` and `g`, continuous along the curve, such that `g` does not vanish on the curve
and two points of the curve with the same value of `f` and the same sign of `g` are equal. -/
theorem not_injective_mod_one_of_separated {X : Type*} {q : ℝ → X} {f g : X → ℝ}
    (hf : Continuous fun s => f (q s)) (hg : Continuous fun s => g (q s))
    (hper : ∀ s, q (s + 1) = q s) (hinj : ∀ s s', q s = q s' → ∃ k : ℤ, s' = s + k)
    (hg0 : ∀ s, g (q s) ≠ 0)
    (hsep : ∀ s s', f (q s) = f (q s') → 0 < g (q s) * g (q s') → q s = q s') : False := by
  -- the function `g` has one sign along the curve
  have h0 : 0 < g (q 0) * g (q 0) := mul_self_pos.2 (hg0 0)
  have hsign0 : ∀ s, 0 < g (q s) * g (q 0) := by
    intro s
    by_contra hneg
    have hcont : ContinuousOn (fun s' => g (q s') * g (q 0)) (uIcc 0 s) :=
      (hg.mul continuous_const).continuousOn
    have hmem : (0 : ℝ) ∈ uIcc (g (q 0) * g (q 0)) (g (q s) * g (q 0)) :=
      mem_uIcc.2 (Or.inr ⟨not_lt.1 hneg, h0.le⟩)
    obtain ⟨s', -, hs'⟩ := intermediate_value_uIcc hcont hmem
    rcases mul_eq_zero.1 hs' with h | h
    · exact hg0 s' h
    · exact hg0 0 h
  have hsign : ∀ s s', 0 < g (q s) * g (q s') := by
    intro s s'
    have e : g (q s) * g (q s') * (g (q 0) * g (q 0)) =
        g (q s) * g (q 0) * (g (q s') * g (q 0)) := by ring
    exact (mul_pos_iff_of_pos_right h0).1 (e ▸ mul_pos (hsign0 s) (hsign0 s'))
  -- two opposite points of the curve with the same value of `f`
  have hcont : ContinuousOn (fun s => f (q (s + 1 / 2)) - f (q s)) (uIcc 0 (1 / 2)) :=
    ((hf.comp (continuous_id.add continuous_const)).sub hf).continuousOn
  have hq1 : q (1 / 2 + 1 / 2) = q 0 := by
    have := hper 0
    rw [zero_add] at this
    rw [← this]
    norm_num
  have hmem : (0 : ℝ) ∈ uIcc (f (q (0 + 1 / 2)) - f (q 0))
      (f (q (1 / 2 + 1 / 2)) - f (q (1 / 2))) := by
    rw [hq1, zero_add]
    rcases le_total (f (q (1 / 2))) (f (q 0)) with h | h
    · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
  obtain ⟨s, -, hs⟩ := intermediate_value_uIcc hcont hmem
  obtain ⟨k, hk⟩ := hinj s (s + 1 / 2)
    (hsep s (s + 1 / 2) (by linarith [sub_eq_zero.1 hs]) (hsign s (s + 1 / 2)))
  have h2 : (2 * k : ℝ) = 1 := by linarith
  have h3 : (2 * k : ℤ) = 1 := by exact_mod_cast h2
  omega

/-- On the cores of the standard crossing the function `|x| - |y| + 2z` is positive on the
upper core and negative on the lower one, and `x + y` is injective on each of them. -/
theorem crossArcs_separated :
    (∀ p ∈ crossArcs, |p 0| - |p 1| + 2 * p 2 ≠ 0) ∧
      ∀ p ∈ crossArcs, ∀ p' ∈ crossArcs, p 0 + p 1 = p' 0 + p' 1 →
        0 < (|p 0| - |p 1| + 2 * p 2) * (|p' 0| - |p' 1| + 2 * p' 2) → p = p' := by
  have hpos : ∀ x : ℝ, 0 < |x| + 2 * hill x := by
    intro x
    rcases eq_or_ne x 0 with rfl | hx
    · rw [KauffmanSphere.hill_zero]
      norm_num
    · linarith [abs_pos.2 hx, hill_nonneg x]
  have hover : ∀ p : E3, p 1 = 0 ∧ p 2 = hill (p 0) → 0 < |p 0| - |p 1| + 2 * p 2 := by
    rintro p ⟨h1, h2⟩
    rw [h1, h2, abs_zero, sub_zero]
    exact hpos _
  have hunder : ∀ p : E3, p 0 = 0 ∧ p 2 = -hill (p 1) → |p 0| - |p 1| + 2 * p 2 < 0 := by
    rintro p ⟨h1, h2⟩
    rw [h1, h2, abs_zero]
    linarith [hpos (p 1)]
  refine ⟨fun p hp => ?_, fun p hp p' hp' hf hg => ?_⟩
  · rcases hp with hp | hp
    · exact (hover p hp).ne'
    · exact (hunder p hp).ne
  · rcases hp with hp | hp <;> rcases hp' with hp' | hp'
    · refine Bridge.ext3 ?_ (hp.1.trans hp'.1.symm) ?_
      · rw [hp.1, hp'.1, add_zero, add_zero] at hf
        exact hf
      · rw [hp.1, hp'.1, add_zero, add_zero] at hf
        rw [hp.2, hp'.2, hf]
    · exact absurd hg (not_lt.2 (mul_nonpos_of_nonneg_of_nonpos (hover p hp).le
        (hunder p' hp').le))
    · exact absurd hg (not_lt.2 (mul_nonpos_of_nonpos_of_nonneg (hunder p hp).le
        (hover p' hp').le))
    · refine Bridge.ext3 (hp.1.trans hp'.1.symm) ?_ ?_
      · rw [hp.1, hp'.1, zero_add, zero_add] at hf
        exact hf
      · rw [hp.1, hp'.1, zero_add, zero_add] at hf
        rw [hp.2, hp'.2, hf]

/-- Two reals with the same absolute value and a positive product are equal. -/
theorem eq_of_abs_eq_of_mul_pos {a a' : ℝ} (h : |a| = |a'|) (hpos : 0 < a * a') : a = a' := by
  rcases abs_eq_abs.1 h with h1 | h1
  · exact h1
  · rw [h1] at hpos
    nlinarith [mul_self_nonneg a']

/-- On the cores of the standard `0`-smoothing the function `y - x` does not vanish, and the
function `x + y` is injective on each of the two cores, which are told apart by the sign of
`y - x`. -/
theorem zeroArcs_separated :
    (∀ p ∈ zeroArcs, p 1 - p 0 ≠ 0) ∧
      ∀ p ∈ zeroArcs, ∀ p' ∈ zeroArcs, p 0 + p 1 = p' 0 + p' 1 →
        0 < (p 1 - p 0) * (p' 1 - p' 0) → p = p' := by
  refine ⟨fun p hp h0 => ?_, fun p hp p' hp' hf hg => ?_⟩
  · have h := hp.2
    rw [h0, abs_zero] at h
    linarith [smoothAbs_pos (p 0 + p 1)]
  · have hd : p 1 - p 0 = p' 1 - p' 0 :=
      eq_of_abs_eq_of_mul_pos (by rw [hp.2, hp'.2, hf]) hg
    exact Bridge.ext3 (by linarith) (by linarith) (hp.1.trans hp'.1.symm)

/-- On the cores of the standard `∞`-smoothing the function `x + y` does not vanish, and the
function `y - x` is injective on each of the two cores, which are told apart by the sign of
`x + y`. -/
theorem inftyArcs_separated :
    (∀ p ∈ inftyArcs, p 0 + p 1 ≠ 0) ∧
      ∀ p ∈ inftyArcs, ∀ p' ∈ inftyArcs, p 1 - p 0 = p' 1 - p' 0 →
        0 < (p 0 + p 1) * (p' 0 + p' 1) → p = p' := by
  refine ⟨fun p hp h0 => ?_, fun p hp p' hp' hf hg => ?_⟩
  · have h := hp.2
    rw [h0, abs_zero] at h
    linarith [smoothAbs_pos (p 1 - p 0)]
  · have hd : p 0 + p 1 = p' 0 + p' 1 :=
      eq_of_abs_eq_of_mul_pos (by rw [hp.2, hp'.2, hf]) hg
    exact Bridge.ext3 (by linarith) (by linarith) (hp.1.trans hp'.1.symm)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] {n : ℕ} {b : Fin n → ℝ × ℝ → M}

/-- **No centre line stays inside the box**, for a model set made of arcs.  Let `φ` be an
oriented coordinate ball of a Hausdorff manifold `M` and `b` a family of bands whose centre
lines are, inside the image of the open cube of half-side `3`, the image of a set `K`.  Suppose
that `f` and `g` are continuous functions on `ℝ³` such that `g` does not vanish on `K` and two
points of `K` with the same value of `f` and the same sign of `g` are equal.  Then every centre
line of `b` has a point outside the image of the box of half-side `5/2`. -/
theorem IsOrientedBall.exists_core_notMem_image_crossBox_of_separated [T2Space M]
    {o : Manifold.Orientation I M} {φ : E3 → M} (hφ : IsOrientedBall o φ)
    (hb : IsBandFamily I b) {K : Set E3}
    (hcore : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b ↔ q ∈ K)) {f g : E3 → ℝ}
    (hf : Continuous f) (hg : Continuous g) (hg0 : ∀ p ∈ K, g p ≠ 0)
    (hsep : ∀ p ∈ K, ∀ p' ∈ K, f p = f p' → 0 < g p * g p' → p = p') (j : Fin n) :
    ∃ s, b j (s, 0) ∉ φ '' crossBox := by
  by_contra hno
  have hall : ∀ s, b j (s, 0) ∈ φ '' crossBox := fun s => by_contra fun h => hno ⟨s, h⟩
  -- an injective chart with the same values on the standard ball
  obtain ⟨φ', hφ', hinj, heq⟩ := hφ.exists_injective
  have hemb : IsOpenEmbedding φ' :=
    IsOpenEmbedding.of_continuous_injective_isOpenMap hφ'.1.continuous hinj
      (isLocalDiffeomorph_of_preserves hφ'.1 hφ'.2.1).isOpenMap
  let e : E3 ≃ₜ range φ' := hemb.toIsEmbedding.toHomeomorph
  have hr : ∀ s, b j (s, 0) ∈ range φ' := fun s => by
    obtain ⟨p, hp, hps⟩ := hall s
    exact ⟨p, (heq p (crossBox_subset_standardBall hp)).trans hps⟩
  -- the centre line, read in the chart
  have hqc : Continuous fun s : ℝ => e.symm ⟨b j (s, 0), hr s⟩ :=
    e.symm.continuous.comp (Continuous.subtype_mk ((hb.1 j).continuous.comp (by fun_prop)) _)
  have hq : ∀ s, e.symm ⟨b j (s, 0), hr s⟩ ∈ crossBox ∧
      φ (e.symm ⟨b j (s, 0), hr s⟩) = b j (s, 0) := by
    intro s
    obtain ⟨p, hp, hps⟩ := hall s
    have h1 : e.symm ⟨b j (s, 0), hr s⟩ = p := by
      rw [e.symm_apply_eq]
      exact Subtype.ext (hps.symm.trans (heq p (crossBox_subset_standardBall hp)).symm)
    rw [h1]
    exact ⟨hp, hps⟩
  have hqK : ∀ s, e.symm ⟨b j (s, 0), hr s⟩ ∈ K := fun s =>
    (hcore _ fun k => ((hq s).1 k).trans_lt (by norm_num)).1 ⟨j, s, (hq s).2.symm⟩
  refine not_injective_mod_one_of_separated (q := fun s : ℝ => e.symm ⟨b j (s, 0), hr s⟩)
    (hf.comp hqc) (hg.comp hqc) (fun s => ?_) (fun s s' h => ?_) (fun s => hg0 _ (hqK s))
    fun s s' h1 h2 => hsep _ (hqK s) _ (hqK s') h1 h2
  · exact congrArg e.symm (Subtype.ext (hb.2.1 j s 0))
  · have h1 : b j (s, 0) = b j (s', 0) := by
      rw [← (hq s).2, ← (hq s').2]
      exact congrArg φ h
    exact (hb.2.2.2.1 j j s 0 s' 0 (by simp) (by simp) h1).2.2

/-- **No centre line stays inside the box of a crossing.**  Let `φ` be an oriented coordinate
ball of a Hausdorff manifold `M` and `b` a family of bands whose centre lines are, inside the
image of the open cube of half-side `3`, the image of the cores of the standard crossing, of
its `0`-smoothing or of its `∞`-smoothing.  Then every centre line of `b` has a point outside
the image of the box of half-side `5/2`. -/
theorem IsOrientedBall.exists_core_notMem_image_crossBox [T2Space M]
    {o : Manifold.Orientation I M} {φ : E3 → M} (hφ : IsOrientedBall o φ)
    (hb : IsBandFamily I b) {K : Set E3} (hK : K = crossArcs ∨ K = zeroArcs ∨ K = inftyArcs)
    (hcore : ∀ q : E3, (∀ k, |q k| < 3) → (φ q ∈ coreSet b ↔ q ∈ K)) (j : Fin n) :
    ∃ s, b j (s, 0) ∉ φ '' crossBox := by
  rcases hK with rfl | rfl | rfl
  · exact hφ.exists_core_notMem_image_crossBox_of_separated hb hcore
      (f := fun p => p 0 + p 1) (g := fun p => |p 0| - |p 1| + 2 * p 2) (by fun_prop)
      (by fun_prop) crossArcs_separated.1 crossArcs_separated.2 j
  · exact hφ.exists_core_notMem_image_crossBox_of_separated hb hcore
      (f := fun p => p 0 + p 1) (g := fun p => p 1 - p 0) (by fun_prop) (by fun_prop)
      zeroArcs_separated.1 zeroArcs_separated.2 j
  · exact hφ.exists_core_notMem_image_crossBox_of_separated hb hcore
      (f := fun p => p 1 - p 0) (g := fun p => p 0 + p 1) (by fun_prop) (by fun_prop)
      inftyArcs_separated.1 inftyArcs_separated.2 j

end Skein
