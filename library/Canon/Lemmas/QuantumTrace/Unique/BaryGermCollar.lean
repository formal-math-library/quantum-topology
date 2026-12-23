/-
Germs of arcs in barycentric coordinates: the cores are moved onto collar lines.
-/
import Canon.Lemmas.Analysis.InjectivePerturbation
import Canon.Lemmas.QuantumTrace.Unique.BaryGermBasic
import Canon.Lemmas.QuantumTrace.Unique.BaryGermSeparation

/-!
# Collars of germs of arcs in barycentric coordinates

A germ of arcs of a tangle over an ideal triangle, read in barycentric coordinates
(`Skein.IsBaryGerm`), whose cores leave the sides at constant speed and whose transversals near
the ends are vertical lines, is joined by a family of germs to a collared germ
(`Skein.IsCollaredGerm`): near each end the core is moved, inside a small ball about the end
point, onto a collar line of the side of the end, and the collar lines of different ends are
different.

## Main definitions

* `Skein.baryCollarLine k ξ c h b`: the collar line over the point `ξ` of the side `k`, at the
  height `h`, run from the end `b` at the speed `c`.
* `Skein.baryCollarFamily β k ξ c δ`: the family of germs which moves the cores of `β` onto
  collar lines.
* `Skein.IsBaryCollarChoice Z β c η d k ξ δ`: the choices of the construction.

## Main statements

* `Skein.IsBaryGerm.exists_family_isCollaredGerm`: the family exists.
-/

open scoped Manifold ContDiff
open Set

noncomputable section

namespace Skein

open Surface

variable {m : ℕ} {Z : Set ((Fin 3 → ℝ) × ℝ)} {β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ}

/-! ### The distance from an end -/

/-- The distances of a parameter in `[0, 1]` from the two ends add up to `1`. -/
theorem baryCollar_abs_sub_endParam_not {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (b : Bool) :
    |t - endParam (!b)| = 1 - |t - endParam b| := by
  rw [abs_sub_endParam ht, abs_sub_endParam ht]
  cases b <;> simp only [endParam, endSign, Bool.not_false, Bool.not_true, cond_false,
    cond_true] <;> ring

/-- A parameter in `[0, 1]` lies within `2 δ` of an end or at least as far from both. -/
theorem baryCollar_exists_abs_lt_or_mem (δ : ℝ) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    (∃ b, |t - endParam b| < 2 * δ) ∨ t ∈ Icc (2 * δ) (1 - 2 * δ) := by
  by_cases h0 : t < 2 * δ
  · refine Or.inl ⟨false, ?_⟩
    rw [abs_sub_endParam ht]
    simpa [endParam, endSign] using h0
  · by_cases h1 : 1 - 2 * δ < t
    · refine Or.inl ⟨true, ?_⟩
      rw [abs_sub_endParam ht]
      simp only [endParam, endSign, cond_true]
      linarith
    · exact Or.inr ⟨not_lt.1 h0, not_lt.1 h1⟩

/-- A convex combination of two positive numbers is positive. -/
theorem baryCollar_combo_pos {l x y : ℝ} (hl : l ∈ Icc (0 : ℝ) 1) (hx : 0 < x) (hy : 0 < y) :
    0 < (1 - l) * x + l * y :=
  convex_Ioi (0 : ℝ) hx hy (sub_nonneg.2 hl.2) hl.1 (sub_add_cancel 1 l)

/-! ### The cut-off and the collar lines -/

/-- The cut-off near an end, multiplied by a time in `[0, 1]`, has its values in `[0, 1]`. -/
theorem baryCollar_mul_endCutoff_mem {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1) (δ : ℝ) (b : Bool)
    (t : ℝ) : u * endCutoff δ b t ∈ Icc (0 : ℝ) 1 :=
  ⟨mul_nonneg hu.1 (endCutoff_mem_Icc δ b t).1,
    mul_le_one₀ hu.2 (endCutoff_mem_Icc δ b t).1 (endCutoff_mem_Icc δ b t).2⟩

/-- The cut-off near an end is `1` at the parameters of `[0, 1]` within `δ` of the end. -/
theorem endCutoff_of_abs_le {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool}
    (h : |t - endParam b| ≤ δ) : endCutoff δ b t = 1 :=
  endCutoff_of_le hδ (by rwa [← abs_sub_endParam ht])

/-- The cut-off near an end is `0` at the parameters of `[0, 1]` at the distance `2 δ` from the
end and beyond. -/
theorem endCutoff_of_le_abs {δ t : ℝ} (hδ : 0 < δ) (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool}
    (h : 2 * δ ≤ |t - endParam b|) : endCutoff δ b t = 0 :=
  endCutoff_of_ge hδ (by rwa [← abs_sub_endParam ht])

/-- The point at the parameter `t` of the collar line over the point `ξ` of the side `k`, at the
height `h`, run from the end `b` of an arc at the speed `c`. -/
def baryCollarLine (k : Fin 3) (ξ c h : ℝ) (b : Bool) (t : ℝ) : (Fin 3 → ℝ) × ℝ :=
  (collarPoint k ξ (c * (endSign b * (t - endParam b))), h)

/-- The collar lines are smooth curves. -/
theorem contDiff_baryCollarLine (k : Fin 3) (ξ c h : ℝ) (b : Bool) :
    ContDiff ℝ ∞ (baryCollarLine k ξ c h b) := by
  refine ContDiff.prodMk (contDiff_pi.2 fun i => ?_) contDiff_const
  have hc : ContDiff ℝ ∞ fun t : ℝ => c * (endSign b * (t - endParam b)) :=
    contDiff_const.mul (contDiff_const.mul (contDiff_id.sub contDiff_const))
  unfold collarPoint
  split_ifs
  · exact contDiff_const
  · exact contDiff_const.sub hc
  · exact hc

/-- The collar line at a parameter in `[0, 1]`. -/
theorem baryCollarLine_of_mem (k : Fin 3) (ξ c h : ℝ) (b : Bool) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    baryCollarLine k ξ c h b t = (collarPoint k ξ (c * |t - endParam b|), h) := by
  rw [baryCollarLine, abs_sub_endParam ht]

/-! ### The family -/

/-- The family of germs which moves the cores of the germs `β j` near their ends onto collar
lines: within `2 δ` of the end `b` of the arc `j` the germ is shifted, at the time `u`, by `u`
times the cut-off times the vector from its core to the collar line over the point `ξ j b` of
the side `k j b`, at the height of the end point, run at the speed `c j b`. -/
def baryCollarFamily (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (k : Fin m → Bool → Fin 3)
    (ξ c : Fin m → Bool → ℝ) (δ u : ℝ) (j : Fin m) (p : ℝ × ℝ) : (Fin 3 → ℝ) × ℝ :=
  β j p + ∑ b : Bool, (u * endCutoff δ b p.1) •
    (baryCollarLine (k j b) (ξ j b) (c j b) (β j (endParam b, 0)).2 b p.1 - β j (p.1, 0))

/-- The family is jointly smooth in the time and the point of the plane. -/
theorem contDiff_baryCollarFamily (hβ : ∀ j, ContDiff ℝ ∞ (β j)) (k : Fin m → Bool → Fin 3)
    (ξ c : Fin m → Bool → ℝ) (δ : ℝ) (j : Fin m) :
    ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => baryCollarFamily β k ξ c δ q.1 j q.2 := by
  unfold baryCollarFamily
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q.2.1 := contDiff_fst.comp contDiff_snd
  refine ((hβ j).comp contDiff_snd).add (ContDiff.sum fun b _ => ?_)
  refine (contDiff_fst.mul ((contDiff_endCutoff δ b).comp h1)).smul ?_
  exact ((contDiff_baryCollarLine _ _ _ _ b).comp h1).sub
    ((hβ j).comp (h1.prodMk contDiff_const))

/-- The germs of the family are smooth. -/
theorem contDiff_baryCollarFamily_apply (hβ : ∀ j, ContDiff ℝ ∞ (β j))
    (k : Fin m → Bool → Fin 3) (ξ c : Fin m → Bool → ℝ) (δ u : ℝ) (j : Fin m) :
    ContDiff ℝ ∞ (baryCollarFamily β k ξ c δ u j) :=
  (contDiff_baryCollarFamily hβ k ξ c δ j).comp (contDiff_const.prodMk contDiff_id)

/-- At the time `0` the family is the germ itself. -/
theorem baryCollarFamily_zero (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (k : Fin m → Bool → Fin 3)
    (ξ c : Fin m → Bool → ℝ) (δ : ℝ) : baryCollarFamily β k ξ c δ 0 = β := by
  funext j p
  simp [baryCollarFamily]

/-- At a parameter which is not within `2 δ` of the other end, only the collar of one end moves
the germ. -/
theorem baryCollarFamily_of_abs_le (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ)
    (k : Fin m → Bool → Fin 3) (ξ c : Fin m → Bool → ℝ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (j : Fin m)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) {b : Bool} (h : |t - endParam b| ≤ 1 - 2 * δ) (s : ℝ) :
    baryCollarFamily β k ξ c δ u j (t, s) = β j (t, s) + (u * endCutoff δ b t) •
      (baryCollarLine (k j b) (ξ j b) (c j b) (β j (endParam b, 0)).2 b t - β j (t, 0)) := by
  have h0 : endCutoff δ (!b) t = 0 :=
    endCutoff_of_le_abs hδ ht (by rw [baryCollar_abs_sub_endParam_not ht]; linarith)
  rw [baryCollarFamily, Fintype.sum_bool]
  cases b
  · simp only [Bool.not_false] at h0
    simp only [h0, mul_zero, zero_smul, zero_add]
  · simp only [Bool.not_true] at h0
    simp only [h0, mul_zero, zero_smul, add_zero]

/-- At the parameters which are not within `2 δ` of an end the family is the germ itself. -/
theorem baryCollarFamily_of_mem_Icc (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ)
    (k : Fin m → Bool → Fin 3) (ξ c : Fin m → Bool → ℝ) {δ : ℝ} (hδ : 0 < δ) (u : ℝ) (j : Fin m)
    {t : ℝ} (ht : t ∈ Icc (2 * δ) (1 - 2 * δ)) (s : ℝ) :
    baryCollarFamily β k ξ c δ u j (t, s) = β j (t, s) := by
  have ht' : t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have h0 : ∀ b, endCutoff δ b t = 0 := fun b => by
    refine endCutoff_of_le_abs hδ ht' ?_
    rw [abs_sub_endParam ht']
    cases b
    · simpa [endParam, endSign] using ht.1
    · simp only [endParam, endSign, cond_true]
      linarith [ht.2]
  simp [baryCollarFamily, h0]

/-! ### The choices of the construction -/

/-- The choices in the construction of the collars of a germ of arcs `β` whose cores leave the
sides at the speeds `c` and whose transversals are vertical lines within `η` of the ends: the
sides `k j b` of the ends, the points `ξ j b` of the sides over which the collar lines stand, the
width `δ` of the collars, and the radius `d` of balls about the end points which contain the
moved pieces of the cores and separate them from each other, from the set `Z` and from the rest
of the cores. -/
structure IsBaryCollarChoice (Z : Set ((Fin 3 → ℝ) × ℝ))
    (β : Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ) (c : Fin m → Bool → ℝ) (η d : ℝ)
    (k : Fin m → Bool → Fin 3) (ξ : Fin m → Bool → ℝ) (δ : ℝ) : Prop where
  /-- The maps are germs of arcs. -/
  germ : IsBaryGerm Z β
  /-- The cores leave the sides at constant speed. -/
  uniform : IsUniformEnds β c η
  /-- The transversals near the ends are vertical lines. -/
  vertical : IsVerticalEnds β η
  /-- The width of the collars is positive. -/
  width_pos : 0 < δ
  /-- The collars of the two ends of an arc are far from each other. -/
  width_le : δ ≤ 1 / 8
  /-- The collars lie in the zone where the germ is in normal form. -/
  three_width_le : 3 * δ ≤ η
  /-- The end `b` of the arc `j` lies on the side `k j b`. -/
  side : ∀ j b, (β j (endParam b, 0)).1 (k j b + 2) = 0
  /-- The collar lines stand over points of the sides. -/
  pos : ∀ j b, 0 < ξ j b
  /-- The collar lines stand over points of the sides. -/
  lt_one : ∀ j b, ξ j b < 1
  /-- The collars stay in the triangle. -/
  speed_lt : ∀ j b, 3 * (c j b * δ) < ξ j b
  /-- The moved pieces of the cores stay in the balls about the end points. -/
  near : ∀ j b, ∀ t ∈ Icc (0 : ℝ) 1, |t - endParam b| < 2 * δ → ∀ l ∈ Icc (0 : ℝ) 1,
    dist (β j (t, 0) + l • (baryCollarLine (k j b) (ξ j b) (c j b) (β j (endParam b, 0)).2 b t -
      β j (t, 0))) (β j (endParam b, 0)) < d
  /-- The balls about different end points are disjoint. -/
  ends_ne : ∀ j b j' b', dist (β j (endParam b, 0)) (β j' (endParam b', 0)) < 2 * d →
    j = j' ∧ b = b'
  /-- The balls about the end points do not meet `Z`. -/
  closed_far : ∀ j b, ∀ q ∈ Z, d ≤ dist q (β j (endParam b, 0))
  /-- The balls about the end points meet the cores only near the end. -/
  cores_far : ∀ j b j', ∀ t' ∈ Icc (0 : ℝ) 1, dist (β j' (t', 0)) (β j (endParam b, 0)) < d →
    j' = j ∧ |t' - endParam b| < η

namespace IsBaryCollarChoice

variable {c : Fin m → Bool → ℝ} {η d : ℝ} {k : Fin m → Bool → Fin 3} {ξ : Fin m → Bool → ℝ}
  {δ : ℝ}

/-- Within `3 δ` of an end the germs of the family are vertical bands over a convex combination
of the core and the collar line. -/
theorem eq_of_abs_le (H : IsBaryCollarChoice Z β c η d k ξ δ) (u : ℝ) (j : Fin m) (b : Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : |t - endParam b| ≤ 3 * δ) (s : ℝ) :
    baryCollarFamily β k ξ c δ u j (t, s) =
      ((1 - u * endCutoff δ b t) • (β j (t, 0)).1 + (u * endCutoff δ b t) •
          collarPoint (k j b) (ξ j b) (c j b * |t - endParam b|),
        (1 - u * endCutoff δ b t) * (β j (t, 0)).2 +
          u * endCutoff δ b t * (β j (endParam b, 0)).2 + s) := by
  rw [baryCollarFamily_of_abs_le β k ξ c H.width_pos u j ht
      (by linarith [H.width_le, H.width_pos]) s,
    H.vertical j b t ht (h.trans H.three_width_le) s, baryCollarLine_of_mem _ _ _ _ b ht]
  refine Prod.ext ?_ ?_
  · simp only [Prod.fst_add, Prod.smul_fst, Prod.fst_sub]
    module
  · simp only [Prod.snd_add, Prod.smul_snd, Prod.snd_sub, smul_eq_mul]
    ring

/-- Within `3 δ` of an end the coordinate of the cores which vanishes at the end does not change
along the family. -/
theorem coord_eq (H : IsBaryCollarChoice Z β c η d k ξ δ) (u : ℝ) (j : Fin m) (b : Bool)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : |t - endParam b| ≤ 3 * δ) (s : ℝ) :
    (baryCollarFamily β k ξ c δ u j (t, s)).1 (k j b + 2) = c j b * |t - endParam b| := by
  rw [H.eq_of_abs_le u j b ht h s]
  simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, collarPoint_add_two,
    H.uniform.2.2 j b (k j b) (H.side j b) t ht (h.trans H.three_width_le)]
  ring

/-- The transversals of the germs of the family lie over the ideal triangle. -/
theorem mem (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (baryCollarFamily β k ξ c δ u j (t, s)).1 ∈ idealTriangle := by
  rcases baryCollar_exists_abs_lt_or_mem δ ht with ⟨b, hb⟩ | hfar
  · have hb3 : |t - endParam b| ≤ 3 * δ := by linarith [H.width_pos]
    have hl := baryCollar_mul_endCutoff_mem hu δ b t
    have hc := (H.uniform.2.1 j b).le
    rw [H.eq_of_abs_le u j b ht hb3 s]
    refine convex_idealTriangle (H.germ.mem j t ht 0) (collarPoint_mem_idealTriangle _ (H.pos j b)
      (H.lt_one j b) (mul_nonneg hc (abs_nonneg _)) ?_) (sub_nonneg.2 hl.2) hl.1 (by ring)
    have := mul_le_mul_of_nonneg_left hb3 hc
    linarith [H.speed_lt j b]
  · rw [baryCollarFamily_of_mem_Icc β k ξ c H.width_pos u j hfar s]
    exact H.germ.mem j t ht s

/-- A transversal of a germ of the family lies over the open triangle exactly when it is not one
of the two ends. -/
theorem pos_iff (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (s : ℝ) :
    (∀ i, 0 < (baryCollarFamily β k ξ c δ u j (t, s)).1 i) ↔ t ≠ 0 ∧ t ≠ 1 := by
  rcases baryCollar_exists_abs_lt_or_mem δ ht with ⟨b, hb⟩ | hfar
  · have hb3 : |t - endParam b| ≤ 3 * δ := by linarith [H.width_pos]
    have hl := baryCollar_mul_endCutoff_mem hu δ b t
    have hc := H.uniform.2.1 j b
    have hδ8 := H.width_le
    constructor
    · intro hall
      have h2 := hall (k j b + 2)
      rw [H.coord_eq u j b ht hb3 s] at h2
      have habs : 0 < |t - endParam b| := (mul_pos_iff_of_pos_left hc).1 h2
      rw [abs_sub_endParam ht] at habs hb
      cases b
      · simp only [endParam, endSign, cond_false, sub_zero, one_mul] at habs hb
        exact ⟨habs.ne', by linarith⟩
      · simp only [endParam, endSign, cond_true] at habs hb
        exact ⟨by linarith, by linarith⟩
    · rintro ⟨h0, h1⟩ i
      have hx := (H.germ.pos_iff j t ht 0).2 ⟨h0, h1⟩
      have habs : 0 < |t - endParam b| := by
        rw [abs_pos, sub_ne_zero]
        cases b
        · exact h0
        · exact h1
      have hlt : c j b * |t - endParam b| < ξ j b := by
        have := mul_le_mul_of_nonneg_left hb3 hc.le
        linarith [H.speed_lt j b]
      rw [H.eq_of_abs_le u j b ht hb3 s]
      simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      refine baryCollar_combo_pos hl (hx i) ?_
      rcases fin_three_cyclic (k j b) i with rfl | rfl | rfl
      · rw [collarPoint_self]
        linarith [H.lt_one j b]
      · rw [collarPoint_add_one]
        linarith
      · rw [collarPoint_add_two]
        exact mul_pos hc habs
  · rw [baryCollarFamily_of_mem_Icc β k ξ c H.width_pos u j hfar s]
    exact H.germ.pos_iff j t ht s

/-- The differential of a germ of the family is injective along its core. -/
theorem injective_fderiv (H : IsBaryCollarChoice Z β c η d k ξ δ) (u : ℝ) (j : Fin m) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    Function.Injective (fderiv ℝ (baryCollarFamily β k ξ c δ u j) (t, 0)) := by
  have hδ := H.width_pos
  have hf : ContDiff ℝ ∞ (baryCollarFamily β k ξ c δ u j) :=
    contDiff_baryCollarFamily_apply H.germ.contDiff k ξ c δ u j
  by_cases hfar : t ∈ Ioo (2 * δ) (1 - 2 * δ)
  · -- away from the ends the germ is not changed
    have he : baryCollarFamily β k ξ c δ u j =ᶠ[nhds (t, 0)] β j := by
      filter_upwards [(isOpen_Ioo.preimage continuous_fst).mem_nhds
        (show (t, (0 : ℝ)) ∈ Prod.fst ⁻¹' Ioo (2 * δ) (1 - 2 * δ) from hfar)] with p hp
      exact baryCollarFamily_of_mem_Icc β k ξ c hδ u j (Ioo_subset_Icc_self hp) p.2
    rw [he.fderiv_eq]
    exact H.germ.injective_fderiv j t ht
  · -- near an end: the transversal is vertical and the core is not
    obtain ⟨b, hb⟩ : ∃ b, |t - endParam b| ≤ 2 * δ := by
      by_cases h0 : t ≤ 2 * δ
      · refine ⟨false, ?_⟩
        rw [abs_sub_endParam ht]
        simpa [endParam, endSign] using h0
      · refine ⟨true, ?_⟩
        have h1 : 1 - 2 * δ ≤ t := not_lt.1 fun h1 => hfar ⟨not_le.1 h0, h1⟩
        rw [abs_sub_endParam ht]
        simp only [endParam, endSign, cond_true]
        linarith
    have hb3 : |t - endParam b| ≤ 3 * δ := by linarith
    have hd : HasFDerivAt (baryCollarFamily β k ξ c δ u j)
        (fderiv ℝ (baryCollarFamily β k ξ c δ u j) (t, 0)) (t, 0) :=
      (hf.differentiable (by simp)).differentiableAt.hasFDerivAt
    generalize fderiv ℝ (baryCollarFamily β k ξ c δ u j) (t, 0) = L at hd ⊢
    -- the derivative across the band
    have hs : L (0, 1) = (0, 1) := by
      have h1 : HasDerivAt (fun s : ℝ => baryCollarFamily β k ξ c δ u j (t, s)) (L (0, 1)) 0 :=
        hd.comp_hasDerivAt (0 : ℝ) ((hasDerivAt_const (0 : ℝ) t).prodMk (hasDerivAt_id (0 : ℝ)))
      have h2 : HasDerivAt (fun s : ℝ => baryCollarFamily β k ξ c δ u j (t, s))
          ((0 : Fin 3 → ℝ), (1 : ℝ)) 0 := by
        have he : (fun s : ℝ => baryCollarFamily β k ξ c δ u j (t, s)) = fun s : ℝ => (_, _ + s) :=
          funext fun s => H.eq_of_abs_le u j b ht hb3 s
        rw [he]
        exact (hasDerivAt_const (0 : ℝ) _).prodMk ((hasDerivAt_id (0 : ℝ)).const_add _)
      exact h1.unique h2
    -- the derivative along the core
    have hl : (L (1, 0)).1 (k j b + 2) = c j b * endSign b := by
      have h1 : HasDerivAt (fun t' : ℝ => (baryCollarFamily β k ξ c δ u j (t', 0)).1 (k j b + 2))
          ((L (1, 0)).1 (k j b + 2)) t := by
        have h0 : HasDerivAt (fun t' : ℝ => (t', (0 : ℝ))) ((1 : ℝ), (0 : ℝ)) t :=
          (hasDerivAt_id t).prodMk (hasDerivAt_const t (0 : ℝ))
        have h1 := hd.comp_hasDerivAt t h0
        exact (((ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 3 => ℝ) (k j b + 2)).comp
          (ContinuousLinearMap.fst ℝ (Fin 3 → ℝ) ℝ)).hasFDerivAt).comp_hasDerivAt t h1
      have haff : HasDerivAt (fun t' : ℝ => c j b * (endSign b * (t' - endParam b)))
          (c j b * endSign b) t := by
        have := (((hasDerivAt_id t).sub_const (endParam b)).const_mul (endSign b)).const_mul
          (c j b)
        rw [mul_one] at this
        exact this
      have h2 : HasDerivWithinAt
          (fun t' : ℝ => (baryCollarFamily β k ξ c δ u j (t', 0)).1 (k j b + 2))
          (c j b * endSign b) (Icc 0 1) t := by
        refine haff.hasDerivWithinAt.congr_of_eventuallyEq ?_ ?_
        · filter_upwards [inter_mem_nhdsWithin (Icc (0 : ℝ) 1) (Metric.ball_mem_nhds t hδ)]
            with t' ht'
          have h3 : |t' - endParam b| ≤ 3 * δ := by
            have h4 := abs_sub_le t' t (endParam b)
            have h5 : |t' - t| < δ := by
              have := ht'.2
              rwa [Metric.mem_ball, Real.dist_eq] at this
            linarith
          rw [H.coord_eq u j b ht'.1 h3 0, abs_sub_endParam ht'.1]
        · rw [H.coord_eq u j b ht hb3 0, abs_sub_endParam ht]
      exact (uniqueDiffOn_Icc zero_lt_one t ht).eq_deriv _ h1.hasDerivWithinAt h2
    refine (injective_iff_map_eq_zero L).2 fun v hv => ?_
    have hv' : L v = v.1 • L (1, 0) + v.2 • L (0, 1) := by
      rw [← map_smul, ← map_smul, ← map_add]
      congr 1
      ext <;> simp
    rw [hv', hs] at hv
    have h1 : v.1 = 0 := by
      have h := congrArg (fun q : (Fin 3 → ℝ) × ℝ => q.1 (k j b + 2)) hv
      simp only [Prod.fst_add, Prod.smul_fst, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hl,
        Prod.fst_zero, Pi.zero_apply, mul_zero, add_zero] at h
      have hne : c j b * endSign b ≠ 0 :=
        mul_ne_zero (H.uniform.2.1 j b).ne' (by cases b <;> simp [endSign])
      exact (mul_eq_zero.1 h).resolve_right hne
    have h2 : v.2 = 0 := by
      have h := congrArg (fun q : (Fin 3 → ℝ) × ℝ => q.2) hv
      simpa [h1] using h
    exact Prod.ext h1 h2

/-- Within `2 δ` of an end the cores of the family stay in the ball about the end point. -/
theorem dist_lt (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) (b : Bool) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (h : |t - endParam b| < 2 * δ) :
    dist (baryCollarFamily β k ξ c δ u j (t, 0)) (β j (endParam b, 0)) < d := by
  rw [baryCollarFamily_of_abs_le β k ξ c H.width_pos u j ht
    (by linarith [H.width_le, H.width_pos]) 0]
  exact H.near j b t ht h _ (baryCollar_mul_endCutoff_mem hu δ b t)

/-- A point of a core of the family within `2 δ` of an end is no other point of the cores. -/
theorem eq_of_abs_lt (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j j' : Fin m) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1) {b : Bool}
    (hb : |t - endParam b| < 2 * δ)
    (h : baryCollarFamily β k ξ c δ u j (t, 0) = baryCollarFamily β k ξ c δ u j' (t', 0)) :
    j = j' ∧ t = t' := by
  have hδ := H.width_pos
  have hb3 : |t - endParam b| ≤ 3 * δ := by linarith
  have hN := H.dist_lt hu j b ht hb
  have hco := H.coord_eq u j b ht hb3 0
  -- the other point is a point of the same arc, with the same coordinate across the side
  have key : j = j' ∧
      (baryCollarFamily β k ξ c δ u j' (t', 0)).1 (k j b + 2) = c j b * |t' - endParam b| := by
    rcases baryCollar_exists_abs_lt_or_mem δ ht' with ⟨b', hb'⟩ | hfar
    · have hN' := H.dist_lt hu j' b' ht' hb'
      rw [← h] at hN'
      have hlt : dist (β j (endParam b, 0)) (β j' (endParam b', 0)) < 2 * d := by
        have := dist_triangle_left (β j (endParam b, 0)) (β j' (endParam b', 0))
          (baryCollarFamily β k ξ c δ u j (t, 0))
        linarith
      obtain ⟨rfl, rfl⟩ := H.ends_ne j b j' b' hlt
      exact ⟨rfl, H.coord_eq u j b ht' (by linarith) 0⟩
    · rw [baryCollarFamily_of_mem_Icc β k ξ c hδ u j' hfar 0] at h ⊢
      rw [h] at hN
      obtain ⟨hj, hη⟩ := H.cores_far j b j' t' ht' hN
      subst hj
      exact ⟨rfl, H.uniform.2.2 j' b (k j' b) (H.side j' b) t' ht' hη.le⟩
  obtain ⟨hj, hco'⟩ := key
  refine ⟨hj, ?_⟩
  rw [← h, hco] at hco'
  have habs : |t - endParam b| = |t' - endParam b| :=
    mul_left_cancel₀ (H.uniform.2.1 j b).ne' hco'
  rw [abs_sub_endParam ht, abs_sub_endParam ht'] at habs
  have hs : endSign b ≠ 0 := by cases b <;> simp [endSign]
  have := mul_left_cancel₀ hs habs
  linarith

/-- The cores of the germs of the family are embedded and pairwise disjoint. -/
theorem injective (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j j' : Fin m) {t t' : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (ht' : t' ∈ Icc (0 : ℝ) 1)
    (h : baryCollarFamily β k ξ c δ u j (t, 0) = baryCollarFamily β k ξ c δ u j' (t', 0)) :
    j = j' ∧ t = t' := by
  rcases baryCollar_exists_abs_lt_or_mem δ ht with ⟨b, hb⟩ | hfar
  · exact H.eq_of_abs_lt hu j j' ht ht' hb h
  · rcases baryCollar_exists_abs_lt_or_mem δ ht' with ⟨b', hb'⟩ | hfar'
    · obtain ⟨h1, h2⟩ := H.eq_of_abs_lt hu j' j ht' ht hb' h.symm
      exact ⟨h1.symm, h2.symm⟩
    · rw [baryCollarFamily_of_mem_Icc β k ξ c H.width_pos u j hfar 0,
        baryCollarFamily_of_mem_Icc β k ξ c H.width_pos u j' hfar' 0] at h
      exact H.germ.injective j j' t ht t' ht' h

/-- The cores of the germs of the family do not meet `Z`. -/
theorem notMem (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : baryCollarFamily β k ξ c δ u j (t, 0) ∉ Z := by
  rcases baryCollar_exists_abs_lt_or_mem δ ht with ⟨b, hb⟩ | hfar
  · exact fun hZ => absurd (H.dist_lt hu j b ht hb) (not_lt.2 (H.closed_far j b _ hZ))
  · rw [baryCollarFamily_of_mem_Icc β k ξ c H.width_pos u j hfar 0]
    exact H.germ.notMem j t ht

/-- The end transversals of the germs of the family: the vertical lines through the end points,
which slide along the sides. -/
theorem end_eq (H : IsBaryCollarChoice Z β c η d k ξ δ) (u : ℝ) (j : Fin m) (b : Bool) (s : ℝ) :
    baryCollarFamily β k ξ c δ u j (endParam b, s) =
      ((1 - u) • (β j (endParam b, 0)).1 + u • collarPoint (k j b) (ξ j b) 0,
        (β j (endParam b, 0)).2 + s) := by
  have he := endParam_mem_Icc b
  have hδ := H.width_pos
  have h0 : |endParam b - endParam b| = 0 := by simp
  rw [H.eq_of_abs_le u j b he (by rw [h0]; linarith) s,
    endCutoff_of_abs_le hδ he (by rw [h0]; exact hδ.le), h0, mul_zero, mul_one]
  refine Prod.ext rfl ?_
  simp only
  ring

/-- Two different ends of the germs of the family over one side have different heights. -/
theorem end_height (H : IsBaryCollarChoice Z β c η d k ξ δ) {u : ℝ} (hu : u ∈ Icc (0 : ℝ) 1)
    (j : Fin m) (b : Bool) (j' : Fin m) (b' : Bool) (l : Fin 3)
    (h1 : (baryCollarFamily β k ξ c δ u j (endParam b, 0)).1 (l + 2) = 0)
    (h2 : (baryCollarFamily β k ξ c δ u j' (endParam b', 0)).1 (l + 2) = 0)
    (h3 : (baryCollarFamily β k ξ c δ u j (endParam b, 0)).2 =
      (baryCollarFamily β k ξ c δ u j' (endParam b', 0)).2) : j = j' ∧ b = b' := by
  have key : ∀ j b, (baryCollarFamily β k ξ c δ u j (endParam b, 0)).1 (l + 2) = 0 →
      (β j (endParam b, 0)).1 (l + 2) = 0 := by
    intro j b h
    rw [H.end_eq] at h
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul] at h
    have hx := idealTriangle_pos_of_side (H.germ.mem j _ (endParam_mem_Icc b) 0) (H.side j b)
    rcases fin_three_cyclic (k j b) (l + 2) with h' | h' | h'
    · rw [h', collarPoint_self] at h
      have := baryCollar_combo_pos hu hx.1 (show 0 < 1 - ξ j b by linarith [H.lt_one j b])
      linarith
    · rw [h', collarPoint_add_one, sub_zero] at h
      have := baryCollar_combo_pos hu hx.2 (H.pos j b)
      linarith
    · rw [h']
      exact H.side j b
  rw [H.end_eq, H.end_eq] at h3
  simp only [add_zero] at h3
  exact H.germ.end_height j b j' b' l (key j b h1) (key j' b' h2) h3

/-- The family is a family of germs of arcs. -/
theorem isBaryGermFamily (H : IsBaryCollarChoice Z β c η d k ξ δ) :
    IsBaryGermFamily Z (baryCollarFamily β k ξ c δ) :=
  ⟨fun j => contDiff_baryCollarFamily H.germ.contDiff k ξ c δ j, fun u hu =>
    { contDiff := fun j => contDiff_baryCollarFamily_apply H.germ.contDiff k ξ c δ u j
      mem := fun j _ ht s => H.mem hu j ht s
      pos_iff := fun j _ ht s => H.pos_iff hu j ht s
      injective_fderiv := fun j _ ht => H.injective_fderiv u j ht
      injective := fun j j' _ ht _ ht' h => H.injective hu j j' ht ht' h
      notMem := fun j _ ht => H.notMem hu j ht
      end_vertical := fun j b s => by rw [H.end_eq, H.end_eq]
      end_upward := fun j b => by
        have he : (fun s => (baryCollarFamily β k ξ c δ u j (endParam b, s)).2) =
            fun s => (β j (endParam b, 0)).2 + s := funext fun s => by rw [H.end_eq]
        rw [he, deriv_const_add, deriv_id'']
        exact one_pos
      end_height := fun j b j' b' l h1 h2 h3 => H.end_height hu j b j' b' l h1 h2 h3 }⟩

/-- At the time `1` the germs of the family are collared, if different ends have different
collar lines. -/
theorem isCollaredGerm (H : IsBaryCollarChoice Z β c η d k ξ δ)
    (hinj : ∀ j b j' b', k j b = k j' b' → ξ j b = ξ j' b' → j = j' ∧ b = b') :
    IsCollaredGerm (baryCollarFamily β k ξ c δ 1) := by
  have hδ := H.width_pos
  refine ⟨k, ξ, c, fun j b => (β j (endParam b, 0)).2, δ, hδ,
    fun j b => ⟨H.uniform.2.1 j b, ?_, H.lt_one j b⟩, hinj, fun j b t ht h s => ?_⟩
  · have := mul_pos (H.uniform.2.1 j b) hδ
    linarith [H.speed_lt j b]
  · rw [H.eq_of_abs_le 1 j b ht (by linarith) s, endCutoff_of_abs_le hδ ht h]
    refine Prod.ext ?_ ?_
    · simp
    · simp

end IsBaryCollarChoice

/-! ### The choices exist -/

/-- A point of a collar line near the side is close to the point of the side, if the collar
line stands over a point of the side close to it. -/
theorem dist_collarPoint_lt {x : Fin 3 → ℝ} {k : Fin 3} (hx : x ∈ idealTriangle)
    (hk : x (k + 2) = 0) {ξ v h d : ℝ} (hξ : |ξ - x (k + 1)| < d / 2) (hv0 : 0 ≤ v)
    (hv : v < d / 2) : dist (collarPoint k ξ v, h) (x, h) < d := by
  have hd : 0 < d := by linarith
  have hsum := idealTriangle_sum hx k
  rw [hk, add_zero] at hsum
  obtain ⟨h1, h2⟩ := abs_lt.1 hξ
  rw [Prod.dist_eq, dist_self, max_lt_iff]
  refine ⟨(dist_pi_lt_iff hd).2 fun i => ?_, hd⟩
  rw [Real.dist_eq, abs_lt]
  dsimp only
  rcases fin_three_cyclic k i with rfl | rfl | rfl
  · rw [collarPoint_self]
    constructor <;> linarith
  · rw [collarPoint_add_one]
    constructor <;> linarith
  · rw [collarPoint_add_two, hk]
    constructor <;> linarith

/-- **The choices of the collars exist**, with pairwise different collar lines. -/
theorem IsBaryGerm.exists_isBaryCollarChoice (hZ : IsClosed Z) (hβ : IsBaryGerm Z β)
    {c : Fin m → Bool → ℝ} {η : ℝ} (hu : IsUniformEnds β c η) (hv : IsVerticalEnds β η) :
    ∃ (d : ℝ) (k : Fin m → Bool → Fin 3) (ξ : Fin m → Bool → ℝ) (δ : ℝ),
      IsBaryCollarChoice Z β c η d k ξ δ ∧
        ∀ j b j' b', k j b = k j' b' → ξ j b = ξ j' b' → j = j' ∧ b = b' := by
  have hfin : ∀ f : Fin m × Bool → ℝ, (∀ e, 0 < f e) → ∃ ε > 0, ∀ e, ε ≤ f e := by
    intro f hf
    rcases isEmpty_or_nonempty (Fin m × Bool) with he | he
    · exact ⟨1, one_pos, fun e => isEmptyElim e⟩
    · obtain ⟨e₀, he₀⟩ := Finite.exists_min f
      exact ⟨f e₀, hf e₀, he₀⟩
  choose k hk using hβ.exists_side
  obtain ⟨d, hd, hsep1, hsep2, hsep3⟩ := hβ.exists_end_separation hZ hu.1
  have hmem : ∀ j b, (β j (endParam b, 0)).1 ∈ idealTriangle := fun j b =>
    hβ.mem j _ (endParam_mem_Icc b) 0
  have hside := fun j b => idealTriangle_pos_of_side (hmem j b) (hk j b)
  have hlt1 : ∀ j b, (β j (endParam b, 0)).1 (k j b + 1) < 1 := fun j b =>
    idealTriangle_lt_one (hmem j b) _
  have hc := hu.2.1
  -- the new points of the sides
  obtain ⟨ε, hε, hεle⟩ := hfin (fun e => min (d / 2)
      (min ((β e.1 (endParam e.2, 0)).1 (k e.1 e.2 + 1) / 2)
        ((1 - (β e.1 (endParam e.2, 0)).1 (k e.1 e.2 + 1)) / 2)))
    fun e => lt_min (half_pos hd) (lt_min (half_pos (hside e.1 e.2).2)
      (half_pos (sub_pos.2 (hlt1 e.1 e.2))))
  obtain ⟨y, hy, hyε⟩ := exists_injective_perturbation
    (fun e : Fin m × Bool => (β e.1 (endParam e.2, 0)).1 (k e.1 e.2 + 1)) hε
  have hy1 : ∀ j b, |y (j, b) - (β j (endParam b, 0)).1 (k j b + 1)| < d / 2 := fun j b =>
    (hyε (j, b)).trans_le ((hεle (j, b)).trans (min_le_left _ _))
  have hy2 : ∀ j b, (β j (endParam b, 0)).1 (k j b + 1) / 2 < y (j, b) := fun j b => by
    have h1 := (abs_lt.1 (hyε (j, b))).1
    have h2 := (hεle (j, b)).trans ((min_le_right _ _).trans (min_le_left _ _))
    linarith
  have hy3 : ∀ j b, y (j, b) < 1 := fun j b => by
    have h1 := (abs_lt.1 (hyε (j, b))).2
    have h2 := (hεle (j, b)).trans ((min_le_right _ _).trans (min_le_right _ _))
    have h3 := hlt1 j b
    linarith
  -- the cores are continuous at the ends
  have hcont : ∀ e : Fin m × Bool, ∃ ρ > 0, ∀ t : ℝ, |t - endParam e.2| < ρ →
      dist (β e.1 (t, 0)) (β e.1 (endParam e.2, 0)) < d := by
    intro e
    have hcore : Continuous fun t : ℝ => β e.1 (t, 0) :=
      (hβ.contDiff e.1).continuous.comp (continuous_id.prodMk continuous_const)
    obtain ⟨ρ, hρ, h⟩ := Metric.continuous_iff.1 hcore (endParam e.2) d hd
    exact ⟨ρ, hρ, fun t ht => h t (by rwa [Real.dist_eq])⟩
  choose ρ hρ hρd using hcont
  -- the width of the collars
  obtain ⟨δ₁, hδ₁, hδ₁le⟩ := hfin (fun e => min ((β e.1 (endParam e.2, 0)).1 (k e.1 e.2 + 1) /
      (6 * c e.1 e.2)) (min (d / (4 * c e.1 e.2)) (ρ e / 2)))
    fun e => lt_min (div_pos (hside e.1 e.2).2 (by have := hc e.1 e.2; positivity))
      (lt_min (div_pos hd (by have := hc e.1 e.2; positivity)) (half_pos (hρ e)))
  have hδ : 0 < min (min (1 / 8) (η / 3)) δ₁ :=
    lt_min (lt_min (by norm_num) (div_pos hu.1 (by norm_num))) hδ₁
  have hδ8 : min (min (1 / 8) (η / 3)) δ₁ ≤ 1 / 8 := (min_le_left _ _).trans (min_le_left _ _)
  have hδη : 3 * min (min (1 / 8) (η / 3)) δ₁ ≤ η := by
    have := (min_le_left (min (1 / 8) (η / 3)) δ₁).trans (min_le_right _ _)
    linarith
  have hδδ₁ : min (min (1 / 8) (η / 3)) δ₁ ≤ δ₁ := min_le_right _ _
  generalize min (min (1 / 8) (η / 3)) δ₁ = δ at hδ hδ8 hδη hδδ₁
  have hA : ∀ j b, δ * (6 * c j b) ≤ (β j (endParam b, 0)).1 (k j b + 1) := fun j b =>
    (le_div_iff₀ (by have := hc j b; positivity)).1
      (hδδ₁.trans ((hδ₁le (j, b)).trans (min_le_left _ _)))
  have hB : ∀ j b, δ * (4 * c j b) ≤ d := fun j b =>
    (le_div_iff₀ (by have := hc j b; positivity)).1
      (hδδ₁.trans ((hδ₁le (j, b)).trans ((min_le_right _ _).trans (min_le_left _ _))))
  have hC : ∀ j b, 2 * δ ≤ ρ (j, b) := fun j b => by
    have := hδδ₁.trans ((hδ₁le (j, b)).trans ((min_le_right _ _).trans (min_le_right _ _)))
    linarith
  refine ⟨d, k, fun j b => y (j, b), δ,
    { germ := hβ
      uniform := hu
      vertical := hv
      width_pos := hδ
      width_le := hδ8
      three_width_le := hδη
      side := hk
      pos := fun j b => (half_pos (hside j b).2).trans (hy2 j b)
      lt_one := hy3
      speed_lt := fun j b => by
        have h1 := hA j b
        have h2 := hy2 j b
        linarith
      near := fun j b t ht h l hl => ?_
      ends_ne := hsep1
      closed_far := hsep2
      cores_far := hsep3 }, fun j b j' b' _ hξ => ?_⟩
  · have h1 : dist (β j (t, 0)) (β j (endParam b, 0)) < d :=
      hρd (j, b) t (h.trans_le (hC j b))
    have h2 : dist (baryCollarLine (k j b) (y (j, b)) (c j b) (β j (endParam b, 0)).2 b t)
        (β j (endParam b, 0)) < d := by
      rw [baryCollarLine_of_mem _ _ _ _ b ht]
      refine dist_collarPoint_lt (hmem j b) (hk j b) (hy1 j b)
        (mul_nonneg (hc j b).le (abs_nonneg _)) ?_
      have h3 := mul_lt_mul_of_pos_left h (hc j b)
      have h4 := hB j b
      linarith
    have h3 := (convex_ball (β j (endParam b, 0)) d) (Metric.mem_ball.2 h1) (Metric.mem_ball.2 h2)
      (sub_nonneg.2 hl.2) hl.1 (by ring)
    rw [Metric.mem_ball] at h3
    convert h3 using 2
    module
  · have := hy hξ
    exact ⟨congrArg Prod.fst this, congrArg Prod.snd this⟩

/-- **Collars.**  A germ of arcs whose cores leave the sides at constant speed and whose
transversals near the ends are vertical lines is joined by a family of germs to a collared
one. -/
theorem IsBaryGerm.exists_family_isCollaredGerm (hZ : IsClosed Z) (hβ : IsBaryGerm Z β)
    {c : Fin m → Bool → ℝ} {η : ℝ} (hu : IsUniformEnds β c η) (hv : IsVerticalEnds β η) :
    ∃ B : ℝ → Fin m → ℝ × ℝ → (Fin 3 → ℝ) × ℝ,
      IsBaryGermFamily Z B ∧ B 0 = β ∧ IsCollaredGerm (B 1) := by
  obtain ⟨d, k, ξ, δ, H, hinj⟩ := hβ.exists_isBaryCollarChoice hZ hu hv
  exact ⟨baryCollarFamily β k ξ c δ, H.isBaryGermFamily, baryCollarFamily_zero β k ξ c δ,
    H.isCollaredGerm hinj⟩

end Skein
