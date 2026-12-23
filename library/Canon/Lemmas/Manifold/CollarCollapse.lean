/-
Collapsing the first part of a collar onto the end: a homotopy of the identity.
-/
import Canon.Lemmas.Manifold.CollarTwist
import Mathlib.Topology.Homotopy.Basic

/-!
# Collapsing a collar

Let `c : [0, ∞) × N → W` be a collar: an open embedding, with `N` compact and `W` Hausdorff.
The map of `W` which sends `c (t, x)` to `c (0, x)` for `t ≤ 1`, stretches the part `1 ≤ t ≤ 2`
of the collar over `0 ≤ t ≤ 2` and fixes all other points is homotopic to the identity, by a
homotopy which moves the points of the collar along the collar direction and fixes the points
`c (0, x)` of the end.

* `Manifold.continuous_collarTwist_family`: a family of twists of a collar by functions which
  depend continuously on a parameter is jointly continuous.
* `Manifold.collarCollapse hc`: the homotopy; `Manifold.collarCollapse_apply`,
  `Manifold.collarCollapse_one_apply_of_le`, `Manifold.collarCollapse_apply_zero`,
  `Manifold.collarCollapse_of_notMem_range`: its values.
-/

open Set Filter Topology
open scoped unitInterval

noncomputable section

namespace Manifold

variable {N W : Type*} [TopologicalSpace N] [TopologicalSpace W]
  {c : EuclideanHalfSpace 1 × N → W}

/-- The self-maps of the half line induced by a continuous family of real functions are jointly
continuous. -/
theorem continuous_halfLineMap_family {T : Type*} [TopologicalSpace T] {φ : T → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) :
    Continuous fun q : T × EuclideanHalfSpace 1 => halfLineMap (φ q.1) q.2 :=
  continuous_halfLineMk.comp
    (hφ.comp (continuous_fst.prodMk (continuous_halfLineCoord.comp continuous_snd)))

/-- The twists of a collar over a compact space by a continuous family of real functions, all
equal to the identity on `[R, ∞)`, are jointly continuous. -/
theorem continuous_collarTwist_family {T : Type*} [TopologicalSpace T] [T2Space W]
    [CompactSpace N] (hc : IsOpenEmbedding c) {φ : T → ℝ → ℝ}
    (hφ : Continuous (Function.uncurry φ)) {R : ℝ} (hR : ∀ τ t, R ≤ t → φ τ t = t) :
    Continuous fun q : T × W => collarTwist c (φ q.1) q.2 := by
  rw [continuous_iff_continuousAt]
  rintro ⟨τ, w⟩
  by_cases hw : w ∈ range c
  · obtain ⟨q, rfl⟩ := hw
    have hemb : IsOpenEmbedding (Prod.map (id : T → T) c) := IsOpenEmbedding.id.prodMap hc
    have key : ((fun q : T × W => collarTwist c (φ q.1) q.2) ∘ Prod.map id c) =
        fun p : T × (EuclideanHalfSpace 1 × N) => c (halfLineMap (φ p.1) p.2.1, p.2.2) := by
      funext p
      exact collarTwist_apply hc.injective _ _
    have hcont : Continuous
        fun p : T × (EuclideanHalfSpace 1 × N) => c (halfLineMap (φ p.1) p.2.1, p.2.2) :=
      hc.continuous.comp
        (((continuous_halfLineMap_family hφ).comp
          (continuous_fst.prodMk (continuous_fst.comp continuous_snd))).prodMk
          (continuous_snd.comp continuous_snd))
    have h1 : ContinuousAt ((fun q : T × W => collarTwist c (φ q.1) q.2) ∘ Prod.map id c)
        (τ, q) := by
      rw [key]
      exact hcont.continuousAt
    exact hemb.continuousAt_iff.1 h1
  · have hcl : IsClosed (c '' {q | halfLineCoord q.1 ≤ R}) :=
      isClosed_image_halfLineCoord_le hc.continuous R
    have hw' : w ∉ c '' {q | halfLineCoord q.1 ≤ R} := fun ⟨q, _, h⟩ => hw ⟨q, h⟩
    refine (continuousAt_snd (p := (τ, w))).congr ?_
    filter_upwards [(hcl.isOpen_compl.preimage continuous_snd).mem_nhds hw'] with p hp
    exact (collarTwist_of_notMem_image hc.injective (hR p.1) hp).symm

/-- The profile of the collapse of a collar: at time `0` the identity; at time `1` the function
which is `0` on `[0, 1]`, stretches `[1, 2]` over `[0, 2]` and is the identity on `[2, ∞)`; in
between the convex combination of the two. -/
def collapseProfile (τ t : ℝ) : ℝ :=
  (1 - τ) * t + τ * max 0 (min (2 * t - 2) t)

/-- The collapse profile at time `0` is the identity. -/
theorem collapseProfile_zero (t : ℝ) : collapseProfile 0 t = t := by
  simp [collapseProfile]

/-- The collapse profile at time `1` vanishes on `(-∞, 1]`. -/
theorem collapseProfile_one_of_le {t : ℝ} (ht : t ≤ 1) : collapseProfile 1 t = 0 := by
  have h : min (2 * t - 2) t ≤ 0 := (min_le_left _ _).trans (by linarith)
  simp [collapseProfile, max_eq_left h]

/-- The collapse profile fixes `0` at all times. -/
theorem collapseProfile_apply_zero (τ : ℝ) : collapseProfile τ 0 = 0 := by
  simp [collapseProfile]

/-- The collapse profile is the identity on `[2, ∞)` at all times. -/
theorem collapseProfile_of_two_le (τ : ℝ) {t : ℝ} (ht : 2 ≤ t) : collapseProfile τ t = t := by
  have h1 : min (2 * t - 2) t = t := min_eq_right (by linarith)
  have h2 : max 0 t = t := max_eq_right (by linarith)
  rw [collapseProfile, h1, h2]
  ring

/-- The collapse profile is nonnegative on `[0, ∞)` at the times of the unit interval. -/
theorem collapseProfile_nonneg {τ : ℝ} (h0 : 0 ≤ τ) (h1 : τ ≤ 1) {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ collapseProfile τ t :=
  add_nonneg (mul_nonneg (by linarith) ht) (mul_nonneg h0 (le_max_left _ _))

/-- The collapse profile is continuous in both variables. -/
theorem continuous_collapseProfile : Continuous (Function.uncurry collapseProfile) := by
  unfold collapseProfile Function.uncurry
  fun_prop

/-- The collapse of a collar `c : [0, ∞) × N → W`, as a homotopy from the identity of `W`: at
time `τ` the point `c (t, x)` is at `c (collapseProfile τ t, x)`, and the points outside the
collar stay fixed.  The end map sends `c (t, x)` to `c (0, x)` for `t ≤ 1`. -/
def collarCollapse [T2Space W] [CompactSpace N] (hc : IsOpenEmbedding c) :
    ContinuousMap.Homotopy (ContinuousMap.id W)
      ⟨collarTwist c (collapseProfile 1), by
        have h := continuous_collarTwist_family (T := ℝ) hc continuous_collapseProfile
          (R := 2) (fun τ t ht => collapseProfile_of_two_le τ ht)
        exact h.comp (Continuous.prodMk_right (1 : ℝ))⟩ where
  toFun q := collarTwist c (collapseProfile q.1) q.2
  continuous_toFun := by
    have h := continuous_collarTwist_family (T := ℝ) hc continuous_collapseProfile
      (R := 2) (fun τ t ht => collapseProfile_of_two_le τ ht)
    exact h.comp ((continuous_subtype_val.comp continuous_fst).prodMk continuous_snd)
  map_zero_left w := by
    change collarTwist c (collapseProfile ((0 : I) : ℝ)) w = w
    rw [Icc.coe_zero, collarTwist_congr hc.injective (ψ := id)
      (fun t _ => collapseProfile_zero t), collarTwist_id hc.injective]
    rfl
  map_one_left w := by
    change collarTwist c (collapseProfile ((1 : I) : ℝ)) w = collarTwist c (collapseProfile 1) w
    rw [Icc.coe_one]

variable [T2Space W] [CompactSpace N] (hc : IsOpenEmbedding c)

/-- The collapse of a collar moves the collar points along the collar direction. -/
theorem collarCollapse_apply (τ : I) (q : EuclideanHalfSpace 1 × N) :
    collarCollapse hc (τ, c q) = c (halfLineMap (collapseProfile τ) q.1, q.2) :=
  collarTwist_apply hc.injective _ q

/-- The collapse of a collar fixes the points of the end at all times. -/
theorem collarCollapse_apply_zero (τ : I) (x : N) :
    collarCollapse hc (τ, c (halfLineMk 0, x)) = c (halfLineMk 0, x) := by
  rw [collarCollapse_apply]
  congr 2
  apply halfLineMap_eq_self
  rw [halfLineCoord_mk, max_self, collapseProfile_apply_zero]

/-- The collapse of a collar fixes the points outside the collar at all times. -/
theorem collarCollapse_of_notMem_range (τ : I) {w : W} (hw : w ∉ range c) :
    collarCollapse hc (τ, w) = w :=
  collarTwist_of_notMem_range hw _

/-- The end map of the collapse sends the collar points `c (t, x)` with `t ≤ 1` to the point
`c (0, x)` of the end. -/
theorem collarCollapse_one_apply_of_le {q : EuclideanHalfSpace 1 × N}
    (hq : halfLineCoord q.1 ≤ 1) : collarCollapse hc (1, c q) = c (halfLineMk 0, q.2) := by
  rw [collarCollapse_apply]
  congr 2
  rw [halfLineMap, Icc.coe_one, collapseProfile_one_of_le hq]

end Manifold
