/-
The perturbation of a family of tangles by ambient maps of the box: a polynomial field with
values in the plane of the projection, cut off near the frontier of the box and damped in time.
-/
import Canon.Lemmas.Tangle.Defects
import Canon.Lemmas.Reidemeister.Smooth.Damping

/-!
# Perturbed families of tangles

Let `F` be a smooth family of tangles.  This file perturbs `F` by the ambient maps

`q ↦ q + χ u • cut q • (P q).lift`,

where `χ` is the function `Reidemeister.Smooth.damping` of the time, positive exactly between `0`
and `1`, `cut` is a cut-off function that is positive exactly on an open box strictly inside the
box of the tangles, `P` is the polynomial field `Reidemeister.Smooth.pertField` with values in the
`(x, z)`-plane and `lift` puts the plane into space as the plane `y = 0`.  For small coefficients
of the field the ambient maps are embeddings of the box that fix its frontier, so the perturbed
curves form a smooth family of tangles, which agrees with `F` outside the times between `0` and
`1`; its projection is the perturbation `Reidemeister.Smooth.pertCurve` of the projection of `F`.

## Main definitions and results

* `TangleB.window`, `TangleB.boxCut`: the cut-off functions.
* `TangleB.pertVec`, `TangleB.pertMap`: the perturbation field on space and the ambient map.
* `TangleB.IsSmallPert`: the coefficients are small on the box; `TangleB.eventually_isSmallPert`.
* `TangleB.IsPertFamily`: a family of tangles is the perturbation of another one.
* `TangleB.exists_isPertFamily`: small perturbations of a family of tangles are families of
  tangles.
* `TangleB.IsPertFamily.isSmoothFamily`, `TangleB.IsPertFamily.hasFixedEnds`,
  `TangleB.IsPertFamily.zero_eq`, `TangleB.IsPertFamily.one_eq`,
  `TangleB.IsPertFamily.planeEquiv_projCurve`.
-/

open Set Filter Topology Reidemeister.Smooth
open scoped ContDiff

namespace TangleB

variable {a c : ℕ}

/-! ### Perturbations of the identity -/

section Ambient

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- The sum of the identity and of a multiple, by a factor of absolute value at most one, of a
map whose derivative has norm at most one half on a convex set is injective on this set. -/
theorem injOn_add_smul_of_norm_fderiv_le {V : E → E} {K : Set E} (hK : Convex ℝ K)
    (hV : ∀ x ∈ K, DifferentiableAt ℝ V x) (hb : ∀ x ∈ K, ‖fderiv ℝ V x‖ ≤ 1 / 2) {r : ℝ}
    (hr : |r| ≤ 1) : InjOn (fun x => x + r • V x) K := by
  intro x hx y hy hxy
  have h1 : x - y = r • (V y - V x) := by
    have h2 : x + r • V x = y + r • V y := hxy
    rw [smul_sub]
    rw [← sub_eq_zero] at h2 ⊢
    rw [← h2]
    abel
  have h3 : ‖V y - V x‖ ≤ 1 / 2 * ‖y - x‖ :=
    hK.norm_image_sub_le_of_norm_fderiv_le hV hb hx hy
  have h4 : ‖x - y‖ ≤ 1 / 2 * ‖x - y‖ := by
    calc ‖x - y‖ = |r| * ‖V y - V x‖ := by rw [h1, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖V y - V x‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ ≤ 1 / 2 * ‖x - y‖ := by rw [one_mul, norm_sub_rev x y]; exact h3
  have h5 : ‖x - y‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact sub_eq_zero.1 (norm_eq_zero.1 h5)

/-- The derivative of the sum of the identity and of a multiple, by a factor of absolute value at
most one, of a map whose derivative has norm at most one half is injective. -/
theorem eq_zero_of_fderiv_add_smul_eq_zero {V : E → E} {x : E} (hV : DifferentiableAt ℝ V x)
    (hb : ‖fderiv ℝ V x‖ ≤ 1 / 2) {r : ℝ} (hr : |r| ≤ 1) {v : E}
    (h : fderiv ℝ (fun x => x + r • V x) x v = 0) : v = 0 := by
  have h1 : fderiv ℝ (fun x => x + r • V x) x = ContinuousLinearMap.id ℝ E + r • fderiv ℝ V x := by
    have h2 : HasFDerivAt (fun x => x + r • V x)
        (ContinuousLinearMap.id ℝ E + r • fderiv ℝ V x) x :=
      (hasFDerivAt_id x).add (hV.hasFDerivAt.const_smul r)
    exact h2.fderiv
  rw [h1] at h
  have h3 : v = -(r • fderiv ℝ V x v) := by
    have h4 : v + r • fderiv ℝ V x v = 0 := by simpa using h
    exact eq_neg_of_add_eq_zero_left h4
  have h5 : ‖v‖ ≤ 1 / 2 * ‖v‖ := by
    calc ‖v‖ = |r| * ‖fderiv ℝ V x v‖ := by
          conv_lhs => rw [h3]
          rw [norm_neg, norm_smul, Real.norm_eq_abs]
      _ ≤ 1 * ‖fderiv ℝ V x v‖ := mul_le_mul_of_nonneg_right hr (norm_nonneg _)
      _ ≤ 1 * (‖fderiv ℝ V x‖ * ‖v‖) := by
          rw [one_mul, one_mul]
          exact (fderiv ℝ V x).le_opNorm v
      _ ≤ 1 / 2 * ‖v‖ := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_right hb (norm_nonneg _)
  have h6 : ‖v‖ = 0 := le_antisymm (by linarith) (norm_nonneg _)
  exact norm_eq_zero.1 h6

end Ambient

/-! ### Cut-off functions -/

/-- A smooth function that is positive on the open interval from `a` to `b` and zero elsewhere. -/
noncomputable def window (a b x : ℝ) : ℝ :=
  expNegInvGlue (x - a) * expNegInvGlue (b - x)

/-- The window functions are smooth. -/
theorem contDiff_window (a b : ℝ) : ContDiff ℝ ∞ (window a b) :=
  (expNegInvGlue.contDiff.comp (contDiff_id.sub contDiff_const)).mul
    (expNegInvGlue.contDiff.comp (contDiff_const.sub contDiff_id))

/-- The window functions are nonnegative. -/
theorem window_nonneg (a b x : ℝ) : 0 ≤ window a b x :=
  mul_nonneg (expNegInvGlue.nonneg _) (expNegInvGlue.nonneg _)

/-- A window function vanishes exactly outside its open interval. -/
theorem window_eq_zero_iff {a b x : ℝ} : window a b x = 0 ↔ x ∉ Ioo a b := by
  simp only [window, mul_eq_zero, expNegInvGlue.zero_iff_nonpos, mem_Ioo, not_and_or, not_lt]
  constructor <;> rintro (h | h)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)
  · exact Or.inl (by linarith)
  · exact Or.inr (by linarith)

/-- The damping function of the time takes values between `0` and `1`. -/
theorem abs_damping_le_one (u : ℝ) : |damping u| ≤ 1 := by
  have h1 : ∀ x : ℝ, expNegInvGlue x ≤ 1 := by
    intro x
    by_cases hx : x ≤ 0
    · rw [expNegInvGlue.zero_of_nonpos hx]
      exact zero_le_one
    · push Not at hx
      rw [expNegInvGlue, if_neg (not_le.2 hx)]
      exact Real.exp_le_one_iff.2 (neg_nonpos.2 (inv_nonneg.2 hx.le))
  have h0 : ∀ x : ℝ, 0 ≤ expNegInvGlue x := expNegInvGlue.nonneg
  rw [damping, abs_of_nonneg (mul_nonneg (h0 _) (h0 _))]
  calc expNegInvGlue u * expNegInvGlue (1 - u) ≤ 1 * 1 :=
        mul_le_mul (h1 _) (h1 _) (h0 _) zero_le_one
    _ = 1 := one_mul 1

/-- The cut-off function of a box: positive on the open box
`(m, w - m) × (-1 + m, 1 - m) × (ζ, h - ζ)` and zero elsewhere. -/
noncomputable def boxCut (m ζ w h : ℝ) (q : ℝ × ℝ × ℝ) : ℝ :=
  window m (w - m) q.1 * window (-1 + m) (1 - m) q.2.1 * window ζ (h - ζ) q.2.2

/-- The cut-off function of a box is smooth. -/
theorem contDiff_boxCut (m ζ w h : ℝ) : ContDiff ℝ ∞ (boxCut m ζ w h) :=
  (((contDiff_window _ _).comp contDiff_fst).mul
    ((contDiff_window _ _).comp (contDiff_fst.comp contDiff_snd))).mul
    ((contDiff_window _ _).comp (contDiff_snd.comp contDiff_snd))

/-- The cut-off function of a box is nonnegative. -/
theorem boxCut_nonneg (m ζ w h : ℝ) (q : ℝ × ℝ × ℝ) : 0 ≤ boxCut m ζ w h q :=
  mul_nonneg (mul_nonneg (window_nonneg _ _ _) (window_nonneg _ _ _)) (window_nonneg _ _ _)

/-- The cut-off function of a box does not vanish exactly on the open box. -/
theorem boxCut_ne_zero_iff {m ζ w h : ℝ} {q : ℝ × ℝ × ℝ} :
    boxCut m ζ w h q ≠ 0 ↔
      q.1 ∈ Ioo m (w - m) ∧ q.2.1 ∈ Ioo (-1 + m) (1 - m) ∧ q.2.2 ∈ Ioo ζ (h - ζ) := by
  simp only [boxCut, ne_eq, mul_eq_zero, window_eq_zero_iff, not_or, not_not, and_assoc]

/-! ### The perturbation field and the ambient map -/

/-- The plane as the plane `y = 0` of space. -/
noncomputable def planeLift : ℝ × ℝ →L[ℝ] ℝ × ℝ × ℝ :=
  (ContinuousLinearMap.fst ℝ ℝ ℝ).prod
    ((0 : ℝ × ℝ →L[ℝ] ℝ).prod (ContinuousLinearMap.snd ℝ ℝ ℝ))

/-- The value of the lift of the plane to space. -/
@[simp]
theorem planeLift_apply (v : ℝ × ℝ) : planeLift v = (v.1, 0, v.2) :=
  rfl

section Pert

variable (S D : ℕ) (cut : ℝ × ℝ × ℝ → ℝ)

/-- The perturbation field on space: the polynomial field with coefficients `p`, with values in
the `(x, z)`-plane, damped by the cut-off function `cut`. -/
noncomputable def pertVec (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))
    (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  cut q • planeLift (planeEquiv.symm (pertField S D p (spaceEquiv q)))

/-- The ambient map of the perturbation: the point `q` is moved by `r` times the perturbation
field. -/
noncomputable def pertMap (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (q : ℝ × ℝ × ℝ) : ℝ × ℝ × ℝ :=
  q + r • pertVec S D cut p q

variable {S D cut}

/-- The perturbation field is jointly smooth in the coefficients and the point. -/
theorem contDiff_pertVec (hcut : ContDiff ℝ ∞ cut) :
    ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ × ℝ) =>
      pertVec S D cut z.1 z.2 := by
  have h0 : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × ℝ × ℝ) => ((z.1, spaceEquiv z.2) :
        (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × EuclideanSpace ℝ (Fin 3)) :=
    contDiff_fst.prodMk (spaceEquiv.contDiff.comp contDiff_snd)
  have h1 := ContDiff.comp (g := fun q : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      EuclideanSpace ℝ (Fin 3) => pertField S D q.1 q.2) (contDiff_pertField S D) h0
  have h2 := planeLift.contDiff.comp (planeEquiv.symm.contDiff.comp h1)
  have h3 : ContDiff ℝ ∞ fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × ℝ × ℝ) => cut z.2 := hcut.comp contDiff_snd
  have h4 := h3.smul h2
  exact h4

/-- The perturbation field with given coefficients is smooth. -/
theorem contDiff_pertVec_right (hcut : ContDiff ℝ ∞ cut)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) : ContDiff ℝ ∞ (pertVec S D cut p) :=
  (contDiff_pertVec hcut).comp (contDiff_const.prodMk contDiff_id)

/-- The ambient map is smooth. -/
theorem contDiff_pertMap (hcut : ContDiff ℝ ∞ cut)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ) :
    ContDiff ℝ ∞ (pertMap S D cut p r) := by
  have h1 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => r • pertVec S D cut p q :=
    (contDiff_pertVec_right hcut p).const_smul r
  have h2 : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ => q := contDiff_id
  exact h2.add h1

/-- With zero coefficients the perturbation field vanishes. -/
theorem pertVec_zero (q : ℝ × ℝ × ℝ) : pertVec S D cut 0 q = 0 := by
  simp [pertVec, pertField_zero]

/-- The perturbation field vanishes where the cut-off function does. -/
theorem pertVec_of_eq_zero {q : ℝ × ℝ × ℝ} (h : cut q = 0)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) : pertVec S D cut p q = 0 := by
  simp [pertVec, h]

/-- The ambient map fixes the points at which the cut-off function vanishes. -/
theorem pertMap_of_eq_zero {q : ℝ × ℝ × ℝ} (h : cut q = 0)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ) : pertMap S D cut p r q = q := by
  simp [pertMap, pertVec_of_eq_zero h]

/-- The ambient map with factor zero is the identity. -/
theorem pertMap_zero (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (q : ℝ × ℝ × ℝ) :
    pertMap S D cut p 0 q = q := by
  simp [pertMap]

/-- The ambient map does not change the coordinate `y`. -/
theorem pertMap_snd_fst (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (q : ℝ × ℝ × ℝ) : (pertMap S D cut p r q).2.1 = q.2.1 := by
  simp [pertMap, pertVec]

/-- The projection of the image of a point under the ambient map, in the coordinates of the
Euclidean plane. -/
theorem planeEquiv_proj_pertMap (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ)
    (q : ℝ × ℝ × ℝ) :
    planeEquiv (proj (pertMap S D cut p r q)) =
      planeEquiv (proj q) + (r * cut q) • pertField S D p (spaceEquiv q) := by
  have h1 : proj (pertMap S D cut p r q) =
      proj q + (r * cut q) • planeEquiv.symm (pertField S D p (spaceEquiv q)) := by
    simp only [pertMap, pertVec, ← projL_apply, map_add, map_smul, mul_smul]
    rfl
  rw [h1, map_add, map_smul, ContinuousLinearEquiv.apply_symm_apply]

/-- Where the cut-off function vanishes the derivative of the perturbation field vanishes, if
the cut-off function is smooth and nonnegative. -/
theorem fderiv_pertVec_of_eq_zero (hcut : ContDiff ℝ ∞ cut) (hnn : ∀ q, 0 ≤ cut q)
    {q : ℝ × ℝ × ℝ} (h : cut q = 0) (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) :
    fderiv ℝ (pertVec S D cut p) q = 0 := by
  have hmin : IsLocalMin cut q := Filter.Eventually.of_forall fun x => by rw [h]; exact hnn x
  have h0 : fderiv ℝ cut q = 0 := hmin.fderiv_eq_zero
  have hW : ContDiff ℝ ∞ fun q : ℝ × ℝ × ℝ =>
      planeLift (planeEquiv.symm (pertField S D p (spaceEquiv q))) :=
    planeLift.contDiff.comp (planeEquiv.symm.contDiff.comp
      ((contDiff_pertField_right S D p).comp spaceEquiv.contDiff))
  have h1 := fderiv_smul (c := cut)
    (f := fun q : ℝ × ℝ × ℝ => planeLift (planeEquiv.symm (pertField S D p (spaceEquiv q))))
    ((hcut.differentiable (by simp)) q) ((hW.differentiable (by simp)) q)
  have h2 : pertVec S D cut p = cut • fun q : ℝ × ℝ × ℝ =>
      planeLift (planeEquiv.symm (pertField S D p (spaceEquiv q))) := rfl
  rw [h2, h1, h, h0]
  simp

/-- On a compact set the perturbation field and its derivative are small for small
coefficients. -/
theorem eventually_pertVec_small (hcut : ContDiff ℝ ∞ cut) {K : Set (ℝ × ℝ × ℝ)}
    (hK : IsCompact K) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)), ∀ q ∈ K,
      ‖pertVec S D cut p q‖ < ε ∧ ‖fderiv ℝ (pertVec S D cut p) q‖ < ε := by
  have hc1 : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × ℝ × ℝ) => pertVec S D cut z.1 z.2 := (contDiff_pertVec hcut).continuous
  have hc2 : Continuous fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) ×
      (ℝ × ℝ × ℝ) => fderiv ℝ (pertVec S D cut z.1) z.2 := by
    have h := ContDiff.fderiv (𝕜 := ℝ) (m := ∞) (n := 0)
      (f := fun z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ × ℝ) =>
        pertVec S D cut z.1) (g := fun z => z.2)
      ((contDiff_pertVec hcut).comp (contDiff_fst.fst.prodMk contDiff_snd))
      contDiff_snd (by simp)
    exact h.continuous
  refine hK.eventually_forall_of_forall_eventually fun q _ => ?_
  have e1 : pertVec S D cut 0 q = 0 := pertVec_zero q
  have e2 : fderiv ℝ (pertVec S D cut (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2))) q
      = 0 := by
    have : pertVec S D cut (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) = fun _ => 0 :=
      funext pertVec_zero
    rw [this]
    simp
  have h1 : ∀ᶠ z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ × ℝ) in 𝓝 (0, q),
      ‖pertVec S D cut z.1 z.2‖ < ε := by
    have h0 : ‖pertVec S D cut 0 q‖ < ε := by rw [e1, norm_zero]; exact hε
    exact (hc1.norm.tendsto (0, q)).eventually (gt_mem_nhds h0)
  have h2 : ∀ᶠ z : (Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) × (ℝ × ℝ × ℝ) in 𝓝 (0, q),
      ‖fderiv ℝ (pertVec S D cut z.1) z.2‖ < ε := by
    have h0 : ‖fderiv ℝ (pertVec S D cut 0) q‖ < ε := by rw [e2, norm_zero]; exact hε
    exact (hc2.norm.tendsto (0, q)).eventually (gt_mem_nhds h0)
  exact h1.and h2

end Pert

/-! ### Small perturbations -/

section Small

variable {S D : ℕ} {cut : ℝ × ℝ × ℝ → ℝ}

/-- The coefficients `p` are small on the box of width `w` and height `h`: there the perturbation
field has norm less than `ε` and its derivative has norm at most one half. -/
def IsSmallPert (S D : ℕ) (cut : ℝ × ℝ × ℝ → ℝ) (w h ε : ℝ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ q ∈ closedBox w h,
    ‖pertVec S D cut p q‖ < ε ∧ ‖fderiv ℝ (pertVec S D cut p) q‖ ≤ 1 / 2

/-- The closed box is compact. -/
theorem isCompact_closedBox (w h : ℝ) : IsCompact (closedBox w h) :=
  isCompact_Icc.prod (isCompact_Icc.prod isCompact_Icc)

/-- The closed box is convex. -/
theorem convex_closedBox (w h : ℝ) : Convex ℝ (closedBox w h) :=
  (convex_Icc _ _).prod ((convex_Icc _ _).prod (convex_Icc _ _))

/-- All coefficients close to zero are small. -/
theorem eventually_isSmallPert (hcut : ContDiff ℝ ∞ cut) (w h : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ p in 𝓝 (0 : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)),
      IsSmallPert S D cut w h ε p := by
  filter_upwards [eventually_pertVec_small (S := S) (D := D) hcut (isCompact_closedBox w h)
    (lt_min hε (by norm_num : (0 : ℝ) < 1 / 2))] with p hp q hq
  exact ⟨(hp q hq).1.trans_le (min_le_left _ _), ((hp q hq).2.trans_le (min_le_right _ _)).le⟩

/-- For small coefficients the ambient map moves the points of the box by less than `ε`. -/
theorem IsSmallPert.norm_pertMap_sub_lt {w h ε : ℝ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} (hp : IsSmallPert S D cut w h ε p)
    {r : ℝ} (hr : |r| ≤ 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ closedBox w h) :
    ‖pertMap S D cut p r q - q‖ < ε := by
  have h1 : pertMap S D cut p r q - q = r • pertVec S D cut p q := by
    simp [pertMap]
  rw [h1, norm_smul, Real.norm_eq_abs]
  calc |r| * ‖pertVec S D cut p q‖ ≤ 1 * ‖pertVec S D cut p q‖ :=
        mul_le_mul_of_nonneg_right hr (norm_nonneg _)
    _ < ε := by rw [one_mul]; exact (hp q hq).1

/-- For small coefficients the ambient map is injective on the box. -/
theorem IsSmallPert.injOn_pertMap (hcut : ContDiff ℝ ∞ cut) {w h ε : ℝ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} (hp : IsSmallPert S D cut w h ε p)
    {r : ℝ} (hr : |r| ≤ 1) : InjOn (pertMap S D cut p r) (closedBox w h) :=
  injOn_add_smul_of_norm_fderiv_le (convex_closedBox w h)
    (fun x _ => ((contDiff_pertVec_right hcut p).differentiable (by simp)) x)
    (fun x hx => (hp x hx).2) hr

/-- For small coefficients the derivative of the ambient map is injective at the points of the
box. -/
theorem IsSmallPert.eq_zero_of_fderiv_pertMap (hcut : ContDiff ℝ ∞ cut) {w h ε : ℝ}
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)} (hp : IsSmallPert S D cut w h ε p)
    {r : ℝ} (hr : |r| ≤ 1) {q : ℝ × ℝ × ℝ} (hq : q ∈ closedBox w h) {v : ℝ × ℝ × ℝ}
    (hv : fderiv ℝ (pertMap S D cut p r) q v = 0) : v = 0 :=
  eq_zero_of_fderiv_add_smul_eq_zero
    (((contDiff_pertVec_right hcut p).differentiable (by simp)) q) (hp q hq).2 hr hv

/-- The ambient map for the cut-off function of a box fixes the frontier of the closed box. -/
theorem pertMap_boxCut_of_mem_frontier {m ζ w h : ℝ} (hm : 0 ≤ m) (hζ : 0 ≤ ζ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (r : ℝ) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ frontier (closedBox w h)) : pertMap S D (boxCut m ζ w h) p r q = q := by
  refine pertMap_of_eq_zero ?_ p r
  by_contra hne
  rw [frontier_closedBox] at hq
  obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := boxCut_ne_zero_iff.1 hne
  exact hq.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith, by linarith⟩

/-- For small coefficients the ambient map for the cut-off function of a box maps the closed
box into itself. -/
theorem IsSmallPert.mapsTo_pertMap {m ζ w h ε : ℝ} (hεm : ε ≤ m) (hεζ : ε ≤ ζ)
    {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)}
    (hp : IsSmallPert S D (boxCut m ζ w h) w h ε p) {r : ℝ} (hr : |r| ≤ 1) :
    MapsTo (pertMap S D (boxCut m ζ w h) p r) (closedBox w h) (closedBox w h) := by
  intro q hq
  by_cases h0 : boxCut m ζ w h q = 0
  · rw [pertMap_of_eq_zero h0]
    exact hq
  · obtain ⟨⟨h1, h2⟩, ⟨h3, h4⟩, h5, h6⟩ := boxCut_ne_zero_iff.1 h0
    have hlt := hp.norm_pertMap_sub_lt hr hq
    set q' := pertMap S D (boxCut m ζ w h) p r q with hq'
    have hx : |q'.1 - q.1| < ε := lt_of_le_of_lt (norm_fst_le (q' - q)) hlt
    have hy : |q'.2.1 - q.2.1| < ε :=
      lt_of_le_of_lt ((norm_fst_le (q' - q).2).trans (norm_snd_le (q' - q))) hlt
    have hz : |q'.2.2 - q.2.2| < ε :=
      lt_of_le_of_lt ((norm_snd_le (q' - q).2).trans (norm_snd_le (q' - q))) hlt
    rw [abs_sub_lt_iff] at hx hy hz
    exact mem_closedBox.2 ⟨by linarith, by linarith, by linarith, by linarith, by linarith,
      by linarith⟩

end Small

/-! ### The perturbed family -/

section Family

variable {S D : ℕ} {cut : ℝ × ℝ × ℝ → ℝ} {p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)}
  {F G : ℝ → TangleB a c}

/-- The family `G` of tangles is the perturbation of the family `F` by the polynomial field with
coefficients `p`, damped by the cut-off function `cut` and, in time, by
`Reidemeister.Smooth.damping`: the members have the same boxes, and the components of `G u` are
the images of those of `F u` under the ambient map. -/
structure IsPertFamily (S D : ℕ) (cut : ℝ × ℝ × ℝ → ℝ)
    (p : Fin S → Fin (D + 1) → EuclideanSpace ℝ (Fin 2)) (F G : ℝ → TangleB a c) : Prop where
  /-- The members have the same width. -/
  width_eq : ∀ u, (G u).width = (F u).width
  /-- The members have the same height. -/
  height_eq : ∀ u, (G u).height = (F u).height
  /-- The components of `G u` are the images of those of `F u` under the ambient map. -/
  curve_eq : ∀ u k t,
    familyCurve G k u t = pertMap S D cut p (damping u) (familyCurve F k u t)

/-- The points of the members of a smooth family lie in the closed box of the family. -/
theorem IsSmoothFamily.familyCurve_mem_closedBox (hF : IsSmoothFamily F) (u : ℝ)
    {k : Fin a ⊕ Fin c} {t : ℝ} (ht : t ∈ familyDomain k) :
    familyCurve F k u t ∈ closedBox (F 0).width (F 0).height := by
  rw [← hF.width_eq u 0, ← hF.height_eq u 0]
  cases k with
  | inl i => exact (F u).arc_mem_closedBox i ht
  | inr j => exact (F u).circle_mem_closedBox j t

/-- **Small perturbations of a family of tangles are families of tangles.**  For small
coefficients the images of the members of a smooth family under the ambient maps for the cut-off
function of a box inside the box of the family are tangles. -/
theorem exists_isPertFamily (hF : IsSmoothFamily F) {m ζ ε : ℝ} (hm : 0 ≤ m) (hζ : 0 ≤ ζ)
    (hεm : ε ≤ m) (hεζ : ε ≤ ζ)
    (hp : IsSmallPert S D (boxCut m ζ (F 0).width (F 0).height) (F 0).width (F 0).height ε p) :
    ∃ G : ℝ → TangleB a c, IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G := by
  have hcut := contDiff_boxCut m ζ (F 0).width (F 0).height
  refine ⟨fun u => (F u).ambientImage
    (pertMap S D (boxCut m ζ (F 0).width (F 0).height) p (damping u))
    (contDiff_pertMap hcut p _) ?_ ?_ ?_ ?_, fun u => rfl, fun u => rfl, fun u k t => ?_⟩
  · rw [hF.width_eq u 0, hF.height_eq u 0]
    exact hp.injOn_pertMap hcut (abs_damping_le_one u)
  · rw [hF.width_eq u 0, hF.height_eq u 0]
    exact hp.mapsTo_pertMap hεm hεζ (abs_damping_le_one u)
  · rw [hF.width_eq u 0, hF.height_eq u 0]
    exact fun x hx v hv => hp.eq_zero_of_fderiv_pertMap hcut (abs_damping_le_one u) hx hv
  · rw [hF.width_eq u 0, hF.height_eq u 0]
    exact fun x hx => pertMap_boxCut_of_mem_frontier hm hζ p _ hx
  · cases k with
    | inl i => rfl
    | inr j => rfl

/-- The perturbation of a smooth family is a smooth family. -/
theorem IsPertFamily.isSmoothFamily (h : IsPertFamily S D cut p F G) (hcut : ContDiff ℝ ∞ cut)
    (hF : IsSmoothFamily F) : IsSmoothFamily G := by
  have key : ∀ k : Fin a ⊕ Fin c, ContDiff ℝ ∞ fun z : ℝ × ℝ => familyCurve G k z.1 z.2 := by
    intro k
    have h1 : ContDiff ℝ ∞ fun z : ℝ × ℝ => familyCurve F k z.1 z.2 :=
      hF.contDiff_familyCurve k
    have h2 : ContDiff ℝ ∞ fun z : ℝ × ℝ => pertVec S D cut p (familyCurve F k z.1 z.2) :=
      (contDiff_pertVec_right hcut p).comp h1
    have h3 : ContDiff ℝ ∞ fun z : ℝ × ℝ => damping z.1 := contDiff_damping.comp contDiff_fst
    have h4 := h1.add (h3.smul h2)
    have h5 : (fun z : ℝ × ℝ => familyCurve G k z.1 z.2) = fun z : ℝ × ℝ =>
        familyCurve F k z.1 z.2 + damping z.1 • pertVec S D cut p (familyCurve F k z.1 z.2) :=
      funext fun z => h.curve_eq z.1 k z.2
    rw [h5]
    exact h4
  exact ⟨fun u => by rw [h.width_eq, h.width_eq, hF.width_eq u 0],
    fun u => by rw [h.height_eq, h.height_eq, hF.height_eq u 0],
    fun i => key (Sum.inl i), fun j => key (Sum.inr j)⟩

/-- At the times at which the damping function of the time vanishes the perturbed family agrees
with the given one. -/
theorem IsPertFamily.eq_of_damping_eq_zero (h : IsPertFamily S D cut p F G) {u : ℝ}
    (hu : damping u = 0) : G u = F u := by
  refine ext_of (h.width_eq u) (h.height_eq u) (fun i t => ?_) fun j t => ?_
  · have := h.curve_eq u (Sum.inl i) t
    rw [hu, pertMap_zero] at this
    exact this
  · have := h.curve_eq u (Sum.inr j) t
    rw [hu, pertMap_zero] at this
    exact this

/-- The perturbed family starts at the same tangle. -/
theorem IsPertFamily.zero_eq (h : IsPertFamily S D cut p F G) : G 0 = F 0 :=
  h.eq_of_damping_eq_zero ((damping_eq_zero_iff 0).2 (by simp))

/-- The perturbed family ends at the same tangle. -/
theorem IsPertFamily.one_eq (h : IsPertFamily S D cut p F G) : G 1 = F 1 :=
  h.eq_of_damping_eq_zero ((damping_eq_zero_iff 1).2 (by simp))

/-- The projection of the perturbed family, in the coordinates of the Euclidean plane, is the
perturbation `Reidemeister.Smooth.pertCurve` of the projection of the given family. -/
theorem IsPertFamily.planeEquiv_projCurve (h : IsPertFamily S D cut p F G) :
    (fun u k t => planeEquiv (projCurve G k u t)) =
      pertCurve S D (fun u k t => damping u * cut (familyCurve F k u t))
        (fun u k t => spaceEquiv (familyCurve F k u t))
        (fun u k t => planeEquiv (projCurve F k u t)) p := by
  funext u k t
  rw [projCurve, h.curve_eq, planeEquiv_proj_pertMap]
  rfl

/-- The cut-off function of a box inside the box of a tangle vanishes at the points of the two
lines that carry the end points. -/
theorem boxCut_of_mem_endLines {m ζ w h : ℝ} (hζ : 0 ≤ ζ) {q : ℝ × ℝ × ℝ}
    (hq : q ∈ endLines w h) : boxCut m ζ w h q = 0 := by
  by_contra hne
  obtain ⟨-, -, h5, h6⟩ := boxCut_ne_zero_iff.1 hne
  rcases hq.2.2.2 with h0 | h0 <;> rw [h0] at h5 h6 <;> linarith

/-- The perturbation for the cut-off function of a box inside the box of the family does not
move the end points of the arcs. -/
theorem IsPertFamily.arc_end_eq {m ζ : ℝ} (hζ : 0 ≤ ζ)
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G) (hF : IsSmoothFamily F)
    (u : ℝ) (i : Fin a) : (G u).arc i 0 = (F u).arc i 0 ∧ (G u).arc i 1 = (F u).arc i 1 := by
  have h0 := (F u).arc_zero_mem i
  have h1 := (F u).arc_one_mem i
  rw [hF.width_eq u 0, hF.height_eq u 0] at h0 h1
  exact ⟨(h.curve_eq u (Sum.inl i) 0).trans
      (pertMap_of_eq_zero (boxCut_of_mem_endLines hζ h0) p _),
    (h.curve_eq u (Sum.inl i) 1).trans (pertMap_of_eq_zero (boxCut_of_mem_endLines hζ h1) p _)⟩

/-- The perturbation for the cut-off function of a box inside the box of the family keeps the
end points fixed. -/
theorem IsPertFamily.hasFixedEnds {m ζ : ℝ} (hζ : 0 ≤ ζ)
    (h : IsPertFamily S D (boxCut m ζ (F 0).width (F 0).height) p F G) (hF : IsSmoothFamily F)
    (hE : HasFixedEnds F) : HasFixedEnds G := by
  intro u i
  rw [(h.arc_end_eq hζ hF u i).1, (h.arc_end_eq hζ hF u i).2, (h.arc_end_eq hζ hF 0 i).1,
    (h.arc_end_eq hζ hF 0 i).2]
  exact hE u i

end Family

end TangleB
