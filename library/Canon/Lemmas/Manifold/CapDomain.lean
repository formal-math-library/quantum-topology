/-
Convex planar domains bounded by finitely many graphs over their chords, and their symmetries.
-/
import Canon.Lemmas.Manifold.SupportedFamily
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Complex.Basic
import Mathlib.Analysis.Complex.Isometry
import Mathlib.Analysis.Complex.RealDeriv
import Mathlib.LinearAlgebra.Complex.Module
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Order.IntermediateValue

/-!
# Planar domains bounded by caps

A cap domain is a compact convex neighbourhood of the origin of the plane whose frontier is made
of finitely many caps, graphs of functions over segments in given directions, meeting at corners
with independent tangents; it carries a function which vanishes on the frontier and increases
outwards.  Discs cut off along chords and rectangles are examples.

A map of the plane which is an orientation-preserving local diffeomorphism near the frontier,
carries the frontier into itself and fixes two neighbouring corners, fixes all corners and maps
each cap to itself, increasingly.

## Main definitions and results

* `Manifold.CapDomain`: cap domains.
* `Manifold.CapDomain.exists_param`: the maps of the caps into themselves.
-/

open Set Function Filter Metric Complex
open scoped ContDiff Topology ComplexConjugate

noncomputable section

namespace Manifold

/-- The oriented area spanned by two vectors of the plane. -/
def complexCross (z w : ℂ) : ℝ := z.re * w.im - z.im * w.re

/-- The determinant of a real linear map of the plane is the area of the images of `1` and `I`. -/
theorem det_eq_complexCross (L : ℂ →L[ℝ] ℂ) : L.det = complexCross (L 1) (L Complex.I) := by
  rw [ContinuousLinearMap.det, ← LinearMap.det_toMatrix Complex.basisOneI, Matrix.det_fin_two]
  simp [LinearMap.toMatrix_apply, Complex.coe_basisOneI, Complex.coe_basisOneI_repr, complexCross]
  ring

/-- A real linear map of the plane multiplies areas by its determinant. -/
theorem complexCross_map (L : ℂ →L[ℝ] ℂ) (z w : ℂ) :
    complexCross (L z) (L w) = L.det * complexCross z w := by
  have h : ∀ v : ℂ, L v = v.re • L 1 + v.im • L Complex.I := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul]
  rw [h z, h w, det_eq_complexCross]
  simp only [complexCross, add_re, add_im, smul_re, smul_im, smul_eq_mul]
  ring

/-- Multiplying both vectors by a unit keeps the area. -/
theorem complexCross_unit_mul {d : ℂ} (hd : ‖d‖ = 1) (z w : ℂ) :
    complexCross (d * z) (d * w) = complexCross z w := by
  have h : d.re ^ 2 + d.im ^ 2 = 1 := by
    rw [← one_pow (M := ℝ) 2, ← hd, Complex.sq_norm, Complex.normSq_apply]; ring
  simp only [complexCross, mul_re, mul_im]
  linear_combination (z.re * w.im - z.im * w.re) * h

/-- Two vectors in the kernel of a non-zero functional of the plane span no area. -/
theorem complexCross_eq_zero {α : ℂ →L[ℝ] ℝ} (hα : α ≠ 0) {z w : ℂ} (hz : α z = 0) (hw : α w = 0) :
    complexCross z w = 0 := by
  have h : ∀ v : ℂ, α v = v.re * α 1 + v.im * α Complex.I := fun v => by
    conv_lhs => rw [show v = v.re • (1 : ℂ) + v.im • Complex.I by apply Complex.ext <;> simp]
    rw [map_add, map_smul, map_smul, smul_eq_mul, smul_eq_mul]
  rw [h] at hz hw
  by_contra hne
  have h1 : complexCross z w * α 1 = 0 := by
    simp only [complexCross]; linear_combination w.im * hz - z.im * hw
  have h2 : complexCross z w * α Complex.I = 0 := by
    simp only [complexCross]; linear_combination -w.re * hz + z.re * hw
  refine hα (ContinuousLinearMap.ext fun v => ?_)
  rw [h, (mul_eq_zero.1 h1).resolve_left hne, (mul_eq_zero.1 h2).resolve_left hne]
  simp

/-- A **cap domain** with `n` caps: the `i`-th cap is the graph of `height i` over the interval
`[lo i, hi i]` in the frame `dir i`, `I * dir i`, and the cap after it is the `next i`-th one. -/
structure CapDomain (n : ℕ) where
  /-- The domain. -/
  carrier : Set ℂ
  /-- A function which vanishes on the frontier and increases outwards. -/
  defining : ℂ → ℝ
  /-- The outward direction of a cap. -/
  dir : Fin n → ℂ
  /-- The function whose graph is a cap. -/
  height : Fin n → ℝ → ℝ
  /-- The derivative of the height. -/
  slope : Fin n → ℝ → ℝ
  /-- The left end of the interval under a cap. -/
  lo : Fin n → ℝ
  /-- The right end of the interval under a cap. -/
  hi : Fin n → ℝ
  /-- The cap which follows a cap. -/
  next : Fin n → Fin n
  isCompact : IsCompact carrier
  convex : Convex ℝ carrier
  zero_mem : (0 : ℂ) ∈ interior carrier
  contDiff_defining : ContDiff ℝ ∞ defining
  norm_dir : ∀ i, ‖dir i‖ = 1
  lo_lt_hi : ∀ i, lo i < hi i
  hasDerivAt_height : ∀ i, ∀ t ∈ Icc (lo i) (hi i), HasDerivAt (height i) (slope i t) t
  frontier_eq : frontier carrier =
    ⋃ i, (fun t => dir i * ((height i t : ℂ) + t * Complex.I)) '' Icc (lo i) (hi i)
  defining_eq_zero : ∀ i, ∀ t ∈ Icc (lo i) (hi i),
    defining (dir i * ((height i t : ℂ) + t * Complex.I)) = 0
  outward : ∀ i, ∀ t ∈ Ioo (lo i) (hi i),
    0 < fderiv ℝ defining (dir i * ((height i t : ℂ) + t * Complex.I))
      (dir i * ((height i t : ℂ) + t * Complex.I))
  star : ∀ i, ∀ t ∈ Icc (lo i) (hi i), ∀ u ∈ Icc (lo i) (hi i),
    0 < height i t - t * slope i u
  separated : ∀ i, ∀ y ∈ frontier carrier,
    y ∉ (fun t => dir i * ((height i t : ℂ) + t * Complex.I)) '' Icc (lo i) (hi i) →
    ∀ t ∈ Icc (lo i) (hi i), (conj (dir i) * y).re < height i t
  disjoint : ∀ i j, j ≠ i → ∀ t ∈ Ioo (lo i) (hi i),
    dir i * ((height i t : ℂ) + t * Complex.I) ∉
      (fun t => dir j * ((height j t : ℂ) + t * Complex.I)) '' Icc (lo j) (hi j)
  corner_next : ∀ i, dir i * ((height i (hi i) : ℂ) + hi i * Complex.I) =
    dir (next i) * ((height (next i) (lo (next i)) : ℂ) + lo (next i) * Complex.I)
  corner_inj : Injective fun i => dir i * ((height i (lo i) : ℂ) + lo i * Complex.I)
  corner_indep : ∀ i, complexCross (dir i * ((slope i (hi i) : ℂ) + Complex.I))
    (dir (next i) * ((slope (next i) (lo (next i)) : ℂ) + Complex.I)) ≠ 0
  next_injective : Injective next
  next_ne : ∀ i, next i ≠ i
  next_next_ne : ∀ i, next (next i) ≠ i
  next_transitive : ∀ i j, ∃ k : ℕ, next^[k] i = j

namespace CapDomain

variable {n : ℕ} (Q : CapDomain n)

/-- The point of the `i`-th cap over `t`. -/
def pt (i : Fin n) (t : ℝ) : ℂ := Q.dir i * ((Q.height i t : ℂ) + t * Complex.I)

/-- The tangent of the `i`-th cap over `t`. -/
def tan (i : Fin n) (t : ℝ) : ℂ := Q.dir i * ((Q.slope i t : ℂ) + Complex.I)

/-- The `i`-th cap. -/
def cap (i : Fin n) : Set ℂ := Q.pt i '' Icc (Q.lo i) (Q.hi i)

/-- The coordinate along the chord of the `i`-th cap. -/
def along (i : Fin n) : ℂ →L[ℝ] ℝ :=
  Complex.imCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (Q.dir i)))

/-- The coordinate across the chord of the `i`-th cap. -/
def across (i : Fin n) : ℂ →L[ℝ] ℝ :=
  Complex.reCLM.comp (ContinuousLinearMap.mul ℝ ℂ (conj (Q.dir i)))

/-- The direction of a cap has length one: multiplying by it and then by its conjugate changes
nothing. -/
theorem conj_dir_mul (i : Fin n) (z : ℂ) : conj (Q.dir i) * (Q.dir i * z) = z := by
  rw [← mul_assoc, Complex.conj_mul', Q.norm_dir]
  simp

/-- The point of a cap with parameter `t` has the coordinate `t` along the cap. -/
@[simp]
theorem along_pt (i : Fin n) (t : ℝ) : Q.along i (Q.pt i t) = t := by
  simp [along, pt, conj_dir_mul]

/-- The point of a cap with parameter `t` lies at the height of the cap at `t`. -/
@[simp]
theorem across_pt (i : Fin n) (t : ℝ) : Q.across i (Q.pt i t) = Q.height i t := by
  simp [across, pt, conj_dir_mul]

/-- The tangent of a cap advances the coordinate along the cap at unit speed. -/
@[simp]
theorem along_tan (i : Fin n) (t : ℝ) : Q.along i (Q.tan i t) = 1 := by
  simp [along, tan, conj_dir_mul]

/-- The area spanned by a point of a cap and a tangent of the same cap. -/
theorem complexCross_tan_pt (i : Fin n) (u t : ℝ) :
    complexCross (Q.tan i u) (Q.pt i t) = t * Q.slope i u - Q.height i t := by
  have h : complexCross (Q.tan i u) (Q.pt i t) =
      ((Q.dir i).re ^ 2 + (Q.dir i).im ^ 2) * (t * Q.slope i u - Q.height i t) := by
    simp only [tan, pt, complexCross, mul_re, mul_im, add_re, add_im, ofReal_re, ofReal_im, I_re,
      I_im]
    ring
  rw [h, show (Q.dir i).re ^ 2 + (Q.dir i).im ^ 2 = ‖Q.dir i‖ ^ 2 by
    rw [Complex.sq_norm, normSq_apply]; ring, Q.norm_dir, one_pow, one_mul]

/-- Different parameters of a cap give different points. -/
theorem pt_injective (i : Fin n) : Injective (Q.pt i) := fun t t' h => by
  simpa using congrArg (Q.along i) h

/-- The tangent of a cap is the derivative of its parametrisation. -/
theorem hasDerivAt_pt (i : Fin n) {t : ℝ} (ht : t ∈ Icc (Q.lo i) (Q.hi i)) :
    HasDerivAt (Q.pt i) (Q.tan i t) t := by
  have h1 : HasDerivAt (fun s => (Q.height i s : ℂ)) (Q.slope i t : ℂ) t :=
    (Q.hasDerivAt_height i t ht).ofReal_comp
  have h2 : HasDerivAt (fun s : ℝ => (s : ℂ) * Complex.I) Complex.I t := by
    simpa using ((hasDerivAt_id t).ofReal_comp).mul_const Complex.I
  exact (h1.add h2).const_mul (Q.dir i)

/-- The parametrisation of a cap is continuous. -/
theorem continuousOn_pt (i : Fin n) : ContinuousOn (Q.pt i) (Icc (Q.lo i) (Q.hi i)) :=
  fun _ ht => (Q.hasDerivAt_pt i ht).continuousAt.continuousWithinAt

/-- The frontier of a domain with caps is the union of its caps. -/
theorem frontier_eq_iUnion : frontier Q.carrier = ⋃ i, Q.cap i := Q.frontier_eq

/-- The frontier points are the points of the caps. -/
theorem mem_frontier_iff {y : ℂ} :
    y ∈ frontier Q.carrier ↔ ∃ i, ∃ t ∈ Icc (Q.lo i) (Q.hi i), Q.pt i t = y := by
  simp [frontier_eq_iUnion, cap]

/-- The points of the caps are frontier points. -/
theorem pt_mem_frontier (i : Fin n) {t : ℝ} (ht : t ∈ Icc (Q.lo i) (Q.hi i)) :
    Q.pt i t ∈ frontier Q.carrier :=
  Q.mem_frontier_iff.2 ⟨i, t, ht, rfl⟩

/-- The frontier of a domain with caps is compact. -/
theorem isCompact_frontier : IsCompact (frontier Q.carrier) :=
  Q.isCompact.of_isClosed_subset isClosed_frontier Q.isCompact.isClosed.frontier_subset

/-- A cap ends at the corner at which the next cap begins. -/
theorem pt_hi (i : Fin n) : Q.pt i (Q.hi i) = Q.pt (Q.next i) (Q.lo (Q.next i)) := Q.corner_next i

/-- The defining function vanishes on the frontier. -/
theorem defining_of_mem_frontier {y : ℂ} (hy : y ∈ frontier Q.carrier) : Q.defining y = 0 := by
  obtain ⟨i, t, ht, rfl⟩ := Q.mem_frontier_iff.1 hy
  exact Q.defining_eq_zero i t ht

/-- A differentiable curve in the frontier has its velocity in the kernel of the differential of
the defining function. -/
theorem fderiv_defining_eq_zero {a b : ℝ} (hab : a < b) {γ : ℝ → ℂ} {v : ℂ} {t : ℝ}
    (ht : t ∈ Icc a b) (hγ : HasDerivWithinAt γ v (Icc a b) t)
    (hγm : MapsTo γ (Icc a b) (frontier Q.carrier)) :
    fderiv ℝ Q.defining (γ t) v = 0 := by
  have h1 := ((Q.contDiff_defining.differentiable (by simp)) (γ t)).hasFDerivAt
    |>.comp_hasDerivWithinAt t hγ
  have h2 : HasDerivWithinAt (Q.defining ∘ γ) 0 (Icc a b) t :=
    (hasDerivWithinAt_const t (Icc a b) (0 : ℝ)).congr
      (fun s hs => Q.defining_of_mem_frontier (hγm hs)) (Q.defining_of_mem_frontier (hγm ht))
  exact (uniqueDiffOn_Icc hab t ht).eq_deriv _ h1 h2

/-- The defining function is constant along a cap: its derivative kills the tangent. -/
theorem fderiv_defining_tan (i : Fin n) {t : ℝ} (ht : t ∈ Icc (Q.lo i) (Q.hi i)) :
    fderiv ℝ Q.defining (Q.pt i t) (Q.tan i t) = 0 :=
  Q.fderiv_defining_eq_zero (Q.lo_lt_hi i) ht (Q.hasDerivAt_pt i ht).hasDerivWithinAt
    fun _ hs => Q.pt_mem_frontier i hs

/-- At a corner the differential of the defining function vanishes. -/
theorem fderiv_defining_corner (i : Fin n) : fderiv ℝ Q.defining (Q.pt i (Q.hi i)) = 0 := by
  by_contra hne
  exact Q.corner_indep i (complexCross_eq_zero hne
    (Q.fderiv_defining_tan i (right_mem_Icc.2 (Q.lo_lt_hi i).le))
    (by
      rw [Q.pt_hi]
      exact Q.fderiv_defining_tan _ (left_mem_Icc.2 (Q.lo_lt_hi _).le)))

/-- A point of a cap which is the beginning of another one is an end of it. -/
theorem eq_lo_or_next {i j : Fin n} (h : Q.pt i (Q.lo i) ∈ Q.cap j) : j = i ∨ Q.next j = i := by
  obtain ⟨t, ht, he⟩ := h
  rcases eq_or_lt_of_le ht.1 with rfl | h1
  · exact Or.inl (Q.corner_inj he)
  rcases eq_or_lt_of_le ht.2 with rfl | h2
  · exact Or.inr (Q.corner_inj ((Q.pt_hi j).symm.trans he))
  refine Or.inl (by_contra fun hne => Q.disjoint j i (Ne.symm hne) t ⟨h1, h2⟩ ?_)
  exact ⟨Q.lo i, left_mem_Icc.2 (Q.lo_lt_hi i).le, he.symm⟩

section

variable {U : Set ℂ} {φ : ℂ → ℂ} (hU : IsOpen U) (hQU : frontier Q.carrier ⊆ U)
  (hφ : ContDiffOn ℝ ∞ φ U) (hinj : InjOn φ U) (hdet : ∀ y ∈ U, 0 < (fderiv ℝ φ y).det)
  (hfr : MapsTo φ (frontier Q.carrier) (frontier Q.carrier))

include hU hQU hφ in
/-- The derivative of a function along a cap is its derivative in the direction of the tangent. -/
theorem hasDerivWithinAt_comp_pt (i : Fin n) {t : ℝ} (ht : t ∈ Icc (Q.lo i) (Q.hi i)) :
    HasDerivWithinAt (fun s => φ (Q.pt i s)) (fderiv ℝ φ (Q.pt i t) (Q.tan i t))
      (Icc (Q.lo i) (Q.hi i)) t :=
  (((hφ.differentiableOn (by simp)).differentiableAt
    (hU.mem_nhds (hQU (Q.pt_mem_frontier i ht)))).hasFDerivAt).comp_hasDerivWithinAt t
    (Q.hasDerivAt_pt i ht).hasDerivWithinAt

include hU hQU hφ hdet hfr in
/-- The corners go to corners. -/
theorem exists_map_corner (i : Fin n) : ∃ k, φ (Q.pt i (Q.lo i)) = Q.pt k (Q.lo k) := by
  obtain ⟨i', rfl⟩ := Finite.injective_iff_surjective.1 Q.next_injective i
  obtain ⟨j, s, hs, he⟩ := Q.mem_frontier_iff.1
    (hfr (Q.pt_mem_frontier _ (left_mem_Icc.2 (Q.lo_lt_hi (Q.next i')).le)))
  rcases eq_or_lt_of_le hs.1 with rfl | h1
  · exact ⟨j, he.symm⟩
  rcases eq_or_lt_of_le hs.2 with rfl | h2
  · exact ⟨Q.next j, he.symm.trans (Q.pt_hi j)⟩
  exfalso
  have h1' := right_mem_Icc.2 (Q.lo_lt_hi i').le
  have h2' := left_mem_Icc.2 (Q.lo_lt_hi (Q.next i')).le
  have hα : fderiv ℝ Q.defining (φ (Q.pt i' (Q.hi i'))) ≠ 0 := fun h0 => by
    have := Q.outward j s ⟨h1, h2⟩
    change 0 < fderiv ℝ Q.defining (Q.pt j s) (Q.pt j s) at this
    rw [he, ← Q.pt_hi, h0] at this
    simp at this
  have e1 := Q.fderiv_defining_eq_zero (Q.lo_lt_hi i') h1'
    (Q.hasDerivWithinAt_comp_pt hU hQU hφ i' h1') fun t ht => hfr (Q.pt_mem_frontier i' ht)
  have e2 := Q.fderiv_defining_eq_zero (Q.lo_lt_hi (Q.next i')) h2'
    (Q.hasDerivWithinAt_comp_pt hU hQU hφ _ h2') fun t ht => hfr (Q.pt_mem_frontier _ ht)
  rw [← Q.pt_hi] at e2
  have h3 := complexCross_eq_zero hα e1 e2
  rw [complexCross_map] at h3
  exact Q.corner_indep i' ((mul_eq_zero.1 h3).resolve_left
    (hdet _ (hQU (Q.pt_mem_frontier i' h1'))).ne')

include hU hQU hφ hinj hdet hfr in
/-- A point of the frontier which is sent to a corner is a corner. -/
theorem exists_eq_corner_of_map {y : ℂ} (hy : y ∈ frontier Q.carrier) {k : Fin n}
    (hk : φ y = Q.pt k (Q.lo k)) : ∃ i, y = Q.pt i (Q.lo i) := by
  choose σ hσ using Q.exists_map_corner hU hQU hφ hdet hfr
  have hmem : ∀ i, Q.pt i (Q.lo i) ∈ U := fun i =>
    hQU (Q.pt_mem_frontier i (left_mem_Icc.2 (Q.lo_lt_hi i).le))
  have hσi : Injective σ := fun a b h =>
    Q.corner_inj (show Q.pt a (Q.lo a) = Q.pt b (Q.lo b) from
      hinj (hmem a) (hmem b) (by rw [hσ a, hσ b, h]))
  obtain ⟨i, rfl⟩ := Finite.injective_iff_surjective.1 hσi k
  exact ⟨i, hinj (hQU hy) (hmem i) (hk.trans (hσ i).symm)⟩

include hU hQU hφ hinj hdet hfr in
/-- Each cap goes into a cap, its interior points to interior points. -/
theorem exists_map_cap (i : Fin n) : ∃ j, ∀ t ∈ Icc (Q.lo i) (Q.hi i), φ (Q.pt i t) ∈ Q.cap j := by
  have hsub : Ioo (Q.lo i) (Q.hi i) ⊆ Icc (Q.lo i) (Q.hi i) := Ioo_subset_Icc_self
  have hnc : ∀ t ∈ Ioo (Q.lo i) (Q.hi i), ∀ k, φ (Q.pt i t) ≠ Q.pt k (Q.lo k) := fun t ht k hk => by
    obtain ⟨l, hl⟩ := Q.exists_eq_corner_of_map hU hQU hφ hinj hdet hfr
      (Q.pt_mem_frontier i (hsub ht)) hk
    rcases eq_or_ne l i with rfl | hne
    · exact ht.1.ne' (Q.pt_injective l hl)
    · exact Q.disjoint i l hne t ht ⟨Q.lo l, left_mem_Icc.2 (Q.lo_lt_hi l).le, hl.symm⟩
  have huniq : ∀ t ∈ Ioo (Q.lo i) (Q.hi i), ∀ j j', φ (Q.pt i t) ∈ Q.cap j →
      φ (Q.pt i t) ∈ Q.cap j' → j = j' := fun t ht j j' ⟨s, hs, he⟩ hj' => by
    by_contra hne
    rcases eq_or_lt_of_le hs.1 with rfl | h1
    · exact hnc t ht j he.symm
    rcases eq_or_lt_of_le hs.2 with rfl | h2
    · exact hnc t ht _ (he.symm.trans (Q.pt_hi j))
    exact Q.disjoint j j' (Ne.symm hne) s ⟨h1, h2⟩ (by change Q.pt j s ∈ Q.cap j'; rwa [he])
  obtain ⟨t₀, ht₀⟩ := nonempty_Ioo.2 (Q.lo_lt_hi i)
  obtain ⟨j, s, hs, he⟩ := Q.mem_frontier_iff.1 (hfr (Q.pt_mem_frontier i (hsub ht₀)))
  refine ⟨j, ?_⟩
  let F : ℝ → ℂ := fun t => φ (Q.pt i t)
  have hF : ContinuousOn F (Icc (Q.lo i) (Q.hi i)) := fun t ht =>
    (Q.hasDerivWithinAt_comp_pt hU hQU hφ i ht).continuousWithinAt
  let B : Set ℂ := ⋃ k ∈ {k | k ≠ j}, Q.cap k
  have hcap : ∀ k, IsClosed (Q.cap k) := fun k =>
    (isCompact_Icc.image_of_continuousOn (Q.continuousOn_pt k)).isClosed
  have hB : IsClosed B := (Set.toFinite _).isClosed_biUnion fun k _ => hcap k
  have hcover : F '' Ioo (Q.lo i) (Q.hi i) ⊆ Q.cap j ∪ B := by
    rintro _ ⟨t, ht, rfl⟩
    obtain ⟨k, s', hs', he'⟩ := Q.mem_frontier_iff.1 (hfr (Q.pt_mem_frontier i (hsub ht)))
    rcases eq_or_ne k j with rfl | hk
    · exact Or.inl ⟨s', hs', he'⟩
    · exact Or.inr (mem_biUnion hk ⟨s', hs', he'⟩)
  have hdisj : F '' Ioo (Q.lo i) (Q.hi i) ∩ (Q.cap j ∩ B) = ∅ := by
    refine eq_empty_of_forall_notMem ?_
    rintro _ ⟨⟨t, ht, rfl⟩, hj, hB'⟩
    obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 hB'
    exact hk (huniq t ht k j hk' hj)
  have hopen : F '' Ioo (Q.lo i) (Q.hi i) ⊆ Q.cap j := by
    refine (isPreconnected_iff_subset_of_disjoint_closed.1
      (isPreconnected_Ioo.image F (hF.mono hsub)) _ _ (hcap j) hB hcover hdisj).resolve_right ?_
    intro h
    obtain ⟨k, hk, hk'⟩ := mem_iUnion₂.1 (h (mem_image_of_mem F ht₀))
    exact hk (huniq t₀ ht₀ k j hk' ⟨s, hs, he⟩)
  intro t ht
  rw [← closure_Ioo (Q.lo_lt_hi i).ne] at ht hF
  exact (hcap j).closure_subset_iff.2 hopen
    (hF.image_closure (mem_image_of_mem F ht))

include hU hQU hφ hinj hdet hfr in
/-- A map fixing the two ends of a cap maps it onto itself. -/
theorem mem_cap_self {i : Fin n} (ha : φ (Q.pt i (Q.lo i)) = Q.pt i (Q.lo i))
    (hb : φ (Q.pt i (Q.hi i)) = Q.pt i (Q.hi i)) :
    ∀ t ∈ Icc (Q.lo i) (Q.hi i), φ (Q.pt i t) ∈ Q.cap i := by
  obtain ⟨j, hj⟩ := Q.exists_map_cap hU hQU hφ hinj hdet hfr i
  have h1 := hj _ (left_mem_Icc.2 (Q.lo_lt_hi i).le)
  have h2 := hj _ (right_mem_Icc.2 (Q.lo_lt_hi i).le)
  rw [ha] at h1
  rw [hb, Q.pt_hi] at h2
  rcases Q.eq_lo_or_next h2 with rfl | hn
  · rcases Q.eq_lo_or_next h1 with h | h
    · exact absurd h (Q.next_ne i)
    · exact absurd h (Q.next_next_ne i)
  · exact Q.next_injective hn ▸ hj

include hU hQU hφ hinj hdet hfr in
/-- If the ends of a cap are fixed, so are those of the next one. -/
theorem fix_next {i : Fin n} (ha : φ (Q.pt i (Q.lo i)) = Q.pt i (Q.lo i))
    (hb : φ (Q.pt i (Q.hi i)) = Q.pt i (Q.hi i)) :
    φ (Q.pt (Q.next i) (Q.lo (Q.next i))) = Q.pt (Q.next i) (Q.lo (Q.next i)) ∧
      φ (Q.pt (Q.next i) (Q.hi (Q.next i))) = Q.pt (Q.next i) (Q.hi (Q.next i)) := by
  obtain ⟨k, hk_def⟩ : ∃ k, Q.next i = k := ⟨_, rfl⟩
  rw [hk_def]
  have hc : φ (Q.pt k (Q.lo k)) = Q.pt k (Q.lo k) := by rw [← hk_def, ← Q.pt_hi, hb]
  refine ⟨hc, ?_⟩
  have hkm : ∀ t ∈ Icc (Q.lo k) (Q.hi k), Q.pt k t ∈ U := fun t ht => hQU (Q.pt_mem_frontier k ht)
  have hlk := left_mem_Icc.2 (Q.lo_lt_hi k).le
  have hrk := right_mem_Icc.2 (Q.lo_lt_hi k).le
  obtain ⟨j, hj⟩ := Q.exists_map_cap hU hQU hφ hinj hdet hfr k
  have hjc := hj _ hlk
  rw [hc] at hjc
  have hji : j ≠ i := by
    rintro rfl
    obtain ⟨tm, htm⟩ := nonempty_Ioo.2 (Q.lo_lt_hi k)
    obtain ⟨s, hs, he⟩ := hj tm (Ioo_subset_Icc_self htm)
    -- the `i`-th cap is covered by its own image
    have hcov : Icc (Q.lo j) (Q.hi j) ⊆
        (fun t => Q.along j (φ (Q.pt j t))) '' Icc (Q.lo j) (Q.hi j) := by
      have h := intermediate_value_Icc (f := fun t => Q.along j (φ (Q.pt j t)))
        (Q.lo_lt_hi j).le fun t ht => ((Q.along j).continuous.continuousAt.comp_continuousWithinAt
          (Q.hasDerivWithinAt_comp_pt hU hQU hφ j ht).continuousWithinAt)
      simpa [ha, hb] using h
    obtain ⟨r, hr, hre⟩ := hcov hs
    obtain ⟨r', -, hr'e⟩ := Q.mem_cap_self hU hQU hφ hinj hdet hfr ha hb r hr
    have heq : φ (Q.pt j r) = φ (Q.pt k tm) := by
      simp only [← hr'e, along_pt] at hre
      rw [← hr'e, hre, he]
    exact Q.disjoint k j (fun h => Q.next_ne j (hk_def.trans h.symm)) tm htm
      ⟨r, hr, hinj (hQU (Q.pt_mem_frontier j hr)) (hkm tm (Ioo_subset_Icc_self htm)) heq⟩
  have hjk : j = k := (Q.eq_lo_or_next hjc).resolve_right fun h =>
    hji (Q.next_injective (h.trans hk_def.symm))
  rw [hjk] at hj
  obtain ⟨l, hl⟩ := Q.exists_map_corner hU hQU hφ hdet hfr (Q.next k)
  have hl' := hj _ hrk
  rw [Q.pt_hi, hl] at hl'
  rw [Q.pt_hi, hl]
  rcases Q.eq_lo_or_next hl' with h | h
  · subst h
    exact absurd (Q.pt_injective _ (hinj (hkm _ hrk) (hkm _ hlk)
      (by rw [Q.pt_hi, hl, hc]))) (Q.lo_lt_hi k).ne'
  · rw [← h]

include hU hQU hφ hinj hdet hfr in
/-- **All corners are fixed, and every cap is reparametrised increasingly.** -/
theorem exists_param {i₀ : Fin n} (ha : φ (Q.pt i₀ (Q.lo i₀)) = Q.pt i₀ (Q.lo i₀))
    (hb : φ (Q.pt i₀ (Q.hi i₀)) = Q.pt i₀ (Q.hi i₀)) (i : Fin n) :
    ∃ u u' : ℝ → ℝ, StrictMonoOn u (Icc (Q.lo i) (Q.hi i)) ∧ u (Q.lo i) = Q.lo i ∧
      u (Q.hi i) = Q.hi i ∧ ∀ t ∈ Icc (Q.lo i) (Q.hi i),
        u t ∈ Icc (Q.lo i) (Q.hi i) ∧ φ (Q.pt i t) = Q.pt i (u t) ∧ 0 < u' t ∧
          fderiv ℝ φ (Q.pt i t) (Q.tan i t) = u' t • Q.tan i (u t) := by
  have hfix : ∀ k : ℕ, φ (Q.pt (Q.next^[k] i₀) (Q.lo (Q.next^[k] i₀))) =
        Q.pt (Q.next^[k] i₀) (Q.lo (Q.next^[k] i₀)) ∧
      φ (Q.pt (Q.next^[k] i₀) (Q.hi (Q.next^[k] i₀))) =
        Q.pt (Q.next^[k] i₀) (Q.hi (Q.next^[k] i₀)) := by
    intro k
    induction k with
    | zero => exact ⟨ha, hb⟩
    | succ k ih =>
      rw [Function.iterate_succ_apply']
      exact Q.fix_next hU hQU hφ hinj hdet hfr ih.1 ih.2
  obtain ⟨k, rfl⟩ := Q.next_transitive i₀ i
  obtain ⟨ha', hb'⟩ := hfix k
  revert ha' hb'
  generalize Q.next^[k] i₀ = i
  intro ha' hb'
  let u : ℝ → ℝ := fun t => Q.along i (φ (Q.pt i t))
  have hmem : ∀ t ∈ Icc (Q.lo i) (Q.hi i), u t ∈ Icc (Q.lo i) (Q.hi i) ∧
      φ (Q.pt i t) = Q.pt i (u t) := fun t ht => by
    obtain ⟨s, hs, he⟩ := Q.mem_cap_self hU hQU hφ hinj hdet hfr ha' hb' t ht
    have : u t = s := by simp [u, ← he]
    exact ⟨this ▸ hs, by rw [this, he]⟩
  have hul : u (Q.lo i) = Q.lo i := by simp [u, ha']
  have huh : u (Q.hi i) = Q.hi i := by simp [u, hb']
  have hud : ∀ t ∈ Icc (Q.lo i) (Q.hi i), HasDerivWithinAt u
      (Q.along i (fderiv ℝ φ (Q.pt i t) (Q.tan i t))) (Icc (Q.lo i) (Q.hi i)) t := fun t ht =>
    (Q.along i).hasFDerivAt.comp_hasDerivWithinAt t (Q.hasDerivWithinAt_comp_pt hU hQU hφ i ht)
  have huc : ContinuousOn u (Icc (Q.lo i) (Q.hi i)) := fun t ht => (hud t ht).continuousWithinAt
  have hui : InjOn u (Icc (Q.lo i) (Q.hi i)) := fun t ht t' ht' h =>
    Q.pt_injective i (hinj (hQU (Q.pt_mem_frontier i ht)) (hQU (Q.pt_mem_frontier i ht'))
      (by rw [(hmem t ht).2, (hmem t' ht').2, h]))
  have hmono : StrictMonoOn u (Icc (Q.lo i) (Q.hi i)) :=
    huc.strictMonoOn_of_injOn_Icc (Q.lo_lt_hi i).le (by rw [hul, huh]; exact (Q.lo_lt_hi i).le) hui
  refine ⟨u, fun t => Q.along i (fderiv ℝ φ (Q.pt i t) (Q.tan i t)), hmono, hul, huh,
    fun t ht => ?_⟩
  have hu := uniqueDiffOn_Icc (Q.lo_lt_hi i) t ht
  have hnn : 0 ≤ Q.along i (fderiv ℝ φ (Q.pt i t) (Q.tan i t)) := by
    rw [← (hud t ht).derivWithin hu]
    exact hmono.monotoneOn.derivWithin_nonneg
  have hpu := ((Q.hasDerivAt_pt i (hmem t ht).1).hasDerivWithinAt
    (s := Icc (Q.lo i) (Q.hi i))).scomp t (hud t ht) fun s hs => (hmem s hs).1
  have heq := hu.eq_deriv _ (Q.hasDerivWithinAt_comp_pt hU hQU hφ i ht)
    (hpu.congr (fun s hs => (hmem s hs).2) (hmem t ht).2)
  refine ⟨(hmem t ht).1, (hmem t ht).2, lt_of_le_of_ne hnn fun h0 => ?_, heq⟩
  simp only at h0
  rw [← h0, zero_smul] at heq
  have h1 := complexCross_map (fderiv ℝ φ (Q.pt i t)) (Q.tan i t) (Q.pt i t)
  rw [heq, Q.complexCross_tan_pt] at h1
  have h2 : complexCross 0 (fderiv ℝ φ (Q.pt i t) (Q.pt i t)) = 0 := by simp [complexCross]
  rw [h2, eq_comm, mul_eq_zero] at h1
  rcases h1 with h1 | h1
  · exact (hdet _ (hQU (Q.pt_mem_frontier i ht))).ne' h1
  · linarith [Q.star i t ht t ht]

include hU hQU hφ hdet hfr in
/-- A map which carries a flat cap into itself and no point below it above it fixes its ends. -/
theorem fix_flat {i : Fin n} {g : ℝ} (hg : 0 < g)
    (hh : ∀ t ∈ Icc (Q.lo i) (Q.hi i), Q.height i t = g ∧ Q.slope i t = 0)
    (hcap : ∀ t ∈ Icc (Q.lo i) (Q.hi i), φ (Q.pt i t) ∈ Q.cap i)
    (hside : ∀ t ∈ Ioo (Q.lo i) (Q.hi i),
      ∀ᶠ s in 𝓝[<] (1 : ℝ), Q.across i (φ (s • Q.pt i t)) ≤ g) :
    φ (Q.pt i (Q.lo i)) = Q.pt i (Q.lo i) ∧ φ (Q.pt i (Q.hi i)) = Q.pt i (Q.hi i) := by
  let u : ℝ → ℝ := fun t => Q.along i (φ (Q.pt i t))
  have hpt : ∀ t ∈ Icc (Q.lo i) (Q.hi i), φ (Q.pt i t) = Q.pt i (u t) := fun t ht => by
    obtain ⟨s, -, he⟩ := hcap t ht
    rw [show u t = s by simp [u, ← he], he]
  have hud : ∀ t ∈ Icc (Q.lo i) (Q.hi i), HasDerivWithinAt u
      (Q.along i (fderiv ℝ φ (Q.pt i t) (Q.tan i t))) (Icc (Q.lo i) (Q.hi i)) t := fun t ht =>
    (Q.along i).hasFDerivAt.comp_hasDerivWithinAt t (Q.hasDerivWithinAt_comp_pt hU hQU hφ i ht)
  have hmono : StrictMonoOn u (Icc (Q.lo i) (Q.hi i)) := by
    refine strictMonoOn_of_deriv_pos (convex_Icc _ _) (fun t ht => (hud t ht).continuousWithinAt) ?_
    intro t ht
    rw [interior_Icc] at ht
    have ht' := Ioo_subset_Icc_self ht
    rw [((hud t ht').hasDerivAt (Icc_mem_nhds ht.1 ht.2)).deriv]
    -- the velocity along the cap
    have hacr : HasDerivWithinAt (fun s => Q.across i (φ (Q.pt i s)))
        (Q.across i (fderiv ℝ φ (Q.pt i t) (Q.tan i t))) (Icc (Q.lo i) (Q.hi i)) t :=
      (Q.across i).hasFDerivAt.comp_hasDerivWithinAt t
        (Q.hasDerivWithinAt_comp_pt hU hQU hφ i ht')
    have hacr0 : Q.across i (fderiv ℝ φ (Q.pt i t) (Q.tan i t)) = 0 := by
      refine (uniqueDiffOn_Icc (Q.lo_lt_hi i) t ht').eq_deriv _ hacr
        ((hasDerivWithinAt_const t _ g).congr ?_ ?_)
      · intro s hs
        obtain ⟨r, hr, he⟩ := hcap s hs
        rw [← he, across_pt, (hh r hr).1]
      · obtain ⟨r, hr, he⟩ := hcap t ht'
        rw [← he, across_pt, (hh r hr).1]
    -- the velocity across the cap
    have hline : HasDerivAt (fun s : ℝ => s • Q.pt i t) (Q.pt i t) 1 := by
      simpa using (hasDerivAt_id (1 : ℝ)).smul_const (Q.pt i t)
    have hφd : HasFDerivAt φ (fderiv ℝ φ (Q.pt i t)) ((1 : ℝ) • Q.pt i t) := by
      rw [one_smul]
      exact ((hφ.differentiableOn (by simp)).differentiableAt
        (hU.mem_nhds (hQU (Q.pt_mem_frontier i ht')))).hasFDerivAt
    have hs1 := ((Q.across i).hasFDerivAt.comp_hasDerivAt 1 (hφd.comp_hasDerivAt 1 hline))
    have hout : 0 ≤ Q.across i (fderiv ℝ φ (Q.pt i t) (Q.pt i t)) := by
      have h1 := (hasDerivWithinAt_iff_tendsto_slope' (s := Iio (1 : ℝ)) self_notMem_Iio).1
        hs1.hasDerivWithinAt
      refine ge_of_tendsto h1 ?_
      filter_upwards [hside t ht, self_mem_nhdsWithin] with s hs hs'
      rw [slope_def_field]
      refine div_nonneg_of_nonpos ?_ (sub_nonpos.2 (le_of_lt hs'))
      obtain ⟨r, hr, he⟩ := hcap t ht'
      have h2 : Q.across i (φ ((1 : ℝ) • Q.pt i t)) = g := by
        rw [one_smul, ← he, across_pt, (hh r hr).1]
      simp only [Function.comp_apply, h2]
      linarith
    have hconj : ∀ w : ℂ, w = Q.dir i * ((Q.across i w : ℂ) + Q.along i w * Complex.I) :=
      fun w => by
      have : ((Q.across i w : ℂ) + Q.along i w * Complex.I) = conj (Q.dir i) * w := by
        apply Complex.ext <;> simp [across, along]
      rw [this, ← mul_assoc, Complex.mul_conj', Q.norm_dir]
      simp
    have h := complexCross_map (fderiv ℝ φ (Q.pt i t)) (Q.tan i t) (Q.pt i t)
    rw [hconj (fderiv ℝ φ (Q.pt i t) (Q.tan i t)), hconj (fderiv ℝ φ (Q.pt i t) (Q.pt i t)),
      complexCross_unit_mul (Q.norm_dir i), hacr0, Q.complexCross_tan_pt, (hh t ht').1, (hh t ht').2]
      at h
    simp [complexCross] at h
    have hd := hdet _ (hQU (Q.pt_mem_frontier i ht'))
    nlinarith [mul_pos hd hg]
  have hend : ∀ k, Q.pt k (Q.lo k) ∈ Q.cap i →
      Q.pt k (Q.lo k) = Q.pt i (Q.lo i) ∨ Q.pt k (Q.lo k) = Q.pt i (Q.hi i) := fun k hk => by
    rcases Q.eq_lo_or_next hk with h | h
    · exact Or.inl (by rw [h])
    · exact Or.inr (by rw [Q.pt_hi, h])
  have hlo := left_mem_Icc.2 (Q.lo_lt_hi i).le
  have hhi := right_mem_Icc.2 (Q.lo_lt_hi i).le
  have hlt : u (Q.lo i) < u (Q.hi i) := hmono hlo hhi (Q.lo_lt_hi i)
  obtain ⟨k, hk⟩ := Q.exists_map_corner hU hQU hφ hdet hfr i
  obtain ⟨l, hl⟩ := Q.exists_map_corner hU hQU hφ hdet hfr (Q.next i)
  rw [← Q.pt_hi] at hl
  have e1 := hend k (hk ▸ hcap _ hlo)
  have e2 := hend l (hl ▸ hcap _ hhi)
  rw [← hk, hpt _ hlo] at e1
  rw [← hl, hpt _ hhi] at e2
  rw [hpt _ hlo, hpt _ hhi]
  rcases e1 with e1 | e1 <;> rcases e2 with e2 | e2 <;>
    have f1 := Q.pt_injective i e1 <;> have f2 := Q.pt_injective i e2 <;>
    first
      | exact ⟨e1, e2⟩
      | linarith [Q.lo_lt_hi i]

end

end CapDomain

end Manifold
