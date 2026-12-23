/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.QuantumTrace.Reindex.CollarChart
import Canon.Lemmas.Skein.Closure.StateExchange

/-!
# The exchange of the states of two neighbouring ends on a boundary side

Two points of one boundary side of a smooth triangulated surface lie in one chart at the
boundary, at the points `(0, -1)` and `(0, 1)`: the chart reads the collar coordinates of the
side, the parameter of the side through a function which is not affine, so that the chart stays
on the side however far apart the two points are.  So the state exchange relation for two
neighbouring ends of a parametrised tangle
(`Skein.StatedSkein.exists_mk_ofParam_stateExchange`) applies to two ends on one boundary side
whose heights increase with the parameter of the side.

## Main statements

* `Skein.exists_isOrientedHalfDisc_collar_of_deriv_neg`: a chart at a boundary side which reads
  the parameter of the side through a decreasing function.
* `Skein.exists_isOrientedHalfDisc_collar_two`: the chart through two points of a boundary
  side.
* `Skein.StatedSkein.exists_mk_ofParam_stateExchange_of_isSidePoint`: the state exchange
  relation for two neighbouring ends on a boundary side.
-/

open scoped Manifold ContDiff Topology
open Set Function Surface

noncomputable section

namespace Skein

/-- The map `(x₀, x₁) ↦ (η x₀, - θ x₁)` of the plane. -/
def collarStretch (η : ℝ) (θ : ℝ → ℝ) (x : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  !₂[η * x 0, -θ (x 1)]

/-- The derivative of the map `(x₀, x₁) ↦ (η x₀, - θ x₁)` of the plane. -/
theorem hasFDerivAt_collarStretch (η : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (x : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (collarStretch η θ) (planeLinear η 0 0 (-deriv θ (x 1))) x := by
  have hp : ∀ i : Fin 2, HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => y i)
      (sideChartCoord i) x := fun i => (sideChartCoord i).hasFDerivAt
  have h0 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => η * y 0)
      (η • sideChartCoord 0 + (0 : ℝ) • sideChartCoord 1) x := by
    have h := (hp 0).const_mul η
    rwa [zero_smul, add_zero]
  have h1 : HasFDerivAt (fun y : EuclideanSpace ℝ (Fin 2) => -θ (y 1))
      ((0 : ℝ) • sideChartCoord 0 + (-deriv θ (x 1)) • sideChartCoord 1) x := by
    have hθd : HasDerivAt θ (deriv θ (x 1)) (x 1) :=
      (hθ.differentiable (by simp)).differentiableAt.hasDerivAt
    have h := (hθd.comp_hasFDerivAt x (hp 1)).neg
    have e : (0 : ℝ) • sideChartCoord 0 + (-deriv θ (x 1)) • sideChartCoord 1 =
        -(deriv θ (x 1) • sideChartCoord 1) := by
      ext v
      simp
    rw [e]
    exact h
  have e : collarStretch η θ = fun y =>
      (η * y 0) • EuclideanSpace.single (0 : Fin 2) (1 : ℝ) +
        (-θ (y 1)) • EuclideanSpace.single (1 : Fin 2) (1 : ℝ) := by
    funext y
    ext i
    fin_cases i <;> simp [collarStretch]
  rw [e]
  exact (h0.smul_const _).add (h1.smul_const _)

/-- The map `(x₀, x₁) ↦ (η x₀, - θ x₁)` of the plane is smooth. -/
theorem contDiff_collarStretch (η : ℝ) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ) :
    ContDiff ℝ ∞ (collarStretch η θ) := by
  have hp : ∀ i : Fin 2, ContDiff ℝ ∞ fun y : EuclideanSpace ℝ (Fin 2) => y i :=
    fun i => (sideChartCoord i).contDiff
  rw [contDiff_euclidean]
  intro i
  fin_cases i
  · exact contDiff_const.mul (hp 0)
  · exact (hθ.comp (hp 1)).neg

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S] {F E : Type*} {o : Manifold.Orientation (𝓡∂ 2) S}
  {lam : Surface.IdealTriangulation S F E}

/-- **A chart at a boundary side which reads the parameter of the side through a decreasing
function.**  Let the side `k` of the face `f` of a smooth ideal triangulation lie on a boundary
edge, `θ` a smooth function with negative derivative and `η > 0` a scale such that
`4 η < θ y < 1` for `|y| ≤ 4`.  There is an orientation-preserving half-disc chart of the
surface which sends the point `(x₀, x₁)` of the standard half-disc to the point of the face on
the collar line over `θ x₁`, at the distance `η x₀` from the side. -/
theorem exists_isOrientedHalfDisc_collar_of_deriv_neg (h : lam.IsSmooth (𝓡∂ 2) o) (f : F)
    (k : Fin 3) (hb : lam.IsBoundaryEdge (lam.side f k)) {θ : ℝ → ℝ} (hθ : ContDiff ℝ ∞ θ)
    (hθ' : ∀ y, deriv θ y < 0) {η : ℝ} (hη : 0 < η)
    (h0 : ∀ y ∈ Icc (-4 : ℝ) 4, 4 * η < θ y) (h1 : ∀ y ∈ Icc (-4 : ℝ) 4, θ y < 1) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      ∀ x ∈ standardHalfDisc,
        ∃ hx : collarPoint k (θ (x.1 1)) (η * x.1 0) ∈ idealTriangle,
          ψ x = lam.faceMap f ⟨collarPoint k (θ (x.1 1)) (η * x.1 0), hx⟩ := by
  obtain ⟨a₀, a₁, b₀₀, b₀₁, b₁₀, b₁₁, hΨ, hdet⟩ := exists_sideChartPlane_eq_planeAffine k 0 1
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have hanti : StrictAnti θ := strictAnti_of_deriv_neg hθ'
  -- the barycentric coordinates of the points of the chart
  have hval : ∀ x : EuclideanSpace ℝ (Fin 2),
      planeToTriangle (sideChartPlane k 0 1 (collarStretch η θ x)) =
        collarPoint k (θ (x 1)) (η * x 0) := by
    intro x
    rw [planeToTriangle_sideChartPlane]
    have e0 : collarStretch η θ x 0 = η * x 0 := rfl
    have e1 : collarStretch η θ x 1 = -θ (x 1) := rfl
    rw [e0, e1, one_mul, one_mul, zero_sub, neg_neg]
  -- the collar coordinates of the points of the half-square
  have hbd : ∀ x ∈ swapSquare, 0 < θ (x 1) ∧ θ (x 1) < 1 ∧ 0 ≤ η * x 0 ∧ η * x 0 < θ (x 1) := by
    rintro x ⟨hx0, hx4, hx1⟩
    have h3 := abs_le.1 hx1
    have e3 : η * x 0 ≤ η * 4 := mul_le_mul_of_nonneg_left hx4 hη.le
    have e4 := h0 (x 1) ⟨h3.1, h3.2⟩
    exact ⟨by linarith, h1 (x 1) ⟨h3.1, h3.2⟩, mul_nonneg hη.le hx0, by linarith⟩
  obtain ⟨ψ, hψ, hψf⟩ := exists_isOrientedHalfDisc_of_planeMap_of_isBoundaryEdge h f k hb
    (Ψ := sideChartPlane k 0 1 ∘ collarStretch η θ)
    ((hΨ ▸ contDiff_planeAffine _ _ _ _ _ _).comp (contDiff_collarStretch η hθ)).contDiffOn
    (fun x _ => ⟨(planeLinear b₀₀ b₀₁ b₁₀ b₁₁).comp (planeLinear η 0 0 (-deriv θ (x 1))),
      ((hΨ ▸ hasFDerivAt_planeAffine _ _ _ _ _ _ (collarStretch η θ x)).comp x
        (hasFDerivAt_collarStretch η hθ x)).hasFDerivWithinAt, by
        have e : (((planeLinear b₀₀ b₀₁ b₁₀ b₁₁).comp (planeLinear η 0 0 (-deriv θ (x 1))) :
            EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2)) :
            EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) =
            (planeLinear b₀₀ b₀₁ b₁₀ b₁₁ :
              EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)).comp
              (planeLinear η 0 0 (-deriv θ (x 1)) :
                EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2)) := rfl
        rw [e, LinearMap.det_comp, det_planeLinear, det_planeLinear, hdet]
        have := hθ' (x 1)
        nlinarith⟩)
    ((sideChartPlane_injective k 0 one_ne_zero).comp_injOn (fun x _ y _ hxy => by
      have e0 : η * x 0 = η * y 0 :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 0) hxy
      have e1 : -θ (x 1) = -θ (y 1) :=
        congrArg (fun z : EuclideanSpace ℝ (Fin 2) => z 1) hxy
      ext i
      fin_cases i
      · exact mul_left_cancel₀ hη.ne' e0
      · exact hanti.injective (neg_injective e1)))
    (fun x hx => by
      obtain ⟨e1, e2, e3, e4⟩ := hbd x hx
      rw [Function.comp_apply, hval]
      exact collarPoint_mem_idealTriangle k e1 e2 e3 e4.le)
    (fun x _ hx0 => by
      rw [Function.comp_apply, hval, collarPoint_add_two, hx0, mul_zero])
    (fun x hx hx0 i => by
      obtain ⟨e1, e2, e3, e4⟩ := hbd x hx
      rw [Function.comp_apply, hval]
      rcases key k i with rfl | rfl | rfl
      · rw [collarPoint_self]
        linarith
      · rw [collarPoint_add_one]
        linarith
      · rw [collarPoint_add_two]
        exact mul_pos hη hx0)
  refine ⟨ψ, hψ, fun x hx => ?_⟩
  obtain ⟨hx', e⟩ := hψf x hx
  have e' := hval x.1
  exact ⟨e' ▸ hx', e.trans (congrArg (lam.faceMap f) (Subtype.ext e'))⟩

/-- **The chart through two points of a boundary side.**  Let the side `k` of the face `f` of a
smooth ideal triangulation lie on a boundary edge, and let `tb < ta` be two parameters of the
side.  There is an orientation-preserving half-disc chart of the surface with the point of the
side at `ta` at `(0, -1)` and the point of the side at `tb` at `(0, 1)`: in the direction of the
boundary, the point at the greater parameter comes after the other one. -/
theorem exists_isOrientedHalfDisc_collar_two (h : lam.IsSmooth (𝓡∂ 2) o) (f : F) (k : Fin 3)
    (hb : lam.IsBoundaryEdge (lam.side f k)) {ta tb : ℝ} (h0 : 0 < tb) (hab : tb < ta)
    (h1 : ta < 1) :
    ∃ ψ : EuclideanHalfSpace 2 → S, IsOrientedHalfDisc o ψ ∧
      (∃ hx : collarPoint k ta 0 ∈ idealTriangle,
        ψ (halfPlanePt 0 (-1)) = lam.faceMap f ⟨collarPoint k ta 0, hx⟩) ∧
      ∃ hx : collarPoint k tb 0 ∈ idealTriangle,
        ψ (halfPlanePt 0 1) = lam.faceMap f ⟨collarPoint k tb 0, hx⟩ := by
  -- a function of the boundary coordinate which is affine about `-1` and about `1`
  set ρ : ℝ := min (tb / 7) (min ((1 - ta) / 7) ((ta - tb) / 4)) with hρdef
  have hρ : 0 < ρ :=
    lt_min (by positivity) (lt_min (div_pos (by linarith) (by norm_num))
      (div_pos (by linarith) (by norm_num)))
  have hρ1 : 7 * ρ ≤ tb := by
    have := min_le_left (tb / 7) (min ((1 - ta) / 7) ((ta - tb) / 4))
    linarith
  have hρ2 : 7 * ρ ≤ 1 - ta := by
    have := (min_le_right (tb / 7) _).trans (min_le_left ((1 - ta) / 7) ((ta - tb) / 4))
    linarith
  have hρ3 : 4 * ρ ≤ ta - tb := by
    have := (min_le_right (tb / 7) _).trans (min_le_right ((1 - ta) / 7) ((ta - tb) / 4))
    linarith
  obtain ⟨g, hg, hgl, hgr⟩ := exists_isHeightChange_affine_affine (ha := ta) (hb := tb) hρ hρ3
  have hgmono : StrictMono g := strictMono_of_deriv_pos hg.2
  have hθ : ContDiff ℝ ∞ fun y : ℝ => g ((1 - y) / 2) := hg.1.comp (by fun_prop)
  have hθ' : ∀ y : ℝ, deriv (fun y : ℝ => g ((1 - y) / 2)) y < 0 := by
    intro y
    have h1 : HasDerivAt (fun y : ℝ => (1 - y) / 2) (-1 / 2) y := by
      have := ((hasDerivAt_id y).const_sub 1).div_const 2
      simpa using this
    have hd : HasDerivAt (fun y : ℝ => g ((1 - y) / 2)) (deriv g ((1 - y) / 2) * (-1 / 2)) y :=
      ((hg.1.differentiable (by simp)).differentiableAt.hasDerivAt).comp y h1
    rw [hd.deriv]
    have := hg.2 ((1 - y) / 2)
    nlinarith
  have hθ0 : ∀ y ∈ Icc (-4 : ℝ) 4, 4 * (tb / 35) < g ((1 - y) / 2) := by
    intro y hy
    have h1 : g (-3 / 2) ≤ g ((1 - y) / 2) := hgmono.monotone (by linarith [hy.2])
    have h2 : g (-3 / 2) = tb + 4 * ρ * (-3 / 2) := hgl _ (by norm_num)
    linarith
  have hθ1 : ∀ y ∈ Icc (-4 : ℝ) 4, g ((1 - y) / 2) < 1 := by
    intro y hy
    have h1 : g ((1 - y) / 2) ≤ g (5 / 2) := hgmono.monotone (by linarith [hy.1])
    have h2 : g (5 / 2) = ta + 4 * ρ * (5 / 2 - 1) := hgr _ (by norm_num)
    linarith
  obtain ⟨ψ, hψ, hψf⟩ := exists_isOrientedHalfDisc_collar_of_deriv_neg h f k hb hθ hθ'
    (η := tb / 35) (by positivity) hθ0 hθ1
  refine ⟨ψ, hψ, ?_, ?_⟩
  · obtain ⟨hx, e⟩ := hψf (halfPlanePt 0 (-1))
      (halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num))
    have e3 : collarPoint k (g ((1 - (halfPlanePt 0 (-1)).1 1) / 2))
        (tb / 35 * (halfPlanePt 0 (-1)).1 0) = collarPoint k ta 0 := by
      have e1 : (halfPlanePt 0 (-1)).1 1 = -1 := halfPlanePt_val_one 0 (-1)
      have e2 : (halfPlanePt 0 (-1)).1 0 = 0 := by
        rw [halfPlanePt_val_zero, max_self]
      rw [e1, e2, mul_zero, hgr _ (by norm_num)]
      congr 1
      ring
    exact ⟨e3 ▸ hx, e.trans (congrArg (lam.faceMap f) (Subtype.ext e3))⟩
  · obtain ⟨hx, e⟩ := hψf (halfPlanePt 0 1)
      (halfPlanePt_mem_standardHalfDisc (by norm_num) (by norm_num))
    have e3 : collarPoint k (g ((1 - (halfPlanePt 0 1).1 1) / 2))
        (tb / 35 * (halfPlanePt 0 1).1 0) = collarPoint k tb 0 := by
      have e1 : (halfPlanePt 0 1).1 1 = 1 := halfPlanePt_val_one 0 1
      have e2 : (halfPlanePt 0 1).1 0 = 0 := by
        rw [halfPlanePt_val_zero, max_self]
      rw [e1, e2, mul_zero, hgl _ (by norm_num)]
      congr 1
      ring
    exact ⟨e3 ▸ hx, e.trans (congrArg (lam.faceMap f) (Subtype.ext e3))⟩

/-- **The exchange of the states of two neighbouring ends on a boundary side.**  Let the ends
`qa` and `qb` of a boundary tangle of a smooth triangulated surface lie on the side `k` of the
face `f`, a boundary edge, at the parameters `tb < ta`; let `qa` be higher than `qb`, with no
end on this boundary edge at a height between theirs, and let `qa` have the state `-` and `qb`
the state `+`.  Then the class of the stated tangle in the stated skein module is `r⁴` times
the class of the tangle with the states of `qa` and `qb` exchanged, plus `r⁻¹` times the class
of a stated tangle with one arc less, which has the same state sums over the unions of boundary
components. -/
theorem StatedSkein.exists_mk_ofParam_stateExchange_of_isSidePoint [T2Space S] (R : Type*)
    [CommRing R] (r : Rˣ) (hlam : lam.IsSmooth (𝓡∂ 2) o) {n m : ℕ}
    {c : Fin n → ℝ × ℝ → S × ℝ} {a : Fin m → ℝ × ℝ → S × ℝ}
    (hp : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c a) (σ : Fin m → Bool → ℤˣ) {f : F}
    {k : Fin 3} (hb : lam.IsBoundaryEdge (lam.side f k)) {qa qb : Fin m × Bool} {ta tb : ℝ}
    (hqa : lam.IsSidePoint f k ta (a qa.1 (endParam qa.2, 0)).1)
    (hqb : lam.IsSidePoint f k tb (a qb.1 (endParam qb.2, 0)).1) (htab : tb < ta)
    (hlt : (a qb.1 (endParam qb.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2)
    (hcons : ∀ q : Fin m × Bool, (a q.1 (endParam q.2, 0)).1 ∈ lam.edgeSet (lam.side f k) →
      ¬ ((a qb.1 (endParam qb.2, 0)).2 < (a q.1 (endParam q.2, 0)).2 ∧
        (a q.1 (endParam q.2, 0)).2 < (a qa.1 (endParam qa.2, 0)).2))
    (hσa : σ qa.1 qa.2 = -1) (hσb : σ qb.1 qb.2 = 1) :
    ∃ (n₃ m₃ : ℕ) (c₃ : Fin n₃ → ℝ × ℝ → S × ℝ) (a₃ : Fin m₃ → ℝ × ℝ → S × ℝ)
      (h₃ : IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary S) c₃ a₃) (σ₃ : Fin m₃ → Bool → ℤˣ),
      m₃ + 1 = m ∧
      (∀ C : Set S, (∀ x ∈ (𝓡∂ 2).boundary S, x ∈ C →
          connectedComponentIn ((𝓡∂ 2).boundary S) x ⊆ C) →
        (StatedTangle.ofParam h₃ σ₃).stateSum C = (StatedTangle.ofParam hp σ).stateSum C) ∧
      StatedSkein.mk o R r (StatedTangle.ofParam hp σ) =
        ((r ^ 4 : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam hp fun j e =>
          σ (Equiv.swap qa qb (j, e)).1 (Equiv.swap qa qb (j, e)).2) +
        ((r⁻¹ : Rˣ) : R) • StatedSkein.mk o R r (StatedTangle.ofParam h₃ σ₃) := by
  have hqaE : (a qa.1 (endParam qa.2, 0)).1 ∈ lam.edgeSet (lam.side f k) := hqa.mem_edgeSet
  -- a point of the side with the parameter `t` is the point of the collar line over `t`
  have key : ∀ k i : Fin 3, i = k ∨ i = k + 1 ∨ i = k + 2 := by decide
  have hcp : ∀ (x : idealTriangle) (t : ℝ), (x : Fin 3 → ℝ) (k + 2) = 0 →
      (x : Fin 3 → ℝ) (k + 1) = t → (x : Fin 3 → ℝ) = collarPoint k t 0 := by
    intro x t hx2 hx1
    have hsum : (x : Fin 3 → ℝ) k + (x : Fin 3 → ℝ) (k + 1) + (x : Fin 3 → ℝ) (k + 2) = 1 := by
      have h1 : ∑ i, (x : Fin 3 → ℝ) i = 1 := x.2.1.2
      rw [Fin.sum_univ_three] at h1
      rw [← h1]
      fin_cases k <;> simp <;> ring
    funext i
    rcases key k i with rfl | rfl | rfl
    · rw [collarPoint_self]
      linarith
    · rw [collarPoint_add_one, sub_zero, hx1]
    · rw [collarPoint_add_two]
      exact hx2
  obtain ⟨xa, hxa2, hxa1, hxa⟩ := hqa
  obtain ⟨xb, hxb2, hxb1, hxb⟩ := hqb
  have hta := (collarPoint_zero_mem_idealTriangle_iff k).1 (hcp xa ta hxa2 hxa1 ▸ xa.2)
  have htb := (collarPoint_zero_mem_idealTriangle_iff k).1 (hcp xb tb hxb2 hxb1 ▸ xb.2)
  obtain ⟨ψ, hψ, ⟨hxa', ea⟩, hxb', eb⟩ :=
    exists_isOrientedHalfDisc_collar_two (o := o) hlam f k hb htb.1 htab hta.2
  have hqa' : (a qa.1 (endParam qa.2, 0)).1 = ψ (halfPlanePt 0 (-1)) := by
    rw [ea, ← hxa]
    exact congrArg (lam.faceMap f) (Subtype.ext (hcp xa ta hxa2 hxa1))
  have hqb' : (a qb.1 (endParam qb.2, 0)).1 = ψ (halfPlanePt 0 1) := by
    rw [eb, ← hxb]
    exact congrArg (lam.faceMap f) (Subtype.ext (hcp xb tb hxb2 hxb1))
  refine exists_mk_ofParam_stateExchange R r hp σ hψ hqa' hqb' hlt (fun q hcomp => hcons q ?_)
    hσa hσb
  -- the boundary component of the chart is the boundary edge
  have h1 : connectedComponentIn ((𝓡∂ 2).boundary S) (ψ 0) = lam.edgeSet (lam.side f k) := by
    rw [← IsOrientedHalfDisc.connectedComponentIn_eq hψ (-1), ← hqa',
      lam.connectedComponentIn_boundary_eq hb hqaE]
  rw [h1] at hcomp
  rw [← hcomp]
  exact mem_connectedComponentIn (hp.end_mem q)

end Skein
