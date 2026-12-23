/-
The Maslov index of a Whitney triangle as the windings of the self-incidence and of a field, with
the counts at the vertices.
-/
import Canon.FloerAnalysis.Triangle
import Canon.Lemmas.FloerAnalysis.IND.MaslovSplit

/-!
# The index of a triangle from two glued sections

For three families of curves that cross pairwise and a continuous field nowhere tangent to any of
them, the Maslov index of a Whitney triangle is the winding of the glued self-incidence plus that
of the glued product of the field over the points, plus the count of the turns at the outgoing
vertex, minus those at the two incoming ones: along each edge the argument of the determinant
differs from that of the square of the field by the angles from the field to the curves, and these
angles meet the corner angles at the vertices.

## Main results

* `FloerAnalysis.IND.exists_lift_of_triangle`: on the circle a triangle has a tuple of distinct
  points on the curves.
* `FloerAnalysis.IND.triangleIndex_eq_winding_add`: the index from the winding of the square of
  the field in one trivialisation.
* `FloerAnalysis.IND.exists_triangle_windings`: the index from the two glued windings.
-/

noncomputable section

namespace FloerAnalysis

namespace IND

open Set Metric Complex HeegaardFloer HeegaardFloer.ModelDisk HeegaardFloer.CurveFamily
  SymmetricProductSpace TransverseField
open scoped Manifold ContDiff Topology ComplexConjugate Real

variable {S : Type*} [TopologicalSpace S] [ChartedSpace ℂ S] {d : ℕ}
  {a b c : Fin d → Circle → S} {x y v : SymmetricProductSpace S d}
  {u : C(closedBall (0 : ℂ) 1, SymmetricProductSpace S d)} {V : S → ℂ}

omit [ChartedSpace ℂ S] in
/-- A point of the unit circle is on one of the three edges. -/
theorem mem_edge_of_triangle
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {z : ℂ} (hz : ‖z‖ = 1) :
    (0 ≤ z.re ∧ diskExtension u z ∈ torus fun k => range (a k)) ∨
      (z.re ≤ 0 ∧ z.im ≤ 0 ∧ diskExtension u z ∈ torus fun k => range (b k)) ∨
      (z.re ≤ 0 ∧ 0 ≤ z.im ∧ diskExtension u z ∈ torus fun k => range (c k)) := by
  have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
  rw [show diskExtension u z = u ⟨z, hzK⟩ by rw [diskExtension, dif_pos hzK]]
  rcases le_total 0 z.re with h | h
  · exact Or.inl ⟨h, hu.2.2.2.1 ⟨z, hzK⟩ hz h⟩
  rcases le_total z.im 0 with h' | h'
  · exact Or.inr (Or.inl ⟨h, h', hu.2.2.2.2.1 ⟨z, hzK⟩ hz h h'⟩)
  · exact Or.inr (Or.inr ⟨h, h', hu.2.2.2.2.2 ⟨z, hzK⟩ hz h h'⟩)

/-- On the unit circle a Whitney triangle has a tuple of distinct points, all on the curves of
one of the three families. -/
theorem exists_lift_of_triangle (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {z : ℂ} (hz : ‖z‖ = 1) :
    ∃ p : Fin d → S, Function.Injective p ∧ mk p = diskExtension u z ∧
      ((∀ k, p k ∈ range (a k)) ∨ (∀ k, p k ∈ range (b k)) ∨ ∀ k, p k ∈ range (c k)) := by
  have hinj : ∀ {e : Fin d → Circle → S}, IsCurveFamily e → ∀ p : Fin d → S,
      (∀ k, p k ∈ range (e k)) → Function.Injective p := fun he p hp i j h => by
    by_contra hne
    exact Set.disjoint_left.1 (he.disjoint hne) (hp i) (show p i ∈ range (_) from h ▸ hp j)
  rcases mem_edge_of_triangle hu hz with ⟨-, p, hp, e⟩ | ⟨-, -, p, hp, e⟩ | ⟨-, -, p, hp, e⟩
  exacts [⟨p, hinj ha p hp, e, Or.inl hp⟩, ⟨p, hinj hb p hp, e, Or.inr (Or.inl hp)⟩,
    ⟨p, hinj hc p hp, e, Or.inr (Or.inr hp)⟩]

variable [RiemannSurface S] [Nonempty S]

/-- A triangle of index `μ` has a trivialisation along which the square of a field transverse to
the three families winds so that `μ` is this winding plus the count of turns at the outgoing
vertex, minus those at the two incoming ones. -/
theorem triangleIndex_eq_winding_add (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hV : IsContinuousField V) (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    (hVc : ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {μ : ℤ}
    (hμ : HasTriangleIndex (mk : (Fin d → S) → SymmetricProductSpace S d) (fun k => range (a k))
      (fun k => range (b k)) (fun k => range (c k)) x y v u μ)
    {px py pv : Fin d → S} (hpx : mk px = x) (hpy : mk py = y) (hpv : mk pv = v) :
    ∃ Ψ : ℂ → (Fin d → ℂ) →L[ℂ] (Fin d → ℂ), IsTrivialization u Ψ ∧
      ∀ n : ℤ, HasWinding (Index.fieldSq mk V Ψ u) n →
        μ = n + ∑ k, Index.turnTerm a c V (pv k) - ∑ k, Index.turnTerm a b V (px k) -
          ∑ k, Index.turnTerm b c V (py k) := by
  have : IsManifold 𝓘(ℂ, Fin d → ℂ) 1 (SymmetricProductSpace S d) :=
    IsManifold.of_le (n := ω) le_top
  obtain ⟨Ψ, ϑa, ϑb, ϑc, Θx, Θy, Θv, hΨ, hA, hC, hB, hx, hy, hv, he⟩ := hμ
  refine ⟨Ψ, hΨ, ?_⟩
  rintro n ⟨θ₁, θ₂, c₁, c₂, h₁, h₂, hn⟩
  have h12 : π / 2 ≤ π := by linarith [Real.pi_pos]
  have h23 : π ≤ 3 * π / 2 := by linarith [Real.pi_pos]
  have hsub₁ : Icc (π / 2) π ⊆ Icc (π / 2) (3 * π / 2) := Icc_subset_Icc le_rfl h23
  have hsub₂ : Icc π (3 * π / 2) ⊆ Icc (π / 2) (3 * π / 2) := Icc_subset_Icc h12 le_rfl
  obtain ⟨σa, hσa, eA⟩ := Index.exists_arc_increase SymmetricProductSpace.contMDiff_mk
    isQuotientMap_mk mk_eq_mk_iff ha hV hVa neg_pi_div_two_le_pi_div_two hA c₁ h₁
  obtain ⟨σc, hσc, eC⟩ := Index.exists_arc_increase SymmetricProductSpace.contMDiff_mk
    isQuotientMap_mk mk_eq_mk_iff hc hV hVc h12 hC (c₂.mono hsub₁) fun t ht => h₂ t (hsub₁ ht)
  obtain ⟨σb, hσb, eB⟩ := Index.exists_arc_increase SymmetricProductSpace.contMDiff_mk
    isQuotientMap_mk mk_eq_mk_iff hb hV hVb h23 hB (c₂.mono hsub₂) fun t ht => h₂ t (hsub₂ ht)
  have hxu : diskExtension u (-I) = x := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.1 _ rfl
  have hyu : diskExtension u (-1) = y := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.1 _ rfl
  have hvu : diskExtension u I = v := by
    rw [diskExtension, dif_pos (by simp)]
    exact hu.2.2.1 _ rfl
  have hxa := hσa _ (left_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hva := hσa _ (right_mem_Icc.2 neg_pi_div_two_le_pi_div_two)
  have hvc := hσc _ (left_mem_Icc.2 h12)
  have hyc := hσc _ (right_mem_Icc.2 h12)
  have hyb := hσb _ (left_mem_Icc.2 h23)
  have hxb := hσb _ (right_mem_Icc.2 h23)
  rw [ModelDisk.exp_neg_pi_div_two_mul_I, hxu] at hxa
  rw [exp_pi_div_two_mul_I', hvu] at hva hvc
  rw [Complex.exp_pi_mul_I, hyu] at hyc hyb
  rw [exp_three_pi_div_two_mul_I, hxu] at hxb
  have hCx := Index.angleSum_add_cornerAngle mk_eq_mk_iff ha hb hab hVa hVb hx hxa hxb hpx
  have hCy := Index.angleSum_add_cornerAngle mk_eq_mk_iff hb hc hbc hVb hVc hy hyb hyc hpy
  have hCv := Index.angleSum_add_cornerAngle mk_eq_mk_iff ha hc hac hVa hVc hv hva hvc hpv
  have h : 2 * π * (μ : ℝ) = 2 * π * ((n : ℝ) + ∑ k, (Index.turnTerm a c V (pv k) : ℝ) -
      ∑ k, (Index.turnTerm a b V (px k) : ℝ) - ∑ k, (Index.turnTerm b c V (py k) : ℝ)) := by
    linarith
  exact_mod_cast mul_left_cancel₀ (by positivity) h

/-- **The index of a triangle from two glued windings.** -/
theorem exists_triangle_windings (ha : IsCurveFamily a) (hb : IsCurveFamily b)
    (hc : IsCurveFamily c) (hab : Crosses a b) (hbc : Crosses b c) (hac : Crosses a c)
    (hV : IsContinuousField V) (hVa : ∀ k t, (conj (velocity (a k) t) * V (a k t)).im ≠ 0)
    (hVb : ∀ k t, (conj (velocity (b k) t) * V (b k t)).im ≠ 0)
    (hVc : ∀ k t, (conj (velocity (c k) t) * V (c k t)).im ≠ 0)
    (hu : IsWhitneyTriangle (torus fun k => range (a k)) (torus fun k => range (b k))
      (torus fun k => range (c k)) x y v u) {μ : ℤ}
    (hμ : HasTriangleIndex (mk : (Fin d → S) → SymmetricProductSpace S d) (fun k => range (a k))
      (fun k => range (b k)) (fun k => range (c k)) x y v u μ)
    {px py pv : Fin d → S} (hpx : mk px = x) (hpy : mk py = y) (hpv : mk pv = v) :
    ∃ (FR FH : ℂ → ℂ) (sH : Chart S → ℂ → ℂ) (nR nH : ℤ),
      IsGlued (closedBall 0 1) (diskExtension u) (diskExtension u)
        (fun φ z => selfIncidence V φ.1 (diskExtension u z)) FR ∧ HasWinding FR nR ∧
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
          ContinuousWithinAt (sH φ) (closedBall 0 1) e ∧ sH φ e ≠ 0) ∧
      (∀ φ ψ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
          e ∈ pointsIn (diskExtension u) ψ → sH φ e = sH ψ e *
            pointsProd (fun p => chartSlope φ.1 ψ.1 p p) (diskExtension u e)) ∧
      (∀ φ, ∀ e ∈ closedBall (0 : ℂ) 1, e ∈ pointsIn (diskExtension u) φ →
          FH e = sH φ e * fieldProd V φ.1 (diskExtension u e)) ∧ HasWinding FH nH ∧
      μ = nR + nH + ∑ k, Index.turnTerm a c V (pv k) - ∑ k, Index.turnTerm a b V (px k) -
        ∑ k, Index.turnTerm b c V (py k) := by
  have hray : ∀ z ∈ closedBall (0 : ℂ) 1, ∀ t ∈ Icc (0 : ℝ) 1, t • z ∈ closedBall (0 : ℂ) 1 :=
    fun z hz t ht => (convex_closedBall (0 : ℂ) 1).smul_mem_of_zero_mem
      (mem_closedBall_self zero_le_one) hz ht
  have hf := MultiplicityUnique.continuousOn_diskExtension u
  obtain ⟨FR, sR, hRc, hR, hRg, hFR⟩ :=
    exists_glued_incidence (isCompact_closedBall (0 : ℂ) 1) hray hf hV
  obtain ⟨FH, sH, hHc, hH, hHg, hFH⟩ :=
    exists_glued_field (isCompact_closedBall (0 : ℂ) 1) hray hf hV
  have hne : ∀ z : ℂ, ‖z‖ = 1 →
      discr (pointsChart (diskExtension u z)).1 (diskExtension u z) ≠ 0 ∧
        fieldProd V (pointsChart (diskExtension u z)).1 (diskExtension u z) ≠ 0 := fun z hz => by
    obtain ⟨p, hp, hpu, hon⟩ := exists_lift_of_triangle ha hb hc hu hz
    have hsrc : ∀ k, p k ∈ (pointsChart (diskExtension u z)).1.1.source := fun k =>
      mem_pointsChart _ _ (hpu ▸ mem_points_mk.2 ⟨k, rfl⟩)
    rw [← hpu] at hsrc ⊢
    simp only [discr, offDiagProd_mk, fieldProd, pointsProd_mk, Finset.prod_ne_zero_iff]
    refine ⟨fun i _ j hj => sub_ne_zero.2 fun h => ?_, fun k _ => ?_⟩
    · exact (Finset.ne_of_mem_erase hj) (hp ((pointsChart (mk p)).1.injOn (hsrc j) (hsrc i) h))
    · refine mul_ne_zero (ChartChange.deriv_ne_zero (IsManifold.chart_mem_maximalAtlas _)
        (pointsChart (mk p)).2 (mem_chart_source ℂ _) (hsrc k)) fun h0 => ?_
      rcases hon with h | h | h
      all_goals obtain ⟨t, ht⟩ := h k
      exacts [hVa k t (by rw [ht, h0]; simp), hVb k t (by rw [ht, h0]; simp),
        hVc k t (by rw [ht, h0]; simp)]
  have hsphere : sphere (0 : ℂ) 1 ⊆ closedBall 0 1 := sphere_subset_closedBall
  obtain ⟨nR, hnR⟩ := exists_hasWinding (hRc.mono hsphere) fun z hz => by
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hFR _ z hzK (mem_pointsChart _)]
    exact mul_ne_zero (hR _ z hzK (mem_pointsChart _)).2 (mul_ne_zero (hne z hz).1 (hne z hz).2)
  obtain ⟨nH, hnH⟩ := exists_hasWinding (hHc.mono hsphere) fun z hz => by
    have hzK : z ∈ closedBall (0 : ℂ) 1 := mem_closedBall_zero_iff.2 hz.le
    rw [hFH _ z hzK (mem_pointsChart _)]
    exact mul_ne_zero (hH _ z hzK (mem_pointsChart _)).2 (hne z hz).2
  obtain ⟨Ψ, hΨ, key⟩ :=
    triangleIndex_eq_winding_add ha hb hc hab hbc hac hV hVa hVb hVc hu hμ hpx hpy hpv
  refine ⟨FR, FH, sH, nR, nH, ⟨sR, fun φ e he h => hR φ e he h.1,
    fun φ ψ e he h h' => hRg φ ψ e he h.1 h'.1, fun φ e he h => hFR φ e he h.1⟩, hnR,
    hH, hHg, hFH, hnH,
    key _ (hasWinding_det_field hΨ V hR hRg hFR hH hHg hFH (fun z hz => ?_) hnR hnH)⟩
  obtain ⟨p, hp, hpu, -⟩ := exists_lift_of_triangle ha hb hc hu hz
  refine ⟨p, hp, hpu, ?_⟩
  rw [Index.fieldSq_eq SymmetricProductSpace.contMDiff_mk isQuotientMap_mk mk_eq_mk_iff V Ψ u hpu,
    Index.tupleFieldSq, mul_assoc]

end IND

end FloerAnalysis

end
