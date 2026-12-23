/-
The points of a smooth curve diagram form a curve diagram.
-/
import Canon.Lemmas.SharedLemmasB.CrossinglessDiagram
import Canon.Lemmas.Checks.ImmersedDiagram.Image
import Canon.Lemmas.Checks.ImmersedDiagram.LinkDiagram
import Canon.Lemmas.Diagram.MarkedImage

/-!
# The points of a smooth curve diagram

A curve diagram `D` on a marked surface is a family of smooth parametrised curves with transverse
crossings, `CurveDiagram`, or a set of points given by local models, `MarkedSurface.IsCurveDiagram`.
The points of the first form the second.

## Main statements

* `SharedLemmasB.CurveDiagramPoints.exists_axes`: two smooth curves that cross transversally inside a
  surface run along the axes of a smooth chart.
* `SharedLemmasB.CurveDiagramPoints.isCurveDiagram_points`: the points of a smooth curve diagram form
  a curve diagram.
-/

open Set Topology Filter MarkedSurface CurveDiagram Checks.ImmersedDiagram Skein.SurfaceDiagram
open scoped Manifold ContDiff Real

namespace SharedLemmasB.CurveDiagramPoints

section Curves

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [IsManifold (𝓡∂ 2) ∞ S]

/-- A smooth curve, read in the chart at one of its points. -/
theorem exists_contDiffOn_extChartAt {γ : ℝ → S} {U : Set ℝ} (hU : IsOpen U)
    (hγ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ γ U) {s : ℝ} (hs : s ∈ U) :
    ∃ ε : ℝ, 0 < ε ∧ ContDiffOn ℝ ∞ (fun τ => extChartAt (𝓡∂ 2) (γ s) (γ (s + τ))) (Ioo (-ε) ε) ∧
      (∀ τ ∈ Ioo (-ε) ε, γ (s + τ) ∈ (chartAt (EuclideanHalfSpace 2) (γ s)).source) ∧
      deriv (fun τ => extChartAt (𝓡∂ 2) (γ s) (γ (s + τ))) 0 =
        (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)) := by
  have hW : IsOpen (U ∩ γ ⁻¹' (chartAt (EuclideanHalfSpace 2) (γ s)).source) :=
    hγ.continuousOn.isOpen_inter_preimage hU (chartAt (EuclideanHalfSpace 2) (γ s)).open_source
  have h2 : ContDiffOn ℝ ∞ (extChartAt (𝓡∂ 2) (γ s) ∘ γ)
      (U ∩ γ ⁻¹' (chartAt (EuclideanHalfSpace 2) (γ s)).source) :=
    (contMDiffOn_extChartAt.comp (hγ.mono inter_subset_left) fun x hx => hx.2).contDiffOn
  have hA : ContDiff ℝ ∞ fun τ : ℝ => s + τ := by fun_prop
  obtain ⟨ε, hε, hsub⟩ := Metric.isOpen_iff.1 (hW.preimage hA.continuous) 0
    ⟨by simpa using hs, by simp⟩
  rw [Real.ball_eq_Ioo, zero_sub, zero_add] at hsub
  refine ⟨ε, hε, h2.comp hA.contDiffOn fun τ hτ => hsub hτ, fun τ hτ => (hsub hτ).2, ?_⟩
  have h1 := (Diagram.hasStrictDerivAt_extChartAt_comp (((hγ.contMDiffAt (hU.mem_nhds hs)).of_le
    (by simp)) : ContMDiffAt 𝓘(ℝ, ℝ) (𝓡∂ 2) 1 γ s)).hasDerivAt
  have h3 : HasDerivAt (fun τ : ℝ => s + τ) 1 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).const_add s
  rw [← add_zero s] at h1
  have h4 := HasDerivAt.scomp (0 : ℝ) h1 h3
  rw [add_zero] at h4
  exact h4.deriv.trans (one_smul ℝ _)

/-- Two smooth curves that cross transversally inside a surface run along the axes of a smooth
chart. -/
theorem exists_axes {α β : ℝ → S} {U V : Set ℝ} (hU : IsOpen U) (hV : IsOpen V)
    (hα : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ α U) (hβ : ContMDiffOn 𝓘(ℝ, ℝ) (𝓡∂ 2) ∞ β V) {s t : ℝ}
    (hs : s ∈ U) (ht : t ∈ V) (hst : β t = α s) (hp : (𝓡∂ 2).IsInteriorPoint (α s))
    (hli : LinearIndependent ℝ
      ![(mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) α s (1 : ℝ) : EuclideanSpace ℝ (Fin 2)),
        mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) β t (1 : ℝ)]) :
    ∃ e : OpenPartialHomeomorph S (EuclideanSpace ℝ (Fin 2)), IsSmoothChart (𝓡 2) e ∧
      (∀ᶠ τ in 𝓝 (0 : ℝ), α (s + τ) ∈ e.source ∧ e (α (s + τ)) = !₂[τ, 0]) ∧
      ∀ᶠ τ in 𝓝 (0 : ℝ), β (t + τ) ∈ e.source ∧ e (β (t + τ)) = !₂[0, τ] := by
  obtain ⟨ε₁, hε₁, hα₁, hαs, hdα⟩ := exists_contDiffOn_extChartAt hU hα hs
  obtain ⟨ε₂, hε₂, hβ₁, hβs, hdβ⟩ := exists_contDiffOn_extChartAt hV hβ ht
  rw [hst] at hβ₁ hβs hdβ
  obtain ⟨ε, hε, hεε₁, hεε₂⟩ : ∃ ε : ℝ, 0 < ε ∧ ε ≤ ε₁ ∧ ε ≤ ε₂ :=
    ⟨min ε₁ ε₂, lt_min hε₁ hε₂, min_le_left _ _, min_le_right _ _⟩
  have h₁ : Ioo (-ε) ε ⊆ Ioo (-ε₁) ε₁ := Ioo_subset_Ioo (neg_le_neg hεε₁) hεε₁
  have h₂ : Ioo (-ε) ε ⊆ Ioo (-ε₂) ε₂ := Ioo_subset_Ioo (neg_le_neg hεε₂) hεε₂
  obtain ⟨e, δ, hδ, hδε, he, hch⟩ := exists_isSmoothChart_of_transversal hp hε (hα₁.mono h₁)
    ((hβ₁.mono h₂).sub contDiffOn_const (g := fun _ => extChartAt (𝓡∂ 2) (α s) (α s)))
    (by rw [add_zero]) (by simp [hst]) (by
      change LinearIndependent ℝ ![_, deriv (fun τ => extChartAt (𝓡∂ 2) (α s) (β (t + τ)) -
        extChartAt (𝓡∂ 2) (α s) (α s)) 0]
      rw [deriv_sub_const, hdα, hdβ]
      exact hli)
  have hnhds : ∀ᶠ τ in 𝓝 (0 : ℝ), |τ| < δ :=
    Metric.eventually_nhds_iff.2 ⟨δ, hδ, fun τ hτ => by simpa using hτ⟩
  have hin : ∀ τ : ℝ, |τ| < δ → τ ∈ Ioo (-ε) ε := fun τ hτ =>
    ⟨by linarith [(abs_lt.1 hτ).1], (abs_lt.1 hτ).2.trans_le hδε⟩
  refine ⟨e, he, ?_, ?_⟩
  · filter_upwards [hnhds] with τ hτ
    exact hch _ (hαs τ (h₁ (hin τ hτ))) τ 0 hτ (by simpa using hδ) (by simp [hst])
  · filter_upwards [hnhds] with τ hτ
    exact hch _ (hβs τ (h₂ (hin τ hτ))) 0 τ (by simpa using hδ) hτ (by simp)

end Curves

/-- The point of the circles and intervals with a given parameter. -/
noncomputable def curvePoint {n m : ℕ} : Fin m ⊕ Fin n → ℝ → Curves n m
  | .inl i, s => .inr (i, projIcc 0 1 zero_le_one s)
  | .inr j, s => .inl (j, Circle.exp (2 * π * s))

/-- Every point has a parameter, an inner one if it is not an end. -/
theorem exists_curvePoint_eq {n m : ℕ} (x : Curves n m) :
    ∃ c, ∃ s ∈ dom c, curvePoint c s = x ∧ (x ∉ ends n m → s ∈ openDom c) := by
  rcases x with ⟨j, z⟩ | ⟨i, t⟩
  · refine ⟨.inr j, Int.fract (Complex.arg z / (2 * π)), mem_univ _, ?_, fun _ =>
      ⟨Int.fract_nonneg _, Int.fract_lt_one _⟩⟩
    have h1 : 2 * π * Int.fract (Complex.arg z / (2 * π)) =
        Complex.arg z - ⌊Complex.arg z / (2 * π)⌋ * (2 * π) := by
      rw [Int.fract]
      field_simp
    change Sum.inl (j, Circle.exp _) = _
    rw [h1, Circle.periodic_exp.sub_int_mul_eq, Circle.exp_arg]
  · refine ⟨.inl i, t, t.2, congrArg (fun t => Sum.inr (i, t)) (projIcc_val zero_le_one t),
      fun h => ?_⟩
    rw [inr_mem_ends, not_or] at h
    exact ⟨unitInterval.pos_iff_ne_zero.2 h.1, unitInterval.lt_one_iff_ne_one.2 h.2⟩

/-- An inner parameter moves over a neighbourhood of its point. -/
theorem map_curvePoint_nhds {n m : ℕ} {c : Fin m ⊕ Fin n} {s : ℝ} (hs : s ∈ openDom c) :
    map (curvePoint c) (𝓝 s) = 𝓝 (curvePoint c s : Curves n m) := by
  rcases c with i | j
  · have h1 := map_nhds_subtype_coe_eq_nhds (p := (· ∈ Icc (0 : ℝ) 1)) (Ioo_subset_Icc_self hs)
      (Icc_mem_nhds hs.1 hs.2)
    have h2 : map (projIcc 0 1 zero_le_one) (𝓝 s) = 𝓝 (projIcc 0 1 zero_le_one s) := by
      rw [← h1, map_map, projIcc_of_mem zero_le_one (Ioo_subset_Icc_self hs)]
      exact (map_congr (Eventually.of_forall fun t => projIcc_val zero_le_one t)).trans map_id
    have h3 := (IsOpenEmbedding.inr.comp (isOpenEmbedding_mk i) :
      IsOpenEmbedding (fun t : unitInterval => (Sum.inr (i, t) : Curves n m))).map_nhds_eq
    change map ((fun t : unitInterval => (Sum.inr (i, t) : Curves n m)) ∘ projIcc 0 1 zero_le_one)
      (𝓝 s) = _
    rw [← map_map, h2]
    exact h3 _
  · have h2 : map (fun s : ℝ => Circle.exp (2 * π * s)) (𝓝 s) = 𝓝 (Circle.exp (2 * π * s)) :=
      (isLocalHomeomorph_circleExp.comp (Homeomorph.mulLeft₀ (2 * π)
        Real.two_pi_pos.ne').isLocalHomeomorph).map_nhds_eq s
    have h3 := (IsOpenEmbedding.inl.comp (isOpenEmbedding_mk j) :
      IsOpenEmbedding (fun t : Circle => (Sum.inl (j, t) : Curves n m))).map_nhds_eq
    change map ((fun t : Circle => (Sum.inl (j, t) : Curves n m)) ∘
      fun s : ℝ => Circle.exp (2 * π * s)) (𝓝 s) = _
    rw [← map_map, h2]
    exact h3 _

section Points

variable {S : Type*} [TopologicalSpace S] [ChartedSpace (EuclideanHalfSpace 2) S]
  [Fact (Module.finrank ℝ (EuclideanSpace ℝ (Fin 2)) = 2)] {P : Finset S}
  (D : CurveDiagram (𝓡∂ 2) S P)

/-- The curves of a diagram as one map of circles and intervals. -/
theorem exists_curvesMap : ∃ φ : Curves D.nL D.nA → S, Continuous φ ∧
    ∀ c, ∀ s ∈ dom c, φ (curvePoint c s) = D.path c s := by
  have hcircle : ∀ j, ∃ f : Circle → S, Continuous f ∧
      ∀ s : ℝ, f (Circle.exp (2 * π * s)) = D.path (.inr j) s := fun j => by
    have hper := D.periodic j
    have hcont : Continuous (D.path (.inr j)) := continuousOn_univ.1 (D.contMDiffOn _).continuousOn
    have hlift : Continuous (hper.lift : AddCircle (1 : ℝ) → S) :=
      (QuotientAddGroup.isQuotientMap_mk _).continuous_iff.2 hcont
    refine ⟨hper.lift ∘ (AddCircle.homeomorphCircle one_ne_zero).symm,
      hlift.comp (Homeomorph.continuous _), fun s => ?_⟩
    have hs : Circle.exp (2 * π * s) =
        AddCircle.homeomorphCircle one_ne_zero (s : AddCircle (1 : ℝ)) := by
      rw [AddCircle.homeomorphCircle_apply, AddCircle.toCircle_apply_mk, div_one]
    rw [Function.comp_apply, hs, Homeomorph.symm_apply_apply]
    rfl
  choose f hf hfs using hcircle
  refine ⟨Sum.elim (fun x => f x.1 x.2) fun x => D.path (.inl x.1) x.2, ?_, ?_⟩
  · refine Continuous.sumElim (continuous_prod_of_discrete_left.2 hf)
      (continuous_prod_of_discrete_left.2 fun i => ?_)
    exact (D.contMDiffOn (.inl i)).continuousOn.comp_continuous continuous_subtype_val fun t => t.2
  · rintro (i | j) s hs
    · change D.path (.inl i) (projIcc 0 1 zero_le_one s) = _
      rw [projIcc_of_mem zero_le_one hs]
    · exact hfs j s

variable [IsManifold (𝓡∂ 2) ∞ S] {D}

/-- The curves of a diagram are immersed circles and intervals with transverse crossings. -/
theorem isImmersed_curvesMap {φ : Curves D.nL D.nA → S} (hφ : Continuous φ)
    (hD : ∀ c, ∀ s ∈ dom c, φ (curvePoint c s) = D.path c s) : IsImmersed ↑P φ := by
  have hdom : ∀ c : Fin D.nA ⊕ Fin D.nL, openDom c ⊆ dom c := by
    rintro (i | j)
    · exact Ioo_subset_Icc_self
    · exact subset_univ _
  have hpar : ∀ x ∉ ends D.nL D.nA, ∃ c, ∃ s ∈ openDom c, curvePoint c s = x := fun x hx => by
    obtain ⟨c, s, -, h1, h2⟩ := exists_curvePoint_eq x
    exact ⟨c, s, h2 hx, h1⟩
  have hoff : ∀ x ∉ ends D.nL D.nA, φ x ∉ (𝓡∂ 2).boundary S ∪ ↑P := fun x hx => by
    obtain ⟨c, s, hs, rfl⟩ := hpar x hx
    rw [hD c s (hdom c hs)]
    exact D.notMem c s hs
  have hmem : ∀ x, φ x ∈ (P : Set S) ↔ x ∈ ends D.nL D.nA := fun x => by
    refine ⟨fun h => by_contra fun hx => hoff x hx (Or.inr h), ?_⟩
    rintro ⟨i, rfl | rfl⟩
    · have h := hD (.inl i) 0 (left_mem_Icc.2 zero_le_one)
      rw [curvePoint, projIcc_left] at h
      exact mem_of_eq_of_mem h (D.end_mem i).1
    · have h := hD (.inl i) 1 (right_mem_Icc.2 zero_le_one)
      rw [curvePoint, projIcc_right] at h
      exact mem_of_eq_of_mem h (D.end_mem i).2
  have hsimple : ∀ x ∉ ends D.nL D.nA, ∀ y, y ≠ x → φ y = φ x → ∀ z, φ z = φ x → z = x ∨ z = y := by
    intro x hx y hyx hy z hz
    have hends : ∀ y, φ y = φ x → y ∉ ends D.nL D.nA := fun y hy h =>
      hx ((hmem x).1 (hy ▸ (hmem y).2 h))
    obtain ⟨a, s, hs, rfl⟩ := hpar x hx
    obtain ⟨b, t, ht, rfl⟩ := hpar y (hends y hy)
    obtain ⟨d, u, hu, rfl⟩ := hpar z (hends z hz)
    rw [hD a s (hdom a hs), hD b t (hdom b ht)] at hy
    rw [hD a s (hdom a hs), hD d u (hdom d hu)] at hz
    rcases D.simple (a, s) (b, t) (d, u) hs ht hu hy.symm hz.symm with h | h | h
    · exact absurd (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]) hyx
    · exact Or.inl (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
    · exact Or.inr (by rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])
  have hcross : ∀ x ∉ ends D.nL D.nA, ∀ y, y ≠ x → φ y = φ x → φ x ∈ D.cross := by
    intro x hx y hyx hy
    obtain ⟨a, s, hs, rfl⟩ := hpar x hx
    obtain ⟨b, t, ht, rfl⟩ := hpar y fun h => hx ((hmem _).1 (hy ▸ (hmem y).2 h))
    refine ⟨(a, s), (b, t), fun h => hyx ?_, hs, ht, (hD a s (hdom a hs)).symm,
      (hD b t (hdom b ht)).symm.trans hy⟩
    rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2]
  refine ⟨hφ, hmem, fun x hx h => hoff x hx (Or.inl h), fun x => ?_, fun x hx y hyx hy =>
    ⟨hsimple x hx y hyx hy, ?_⟩, ?_⟩
  · -- off finitely many points the map is injective
    have hT : {x | x ∉ ends D.nL D.nA ∧ ∃ y, y ≠ x ∧ φ y = φ x}.Finite := by
      refine Set.Finite.of_finite_fibers φ (D.doublePoints_finite.subset ?_) ?_
      · rintro _ ⟨x, ⟨hx, y, hyx, hy⟩, rfl⟩
        exact hcross x hx y hyx hy
      · rintro _ ⟨x, ⟨hx, y, hyx, hy⟩, rfl⟩
        exact (toFinite {x, y}).subset fun z hz => hsimple x hx y hyx hy z hz.2
    refine ⟨(({x | x ∉ ends D.nL D.nA ∧ ∃ y, y ≠ x ∧ φ y = φ x} ∪ ends D.nL D.nA) \ {x})ᶜ,
      ((hT.union (finite_ends _ _)).subset sdiff_subset).isClosed.isOpen_compl.mem_nhds
        fun h => h.2 rfl, fun y hy z hz hyz => ?_⟩
    by_contra hne
    have hx : ∀ w, w ∉ ({x | x ∉ ends D.nL D.nA ∧ ∃ y, y ≠ x ∧ φ y = φ x} ∪ ends D.nL D.nA) \ {x} →
        (∃ v, v ≠ w ∧ φ v = φ w) → w = x := fun w hw hv => by
      by_contra hwx
      refine hw ⟨?_, hwx⟩
      by_cases he : w ∈ ends D.nL D.nA
      · exact Or.inr he
      · exact Or.inl ⟨he, hv⟩
    exact hne ((hx y hy ⟨z, fun h => hne h.symm, hyz.symm⟩).trans (hx z hz ⟨y, hne, hyz⟩).symm)
  · -- the chart at a crossing
    obtain ⟨a, s, hs, rfl⟩ := hpar x hx
    obtain ⟨b, t, ht, rfl⟩ := hpar y fun h => hx ((hmem _).1 (hy ▸ (hmem y).2 h))
    have hint : ∀ (c : Fin D.nA ⊕ Fin D.nL) (u : ℝ), u ∈ openDom c → u ∈ interior (dom c) := by
      rintro (i | j) u hu
      · simpa [dom, openDom] using hu
      · simp [dom]
    have hnear : ∀ (c : Fin D.nA ⊕ Fin D.nL) (u : ℝ), u ∈ openDom c → ∀ p : S → Prop,
        (∀ᶠ τ in 𝓝 (0 : ℝ), p (D.path c (u + τ))) →
          ∀ᶠ z in 𝓝 (curvePoint c u : Curves D.nL D.nA), p (φ z) := fun c u hu p h => by
      have h' : ∀ᶠ v in map (u + ·) (𝓝 0), p (D.path c v) := h
      rw [map_add_left_nhds_zero] at h'
      rw [← map_curvePoint_nhds hu, eventually_map]
      filter_upwards [h', mem_interior_iff_mem_nhds.1 (hint c u hu)] with v hv hvd
      rwa [hD c v hvd]
    rw [hD a s (hdom a hs), hD b t (hdom b ht)] at hy
    rw [hD a s (hdom a hs)]
    obtain ⟨e, -, h1, h2⟩ := exists_axes isOpen_interior isOpen_interior
      ((D.contMDiffOn a).mono interior_subset) ((D.contMDiffOn b).mono interior_subset)
      (hint a s hs) (hint b t ht) hy (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).2
        fun h => D.notMem a s hs (Or.inl h)) (D.transverse (a, s) (b, t) hs ht (fun h => hyx (by
          rw [(Prod.mk.inj h).1, (Prod.mk.inj h).2])) hy.symm)
    obtain ⟨hxe, hx0⟩ := h1.self_of_nhds
    rw [add_zero] at hxe hx0
    refine ⟨e.transHomeomorph toComplex, hxe, ?_, ?_, ?_⟩
    · change toComplex (e (D.path a s)) = 0
      rw [hx0]
      exact Complex.ext (by simp [re_toComplex]) (by simp [im_toComplex])
    · refine hnear a s hs (fun q => (toComplex (e q)).im = 0) (h1.mono fun τ hτ => ?_)
      rw [im_toComplex, hτ.2]
      rfl
    · refine hnear b t ht (fun q => (toComplex (e q)).re = 0) (h2.mono fun τ hτ => ?_)
      rw [re_toComplex, hτ.2]
      rfl
  · refine D.doublePoints_finite.subset ?_
    rintro _ ⟨hp, x, y, hxy, rfl, hy⟩
    exact hcross x (fun h => hp ((hmem x).2 h)) y hxy.symm hy

variable [T2Space S]

variable (D) in
/-- **The points of a smooth curve diagram form a curve diagram.** -/
theorem isCurveDiagram_points : IsCurveDiagram ↑P D.support := by
  obtain ⟨φ, hφ, hD⟩ := exists_curvesMap D
  have h : range φ = D.support := by
    refine Subset.antisymm ?_ (iUnion_subset fun c => ?_)
    · rintro _ ⟨x, rfl⟩
      obtain ⟨c, s, hs, rfl, -⟩ := exists_curvePoint_eq x
      exact mem_iUnion.2 ⟨c, s, hs, (hD c s hs).symm⟩
    · rintro _ ⟨s, hs, rfl⟩
      exact ⟨_, hD c s hs⟩
  exact h ▸ (isImmersed_curvesMap hφ hD).isCurveDiagram

end Points

end SharedLemmasB.CurveDiagramPoints
