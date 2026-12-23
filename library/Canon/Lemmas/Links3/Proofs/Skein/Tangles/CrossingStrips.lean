import Canon.Lemmas.Links3.Proofs.Skein.Tangles.ColumnRibbons
import Canon.Bridge.Proofs.Skein.Marked.ColumnStrips
import Canon.Lemmas.Skein.Wall.TripleParam

/-!
# The strips of a crossing in a column

A stated tangle with a crossing in a column has thin ribbons which run lengthwise along the two
strands of the crossing.

## Main results

* `Published3.Links.Tangles.exists_crossStrips`
-/

open Set Function Filter
open scoped Manifold ContDiff Topology

noncomputable section

namespace Published3.Links.Tangles

open Canon.Skein Skein.MarkedBridge Skein.KRel
open Skein (overRibbon underRibbon IsCrossStrip IsArcCrossStrip overStrip underStrip)

variable {F : Type*} [TopologicalSpace F] [ChartedSpace (EuclideanHalfSpace 2) F]
  [IsManifold (𝓡∂ 2) ∞ F]

/-- The curves of a stated tangle, as framed curves with ends over the boundary. -/
theorem isMarkedCurves_of_isTangleBand {n m : ℕ} {loop : Fin n → ℝ → FramedPoint F}
    {arc : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc) :
    IsMarkedCurves ((𝓡∂ 2).boundary F) loop arc :=
  ⟨h.loops, h.smooth, h.injective, h.disjoint, h.loop_interior, h.arc_interior, h.end_boundary,
    h.end_boundary, h.transverse, h.independent, h.vertical⟩

/-- Framed curves with the arcs of a stated tangle form a framed tangle. -/
theorem isFramedTangle_of_image_eq {n m : ℕ} {loop loop' : Fin n → ℝ → FramedPoint F}
    {arc arc' : Fin m → ℝ → FramedPoint F} (h : IsTangleBand loop arc)
    (h' : IsMarkedCurves ((𝓡∂ 2).boundary F) loop' arc')
    (he : ∀ j, arc' j '' Icc 0 1 = arc j '' Icc 0 1) :
    IsFramedTangle ((𝓡∂ 2).boundary F) loop' arc' := by
  have hI : ∀ b, endTime b ∈ Icc (0 : ℝ) 1 := fun b => by cases b <;> simp [endTime]
  have hend : ∀ p : Fin m × Bool, ∃ b, arc' p.1 (endTime p.2) = arc p.1 (endTime b) := by
    intro p
    obtain ⟨t, ht, e⟩ := (he p.1).subset ⟨_, hI p.2, rfl⟩
    rcases ht.1.eq_or_lt with h0 | h0
    · exact ⟨false, by rw [← e, ← h0]; rfl⟩
    rcases ht.2.eq_or_lt with h1 | h1
    · exact ⟨true, by rw [← e, h1]; rfl⟩
    · have := h.arc_interior p.1 t ⟨h0, h1⟩
      rw [e] at this
      exact absurd (h'.end_boundary p.1 p.2)
        (((𝓡∂ 2).isInteriorPoint_iff_not_isBoundaryPoint _).1 this)
  refine ⟨h'.loops, h'.smooth, h'.injective, h'.disjoint, h'.loop_interior, h'.arc_interior,
    h'.end_boundary, h'.end_mem, h'.transverse, h'.independent, h'.vertical,
    fun p q hpq hh => ?_⟩
  obtain ⟨b, hb⟩ := hend p
  obtain ⟨b', hb'⟩ := hend q
  have key := (isFramedTangle_of_isTangleBand h).end_height (p.1, b) (q.1, b')
    (by simpa only [← hb, ← hb'] using hpq) (by simpa only [← hb, ← hb'] using hh)
  obtain ⟨h1, h2⟩ := Prod.ext_iff.1 key
  have h1' : p.1 = q.1 := h1
  have h2' : b = b' := h2
  have e : (arc' p.1 (endTime p.2)).proj = (arc' q.1 (endTime q.2)).proj := by
    rw [hb, hb', h1', h2']
  have := (h'.injective _ _ _ (hI p.2) _ (hI q.2) e).2
  refine Prod.ext h1' ?_
  rcases p with ⟨i, _ | _⟩ <;> rcases q with ⟨j, _ | _⟩ <;> simp_all [endTime]

/-- The points of the crossing in the cube are the points of the two strands of the standard
crossing. -/
theorem cubeMap_mem_crossingModel_iff {k : ℝ} (hk : 1 / 8 ≤ k) {p : EuclideanSpace ℝ (Fin 3)} :
    cubeMap k p ∈ crossingModel ↔ ∃ i X, p = crossStrip i (X, 0) := by
  have hk0 : k ≠ 0 := by linarith
  have inj := (bijective_cubeMap hk).injective
  constructor
  · rintro (⟨h1, h2⟩ | ⟨h1, h2⟩)
    · refine ⟨0, cubeMap k p 0 / k, inj ?_⟩
      rw [crossStrip_zero, cubeMap_over, mul_div_cancel₀ _ hk0]
      ext i
      fin_cases i
      exacts [rfl, h1, h2]
    · refine ⟨1, cubeMap k p 1 / k, inj ?_⟩
      rw [crossStrip_one, cubeMap_under, mul_div_cancel₀ _ hk0]
      ext i
      fin_cases i
      exacts [h1, rfl, h2]
  · rintro ⟨i, X, rfl⟩
    fin_cases i
    · show cubeMap k (overStrip (X, 0)) ∈ _
      rw [cubeMap_over]
      exact .inl ⟨rfl, rfl⟩
    · show cubeMap k (underStrip (X, 0)) ∈ _
      rw [cubeMap_under]
      exact .inr ⟨rfl, rfl⟩

variable {w : F → ℝ} {E : TangentBundle (𝓡∂ 2) F → F} {ψ : EuclideanSpace ℝ (Fin 2) → F}
  {c ρ : ℝ} {K : Set (FramedPoint F)} {e : Set ((F × ℝ) × ℤˣ)}
  {M : Set (EuclideanSpace ℝ (Fin 3))} {α : Canon.Skein.StatedTangle F}

/-- A framed point of a tangle over the cube of a column is one of its model. -/
theorem eq_of_proj_eq_column (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c ρ K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e M ∅ α) {z : FramedPoint F}
    (hz : z ∈ α.support) {q : EuclideanSpace ℝ (Fin 3)} (hq : q ∈ modelBox)
    (h : z.proj = column (ψ ∘ planePoint) c ρ q) :
    q ∈ M ∧ z = ⟨column (ψ ∘ planePoint) c ρ q, ((0 : EuclideanSpace ℝ (Fin 2)), ρ)⟩ := by
  rcases hα.1.subset hz with hzK | ⟨q', hq', rfl⟩
  · exact absurd ⟨_, ⟨z, hzK, rfl⟩, q, hq, h.symm⟩ (not_disjoint_iff.2 · hK.2.2.2)
  · obtain rfl := column_injective hψ hK.1.ne' h
    exact ⟨hq'.1, rfl⟩

/-- **The strips of a crossing in a column.**  Thin ribbons along a tangle with a crossing in a
column run lengthwise along the two strands, for every chart in which these are standard. -/
theorem exists_crossStrips [T2Space F] (hE : IsFlowOut w E) (hψ : IsPlaneChartMap ψ)
    (hK : IsColumn (ψ ∘ planePoint) modelBox c ρ K)
    (hα : AgreesInColumn (ψ ∘ planePoint) modelBox c ρ K e crossingModel ∅ α)
    (hw : ∀ p ∈ α.support, w p.proj.1 = 1) :
    ∀ᶠ r in 𝓝[>] (0 : ℝ), ∃ (c' : Fin α.numLoops → ℝ × ℝ → F × ℝ)
      (a' : Fin α.numArcs → ℝ × ℝ → F × ℝ),
      Skein.IsTangleParam (𝓡∂ 2) ((𝓡∂ 2).boundary F) c' a' ∧
      Skein.bandSystemSet c' a' = ribbon E r α.support ∧
      ∀ Θ : EuclideanSpace ℝ (Fin 3) → EuclideanSpace ℝ (Fin 3),
        (∀ X, ∀ s ∈ Icc (-1 : ℝ) 1, Θ (overRibbon (X, s)) =
          !₂[1 / 4 * X, 0, bend ((1 / 4 * X) ^ 2)] + (r * s) • vertical) →
        (∀ Y, ∀ s ∈ Icc (-1 : ℝ) 1,
          Θ (underRibbon (Y, s)) = !₂[0, 1 / 4 * Y, 0] + (r * s) • vertical) →
        (IsCrossStrip c' (column (ψ ∘ planePoint) c ρ ∘ Θ) overRibbon ∨
          IsArcCrossStrip a' (column (ψ ∘ planePoint) c ρ ∘ Θ) overRibbon) ∧
        (IsCrossStrip c' (column (ψ ∘ planePoint) c ρ ∘ Θ) underRibbon ∨
          IsArcCrossStrip a' (column (ψ ∘ planePoint) c ρ ∘ Θ) underRibbon) := by
  have hk : (1 : ℝ) / 8 ≤ 1 / 4 := by norm_num
  obtain ⟨hχ, hχb⟩ := isOpenEmbedding_columnChart (c := c) hψ hK.1.ne'
  have hχs := contMDiff_columnChart hψ c ρ
  have hc := isPositiveEmbedding_cubeMap hk
  set χ := column (ψ ∘ planePoint) c ρ
  have hbij : ∀ p, Bijective (mfderiv (𝓡 3) thickeningModel (χ ∘ cubeMap (1 / 4)) p) := fun p => by
    rw [mfderiv_comp p (hχs.mdifferentiableAt (by simp)) (hc.2.1.mdifferentiableAt (by simp))]
    exact (hχb _).comp (hc.bijective_mfderiv p)
  have hsupp : ∀ {k : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ}, t ∈ coreDom k →
      Sum.elim α.loop α.arc k t ∈ α.support := by
    rintro (i | j) t ht
    exacts [.inl (mem_iUnion.2 ⟨i, t, rfl⟩), .inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩)]
  have hproj : ∀ k t, curvePoint α.loop α.arc k t = (Sum.elim α.loop α.arc k t).proj := by
    rintro (i | j) t <;> rfl
  obtain ⟨loop, arc, hT, -, hrl, hra, ι, τ, v, hwin⟩ := exists_straight_curves
    (φ := χ ∘ cubeMap (1 / 4))
    (T := ⟨α.numLoops, α.numArcs, α.loop, α.arc, isMarkedCurves_of_isTangleBand α.isTangleBand⟩)
    (hχ.comp hc.1) (hχs.comp hc.2.1) hbij (fun p => isInteriorPoint_planeChart hψ _)
    (fun k t ht p hp h => (cubeMap_mem_crossingModel_iff hk).1 (eq_of_proj_eq_column hψ hK hα
      (hsupp ht) (abs_cubeMap_quarter_lt hp) ((hproj k t).symm.trans h)).1)
    (fun i => by
      have hm : cubeMap (1 / 4) (crossStrip i (0, 0)) ∈ crossingModel ∩ modelBox :=
        ⟨(cubeMap_mem_crossingModel_iff hk).2 ⟨i, 0, rfl⟩,
          abs_cubeMap_quarter_lt (abs_crossStrip_lt (by norm_num) (by simp) (by simp))⟩
      rcases hα.1.symm.subset (.inr ⟨_, hm, rfl⟩) with h | h <;> obtain ⟨j, hj⟩ := mem_iUnion.1 h
      · obtain ⟨t, ht⟩ := hj
        exact ⟨.inl j, t, mem_univ _, congrArg Bundle.TotalSpace.proj ht⟩
      · obtain ⟨t, ht, e⟩ := hj
        exact ⟨.inr j, t, ht, congrArg Bundle.TotalSpace.proj e⟩)
  have hsupp' : (⋃ i, range (loop i)) ∪ ⋃ j, arc j '' Icc 0 1 = α.support :=
    congrArg₂ (· ∪ ·) (iUnion_congr hrl) (iUnion_congr hra)
  have hmem : ∀ {k : Fin α.numLoops ⊕ Fin α.numArcs} {t : ℝ}, t ∈ coreDom k →
      Sum.elim loop arc k t ∈ α.support := by
    rintro (i | j) t ht
    · exact hsupp'.subset (.inl (mem_iUnion.2 ⟨i, t, rfl⟩))
    · exact hsupp'.subset (.inr (mem_iUnion.2 ⟨j, t, ht, rfl⟩))
  filter_upwards [hE.eventually_isTangleParam
    (isFramedTangle_of_image_eq α.isTangleBand hT hra)
    (fun i t => hw _ (hmem (k := .inl i) (mem_univ t)))
    fun j t ht => hw _ (hmem (k := .inr j) ht)] with r hP
  refine ⟨_, _, hP, (bandSystemSet_strip_eq_ribbon E r loop arc).trans (by rw [hsupp']),
    fun Θ h0 h1 => ?_⟩
  have hstrip : ∀ k t s, Sum.elim (fun i => strip E r (loop i)) (fun j => strip E r (arc j)) k
      (t, s) = follow E (scale (r * s) (Sum.elim loop arc k t)) := by
    rintro (i | j) t s <;> rfl
  have key : ∀ i, ∀ X ∈ Icc (-3 : ℝ) 3, ∀ s ∈ Icc (-1 : ℝ) 1,
      τ i + v i * X ∈ coreDom (n := α.numLoops) (m := α.numArcs) (ι i) ∧
        Sum.elim (fun i => strip E r (loop i)) (fun j => strip E r (arc j)) (ι i)
          (τ i + v i * X, 1 * s) =
          χ (cubeMap (1 / 4) (crossStrip i (X, 0)) + (r * s) • vertical) := by
    intro i X hX s hs
    have hX' : |X| ≤ 39 / 10 := (abs_le.2 hX).trans (by norm_num)
    have ht := interior_subset (hwin.mem i X hX')
    have hq : cubeMap (1 / 4) (crossStrip i (X, 0)) ∈ modelBox := abs_cubeMap_quarter_lt
      (abs_crossStrip_lt (by norm_num) (hX'.trans_lt (by norm_num)) (by simp))
    have hcp : (Sum.elim loop arc (ι i) (τ i + v i * X)).proj =
        χ (cubeMap (1 / 4) (crossStrip i (X, 0))) := by
      refine Eq.trans ?_ (hwin.core_eq i X hX')
      cases ι i <;> rfl
    refine ⟨ht, ?_⟩
    rw [hstrip, (eq_of_proj_eq_column hψ hK hα (hmem ht) hq hcp).2, hE.follow_vertical, one_mul]
    refine Prod.ext (congrArg ψ ?_) ?_
    · ext i
      fin_cases i <;> simp [planePoint, vertical]
    · simp [χ, column, vertical]
      ring
  constructor
  · refine Skein.RibbonSurgery.isCrossStrip_or_of_strip (k := ι 0) (s₀ := τ 0) (hwin.v_ne 0)
      abs_one fun X hX s hs => ⟨(key 0 X hX s hs).1, (key 0 X hX s hs).2.trans (congrArg χ ?_)⟩
    rw [h0 X s hs, crossStrip_zero, cubeMap_over]
  · refine Skein.RibbonSurgery.isCrossStrip_or_of_strip (k := ι 1) (s₀ := τ 1) (hwin.v_ne 1)
      abs_one fun X hX s hs => ⟨(key 1 X hX s hs).1, (key 1 X hX s hs).2.trans (congrArg χ ?_)⟩
    rw [h1 X s hs, crossStrip_one, cubeMap_under]

end Published3.Links.Tangles
