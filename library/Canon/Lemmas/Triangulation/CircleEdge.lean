/-
The edges of a triangulation of the circle.
-/
import Canon.Lemmas.EulerStructure.UnitCircle
import Canon.Lemmas.Manifold.FlatTorusWithin
import Canon.Lemmas.Triangulation.EdgePoint

/-!
# The edges of a triangulated circle

Let `T` be a triangulation of the circle `ℝ / ℤ`.

* `UnitAddCircle.card_le_two_of_mem_faces`: `T` has vertices and edges only.
* `UnitAddCircle.exists_edge_lift`: along an edge, the homeomorphism of `T` lifts to a continuous
  strictly monotone function from the unit interval to the line.
* `UnitAddCircle.hasDerivWithinAt_edge_lift`: the derivative of such a lift is the derivative of
  the homeomorphism in the direction of the edge.
-/

open Set Topology Metric
open scoped Manifold

namespace UnitAddCircle

open AbstractSimplicialComplex

attribute [local instance] UnitAddCircle.chartedSpace UnitAddCircle.isManifold

/-- Of three real numbers, one lies between the other two. -/
theorem mem_uIcc_or_mem_uIcc_or_mem_uIcc (x y z : ℝ) :
    x ∈ uIcc y z ∨ y ∈ uIcc x z ∨ z ∈ uIcc x y := by
  simp only [mem_uIcc]
  rcases le_total x y with h1 | h1 <;> rcases le_total y z with h2 | h2 <;>
    rcases le_total x z with h3 | h3 <;> tauto

/-- In a triangulation of the circle, let `a` and `c` be vertices of one simplex and `b` a third
vertex, and let `w` be a point of the realisation whose `b`-th coordinate is neither `0` nor `1`,
sent to the class of `θ`.  In the chart of the circle away from that class the vertex `b` does not
lie between the vertices `a` and `c`: otherwise the edge from `a` to `c` would pass through the
image of `b`. -/
theorem vertex_lift_notMem_uIcc (T : TriangulationB UnitAddCircle)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) {a b c : Fin T.numVertices}
    (ha : a ∈ s) (hc : c ∈ s) (hab : a ≠ b) (hcb : c ≠ b) {w : T.complex.stdRealization}
    (hw0 : (w : Fin T.numVertices → ℝ) b ≠ 0) (hw1 : (w : Fin T.numVertices → ℝ) b ≠ 1) {θ : ℝ}
    (hθ : T.toHomeomorph w = ((θ : ℝ) : UnitAddCircle)) :
    (AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ).symm (T.toHomeomorph (T.complex.vertex b)) ∉
      uIcc ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ).symm
          (T.toHomeomorph (T.complex.vertex a)))
        ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ).symm
          (T.toHomeomorph (T.complex.vertex c))) := by
  classical
  set e := AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ with he
  have hmem : ∀ τ : Icc (0 : ℝ) 1, edgePoint a c τ ∈ T.complex.stdRealization := fun τ =>
    closedFace_subset_realization T.complex hs
      (convex_closedFace s (single_mem_closedFace ha) (single_mem_closedFace hc)
        (sub_nonneg.mpr τ.2.2) τ.2.1 (sub_add_cancel _ _))
  let φ : Icc (0 : ℝ) 1 → T.complex.stdRealization := fun τ => ⟨edgePoint a c τ, hmem τ⟩
  have hφ : Continuous φ := by
    refine Continuous.subtype_mk ?_ _
    unfold edgePoint
    fun_prop
  have htarget : ∀ y : T.complex.stdRealization,
      (y : Fin T.numVertices → ℝ) b ≠ (w : Fin T.numVertices → ℝ) b →
        T.toHomeomorph y ∈ e.symm.source := by
    intro y hy h
    rw [mem_singleton_iff, ← hθ] at h
    exact hy (congrArg (fun z : T.complex.stdRealization => (z : Fin T.numVertices → ℝ) b)
      (T.toHomeomorph.injective h))
  have hφb : ∀ τ, (φ τ : Fin T.numVertices → ℝ) b = 0 := by
    intro τ
    simp [φ, edgePoint, hab.symm, hcb.symm]
  have hvb : (T.complex.vertex b : Fin T.numVertices → ℝ) b = 1 := by
    rw [coe_vertex]
    simp
  have hcont : Continuous fun τ : Icc (0 : ℝ) 1 => e.symm (T.toHomeomorph (φ τ)) :=
    e.symm.continuousOn.comp_continuous (T.toHomeomorph.continuous.comp hφ)
      fun τ => htarget _ (by rw [hφb]; exact hw0.symm)
  have hconn : PreconnectedSpace (Icc (0 : ℝ) 1) := Subtype.preconnectedSpace isPreconnected_Icc
  have h0 : e.symm (T.toHomeomorph (T.complex.vertex a)) ∈
      range fun τ : Icc (0 : ℝ) 1 => e.symm (T.toHomeomorph (φ τ)) := by
    refine ⟨⟨0, by simp⟩, congrArg (fun y => e.symm (T.toHomeomorph y)) (Subtype.ext ?_)⟩
    simp [φ, edgePoint, coe_vertex]
  have h1 : e.symm (T.toHomeomorph (T.complex.vertex c)) ∈
      range fun τ : Icc (0 : ℝ) 1 => e.symm (T.toHomeomorph (φ τ)) := by
    refine ⟨⟨1, by simp⟩, congrArg (fun y => e.symm (T.toHomeomorph y)) (Subtype.ext ?_)⟩
    simp [φ, edgePoint, coe_vertex]
  intro hmid
  obtain ⟨τ, hτ⟩ := (isPreconnected_range hcont).ordConnected.uIcc_subset h0 h1 hmid
  have h2 : φ τ = T.complex.vertex b :=
    T.toHomeomorph.injective (e.symm.injOn (htarget _ (by rw [hφb]; exact hw0.symm))
      (htarget _ (by rw [hvb]; exact hw1.symm)) hτ)
  have h3 := hφb τ
  rw [h2, hvb] at h3
  exact one_ne_zero h3

/-- A triangulation of the circle has no simplex with more than two vertices. -/
theorem card_le_two_of_mem_faces (T : TriangulationB UnitAddCircle)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.faces) : s.card ≤ 2 := by
  classical
  by_contra hcard
  obtain ⟨a, b, c, ha, hb, hc, hab, hac, hbc⟩ := Finset.two_lt_card_iff.mp (not_le.mp hcard)
  have hm : ((1 / 2 : ℝ) • Pi.single b (1 : ℝ) + (1 / 2 : ℝ) • Pi.single c (1 : ℝ) :
      Fin T.numVertices → ℝ) ∈ closedFace s :=
    convex_closedFace s (single_mem_closedFace hb) (single_mem_closedFace hc) (by norm_num)
      (by norm_num) (by norm_num)
  have hw : ((1 / 3 : ℝ) • Pi.single a (1 : ℝ) + (2 / 3 : ℝ) •
      ((1 / 2 : ℝ) • Pi.single b (1 : ℝ) + (1 / 2 : ℝ) • Pi.single c (1 : ℝ)) :
      Fin T.numVertices → ℝ) ∈ T.complex.stdRealization :=
    closedFace_subset_realization T.complex hs
      (convex_closedFace s (single_mem_closedFace ha) hm (by norm_num) (by norm_num)
        (by norm_num))
  set w : T.complex.stdRealization := ⟨_, hw⟩ with hw_def
  obtain ⟨θ, hθ⟩ := QuotientAddGroup.mk_surjective (T.toHomeomorph w)
  have hθ' : T.toHomeomorph w = ((θ : ℝ) : UnitAddCircle) := hθ.symm
  have hwa : (w : Fin T.numVertices → ℝ) a = 1 / 3 := by
    simp [hw_def, hab, hac]
  have hwb : (w : Fin T.numVertices → ℝ) b = 1 / 3 := by
    norm_num [hw_def, hab.symm, hbc]
  have hwc : (w : Fin T.numVertices → ℝ) c = 1 / 3 := by
    norm_num [hw_def, hac.symm, hbc.symm]
  rcases mem_uIcc_or_mem_uIcc_or_mem_uIcc
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ).symm (T.toHomeomorph (T.complex.vertex a)))
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ).symm (T.toHomeomorph (T.complex.vertex b)))
    ((AddCircle.openPartialHomeomorphCoe (1 : ℝ) θ).symm (T.toHomeomorph (T.complex.vertex c)))
    with h | h | h
  · exact vertex_lift_notMem_uIcc T hs hb hc hab.symm hac.symm
      (by rw [hwa]; norm_num) (by rw [hwa]; norm_num) hθ' h
  · exact vertex_lift_notMem_uIcc T hs ha hc hab hbc.symm
      (by rw [hwb]; norm_num) (by rw [hwb]; norm_num) hθ' h
  · exact vertex_lift_notMem_uIcc T hs ha hb hac hbc
      (by rw [hwc]; norm_num) (by rw [hwc]; norm_num) hθ' h

/-- An edge of a triangulation of the circle lifts to the line: the lift is continuous and
strictly monotone, and its end points differ by less than `1`. -/
theorem exists_edge_lift (T : TriangulationB UnitAddCircle) {a b : Fin T.numVertices}
    (hab : a ≠ b) (hs : ({a, b} : Finset (Fin T.numVertices)) ∈ T.faces) :
    ∃ f : ℝ → ℝ, ContinuousOn f (Icc 0 1) ∧
      (∀ τ ∈ Icc (0 : ℝ) 1, ∃ y : T.complex.stdRealization,
        (y : Fin T.numVertices → ℝ) = edgePoint a b τ ∧
          T.toHomeomorph y = ((f τ : ℝ) : UnitAddCircle)) ∧
      (StrictMonoOn f (Icc 0 1) ∨ StrictAntiOn f (Icc 0 1)) ∧ |f 1 - f 0| < 1 := by
  have hmem : ∀ τ : unitInterval, edgePoint a b (τ : ℝ) ∈ T.complex.stdRealization := fun τ =>
    Set.mem_iUnion₂.2 ⟨{a, b}, hs, edgePoint_mem_closedFace a b τ.2⟩
  have hcont : Continuous fun τ : unitInterval => edgePoint a b (τ : ℝ) := by
    unfold edgePoint
    fun_prop
  let c : C(unitInterval, UnitAddCircle) :=
    ⟨fun τ => T.toHomeomorph ⟨edgePoint a b τ, hmem τ⟩,
      T.toHomeomorph.continuous.comp (hcont.subtype_mk hmem)⟩
  obtain ⟨e, he⟩ := QuotientAddGroup.mk_surjective (c 0)
  have cov : IsCoveringMap ((↑) : ℝ → UnitAddCircle) := AddCircle.isCoveringMap_coe (1 : ℝ)
  have hF : ∀ τ : unitInterval, ((cov.liftPath c e he.symm τ : ℝ) : UnitAddCircle) = c τ :=
    fun τ => congrFun (cov.liftPath_lifts c e he.symm) τ
  have hval : ∀ τ (hτ : τ ∈ Icc (0 : ℝ) 1),
      ((Set.IccExtend zero_le_one (cov.liftPath c e he.symm) τ : ℝ) : UnitAddCircle) =
        T.toHomeomorph ⟨edgePoint a b τ, hmem ⟨τ, hτ⟩⟩ := fun τ hτ => by
    rw [Set.IccExtend_of_mem _ _ hτ]
    exact hF ⟨τ, hτ⟩
  have hinj : ∀ τ ∈ Icc (0 : ℝ) 1, ∀ τ' ∈ Icc (0 : ℝ) 1,
      ((Set.IccExtend zero_le_one (cov.liftPath c e he.symm) τ : ℝ) : UnitAddCircle) =
        ((Set.IccExtend zero_le_one (cov.liftPath c e he.symm) τ' : ℝ) : UnitAddCircle) →
      τ = τ' := fun τ hτ τ' hτ' h => by
    rw [hval τ hτ, hval τ' hτ'] at h
    have h' := congrArg (fun y : T.complex.stdRealization => (y : Fin T.numVertices → ℝ) b)
      (T.toHomeomorph.injective h)
    simpa [edgePoint_apply_right hab] using h'
  have hfc : ContinuousOn (Set.IccExtend zero_le_one (cov.liftPath c e he.symm)) (Icc 0 1) :=
    ((cov.liftPath c e he.symm).continuous.Icc_extend').continuousOn
  refine ⟨Set.IccExtend zero_le_one (cov.liftPath c e he.symm), hfc, fun τ hτ =>
    ⟨⟨edgePoint a b τ, hmem ⟨τ, hτ⟩⟩, rfl, (hval τ hτ).symm⟩,
    hfc.strictMonoOn_of_injOn_Icc' zero_le_one fun τ hτ τ' hτ' h =>
      hinj τ hτ τ' hτ' (congrArg _ h), ?_⟩
  by_contra hlt
  rcases le_abs.1 (not_lt.1 hlt) with h1 | h1
  · obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc zero_le_one hfc
      (show Set.IccExtend zero_le_one (cov.liftPath c e he.symm) 0 + 1 ∈ Icc _ _ from
        ⟨by linarith, by linarith⟩)
    have h0 := hinj τ hτ 0 (left_mem_Icc.2 zero_le_one)
      (by rw [hfτ]; exact AddCircle.coe_add_period (1 : ℝ) _)
    subst h0
    linarith
  · obtain ⟨τ, hτ, hfτ⟩ := intermediate_value_Icc' zero_le_one hfc
      (show Set.IccExtend zero_le_one (cov.liftPath c e he.symm) 0 - 1 ∈ Icc _ _ from
        ⟨by linarith, by linarith⟩)
    have h0 := hinj τ hτ 0 (left_mem_Icc.2 zero_le_one)
      (by
        rw [hfτ, ← AddCircle.coe_add_period (1 : ℝ)
          (Set.IccExtend zero_le_one (cov.liftPath c e he.symm) 0 - 1), sub_add_cancel])
    subst h0
    linarith

/-- A lift to the line of a map to the circle along an edge of the standard simplex has the
derivative of the map in the direction of the edge. -/
theorem hasDerivWithinAt_edge_lift {n : ℕ} {a b : Fin n} {g : (Fin n → ℝ) → UnitAddCircle}
    {f : ℝ → ℝ} (hf : ContinuousOn f (Icc 0 1))
    (hfg : ∀ τ ∈ Icc (0 : ℝ) 1, g (edgePoint a b τ) = ((f τ : ℝ) : UnitAddCircle))
    {r : ℝ} (hr : r ∈ Icc (0 : ℝ) 1)
    {L : TangentSpace 𝓘(ℝ, Fin n → ℝ) (edgePoint a b r) →L[ℝ]
      TangentSpace (𝓡 1) (g (edgePoint a b r))}
    (hL : HasMFDerivWithinAt 𝓘(ℝ, Fin n → ℝ) (𝓡 1) g (closedFace {a, b}) (edgePoint a b r) L) :
    HasDerivWithinAt f
      ((show EuclideanSpace ℝ (Fin 1) from L (Pi.single b 1 - Pi.single a 1)) 0) (Icc 0 1) r := by
  have hL' := (toFlatTorus.hasMFDerivWithinAt_pullback_iff (𝓡 1) 𝓘(ℝ, Fin n → ℝ)).1 hL
  let G : (Fin n → ℝ) → Manifold.FlatTorus 1 := toFlatTorus ∘ g
  let L' : (Fin n → ℝ) →L[ℝ] EuclideanSpace ℝ (Fin 1) := L
  have h1 : HasFDerivWithinAt (fun w => extChartAt (𝓡 1) (G (edgePoint a b r)) (G w)) L'
      (closedFace {a, b}) (edgePoint a b r) := by
    have h := hL'.2
    simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, modelWithCornersSelf_coe,
      range_id, inter_univ, PartialEquiv.refl_symm, PartialEquiv.refl_coe, preimage_id,
      Function.comp_id, id] at h
    exact h
  have h2 : HasDerivWithinAt
      (fun τ => extChartAt (𝓡 1) (G (edgePoint a b r)) (G (edgePoint a b τ)))
      (L' (Pi.single b 1 - Pi.single a 1)) (Icc 0 1) r :=
    h1.comp_hasDerivWithinAt r (hasDerivAt_edgePoint a b r).hasDerivWithinAt
      fun τ hτ => edgePoint_mem_closedFace a b hτ
  let F : ℝ → EuclideanSpace ℝ (Fin 1) := fun τ => WithLp.toLp 2 fun _ => f τ
  have hGF : ∀ τ ∈ Icc (0 : ℝ) 1, G (edgePoint a b τ) = Manifold.FlatTorus.proj (F τ) := by
    intro τ hτ
    show toFlatTorus (g (edgePoint a b τ)) = _
    rw [hfg τ hτ, toFlatTorus_coe]
    rfl
  have hFc : ContinuousWithinAt F (Icc 0 1) r :=
    ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun _ => continuous_id)).continuousAt.comp_continuousWithinAt (hf r hr)
  have hsrc : Manifold.FlatTorus.proj (F r) ∈
      (extChartAt (𝓡 1) (G (edgePoint a b r))).source := by
    rw [← hGF r hr]
    exact mem_extChartAt_source (G (edgePoint a b r))
  have hev : ∀ᶠ τ in 𝓝[Icc 0 1] r,
      F τ + (extChartAt (𝓡 1) (G (edgePoint a b r)) (Manifold.FlatTorus.proj (F r)) - F r) =
        extChartAt (𝓡 1) (G (edgePoint a b r)) (G (edgePoint a b τ)) := by
    have h3 := hFc.eventually (Manifold.FlatTorus.eventually_extChartAt_proj _ hsrc)
    filter_upwards [h3, eventually_mem_nhdsWithin] with τ hτ hτI
    rw [hGF τ hτI]
    exact hτ.symm
  have h4 : HasDerivWithinAt (fun τ => F τ +
      (extChartAt (𝓡 1) (G (edgePoint a b r)) (Manifold.FlatTorus.proj (F r)) - F r))
      (L' (Pi.single b 1 - Pi.single a 1)) (Icc 0 1) r :=
    h2.congr_of_eventuallyEq hev (by rw [hGF r hr]; abel)
  have h5 : HasDerivWithinAt F (L' (Pi.single b 1 - Pi.single a 1)) (Icc 0 1) r := by
    have h := h4.sub_const
      (extChartAt (𝓡 1) (G (edgePoint a b r)) (Manifold.FlatTorus.proj (F r)) - F r)
    simpa using h
  exact (EuclideanSpace.proj (0 : Fin 1)).hasFDerivAt.comp_hasDerivWithinAt r h5

end UnitAddCircle
