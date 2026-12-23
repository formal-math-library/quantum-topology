import Canon.Other.Proofs.Lemmas.Manifold.EdgeCollar.EdgeChart

/-!
# Points and vectors in the coordinates along an edge

In a chart along an edge the edge is the axis and each open half lies in the sector of the side
of its sign. The coordinates have injective differentials, so immersed curves stay immersed.

## Main results

* `Canon.IdealTriangulation.EdgeChart.exists_side_of_ne_zero`
* `Canon.IdealTriangulation.EdgeChart.derivWithin_coord_ne_zero`
-/

noncomputable section

open Set Filter Function Topology
open scoped Manifold ContDiff

namespace Canon.IdealTriangulation.EdgeChart

variable {S : MarkedSurface} {T : IdealTriangulation S} {e : Fin T.numEdges} (E : T.EdgeChart e)

/-- The coordinates along the edge of a point of the chart. -/
def coord : S.punctured → ℝ × ℝ := invFunOn E.toFun (univ ×ˢ E.heights)

/-- The coordinates undo the parametrisation. -/
lemma coord_toFun {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) : E.coord (E.toFun z) = z :=
  E.injOn.leftInvOn_invFunOn hz

/-- The height zero is in the range of heights. -/
lemma zero_mem_heights : (0 : ℝ) ∈ E.heights := by
  rcases E.heights_eq with ⟨h, -⟩ | ⟨h, -⟩ <;> simp [h]

/-- A point of the axis is in the domain. -/
lemma axis_mem (s : ℝ) : ((s, 0) : ℝ × ℝ) ∈ univ ×ˢ E.heights := ⟨trivial, E.zero_mem_heights⟩

/-- The range of heights is closed. -/
lemma isClosed_heights : IsClosed E.heights := by
  rcases E.heights_eq with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
  exacts [isClosed_univ, isClosed_Ici]

/-- The points near a point of the chart are the images of the nearby coordinates. -/
lemma eventually_nhds_iff {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) {P : S.punctured → Prop} :
    (∀ᶠ y in 𝓝 (E.toFun z), P y) ↔ ∀ᶠ w in 𝓝[univ ×ˢ E.heights] z, P (E.toFun w) := by
  refine ⟨fun h => (E.contMDiffOn.continuousOn z hz).tendsto.eventually h, fun h => ?_⟩
  obtain ⟨A, hA, hzA, hAP⟩ := mem_nhdsWithin.1 h
  refine mem_of_superset ((E.isOpen_image A hA).mem_nhds ⟨z, ⟨hzA, hz⟩, rfl⟩) ?_
  rintro _ ⟨w, hw, rfl⟩
  exact hAP hw

/-- The axis runs in the edge. -/
lemma toFun_axis_mem_inner (s : ℝ) : (E.toFun (s, 0) : S.carrier) ∈ (T.edge e).inner :=
  E.range_line.subset ⟨s, rfl⟩

/-- Every point of the edge is on the axis. -/
lemma exists_axis {x : S.punctured} (hx : (x : S.carrier) ∈ (T.edge e).inner) :
    ∃ s, E.toFun (s, 0) = x := by
  obtain ⟨s, hs⟩ := E.range_line.superset hx
  exact ⟨s, Subtype.ext hs⟩

/-- A point on the half of a side lies in the sector along it. -/
lemma toFun_mem_sector {p : Fin T.numFaces × Fin 3} (hp : T.side p.1 p.2 = e) {z : ℝ × ℝ}
    (hz : 0 < E.sign p * z.2) :
    (E.toFun z : S.carrier) ∈ T.face p.1 '' stdTriangleSector p.2 := by
  have hsq : E.sign p * E.sign p = 1 := by rcases E.sign_eq p with h | h <;> simp [h]
  have h := (E.halfBand p hp).upper (E.sign p • z) (by simpa using hz)
  rwa [E.halfBand_eq p hp (E.sign p • z) (by simpa using hz.le), smul_smul, hsq, one_smul] at h

/-- A point of the domain off the axis lies in the sector of the side of its sign. -/
lemma exists_side_of_ne_zero {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) (h0 : z.2 ≠ 0) :
    ∃ p : Fin T.numFaces × Fin 3, T.side p.1 p.2 = e ∧ 0 < E.sign p * z.2 ∧
      (E.toFun z : S.carrier) ∈ T.face p.1 '' stdTriangleSector p.2 := by
  obtain ⟨c, hc, hcz⟩ : ∃ c : ℝ, (c = 1 ∨ c = -1) ∧ 0 < c * z.2 := by
    rcases lt_or_gt_of_ne h0 with h | h
    exacts [⟨-1, .inr rfl, by linarith⟩, ⟨1, .inl rfl, by linarith⟩]
  obtain ⟨p, hp, hpc⟩ := E.exists_side c hc fun y hy => by
    rcases E.heights_eq with ⟨h, -⟩ | ⟨h, -⟩ <;> rw [h]
    · exact mem_univ y
    · have hz2 : (0 : ℝ) ≤ z.2 := by simpa [h] using hz.2
      have hcpos : 0 < c := pos_of_mul_pos_left hcz hz2
      exact nonneg_of_mul_nonneg_right hy hcpos
  subst hpc
  exact ⟨p, hp, hcz, E.toFun_mem_sector hp hcz⟩

/-- A point of the domain is on the edge exactly on the axis. -/
lemma toFun_mem_inner_iff {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) :
    (E.toFun z : S.carrier) ∈ (T.edge e).inner ↔ z.2 = 0 := by
  refine ⟨fun h => by_contra fun h0 => ?_, fun h => ?_⟩
  · obtain ⟨p, -, -, w, hw, he⟩ := E.exists_side_of_ne_zero hz h0
    exact disjoint_left.1 (T.edge_face_disjoint _ _) h ⟨w, hw.1, he⟩
  · rw [show z = (z.1, 0) from Prod.ext rfl h]
    exact E.toFun_axis_mem_inner _

/-- The chart lies in the star of its edge. -/
lemma toFun_mem_edgeStar {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) :
    (E.toFun z : S.carrier) ∈ T.edgeStar e := by
  rcases eq_or_ne z.2 0 with h | h
  · exact .inl ((E.toFun_mem_inner_iff hz).2 h)
  · obtain ⟨p, hp, -, hpm⟩ := E.exists_side_of_ne_zero hz h
    exact .inr (mem_biUnion (x := p) hp hpm)

/-- A point of the domain in the sector of a side has the sign of that side. -/
lemma side_of_mem_sector {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) {q : Fin T.numFaces × Fin 3}
    (h : (E.toFun z : S.carrier) ∈ T.face q.1 '' stdTriangleSector q.2) :
    T.side q.1 q.2 = e ∧ 0 < E.sign q * z.2 := by
  obtain ⟨p, hp, hps, hpm⟩ := E.exists_side_of_ne_zero hz fun h0 => by
    obtain ⟨w, hw, he⟩ := h
    exact disjoint_left.1 (T.edge_face_disjoint _ _) ((E.toFun_mem_inner_iff hz).2 h0)
      ⟨w, hw.1, he⟩
  obtain rfl := T.eq_of_mem_image_sector hpm h
  exact ⟨hp, hps⟩

/-- The coordinates have injective differentials. -/
lemma injective_mfderiv_coord {z : ℝ × ℝ} (hz : z ∈ univ ×ˢ E.heights) :
    Injective (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) E.coord (E.toFun z)) := by
  have hD : HasMFDerivWithinAt 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) E.toFun (univ ×ˢ E.heights)
      (E.coord (E.toFun z)) (mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) E.toFun (univ ×ˢ E.heights) z) := by
    rw [E.coord_toFun hz]
    exact ((E.contMDiffOn z hz).mdifferentiableWithinAt (by simp)).hasMFDerivWithinAt
  have hc := ((E.contMDiffAt_coord z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  have hev : ∀ᶠ y in 𝓝 (E.toFun z), E.coord y ∈ univ ×ˢ E.heights ∧ E.toFun (E.coord y) = y :=
    (E.eventually_nhds_iff hz).2 <| eventually_nhdsWithin_of_forall fun w hw =>
      ⟨(E.coord_toFun hw).symm ▸ hw, congrArg E.toFun (E.coord_toFun hw)⟩
  set D := mfderivWithin 𝓘(ℝ, ℝ × ℝ) (𝓡∂ 2) E.toFun (univ ×ˢ E.heights) z
  have h1 := hasMFDerivWithinAt_univ.1 <| (hD.comp (E.toFun z)
    (hc.hasMFDerivWithinAt (s := E.coord ⁻¹' (univ ×ˢ E.heights)))
    (subset_refl _)).mono_of_mem_nhdsWithin (t := univ)
      (by rw [nhdsWithin_univ]; exact hev.mono fun y hy => hy.1)
  have h2 := hasMFDerivAt_unique h1 ((hasMFDerivAt_id (E.toFun z)).congr_of_eventuallyEq
    (hev.mono fun y hy => hy.2))
  intro v w h
  have := congrArg D h
  exact (DFunLike.congr_fun h2 v).symm.trans (this.trans (DFunLike.congr_fun h2 w))

/-- An immersed curve, read in the coordinates, is immersed. -/
lemma derivWithin_coord_ne_zero {γ : ℝ → S.punctured} {D : Set ℝ} {t : ℝ} {z : ℝ × ℝ}
    (hz : z ∈ univ ×ˢ E.heights) (ht : γ t = E.toFun z) (hD : UniqueDiffWithinAt ℝ D t)
    (hγ : MDifferentiableWithinAt 𝓘(ℝ) (𝓡∂ 2) γ D t)
    (hv : mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ D t (1 : ℝ) ≠ 0) :
    derivWithin (E.coord ∘ γ) D t ≠ 0 := by
  have hc : HasMFDerivAt (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) E.coord (γ t)
      (mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) E.coord (E.toFun z)) := by
    rw [ht]
    exact ((E.contMDiffAt_coord z hz).mdifferentiableAt (by simp)).hasMFDerivAt
  obtain ⟨L, hL, hLv⟩ : ∃ L : ℝ →L[ℝ] ℝ × ℝ, HasFDerivWithinAt (E.coord ∘ γ) L D t ∧
      L 1 = mfderiv (𝓡∂ 2) 𝓘(ℝ, ℝ × ℝ) E.coord (E.toFun z)
        (mfderivWithin 𝓘(ℝ) (𝓡∂ 2) γ D t (1 : ℝ)) :=
    ⟨_, hasMFDerivWithinAt_iff_hasFDerivWithinAt.1
      (hc.comp_hasMFDerivWithinAt t hγ.hasMFDerivWithinAt), rfl⟩
  rw [hL.hasDerivWithinAt.derivWithin hD, hLv]
  intro h0
  exact hv (E.injective_mfderiv_coord hz (h0.trans (map_zero _).symm))

end Canon.IdealTriangulation.EdgeChart

end
