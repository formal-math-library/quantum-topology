/-
The positive direction along the boundary of an oriented surface.
-/
import Canon.AlgebraicTopology.TQFT.OpenClosed.StringDirection
import Canon.Lemmas.OpenClosedTFT.HalfDiscEdge

/-!
# Curves that run with the boundary

Facts about curves that run with the boundary of an oriented surface
(`OpenClosedBorderedSurface.Piece.RunsWithBoundary`).

## Main statements

* `OpenClosedTFT.exists_pos_smul_of_runsWithBoundary`: two curves that run with the boundary
  through one point have velocities that are positive multiples of each other.
* `OpenClosedTFT.runsWithBoundary_chart`: the edge of an orientation-preserving half-disc chart,
  traversed by decreasing second coordinate, runs with the boundary.
* `OpenClosedTFT.not_hasBoundaryOrientation_reverse`: a segment does not have the boundary
  orientation together with its reverse.
-/

open Set Module Filter
open scoped Manifold ContDiff Topology

universe u

noncomputable section

namespace OpenClosedTFT

open OpenClosedBorderedSurface Skein Skein.HalfPlaneBoundary

variable {W : Type u} [TopologicalSpace W] [ChartedSpace (EuclideanHalfSpace 2) W]
  [IsManifold (𝓡∂ 2) ∞ W] {o : Manifold.Orientation (𝓡∂ 2) W}

/-- A curve that runs with the boundary passes through a boundary point with a velocity whose
first coordinate, in the chart at the point, is zero, and whose second coordinate is not. -/
theorem apply_zero_of_runsWithBoundary {γ : ℝ → W} {t : ℝ}
    (h : Piece.RunsWithBoundary o γ t) :
    (𝓡∂ 2).IsBoundaryPoint (γ t) ∧
      @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) 0 = 0 :=
  ⟨h.2.choose_spec.2.1.1, Manifold.mfderiv_apply_zero_eq_zero h.1
    (BoundarylessManifold.isInteriorPoint (I := 𝓘(ℝ, ℝ))) h.2.choose_spec.2.1.1 1⟩

/-- Two bases of the plane with one orientation, whose first vectors have negative and whose
second vectors have zero first coordinate: the second vectors differ by a positive factor. -/
theorem exists_pos_smul_of_orientation_eq
    (c c' : Basis (Fin 2) ℝ (EuclideanSpace ℝ (Fin 2))) (h : c.orientation = c'.orientation)
    (hν : c 0 0 < 0) (hν' : c' 0 0 < 0) (hv : c 1 0 = 0) (hv' : c' 1 0 = 0) :
    ∃ r : ℝ, 0 < r ∧ c' 1 = r • c 1 := by
  have hdet := (Basis.orientation_eq_iff_det_pos c c').1 h
  rw [Basis.det_apply, Matrix.det_fin_two] at hdet
  simp only [Basis.toMatrix_apply] at hdet
  have e : ∀ x : EuclideanSpace ℝ (Fin 2), x = c.repr x 0 • c 0 + c.repr x 1 • c 1 := fun x => by
    conv_lhs => rw [← c.sum_repr x, Fin.sum_univ_two]
  have ha : c.repr (c' 1) 0 = 0 := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) (e (c' 1))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, hv', mul_zero, add_zero] at h0
    exact (mul_eq_zero.1 h0.symm).resolve_right hν.ne
  have hb : 0 < c.repr (c' 0) 0 := by
    have h0 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) (e (c' 0))
    simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, hv, mul_zero, add_zero] at h0
    nlinarith
  refine ⟨c.repr (c' 1) 1, ?_, ?_⟩
  · rw [ha] at hdet
    nlinarith
  · conv_lhs => rw [e (c' 1), ha, zero_smul, zero_add]

/-- Two curves that run with the boundary through the same point have velocities there that
differ by a positive factor. -/
theorem exists_pos_smul_of_runsWithBoundary {γ δ : ℝ → W} {t s : ℝ}
    (hγ : Piece.RunsWithBoundary o γ t) (hδ : Piece.RunsWithBoundary o δ s) (hp : δ s = γ t) :
    ∃ r : ℝ, 0 < r ∧ @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) δ s (1 : ℝ)) =
      r • @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ)) := by
  obtain ⟨hbd, hv⟩ := apply_zero_of_runsWithBoundary hγ
  obtain ⟨hbd', hv'⟩ := apply_zero_of_runsWithBoundary hδ
  obtain ⟨-, b, hb, hout, hb1⟩ := hγ
  obtain ⟨-, b', hb', hout', hb1'⟩ := hδ
  let n := finrank ℝ (EuclideanSpace ℝ (Fin 2))
  let c : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin 2)) := b
  let c' : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin 2)) := b'
  have ho : c.orientation = c'.orientation := by
    have hp' : ∀ p q : W, p = q →
        (id (o.toFun p) : _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 2)) (Fin n)) =
          id (o.toFun q) := fun p q e => e ▸ rfl
    exact hb.trans ((hp' _ _ hp.symm).trans hb'.symm)
  let σ : Fin n ≃ Fin 2 := finCongr finrank_euclideanSpace_fin
  have hor : (c.reindex σ).orientation = (c'.reindex σ).orientation := by
    rw [Basis.orientation_reindex, Basis.orientation_reindex, ho]
  have e0 : ∀ d : Basis (Fin n) ℝ (EuclideanSpace ℝ (Fin 2)), ∀ k : Fin 2,
      d.reindex σ k = d (Fin.cast finrank_euclideanSpace_fin.symm k) := fun d k => by
    rw [Basis.reindex_apply]
    rfl
  obtain ⟨r, hr, he⟩ := exists_pos_smul_of_orientation_eq (c.reindex σ) (c'.reindex σ) hor
    (by rw [e0]; exact ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hout).2)
    (by rw [e0]; exact ((Manifold.isOutwardPointing_iff_apply_zero_neg _ _).1 hout').2)
    (by rw [e0]; exact (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hb1).trans hv)
    (by rw [e0]; exact (congrArg (fun x : EuclideanSpace ℝ (Fin 2) => x 0) hb1').trans hv')
  refine ⟨r, hr, ?_⟩
  rw [e0, e0] at he
  exact hb1'.symm.trans (he.trans (congrArg (r • ·) hb1))

omit [IsManifold (𝓡∂ 2) ∞ W] in
/-- In the chart at a point `p` a curve that is differentiable at `t` has, at `t`, the velocity
given by its differential, when it passes through `p` then. -/
theorem hasDerivAt_extChartAt {γ : ℝ → W} {t : ℝ}
    (h : MDifferentiableAt 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t) :
    HasDerivAt (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s))
      (@id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t (1 : ℝ))) t := by
  have h' := h.hasMFDerivAt.2
  rw [writtenInExtChartAt, extChartAt_model_space_eq_id] at h'
  simp only [PartialEquiv.refl_coe, PartialEquiv.refl_symm, Function.comp_id, id_eq,
    modelWithCornersSelf_coe, range_id] at h'
  let g : ℝ →L[ℝ] EuclideanSpace ℝ (Fin 2) := mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t
  have h'' : HasFDerivWithinAt (fun s => extChartAt (𝓡∂ 2) (γ t) (γ s)) g univ t := h'
  exact hasDerivWithinAt_univ.1 h''.hasDerivWithinAt

/-- The edge `u ↦ ψ (0, u)` of an orientation-preserving half-disc chart `ψ`, traversed with
decreasing `u`, runs with the boundary. -/
theorem runsWithBoundary_chart {ψ : EuclideanHalfSpace 2 → W} (hψ : IsOrientedHalfDisc o ψ)
    (c : ℝ) {k : ℝ} (hk : k < 0) (t : ℝ) :
    Piece.RunsWithBoundary o (fun s => ψ (bpt (c + k * s))) t := by
  obtain ⟨h, b, hb, hb'⟩ := exists_basis_halfDiscEdge hψ c hk.ne t
  rw [if_pos hk] at hb
  exact ⟨h, b, hb, hb'⟩

/-- At a boundary point of the chart at `p` the first coordinate is zero. -/
theorem extChartAt_apply_zero {p q : W} (hq : q ∈ (chartAt (EuclideanHalfSpace 2) p).source)
    (hb : (𝓡∂ 2).IsBoundaryPoint q) : extChartAt (𝓡∂ 2) p q 0 = 0 := by
  have hni : ¬ (𝓡∂ 2).IsInteriorPoint q := ((𝓡∂ 2).isBoundaryPoint_iff_not_isInteriorPoint q).1 hb
  rw [(𝓡∂ 2).isInteriorPoint_iff_of_mem_atlas (n := ∞) (by simp)
    (chart_mem_atlas (EuclideanHalfSpace 2) p) hq] at hni
  have h0 : ¬ 0 < extChartAt (𝓡∂ 2) p q 0 := fun h0 => hni
    ((chartAt (EuclideanHalfSpace 2) p).mem_interior_extend_target
      ((chartAt (EuclideanHalfSpace 2) p).map_source hq)
      (by rw [interior_range_modelWithCornersEuclideanHalfSpace]; exact h0))
  refine le_antisymm (not_lt.1 h0) ?_
  exact (chartAt (EuclideanHalfSpace 2) p q).2

/-- A segment whose first end is traced to the second by a curve that runs with the boundary is
not traced from the second end to the first by another one. -/
theorem not_hasBoundaryOrientation_reverse {F : Set W} {P : Piece W} (hP : P.IsPieceOf F)
    (h : P.HasBoundaryOrientation o) : ¬ P.reverse.HasBoundaryOrientation o := by
  obtain ⟨I, ε | ⟨x, y⟩⟩ := P
  · intro h'
    change ε = true at h
    change (!ε) = true at h'
    rw [h] at h'
    exact Bool.false_ne_true h'
  intro h'
  obtain ⟨γ, hγI, hγ0, hγ1, hγ⟩ := h
  obtain ⟨δ, hδI, hδ0, hδ1, hδ⟩ := h'
  obtain ⟨-, e, he, hrange, he0, he1⟩ := hP
  have hcont : ∀ {f : ℝ → W}, (∀ t ∈ Icc (0 : ℝ) 1, Piece.RunsWithBoundary o f t) →
      ContinuousOn f (Icc 0 1) := fun hf t ht => (hf t ht).1.continuousAt.continuousWithinAt
  let E := he.toHomeomorph
  have hex : ∀ {f : ℝ → W}, f '' Icc 0 1 = I → ∀ t ∈ Icc (0 : ℝ) 1, f t ∈ range e := by
    intro f hf t ht
    rw [hrange, ← hf]
    exact mem_image_of_mem f ht
  let F' : (f : ℝ → W) → ℝ → ℝ := fun f t =>
    open Classical in if h : f t ∈ range e then (E.symm ⟨f t, h⟩ : unitInterval) else 0
  have hF : ∀ {f : ℝ → W}, f '' Icc 0 1 = I → (∀ t ∈ Icc (0 : ℝ) 1, f t ∈ range e) →
      ContinuousOn f (Icc 0 1) → ContinuousOn (F' f) (Icc 0 1) ∧ ∀ t ∈ Icc (0 : ℝ) 1,
        ∃ h : F' f t ∈ Icc (0 : ℝ) 1, e ⟨F' f t, h⟩ = f t := by
    intro f _ hm hc
    constructor
    · rw [continuousOn_iff_continuous_domRestrict]
      have : (Icc (0 : ℝ) 1).domRestrict (F' f) =
          fun t => ((E.symm ⟨f t.1, hm t.1 t.2⟩ : unitInterval) : ℝ) := funext fun t => by
        simp only [Set.domRestrict_apply, F', dif_pos (hm t.1 t.2)]
      rw [this]
      exact continuous_subtype_val.comp
        (E.symm.continuous.comp (hc.domRestrict.subtype_mk _))
    · intro t ht
      have e' : F' f t = ((E.symm ⟨f t, hm t ht⟩ : unitInterval) : ℝ) := by
        simp only [F', dif_pos (hm t ht)]
      refine ⟨e' ▸ (E.symm ⟨f t, hm t ht⟩).2, ?_⟩
      have : (⟨F' f t, e' ▸ (E.symm ⟨f t, hm t ht⟩).2⟩ : unitInterval) = E.symm ⟨f t, hm t ht⟩ :=
        Subtype.ext e'
      rw [this]
      exact congrArg Subtype.val (E.apply_symm_apply ⟨f t, hm t ht⟩)
  obtain ⟨hgc, hge⟩ := hF hγI (hex hγI) (hcont hγ)
  obtain ⟨hdc, hde⟩ := hF hδI (hex hδI) (hcont hδ)
  have h01 : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨le_rfl, zero_le_one⟩
  have h11 : (1 : ℝ) ∈ Icc (0 : ℝ) 1 := ⟨zero_le_one, le_rfl⟩
  have hval : ∀ {f : ℝ → W} {t : ℝ} (r : unitInterval),
      (∃ h : F' f t ∈ Icc (0 : ℝ) 1, e ⟨F' f t, h⟩ = f t) → f t = e r → F' f t = r := by
    rintro f t r ⟨h, hh⟩ hr
    exact congrArg Subtype.val (he.injective (hh.trans hr))
  have g0 : F' γ 0 = 0 := hval 0 (hge 0 h01) (hγ0.trans he0.symm)
  have g1 : F' γ 1 = 1 := hval 1 (hge 1 h11) (hγ1.trans he1.symm)
  have d0 : F' δ 0 = 1 := hval 1 (hde 0 h01) (hδ0.trans he1.symm)
  have d1 : F' δ 1 = 0 := hval 0 (hde 1 h11) (hδ1.trans he0.symm)
  -- the last time `γ` is at the middle of the segment and the first time `δ` is there
  let T := Icc (0 : ℝ) 1 ∩ F' γ ⁻¹' {1 / 2}
  let U := Icc (0 : ℝ) 1 ∩ F' δ ⁻¹' {1 / 2}
  have hTc : IsCompact T := isCompact_Icc.of_isClosed_subset
    (hgc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hUc : IsCompact U := isCompact_Icc.of_isClosed_subset
    (hdc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton) inter_subset_left
  have hTne : T.Nonempty := by
    obtain ⟨t, ht, e'⟩ := intermediate_value_Icc zero_le_one hgc
      (show (1 / 2 : ℝ) ∈ Icc (F' γ 0) (F' γ 1) by rw [g0, g1]; constructor <;> norm_num)
    exact ⟨t, ht, e'⟩
  have hUne : U.Nonempty := by
    obtain ⟨t, ht, e'⟩ := intermediate_value_Icc' zero_le_one hdc
      (show (1 / 2 : ℝ) ∈ Icc (F' δ 1) (F' δ 0) by rw [d0, d1]; constructor <;> norm_num)
    exact ⟨t, ht, e'⟩
  obtain ⟨t₀, ⟨ht₀, hgt₀⟩, htmax⟩ := hTc.exists_isGreatest hTne
  obtain ⟨s₀, ⟨hs₀, hds₀⟩, hsmin⟩ := hUc.exists_isLeast hUne
  simp only [mem_preimage, mem_singleton_iff] at hgt₀ hds₀
  have ht₁ : t₀ < 1 := ht₀.2.lt_of_ne fun h => by rw [h, g1] at hgt₀; norm_num at hgt₀
  have hs₁ : 0 < s₀ := hs₀.1.lt_of_ne fun h => by rw [← h, d0] at hds₀; norm_num at hds₀
  have hgt : ∀ t ∈ Ioc t₀ 1, 1 / 2 < F' γ t := by
    intro t ht
    by_contra hle
    obtain ⟨z, hz, e'⟩ := intermediate_value_Icc ht.2
      (hgc.mono (Icc_subset_Icc (ht₀.1.trans ht.1.le) le_rfl))
      (show (1 / 2 : ℝ) ∈ Icc (F' γ t) (F' γ 1) by
        rw [g1]; exact ⟨not_lt.1 hle, by norm_num⟩)
    have : z ≤ t₀ := htmax ⟨⟨(ht₀.1.trans ht.1.le).trans hz.1, hz.2⟩, e'⟩
    linarith [hz.1, ht.1]
  have hdt : ∀ s ∈ Ico 0 s₀, 1 / 2 < F' δ s := by
    intro s hs
    by_contra hle
    obtain ⟨z, hz, e'⟩ := intermediate_value_Icc' hs.1
      (hdc.mono (Icc_subset_Icc le_rfl (hs.2.le.trans hs₀.2)))
      (show (1 / 2 : ℝ) ∈ Icc (F' δ s) (F' δ 0) by
        rw [d0]; exact ⟨not_lt.1 hle, by norm_num⟩)
    have : s₀ ≤ z := hsmin ⟨⟨hz.1, hz.2.trans (hs.2.le.trans hs₀.2)⟩, e'⟩
    linarith [hz.2, hs.2]
  let m : unitInterval := ⟨1 / 2, by norm_num, by norm_num⟩
  let p := γ t₀
  have hp : e m = p := by
    obtain ⟨h, hh⟩ := hge t₀ ht₀
    exact (congrArg e (Subtype.ext hgt₀ : (⟨F' γ t₀, h⟩ : unitInterval) = m)).symm.trans hh
  have hq : δ s₀ = p := by
    obtain ⟨h, hh⟩ := hde s₀ hs₀
    rw [← hp]
    exact hh.symm.trans (congrArg e (Subtype.ext hds₀))
  -- the second coordinate in the chart at `p`, along the segment
  let S := (extChartAt (𝓡∂ 2) p).source
  let u : ℝ → ℝ := fun r => extChartAt (𝓡∂ 2) p (e (projIcc 0 1 zero_le_one r)) 1
  have hu0 : u (1 / 2) = extChartAt (𝓡∂ 2) p p 1 := by
    have hm : projIcc 0 1 zero_le_one (1 / 2 : ℝ) = m := projIcc_of_mem zero_le_one m.2
    simp only [u, hm, hp]
  have hnhds : ∀ᶠ r in 𝓝 (1 / 2 : ℝ), e (projIcc 0 1 zero_le_one r) ∈ S := by
    refine (he.continuous.comp continuous_projIcc).continuousAt.preimage_mem_nhds ?_
    rw [show (e ∘ projIcc 0 1 zero_le_one) (1 / 2) = p from
      (congrArg e (projIcc_of_mem zero_le_one m.2)).trans hp]
    exact extChartAt_source_mem_nhds p
  obtain ⟨η, hη, hηS⟩ := Metric.eventually_nhds_iff.1 hnhds
  let θ := min η (1 / 2) / 2
  have hθ : 0 < θ := by positivity
  let J := Icc (1 / 2 : ℝ) (1 / 2 + θ)
  have hθ' : θ ≤ 1 / 4 ∧ θ < η := by
    constructor <;> simp only [θ] <;> linarith [min_le_left η (1 / 2), min_le_right η (1 / 2)]
  have hJI : J ⊆ Icc (0 : ℝ) 1 := fun r hr => ⟨by linarith [hr.1], by linarith [hr.2, hθ'.1]⟩
  have hJS : ∀ r ∈ J, e (projIcc 0 1 zero_le_one r) ∈ S := fun r hr => hηS (by
    rw [Real.dist_eq, abs_of_nonneg (by linarith [hr.1])]
    linarith [hr.2, hθ'.2])
  have huc : ContinuousOn u J :=
    ((PiLp.continuous_apply 2 (fun _ : Fin 2 => ℝ) 1).comp_continuousOn
      ((continuousOn_extChartAt p).comp (he.continuous.comp continuous_projIcc).continuousOn hJS))
  have hbd : ∀ r : unitInterval, (𝓡∂ 2).IsBoundaryPoint (e r) := by
    intro r
    have : e r ∈ γ '' Icc 0 1 := by rw [hγI, ← hrange]; exact mem_range_self r
    obtain ⟨t, ht, e'⟩ := this
    rw [← e']
    exact (apply_zero_of_runsWithBoundary (hγ t ht)).1
  have huinj : InjOn u J := by
    intro r hr r' hr' h
    have hS : ∀ q ∈ J, e (projIcc 0 1 zero_le_one q) ∈
        (chartAt (EuclideanHalfSpace 2) p).source := fun q hq => by
      rw [← extChartAt_source (𝓡∂ 2)]; exact hJS q hq
    have hx : extChartAt (𝓡∂ 2) p (e (projIcc 0 1 zero_le_one r)) =
        extChartAt (𝓡∂ 2) p (e (projIcc 0 1 zero_le_one r')) := by
      ext i
      fin_cases i
      · exact (extChartAt_apply_zero (hS r hr) (hbd _)).trans
          (extChartAt_apply_zero (hS r' hr') (hbd _)).symm
      · exact h
    have := congrArg Subtype.val
      (he.injective ((extChartAt (𝓡∂ 2) p).injOn (hJS r hr) (hJS r' hr') hx))
    simpa [projIcc_of_mem zero_le_one (hJI hr), projIcc_of_mem zero_le_one (hJI hr')] using this
  -- velocities at the crossing times
  obtain ⟨k, hk, hvel⟩ := exists_pos_smul_of_runsWithBoundary (hγ t₀ ht₀) (hδ s₀ hs₀) hq
  set v := @id (EuclideanSpace ℝ (Fin 2)) (mfderiv 𝓘(ℝ, ℝ) (𝓡∂ 2) γ t₀ (1 : ℝ)) with hv
  have hv1 : v 1 ≠ 0 := by
    intro h1
    obtain ⟨-, b, -, -, hb1⟩ := hγ t₀ ht₀
    refine b.ne_zero (Fin.cast finrank_euclideanSpace_fin.symm 1) (hb1.trans ?_)
    show v = 0
    ext i
    fin_cases i
    · exact (apply_zero_of_runsWithBoundary (hγ t₀ ht₀)).2
    · exact h1
  have hproj : ∀ {f : ℝ → W} {a : ℝ} {w : EuclideanSpace ℝ (Fin 2)},
      HasDerivAt (fun s => extChartAt (𝓡∂ 2) p (f s)) w a →
      HasDerivAt (fun s => extChartAt (𝓡∂ 2) p (f s) 1) (w 1) a := fun h =>
    (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt.comp_hasDerivAt
      _ h
  have hG : HasDerivAt (fun s => extChartAt (𝓡∂ 2) p (γ s) 1) (v 1) t₀ :=
    hproj (hasDerivAt_extChartAt (hγ t₀ ht₀).1)
  have hD : HasDerivAt (fun s => extChartAt (𝓡∂ 2) p (δ s) 1) (k * v 1) s₀ := by
    have h := hasDerivAt_extChartAt (hδ s₀ hs₀).1
    have h' : HasDerivAt (fun s => extChartAt (𝓡∂ 2) (δ s₀) (δ s)) (k • v) s₀ :=
      h.congr_deriv hvel
    rw [hq] at h'
    simpa using hproj h'
  -- `u` cannot be on both sides of its value at the middle
  have key : ∀ r ∈ J, ∀ r' ∈ J, 1 / 2 < r → 1 / 2 < r' →
      0 ≤ (u r - u (1 / 2)) * (u r' - u (1 / 2)) := by
    intro r hr r' hr' h h'
    by_contra hneg
    have hmem : u (1 / 2) ∈ uIcc (u r) (u r') := by
      rcases mul_neg_iff.1 (not_le.1 hneg) with ⟨a, b⟩ | ⟨a, b⟩
      · exact mem_uIcc.2 (Or.inr ⟨by linarith, by linarith⟩)
      · exact mem_uIcc.2 (Or.inl ⟨by linarith, by linarith⟩)
    have hsub : uIcc r r' ⊆ J := uIcc_subset_Icc hr hr'
    obtain ⟨z, hz, hz'⟩ := intermediate_value_uIcc (huc.mono hsub) hmem
    have := huinj (hsub hz) ⟨le_rfl, by linarith⟩ hz'
    rcases mem_uIcc.1 hz with ⟨a, -⟩ | ⟨a, -⟩ <;> linarith
  -- just after `t₀` and just before `s₀`
  have hgs := hG.tendsto_slope.mono_left
    (nhdsWithin_mono t₀ (fun x (hx : t₀ < x) => ne_of_gt hx) : 𝓝[>] t₀ ≤ 𝓝[≠] t₀)
  have hds := hD.tendsto_slope.mono_left
    (nhdsWithin_mono s₀ (fun x (hx : x < s₀) => ne_of_lt hx) : 𝓝[<] s₀ ≤ 𝓝[≠] s₀)
  have hgtend : Tendsto (F' γ) (𝓝[>] t₀) (𝓝 (1 / 2)) := by
    have := (hgc t₀ ht₀).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ioc_mem_nhdsGT ht₁)
        (Ioc_subset_Icc_self.trans (Icc_subset_Icc ht₀.1 le_rfl))))
    rwa [hgt₀] at this
  have hdtend : Tendsto (F' δ) (𝓝[<] s₀) (𝓝 (1 / 2)) := by
    have := (hdc s₀ hs₀).mono_left
      (nhdsWithin_le_iff.2 (mem_of_superset (Ico_mem_nhdsLT hs₁)
        (Ico_subset_Icc_self.trans (Icc_subset_Icc le_rfl hs₀.2))))
    rwa [hds₀] at this
  have hnear : Ioo (1 / 2 - θ) (1 / 2 + θ) ∈ 𝓝 (1 / 2 : ℝ) :=
    Ioo_mem_nhds (by linarith) (by linarith)
  have hsq : 0 < v 1 * v 1 := mul_self_pos.2 hv1
  obtain ⟨t, ⟨htIoc, htJ⟩, hts⟩ := (((Eventually.and (Ioc_mem_nhdsGT ht₁)
    (hgtend.eventually hnear))).and
    ((hgs.mul_const (v 1)).eventually (lt_mem_nhds hsq))).exists
  obtain ⟨s, ⟨hsIco, hsJ⟩, hss⟩ := (((Eventually.and (Ico_mem_nhdsLT hs₁)
    (hdtend.eventually hnear))).and
    ((hds.mul_const (v 1)).eventually (lt_mem_nhds (show 0 < k * v 1 * v 1 by
      rw [mul_assoc]; positivity)))).exists
  have hut : ∀ {f : ℝ → W} {a : ℝ}, (∃ h : F' f a ∈ Icc (0 : ℝ) 1, e ⟨F' f a, h⟩ = f a) →
      u (F' f a) = extChartAt (𝓡∂ 2) p (f a) 1 := by
    rintro f a ⟨h, hh⟩
    simp only [u, projIcc_of_mem zero_le_one h, hh]
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht₀.1.trans htIoc.1.le, htIoc.2⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hsIco.1, hsIco.2.le.trans hs₀.2⟩
  have a1 := hgt t htIoc
  have b1 := hdt s hsIco
  have := key (F' γ t) ⟨a1.le, htJ.2.le⟩ (F' δ s) ⟨b1.le, hsJ.2.le⟩ a1 b1
  rw [hut (hge t htI), hut (hde s hsI), hu0] at this
  rw [slope_def_field] at hts hss
  rw [hq] at hss
  have c1 : 0 < (extChartAt (𝓡∂ 2) p (γ t) 1 - extChartAt (𝓡∂ 2) p p 1) * v 1 := by
    rw [div_mul_eq_mul_div] at hts
    exact (div_pos_iff_of_pos_right (sub_pos.2 htIoc.1)).1 hts
  have c2 : (extChartAt (𝓡∂ 2) p (δ s) 1 - extChartAt (𝓡∂ 2) p p 1) * v 1 < 0 := by
    rw [div_mul_eq_mul_div] at hss
    have hneg : s - s₀ < 0 := sub_neg.2 hsIco.2
    by_contra h
    linarith [div_nonpos_of_nonneg_of_nonpos (not_lt.1 h) hneg.le]
  nlinarith [mul_neg_of_pos_of_neg c1 c2]

end OpenClosedTFT
