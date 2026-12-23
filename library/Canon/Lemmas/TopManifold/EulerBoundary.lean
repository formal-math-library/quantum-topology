/-
The Euler characteristic of an odd-dimensional manifold is half that of its boundary.
-/
import Canon.Lemmas.Bordism.CollaredGluingEuler
import Canon.Lemmas.Duality.Oriented.EulerOdd
import Canon.Lemmas.Manifold.CompactHomologyFinite
import Canon.Lemmas.TopManifold.BoundaryCollar
import Canon.Lemmas.TopManifold.DoubleOrientationExists
import Canon.Lemmas.TopManifold.OrientationChains
import Canon.TopManifold.Orientation

/-!
# The Euler characteristic of the boundary

The double of a compact oriented manifold `X` with boundary of odd dimension is closed and
oriented, so its Euler characteristic vanishes; gluing along the collared boundary gives
`2χ(X) = χ(∂X)`.

## Main results

* `TopManifold.exists_isOpenEmbedding_collar`: an open collar of the boundary on the half line.
* `TopManifold.eulerCharacteristic_boundary_eq_two_mul`: `χ(∂X) = 2χ(X)` in odd dimension.
-/

open Set Topology unitInterval Manifold AlgebraicTopology

noncomputable section

namespace TopManifold

variable {X : Type} [TopologicalSpace X] {d : ℕ}

private theorem halfLineCoord_div_mem (t : EuclideanHalfSpace 1) :
    halfLineCoord t / (1 + halfLineCoord t) ∈ Ico (0 : ℝ) 1 := by
  have h : 0 ≤ halfLineCoord t := t.2
  refine ⟨div_nonneg h (by linarith), ?_⟩
  rw [div_lt_one (by linarith)]
  linarith

/-- The half line is the half-open unit interval. -/
private def halfLineIco : EuclideanHalfSpace 1 ≃ₜ {s : I | (s : ℝ) < 1} where
  toFun t := ⟨⟨halfLineCoord t / (1 + halfLineCoord t),
    (halfLineCoord_div_mem t).1, (halfLineCoord_div_mem t).2.le⟩, (halfLineCoord_div_mem t).2⟩
  invFun s := halfLineMk ((s.1 : ℝ) / (1 - (s.1 : ℝ)))
  left_inv t := by
    have h : 0 ≤ halfLineCoord t := t.2
    have h1 : halfLineCoord t / (1 + halfLineCoord t) / (1 - halfLineCoord t / (1 + halfLineCoord t))
        = halfLineCoord t := by field_simp; ring
    show halfLineMk _ = t
    rw [h1, halfLineMk_coord]
  right_inv s := by
    have h0 : (0 : ℝ) ≤ s.1 := s.1.2.1
    have h1 : (s.1 : ℝ) < 1 := s.2
    have h2 : (0 : ℝ) < 1 - s.1 := by linarith
    refine Subtype.ext (Subtype.ext ?_)
    show halfLineCoord (halfLineMk _) / (1 + halfLineCoord (halfLineMk _)) = (s.1 : ℝ)
    rw [halfLineCoord_mk_of_nonneg (div_nonneg h0 h2.le)]
    field_simp
    ring
  continuous_toFun := by
    refine Continuous.subtype_mk (Continuous.subtype_mk ?_ _) _
    exact continuous_halfLineCoord.div₀ (continuous_const.add continuous_halfLineCoord)
      fun t => by
        have h : 0 ≤ halfLineCoord t := t.2
        positivity
  continuous_invFun := by
    refine continuous_halfLineMk.comp ?_
    refine (continuous_subtype_val.comp continuous_subtype_val).div₀
      (continuous_const.sub (continuous_subtype_val.comp continuous_subtype_val)) fun s => ?_
    have h1 : (s.1 : ℝ) < 1 := s.2
    show (1 : ℝ) - s.1 ≠ 0
    linarith

/-- The boundary of a compact manifold has an open collar on the half line. -/
theorem exists_isOpenEmbedding_collar [CompactSpace X] [NeZero d]
    (hX : IsTopologicalManifold d X) :
    ∃ c : EuclideanHalfSpace 1 × boundary d X → X, IsOpenEmbedding c ∧
      ∀ y, c (halfLineMk 0, y) = y := by
  obtain ⟨k, hk, hk0, -, hopen⟩ := exists_boundaryCollar hX
  let φ : EuclideanHalfSpace 1 × boundary d X → boundary d X × I :=
    fun p => (p.2, (halfLineIco p.1).1)
  have hφ : IsEmbedding φ :=
    ((IsEmbedding.id.prodMap (IsEmbedding.subtypeVal.comp halfLineIco.isEmbedding)).comp
      (Homeomorph.prodComm _ _).isEmbedding)
  have hrange : range (k ∘ φ) = k '' {p | (p.2 : ℝ) < 1} := by
    rw [range_comp]
    congr 1
    ext p
    exact ⟨fun ⟨q, hq⟩ => hq ▸ (halfLineIco q.1).2, fun hp =>
      ⟨(halfLineIco.symm ⟨p.2, hp⟩, p.1), by simp [φ]⟩⟩
  refine ⟨k ∘ φ, ⟨hk.isEmbedding.comp hφ, hrange ▸ hopen⟩, fun y => ?_⟩
  refine (congrArg k (Prod.ext rfl ?_ : φ (halfLineMk 0, y) = (y, 0))).trans (hk0 y)
  refine Subtype.ext ?_
  show halfLineCoord (halfLineMk 0) / (1 + halfLineCoord (halfLineMk 0)) = (0 : ℝ)
  simp

/-- An orientation gives an `ℤ`-orientation of the complement of the boundary. -/
theorem Orientation.nonempty_rOrientation [NeZero d] (o : Orientation d X) :
    Nonempty (ROrientation ℤ d ↥(boundary d X)ᶜ) := by
  have hI : manifoldInterior d X = (boundary d X)ᶜ :=
    ext fun x => ⟨fun h => h, fun h {_} => h⟩
  obtain ⟨μ₀, -⟩ := ROrientation.exists_of_isLocallyConsistent (fun x => (o.toFun x).val)
    (fun x => (o.toFun x).span_eq_top) fun x => by
      obtain ⟨Φ, hx, het, r, hr, μB, -, hμB⟩ := o.locally_consistent x
      exact ⟨Φ.symm '' Metric.ball (Φ x) r,
        Φ.isOpen_image_symm_of_subset_target Metric.isOpen_ball (het ▸ subset_univ _),
        ⟨Φ x, Metric.mem_ball_self hr, Φ.left_inv hx⟩, μB, hμB⟩
  obtain ⟨k, rfl⟩ : ∃ k, d = k + 1 := ⟨d - 1, (Nat.succ_pred (NeZero.ne d)).symm⟩
  exact ROrientation.nonempty_of_homeomorph (Homeomorph.setCongr hI) μ₀

/-- **The Euler characteristic of the boundary of an odd-dimensional compact oriented manifold
is twice that of the manifold.** -/
theorem eulerCharacteristic_boundary_eq_two_mul [CompactSpace X] (hd : Odd (d + 1))
    (hX : IsTopologicalManifold (d + 1) X)
    (μ : ROrientation ℤ (d + 1) ↥(boundary (d + 1) X)ᶜ) :
    eulerCharacteristic ↥(boundary (d + 1) X) = 2 * eulerCharacteristic X := by
  have : T2Space X := hX.t2Space
  have hB : IsClosed (boundary (d + 1) X) :=
    isClosed_boundary_of_forall_exists_chart fun x => hX.exists_halfSpace_chart x
  have : CompactSpace (boundary (d + 1) X) := isCompact_iff_compactSpace.1 hB.isCompact
  set q := Quotient.mk (GluedCopies.setoid (boundary (d + 1) X))
  obtain ⟨h₁, h₂, hc, hj⟩ := GluedCopies.isGlued_quotient hB
  obtain ⟨ν, -⟩ := ROrientation.exists_of_glued hX.exists_halfSpace_chart h₁ h₂ hc hj
    (h₁.continuous.comp continuous_subtype_val) (h₁.injective.comp Subtype.val_injective)
    (h₂.continuous.comp continuous_subtype_val) (h₂.injective.comp Subtype.val_injective) μ
  obtain ⟨hNc, hN2, -, -⟩ := isClosedManifold_of_glued hX h₁ h₂ hc hj
  have hN := exists_chart_of_glued hX.exists_halfSpace_chart h₁ h₂ hc hj
  obtain ⟨O, hO, -⟩ := exists_isOrientation_of_isLocallyConsistent hN
    (fun x => (ν.toFun x).span_eq_top) ν.isLocallyConsistent
  choose e he using hN
  let : ChartedSpace (EuclideanSpace ℝ (Fin (d + 1))) (Quotient (GluedCopies.setoid _)) :=
    { atlas := range e, chartAt := e, mem_chart_source := he, chart_mem_atlas := mem_range_self }
  choose eX heX using hX.exists_halfSpace_chart
  let : ChartedSpace (EuclideanHalfSpace (d + 1)) X :=
    { atlas := range eX, chartAt := eX, mem_chart_source := heX, chart_mem_atlas := mem_range_self }
  choose eB heB using fun x : boundary (d + 1) X => exists_chart_boundary x
  let : ChartedSpace (EuclideanSpace ℝ (Fin d)) (boundary (d + 1) X) :=
    { atlas := range eB, chartAt := eB, mem_chart_source := heB, chart_mem_atlas := mem_range_self }
  obtain ⟨n₀, f₀⟩ := exists_isHomologyFinite_of_compactSpace
    𝓘(ℝ, EuclideanSpace ℝ (Fin (d + 1))) (Quotient (GluedCopies.setoid (boundary (d + 1) X)))
  obtain ⟨n₁, f₁⟩ := exists_isHomologyFinite_of_compactSpace (𝓡∂ (d + 1)) X
  obtain ⟨n₃, f₃⟩ := exists_isHomologyFinite_of_compactSpace
    𝓘(ℝ, EuclideanSpace ℝ (Fin d)) (boundary (d + 1) X)
  have h0 := Oriented.eulerCharacteristic_eq_zero_of_odd hO hd f₀
  obtain ⟨c, hco, hc0⟩ := exists_isOpenEmbedding_collar hX
  have hglue := eulerCharacteristic_add_of_collars hco hco h₁.continuous h₂.continuous
    h₁.injective h₂.injective hc (fun a b => (hj a b).trans ⟨fun ⟨hab, ha⟩ =>
      ⟨⟨a, ha⟩, (hc0 ⟨a, ha⟩).symm, hab ▸ (hc0 ⟨a, ha⟩).symm⟩,
      fun ⟨y, ha, hb⟩ => ⟨ha.trans hb.symm, by rw [ha, hc0]; exact y.2⟩⟩) f₁ f₁ f₃
  rw [h0, zero_add] at hglue
  rw [hglue, two_mul]

end TopManifold
