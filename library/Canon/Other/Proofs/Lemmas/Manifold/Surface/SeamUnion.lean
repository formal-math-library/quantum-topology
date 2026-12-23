import Canon.Other.Proofs.Lemmas.Manifold.HalfLine
import Canon.Other.Proofs.Lemmas.Manifold.Surface.SeamChart
import Mathlib.Topology.Compactness.Lindelof

/-!
# Gluing surfaces along seams

Bicollars of the two parts of a set on either side of a seam that agree over the seam are one
bicollar. Two surfaces that meet in a one-dimensional submanifold of both boundaries form a
surface, in which the ends of the seam are boundary points and its other points interior.

## Main results

* `Canon.exists_bicollar_seamUnion`
* `Canon.isSurface_seamUnion`, `Canon.mem_manifoldBoundary_seamUnion_iff`
* `Canon.isProperlyEmbeddedSurface_seamUnion`
-/

noncomputable section

open Set Filter Topology

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-! ### Bicollars -/

/-- Bicollars on the two sides of a seam that agree over it, and reach it only over it, form a
bicollar of the whole. -/
theorem exists_bicollar_seamUnion {X₁ X₂ F : Set M} (h₁ : IsClosed X₁) (h₂ : IsClosed X₂)
    (hcov : X₁ ∪ X₂ = univ)
    {c₁ : (Subtype.val ⁻¹' F : Set X₁) × Ioo (-1 : ℝ) 1 → X₁} (hc₁ : IsOpenEmbedding c₁)
    (hc₁₀ : ∀ x, c₁ (x, ⟨0, by simp⟩) = x)
    {c₂ : (Subtype.val ⁻¹' F : Set X₂) × Ioo (-1 : ℝ) 1 → X₂} (hc₂ : IsOpenEmbedding c₂)
    (hc₂₀ : ∀ x, c₂ (x, ⟨0, by simp⟩) = x)
    (hagree : ∀ (x : (Subtype.val ⁻¹' F : Set X₁)) (y : (Subtype.val ⁻¹' F : Set X₂)) t,
      ((x : X₁) : M) = ((y : X₂) : M) → (c₁ (x, t) : M) = c₂ (y, t))
    (hseam₁ : ∀ (x : (Subtype.val ⁻¹' F : Set X₁)) t, (c₁ (x, t) : M) ∈ X₂ → ((x : X₁) : M) ∈ X₂)
    (hseam₂ : ∀ (x : (Subtype.val ⁻¹' F : Set X₂)) t,
      (c₂ (x, t) : M) ∈ X₁ → ((x : X₂) : M) ∈ X₁) :
    ∃ c : F × Ioo (-1 : ℝ) 1 → M, IsOpenEmbedding c ∧ (∀ x, c (x, ⟨0, by simp⟩) = x) ∧
      (∀ (x : (Subtype.val ⁻¹' F : Set X₁)) t, c (⟨((x : X₁) : M), x.2⟩, t) = c₁ (x, t)) ∧
      ∀ (x : (Subtype.val ⁻¹' F : Set X₂)) t, c (⟨((x : X₂) : M), x.2⟩, t) = c₂ (x, t) := by
  classical
  let c : F × Ioo (-1 : ℝ) 1 → M := fun q =>
    if h : (q.1 : M) ∈ X₁ then (c₁ (⟨⟨q.1, h⟩, q.1.2⟩, q.2) : M)
    else (c₂ (⟨⟨q.1, (eq_univ_iff_forall.1 hcov _).resolve_left h⟩, q.1.2⟩, q.2) : M)
  let ι₁ : (Subtype.val ⁻¹' F : Set X₁) × Ioo (-1 : ℝ) 1 → F × Ioo (-1 : ℝ) 1 :=
    fun q => (⟨((q.1 : X₁) : M), q.1.2⟩, q.2)
  let ι₂ : (Subtype.val ⁻¹' F : Set X₂) × Ioo (-1 : ℝ) 1 → F × Ioo (-1 : ℝ) 1 :=
    fun q => (⟨((q.1 : X₂) : M), q.1.2⟩, q.2)
  have e₁ : ∀ q, c (ι₁ q) = c₁ q := fun q => by simp [c, ι₁, (q.1 : X₁).2]
  have e₂ : ∀ q, c (ι₂ q) = c₂ q := fun q => by
    by_cases h : ((q.1 : X₂) : M) ∈ X₁
    · simp only [c, ι₂, dif_pos h]
      exact hagree _ _ _ rfl
    · simp [c, ι₂, dif_neg h]
  have hcases : ∀ q, (∃ p, ι₁ p = q) ∨ ∃ p, ι₂ p = q := fun q =>
    (eq_univ_iff_forall.1 hcov (q.1 : M)).imp (fun h => ⟨(⟨⟨q.1, h⟩, q.1.2⟩, q.2), rfl⟩)
      fun h => ⟨(⟨⟨q.1, h⟩, q.1.2⟩, q.2), rfl⟩
  have hval : Continuous fun q : F × Ioo (-1 : ℝ) 1 => (q.1 : M) := by fun_prop
  have hcont : Continuous c := by
    rw [← continuousOn_univ, show (univ : Set (F × Ioo (-1 : ℝ) 1)) =
      (fun q => (q.1 : M)) ⁻¹' X₁ ∪ (fun q => (q.1 : M)) ⁻¹' X₂ by
        rw [← preimage_union, hcov, preimage_univ]]
    refine ContinuousOn.union_of_isClosed ?_ ?_ (h₁.preimage hval) (h₂.preimage hval)
    · rw [continuousOn_iff_continuous_domRestrict]
      have h := continuous_subtype_val.comp (hc₁.continuous.comp
        (show Continuous fun q : (fun q : F × Ioo (-1 : ℝ) 1 => (q.1 : M)) ⁻¹' X₁ =>
          ((⟨⟨q.1.1, q.2⟩, q.1.1.2⟩, q.1.2) : (Subtype.val ⁻¹' F : Set X₁) × Ioo (-1 : ℝ) 1) from
          by fun_prop))
      exact h.congr fun q => (e₁ (⟨⟨q.1.1, q.2⟩, q.1.1.2⟩, q.1.2)).symm
    · rw [continuousOn_iff_continuous_domRestrict]
      have h := continuous_subtype_val.comp (hc₂.continuous.comp
        (show Continuous fun q : (fun q : F × Ioo (-1 : ℝ) 1 => (q.1 : M)) ⁻¹' X₂ =>
          ((⟨⟨q.1.1, q.2⟩, q.1.1.2⟩, q.1.2) : (Subtype.val ⁻¹' F : Set X₂) × Ioo (-1 : ℝ) 1) from
          by fun_prop))
      exact h.congr fun q => (e₂ (⟨⟨q.1.1, q.2⟩, q.1.1.2⟩, q.1.2)).symm
  have hinj : Function.Injective c := by
    intro q q' h
    rcases hcases q with ⟨p, rfl⟩ | ⟨p, rfl⟩ <;> rcases hcases q' with ⟨p', rfl⟩ | ⟨p', rfl⟩
    · rw [e₁, e₁] at h
      rw [hc₁.injective (Subtype.ext h)]
    · rw [e₁, e₂] at h
      have hy : ((p'.1 : X₂) : M) ∈ X₁ := hseam₂ _ p'.2 (h ▸ (c₁ p).2)
      rw [← hagree ⟨⟨_, hy⟩, p'.1.2⟩ p'.1 p'.2 rfl] at h
      rw [hc₁.injective (Subtype.ext h)]
    · rw [e₂, e₁] at h
      have hy : ((p.1 : X₂) : M) ∈ X₁ := hseam₂ _ p.2 (h ▸ (c₁ p').2)
      rw [← hagree ⟨⟨_, hy⟩, p.1.2⟩ p.1 p.2 rfl] at h
      rw [← hc₁.injective (Subtype.ext h)]
    · rw [e₂, e₂] at h
      rw [hc₂.injective (Subtype.ext h)]
  refine ⟨c, .of_continuous_injective_isOpenMap hcont hinj fun O hO => ?_, fun x => ?_,
    fun x t => e₁ (x, t), fun x t => e₂ (x, t)⟩
  · refine isOpen_of_isOpen_preimage_closed_cover h₁ h₂ hcov ?_ ?_
    · convert hc₁.isOpenMap _ (hO.preimage (show Continuous ι₁ by fun_prop)) using 1
      ext z
      refine ⟨fun ⟨q, hq, hz⟩ => ?_, fun ⟨p, hp, hz⟩ => ⟨ι₁ p, hp, (e₁ p).trans (by rw [hz])⟩⟩
      rcases hcases q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · exact ⟨p, hq, Subtype.ext ((e₁ p).symm.trans hz)⟩
      · rw [e₂] at hz
        have hy : ((p.1 : X₂) : M) ∈ X₁ := hseam₂ _ p.2 (hz ▸ z.2)
        exact ⟨(⟨⟨_, hy⟩, p.1.2⟩, p.2), hq, Subtype.ext ((hagree _ _ _ rfl).trans hz)⟩
    · convert hc₂.isOpenMap _ (hO.preimage (show Continuous ι₂ by fun_prop)) using 1
      ext z
      refine ⟨fun ⟨q, hq, hz⟩ => ?_, fun ⟨p, hp, hz⟩ => ⟨ι₂ p, hp, (e₂ p).trans (by rw [hz])⟩⟩
      rcases hcases q with ⟨p, rfl⟩ | ⟨p, rfl⟩
      · rw [e₁] at hz
        have hy : ((p.1 : X₁) : M) ∈ X₂ := hseam₁ _ p.2 (hz ▸ z.2)
        exact ⟨(⟨⟨_, hy⟩, p.1.2⟩, p.2), hq, Subtype.ext ((hagree _ _ _ rfl).symm.trans hz)⟩
      · exact ⟨p, hq, Subtype.ext ((e₂ p).symm.trans hz)⟩
  · rcases hcases (x, ⟨0, by simp⟩) with ⟨p, hp⟩ | ⟨p, hp⟩
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
      rw [← hp, e₁, show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl h2, hc₁₀]
      exact congrArg Subtype.val h1
    · obtain ⟨h1, h2⟩ := Prod.ext_iff.1 hp
      rw [← hp, e₂, show p = (p.1, ⟨0, by simp⟩) from Prod.ext rfl h2, hc₂₀]
      exact congrArg Subtype.val h1

/-- A closed two-sided surface is properly embedded. -/
theorem IsTwoSided.isProperlyEmbeddedSurface {F : Set M} (h : IsTwoSided F) (hc : IsClosed F)
    (hF : IsTopologicalManifoldWithBoundary 2 F) : IsProperlyEmbeddedSurface F :=
  ⟨hc, hF, h.isLocallyBicollared.image_manifoldBoundary_eq hF, h.isLocallyBicollared⟩

/-! ### The glued surface -/

/-- Off the other piece a piece is open in the union. -/
lemma exists_offSeamChart {F₁ F₂ F : Set M} (h₂ : IsClosed F₂) (hsub : F₁ ⊆ F)
    (hF : F ⊆ F₁ ∪ F₂) {x : M} (hx : x ∈ F₁) (hx' : x ∉ F₂) :
    ∃ e : OpenPartialHomeomorph F₁ F, (⟨x, hx⟩ : F₁) ∈ e.source ∧
      ∀ y ∈ e.source, (e y : M) = y := by
  let U : Set F₁ := {y | (y : M) ∉ F₂}
  have hU : IsOpen U := (h₂.preimage continuous_subtype_val).isOpen_compl
  have : Nonempty (⟨U, hU⟩ : TopologicalSpace.Opens F₁) := ⟨⟨⟨x, hx⟩, hx'⟩⟩
  let i : U → F := fun y => ⟨(y : F₁), hsub y.1.2⟩
  have hi : IsEmbedding i :=
    (IsEmbedding.inclusion hsub).comp (IsEmbedding.subtypeVal (p := (· ∈ U)))
  have hr : range i = {y : F | (y : M) ∉ F₂} := by
    ext y
    exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun h => ⟨⟨⟨y, (hF y.2).resolve_right h⟩, h⟩, rfl⟩⟩
  have hio : IsOpenEmbedding i :=
    ⟨hi, hr ▸ (h₂.preimage continuous_subtype_val).isOpen_compl⟩
  have : Nonempty U := ⟨⟨⟨x, hx⟩, hx'⟩⟩
  refine ⟨((⟨U, hU⟩ : TopologicalSpace.Opens F₁).openPartialHomeomorphSubtypeCoe
    inferInstance).symm.trans (hio.toOpenPartialHomeomorph i), ?_, fun y hy => ?_⟩
  · exact ⟨⟨⟨⟨x, hx⟩, hx'⟩, trivial, rfl⟩, trivial⟩
  · obtain ⟨⟨z, -, rfl⟩, -⟩ := hy
    have := ((⟨U, hU⟩ : TopologicalSpace.Opens F₁).openPartialHomeomorphSubtypeCoe
      inferInstance).left_inv (x := z) (mem_univ _)
    simp only [OpenPartialHomeomorph.coe_trans, Function.comp_apply,
      IsOpenEmbedding.toOpenPartialHomeomorph_apply]
    exact congrArg (fun w : U => ((w : F₁) : M)) this

variable [T2Space M] {F₁ F₂ : Set M}

/-- At a point of the seam the union of two surfaces has a chart; the point is on the boundary
exactly when it is an end of the seam. -/
theorem exists_chart_seam (h₁ : IsClosed F₁) (h₂ : IsClosed F₂)
    (hF₁ : IsTopologicalManifoldWithBoundary 2 F₁) (hF₂ : IsTopologicalManifoldWithBoundary 2 F₂)
    (hJ₁ : ∀ y : F₁, (y : M) ∈ F₂ → y ∈ manifoldBoundary 2 F₁)
    (hJ₂ : ∀ y : F₂, (y : M) ∈ F₁ → y ∈ manifoldBoundary 2 F₂)
    (hJ : IsTopologicalManifoldWithBoundary 1 ↥(F₁ ∩ F₂)) (x : ↥(F₁ ∩ F₂)) :
    ∃ e : OpenPartialHomeomorph ↥(F₁ ∪ F₂) (EuclideanHalfSpace 2),
      ⟨x, Or.inl x.2.1⟩ ∈ e.source ∧
        ((⟨x, Or.inl x.2.1⟩ : ↥(F₁ ∪ F₂)) ∈ manifoldBoundary 2 ↥(F₁ ∪ F₂) ↔
          x ∈ manifoldBoundary 1 ↥(F₁ ∩ F₂)) := by
  obtain ⟨e, hex⟩ := hJ.exists_chart x
  set c := Manifold.halfLineCoord (e x)
  have hc0 : 0 ≤ c := Manifold.halfLineCoord_nonneg _
  have hcb : c = 0 ↔ x ∈ manifoldBoundary 1 ↥(F₁ ∩ F₂) := by
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e hex, mem_manifoldBoundary_halfSpace_iff]
    rfl
  let q : ℝ → EuclideanHalfSpace 1 := fun t => Manifold.halfLineMk (c + t)
  have hqc : Continuous q := Manifold.continuous_halfLineMk.comp (continuous_const_add c)
  have hq0 : q 0 = e x := by simp [q, c]
  obtain ⟨ε, hε, hεt⟩ := Metric.eventually_nhds_iff.1 (hqc.continuousAt.eventually
    (e.open_target.mem_nhds (show q 0 ∈ e.target by rw [hq0]; exact e.map_source hex)))
  -- the interval of parameters
  obtain ⟨l, η, hη, hl0, hcl, hηε, hlε, hlc⟩ : ∃ l η : ℝ, 0 < η ∧ l ≤ 0 ∧ 0 ≤ c + l ∧ η < ε ∧
      -ε < l ∧ (c = 0 ∧ l = 0 ∨ 0 < c ∧ l = -η) := by
    rcases hc0.eq_or_lt with h | h
    · exact ⟨0, ε / 2, half_pos hε, le_rfl, by linarith, half_lt_self hε, by linarith,
        Or.inl ⟨h.symm, rfl⟩⟩
    · refine ⟨-min (ε / 2) c, min (ε / 2) c, lt_min (half_pos hε) h, ?_, ?_, ?_, ?_,
        Or.inr ⟨h, rfl⟩⟩ <;> linarith [min_le_left (ε / 2) c, min_le_right (ε / 2) c,
          lt_min (half_pos hε) h]
  have hqt : ∀ t ∈ Icc l η, q t ∈ e.target := fun t ht =>
    hεt (by rw [Real.dist_eq, sub_zero, abs_lt]; constructor <;> linarith [ht.1, ht.2])
  let j : ℝ → M := fun t => ((e.symm (q t) : ↥(F₁ ∩ F₂)) : M)
  have hj0 : j 0 = x := by
    show ((e.symm (q 0) : ↥(F₁ ∩ F₂)) : M) = x
    rw [hq0, e.left_inv hex]
  have hjc : ContinuousOn j (Icc l η) :=
    continuous_subtype_val.comp_continuousOn (e.continuousOn_symm.comp hqc.continuousOn hqt)
  have hji : InjOn j (Icc l η) := fun s hs t ht h => by
    have := congrArg Manifold.halfLineCoord
      (e.symm.injOn (hqt s hs) (hqt t ht) (Subtype.ext h))
    simp only [q, Manifold.halfLineCoord_mk,
      max_eq_left (show 0 ≤ c + s by linarith [hs.1]),
      max_eq_left (show 0 ≤ c + t by linarith [ht.1])] at this
    linarith
  have hjo : j '' Icc l η ∈ 𝓝[F₁ ∩ F₂] (j 0) := by
    have hN : q '' Icc l η ∈ 𝓝 (q 0) := by
      have hd : Continuous fun y => Manifold.halfLineCoord y - c :=
        Manifold.continuous_halfLineCoord.sub continuous_const
      have hI : ∀ᶠ y in 𝓝 (q 0), Manifold.halfLineCoord y - c ∈ Ioo (-η) η := by
        refine hd.continuousAt.eventually (isOpen_Ioo.mem_nhds ?_)
        simp [hq0, c, hη]
      filter_upwards [hI] with y hy
      refine ⟨Manifold.halfLineCoord y - c, ⟨?_, hy.2.le⟩, by simp [q]⟩
      rcases hlc with ⟨h, rfl⟩ | ⟨h, rfl⟩
      · linarith [Manifold.halfLineCoord_nonneg y]
      · exact hy.1.le
    have := e.symm.image_mem_nhds (x := q 0) (hqt 0 ⟨hl0, hη.le⟩) hN
    rw [image_image] at this
    rw [nhdsWithin_eq_map_subtype_coe (show j 0 ∈ F₁ ∩ F₂ by rw [hj0]; exact x.2), mem_map]
    refine mem_of_superset (show _ ∈ 𝓝 (⟨j 0, _⟩ : ↥(F₁ ∩ F₂)) by
      rw [show (⟨j 0, _⟩ : ↥(F₁ ∩ F₂)) = e.symm (q 0) from Subtype.ext rfl]; exact this) ?_
    rintro _ ⟨t, ht, rfl⟩
    exact ⟨t, ht, rfl⟩
  obtain ⟨k₁, hk₁⟩ := exists_seamCoord hF₁ inter_subset_left (fun y hy => hJ₁ y hy.2) hη hl0 hjc
    hji (fun t _ => (e.symm (q t)).2) hjo
  obtain ⟨k₂, hk₂⟩ := exists_seamCoord hF₂ inter_subset_right (fun y hy => hJ₂ y hy.1) hη hl0 hjc
    hji (fun t _ => (e.symm (q t)).2) hjo
  obtain ⟨δ, ⟨⟨hδ₁, hδ₂⟩, hδη⟩, (hδ : 0 < δ)⟩ := (((hk₁.and hk₂).and
    ((eventually_lt_nhds hη).filter_mono nhdsWithin_le_nhds)).and eventually_mem_nhdsWithin).exists
  rcases hlc with ⟨h, rfl⟩ | ⟨h, rfl⟩
  · obtain ⟨hx, d, hd, hd0⟩ := exists_seamChart_end h₁ h₂ hδ hδ₁ hδ₂
    have e0 : (⟨j 0, hx⟩ : ↥(F₁ ∪ F₂)) = ⟨x, Or.inl x.2.1⟩ := Subtype.ext hj0
    rw [e0] at hd hd0
    refine ⟨d, hd, iff_of_true ?_ (hcb.1 h)⟩
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff d hd, mem_manifoldBoundary_halfSpace_iff]
    exact hd0
  · obtain ⟨hx, hint⟩ := exists_seamChart_interior h₁ h₂ hδ
      (show -η ≤ -δ by linarith) hδ₁ hδ₂
    have e0 : (⟨j 0, hx⟩ : ↥(F₁ ∪ F₂)) = ⟨x, Or.inl x.2.1⟩ := Subtype.ext hj0
    rw [e0] at hint
    obtain ⟨d, hd⟩ := exists_halfSpace_chart_of_mem_manifoldInterior hint
    exact ⟨d, hd, iff_of_false (fun h' => h' hint) fun h' => h.ne' (hcb.2 h')⟩

/-- Two surfaces meeting in a one-dimensional submanifold of both boundaries form a surface. -/
theorem isSurface_seamUnion (h₁ : IsClosed F₁) (h₂ : IsClosed F₂)
    (hF₁ : IsTopologicalManifoldWithBoundary 2 F₁) (hF₂ : IsTopologicalManifoldWithBoundary 2 F₂)
    (hJ₁ : ∀ y : F₁, (y : M) ∈ F₂ → y ∈ manifoldBoundary 2 F₁)
    (hJ₂ : ∀ y : F₂, (y : M) ∈ F₁ → y ∈ manifoldBoundary 2 F₂)
    (hJ : IsTopologicalManifoldWithBoundary 1 ↥(F₁ ∩ F₂)) :
    IsTopologicalManifoldWithBoundary 2 ↥(F₁ ∪ F₂) := by
  have hchart : ∀ x : ↥(F₁ ∪ F₂),
      ∃ d : OpenPartialHomeomorph ↥(F₁ ∪ F₂) (EuclideanHalfSpace 2), x ∈ d.source := by
    rintro ⟨x, hx⟩
    by_cases hJx : x ∈ F₁ ∧ x ∈ F₂
    · obtain ⟨d, hd, -⟩ := exists_chart_seam h₁ h₂ hF₁ hF₂ hJ₁ hJ₂ hJ ⟨x, hJx⟩
      exact ⟨d, hd⟩
    rcases hx with hx | hx
    · obtain ⟨d, hd, hdy⟩ := exists_offSeamChart (F := F₁ ∪ F₂) h₂ subset_union_left subset_rfl
        hx fun h => hJx ⟨hx, h⟩
      obtain ⟨c, hc⟩ := hF₁.exists_chart ⟨x, hx⟩
      refine ⟨d.symm.trans c, ?_⟩
      rw [show (⟨x, Or.inl hx⟩ : ↥(F₁ ∪ F₂)) = d ⟨x, hx⟩ from Subtype.ext (hdy _ hd).symm]
      exact ⟨d.map_source hd, by show d.symm (d _) ∈ c.source; rwa [d.left_inv hd]⟩
    · obtain ⟨d, hd, hdy⟩ := exists_offSeamChart (F := F₁ ∪ F₂) h₁ subset_union_right
        (union_comm F₁ F₂).le hx fun h => hJx ⟨h, hx⟩
      obtain ⟨c, hc⟩ := hF₂.exists_chart ⟨x, hx⟩
      refine ⟨d.symm.trans c, ?_⟩
      rw [show (⟨x, Or.inr hx⟩ : ↥(F₁ ∪ F₂)) = d ⟨x, hx⟩ from Subtype.ext (hdy _ hd).symm]
      exact ⟨d.map_source hd, by show d.symm (d _) ∈ c.source; rwa [d.left_inv hd]⟩
  refine ⟨inferInstance, ?_, hchart⟩
  have := hF₁.secondCountable
  have := hF₂.secondCountable
  have hL : IsLindelof (F₁ ∪ F₂) :=
    ((Subtype.range_coe (s := F₁)).symm ▸ isLindelof_range continuous_subtype_val).union
      ((Subtype.range_coe (s := F₂)).symm ▸ isLindelof_range continuous_subtype_val)
  have : LindelofSpace ↥(F₁ ∪ F₂) := isLindelof_iff_lindelofSpace.1 hL
  choose d hd using hchart
  obtain ⟨T, hT, hcov⟩ := countable_cover_nhds fun x => (d x).open_source.mem_nhds (hd x)
  have : Countable T := hT.to_subtype
  have : SecondCountableTopology (EuclideanHalfSpace 2) := by
    unfold EuclideanHalfSpace; infer_instance
  have : ∀ i : T, SecondCountableTopology (d i).source := fun i =>
    (d i).toHomeomorphSourceTarget.secondCountableTopology
  exact TopologicalSpace.secondCountableTopology_of_countable_cover (fun i : T => (d i).open_source)
    (by rw [← hcov, biUnion_eq_iUnion])

/-- The boundary of two surfaces glued along a seam: their boundaries off the seam, and the ends
of the seam. -/
theorem mem_manifoldBoundary_seamUnion_iff (h₁ : IsClosed F₁) (h₂ : IsClosed F₂)
    (hF₁ : IsTopologicalManifoldWithBoundary 2 F₁) (hF₂ : IsTopologicalManifoldWithBoundary 2 F₂)
    (hJ₁ : ∀ y : F₁, (y : M) ∈ F₂ → y ∈ manifoldBoundary 2 F₁)
    (hJ₂ : ∀ y : F₂, (y : M) ∈ F₁ → y ∈ manifoldBoundary 2 F₂)
    (hJ : IsTopologicalManifoldWithBoundary 1 ↥(F₁ ∩ F₂)) (x : ↥(F₁ ∪ F₂)) :
    x ∈ manifoldBoundary 2 ↥(F₁ ∪ F₂) ↔
      (∃ h : (x : M) ∈ F₁, (x : M) ∉ F₂ ∧ (⟨x, h⟩ : F₁) ∈ manifoldBoundary 2 F₁) ∨
      (∃ h : (x : M) ∈ F₂, (x : M) ∉ F₁ ∧ (⟨x, h⟩ : F₂) ∈ manifoldBoundary 2 F₂) ∨
      ∃ h : (x : M) ∈ F₁ ∩ F₂, (⟨x, h⟩ : ↥(F₁ ∩ F₂)) ∈ manifoldBoundary 1 ↥(F₁ ∩ F₂) := by
  obtain ⟨x, hx⟩ := x
  by_cases hJx : x ∈ F₁ ∧ x ∈ F₂
  · obtain ⟨d, -, h⟩ := exists_chart_seam h₁ h₂ hF₁ hF₂ hJ₁ hJ₂ hJ ⟨x, hJx⟩
    rw [h]
    simp [hJx.1, hJx.2]
  by_cases hx₁ : x ∈ F₁
  · have hx₂ : x ∉ F₂ := fun h => hJx ⟨hx₁, h⟩
    obtain ⟨d, hd, hdy⟩ := exists_offSeamChart (F := F₁ ∪ F₂) h₂ subset_union_left subset_rfl
      hx₁ hx₂
    rw [show (⟨x, hx⟩ : ↥(F₁ ∪ F₂)) = d ⟨x, hx₁⟩ from Subtype.ext (hdy _ hd).symm,
      ← OpenPartialHomeomorph.mem_manifoldBoundary_iff d hd]
    simp [hdy _ hd, hx₁, hx₂]
  · have hx₂ : x ∈ F₂ := hx.resolve_left hx₁
    obtain ⟨d, hd, hdy⟩ := exists_offSeamChart (F := F₁ ∪ F₂) h₁ subset_union_right
      (union_comm F₁ F₂).le hx₂ hx₁
    rw [show (⟨x, hx⟩ : ↥(F₁ ∪ F₂)) = d ⟨x, hx₂⟩ from Subtype.ext (hdy _ hd).symm,
      ← OpenPartialHomeomorph.mem_manifoldBoundary_iff d hd]
    simp [hdy _ hd, hx₁, hx₂]

/-- The points of a subset in a piece are the part of the subset in the piece. -/
def traceHomeomorph (X F : Set M) : (Subtype.val ⁻¹' F : Set X) ≃ₜ ↥(F ∩ X) where
  toFun x := ⟨(x : X), x.2, x.1.2⟩
  invFun y := ⟨⟨y, y.2.2⟩, y.2.1⟩
  left_inv _ := rfl
  right_inv _ := rfl
  continuous_toFun := by fun_prop
  continuous_invFun := by fun_prop

/-- A closed set whose parts in two closed pieces of the space are surfaces with agreeing
bicollars, meeting in a one-dimensional submanifold of both boundaries, is a two-sided properly
embedded surface. -/
theorem isProperlyEmbeddedSurface_seamUnion {X₁ X₂ F : Set M} (h₁ : IsClosed X₁)
    (h₂ : IsClosed X₂) (hcov : X₁ ∪ X₂ = univ) (hFc : IsClosed F)
    (hF₁ : IsTopologicalManifoldWithBoundary 2 (Subtype.val ⁻¹' F : Set X₁))
    (hF₂ : IsTopologicalManifoldWithBoundary 2 (Subtype.val ⁻¹' F : Set X₂))
    (hJ₁ : ∀ y : (Subtype.val ⁻¹' F : Set X₁), ((y : X₁) : M) ∈ X₂ →
      y ∈ manifoldBoundary 2 (Subtype.val ⁻¹' F : Set X₁))
    (hJ₂ : ∀ y : (Subtype.val ⁻¹' F : Set X₂), ((y : X₂) : M) ∈ X₁ →
      y ∈ manifoldBoundary 2 (Subtype.val ⁻¹' F : Set X₂))
    (hJ : IsTopologicalManifoldWithBoundary 1 ↥(F ∩ (X₁ ∩ X₂)))
    {c₁ : (Subtype.val ⁻¹' F : Set X₁) × Ioo (-1 : ℝ) 1 → X₁} (hc₁ : IsOpenEmbedding c₁)
    (hc₁₀ : ∀ x, c₁ (x, ⟨0, by simp⟩) = x)
    {c₂ : (Subtype.val ⁻¹' F : Set X₂) × Ioo (-1 : ℝ) 1 → X₂} (hc₂ : IsOpenEmbedding c₂)
    (hc₂₀ : ∀ x, c₂ (x, ⟨0, by simp⟩) = x)
    (hagree : ∀ (x : (Subtype.val ⁻¹' F : Set X₁)) (y : (Subtype.val ⁻¹' F : Set X₂)) t,
      ((x : X₁) : M) = ((y : X₂) : M) → (c₁ (x, t) : M) = c₂ (y, t))
    (hseam₁ : ∀ (x : (Subtype.val ⁻¹' F : Set X₁)) t, (c₁ (x, t) : M) ∈ X₂ → ((x : X₁) : M) ∈ X₂)
    (hseam₂ : ∀ (x : (Subtype.val ⁻¹' F : Set X₂)) t,
      (c₂ (x, t) : M) ∈ X₁ → ((x : X₂) : M) ∈ X₁) :
    IsProperlyEmbeddedSurface F ∧ IsTwoSided F ∧ ∀ p ∈ F,
      ∃ e : OpenPartialHomeomorph M (EuclideanHalfSpace 3),
        p ∈ e.source ∧ ∀ x ∈ e.source, x ∈ F ↔ (e x).1 2 = 0 := by
  obtain ⟨c, hc, hc₀, -, -⟩ :=
    exists_bicollar_seamUnion h₁ h₂ hcov hc₁ hc₁₀ hc₂ hc₂₀ hagree hseam₁ hseam₂
  have h2 : IsTwoSided F := ⟨c, hc, hc₀⟩
  have hS : IsTopologicalManifoldWithBoundary 2 F := by
    have e : (F ∩ X₁) ∪ (F ∩ X₂) = F := by rw [← inter_union_distrib_left, hcov, inter_univ]
    refine (isSurface_seamUnion (hFc.inter h₁) (hFc.inter h₂)
      (hF₁.of_homeomorph (traceHomeomorph X₁ F)) (hF₂.of_homeomorph (traceHomeomorph X₂ F))
      (fun y hy => ?_) (fun y hy => ?_)
      (hJ.of_homeomorph (Homeomorph.setCongr (inter_inter_distrib_left F X₁ X₂)))).of_homeomorph
      (Homeomorph.setCongr e)
    · rw [← image_manifoldBoundary (traceHomeomorph X₁ F)]
      exact ⟨_, hJ₁ ⟨⟨y, y.2.2⟩, y.2.1⟩ hy.2, rfl⟩
    · rw [← image_manifoldBoundary (traceHomeomorph X₂ F)]
      exact ⟨_, hJ₂ ⟨⟨y, y.2.2⟩, y.2.1⟩ hy.2, rfl⟩
  exact ⟨h2.isProperlyEmbeddedSurface hFc hS, h2, fun p hp => h2.exists_flat_chart hS hp⟩

end Canon

end
