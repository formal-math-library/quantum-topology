import Canon.Other.Proofs.Lemmas.Manifold.PL.Chart
import Canon.Other.Proofs.Lemmas.Manifold.PL.Coordinates
import Canon.Other.Proofs.Lemmas.Manifold.PL.Glue
import Canon.Other.Proofs.Lemmas.Manifold.PL.Polyhedron
import Canon.Other.Proofs.Lemmas.Manifold.TopologicalManifold
import Canon.Other.Proofs.Lemmas.Topology.InvarianceOfDomain
import Canon.Other.Proofs.Lemmas.Topology.InverseOn

/-!
# A piecewise-linear 3-manifold seen through coordinates

When a compact part `N` of a piecewise-linear 3-manifold is carried by coordinates `Φ` onto a
polyhedron, the inverse is piecewise linear, the interior of `N` gives charts of the polyhedron,
and the boundary of the manifold corresponds to the boundary of the polyhedral sets around it.
-/

open Set Topology
open scoped Manifold

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsPLManifold (𝓡∂ 3) M] {ι : Type*} [Fintype ι]

/-- Piecewise-linear coordinates on a compact part `N` of a 3-manifold: a map `Φ` which is injective
on `N`, piecewise affine in the charts, and on finitely many polyhedra covering `Φ '' N` inverse to
an affine map into a chart. -/
structure IsPLCoordinatesOn (Φ : M → ι → ℝ) (N : Set M)
    (P : Set (Finset ((ι → ℝ) →ᴬ[ℝ] ℝ))) : Prop where
  isCompact : IsCompact N
  continuous : Continuous Φ
  isPiecewiseAffineOn : ∀ e ∈ atlas (EuclideanHalfSpace 3) M,
    IsPiecewiseAffineOn (Φ ∘ (e.extend (𝓡∂ 3)).symm) (e.extend (𝓡∂ 3)).target
  injOn : InjOn Φ N
  finite : P.Finite
  image_eq : Φ '' N = ⋃ Q ∈ P, halfSpaceInter Q
  exists_affine : ∀ Q ∈ P, ∃ x : M, ∃ L : (ι → ℝ) →ᴬ[ℝ] EuclideanSpace ℝ (Fin 3), ∀ y ∈ N,
    Φ y ∈ halfSpaceInter Q →
      y ∈ (chartAt (EuclideanHalfSpace 3) x).source ∧ L (Φ y) = extChartAt (𝓡∂ 3) x y

omit [Fintype ι] in
/-- Every compact set lies in the interior of the domain of some piecewise-linear coordinates. -/
theorem exists_isPLCoordinatesOn {K : Set M} (hK : IsCompact K) :
    ∃ (κ : Type) (_ : Fintype κ) (Φ : M → κ → ℝ) (N : Set M)
      (P : Set (Finset ((κ → ℝ) →ᴬ[ℝ] ℝ))), IsPLCoordinatesOn Φ N P ∧ K ⊆ interior N := by
  obtain ⟨L, hL⟩ := exists_range_modelEuclideanHalfSpace_eq 3
  obtain ⟨κ, hκ, Φ, N, hN, hKN, hΦ, hΦe, hinj, P, hP, himg, hA⟩ :=
    exists_polyhedral_coordinates hL hK
  exact ⟨κ, hκ, Φ, N, P, ⟨hN, hΦ, hΦe, fun y hy z _ h ↦ hinj y hy z h, hP, himg, hA⟩, hKN⟩

variable {Φ : M → ι → ℝ} {N : Set M} {P : Set (Finset ((ι → ℝ) →ᴬ[ℝ] ℝ))}

/-- Coordinates of a piecewise-linear map are piecewise affine. -/
theorem IsPLCoordinatesOn.isPiecewiseAffineOn_comp (h : IsPLCoordinatesOn Φ N P) {E' : Type*}
    [NormedAddCommGroup E'] [NormedSpace ℝ E'] {g : E' → M} {s : Set E'}
    (hg : IsPLMapOn (𝓡∂ 3) g s) : IsPiecewiseAffineOn (Φ ∘ g) s := by
  refine isPiecewiseAffineOn_of_locally fun x hx ↦ ?_
  let e := chartAt (EuclideanHalfSpace 3) (g x)
  obtain ⟨v, hv, hveq⟩ := continuousOn_iff'.1 hg.1 e.source e.open_source
  refine ⟨v, hv, (hveq.subset ⟨mem_chart_source _ _, hx⟩).1, ?_⟩
  have hsub : s ∩ v ⊆ s ∩ g ⁻¹' e.source := fun w hw ↦ ⟨hw.1, (hveq.superset ⟨hw.2, hw.1⟩).1⟩
  have hsrc : ∀ w ∈ s ∩ g ⁻¹' e.source, g w ∈ (e.extend (𝓡∂ 3)).source := fun w hw ↦ by
    simpa using hw.2
  refine ((((h.isPiecewiseAffineOn e (chart_mem_atlas _ _)).comp
    (hg.isPiecewiseAffineOn_chart (chart_mem_atlas _ _))
      fun w hw ↦ (e.extend (𝓡∂ 3)).map_source (hsrc w hw))).congr fun w hw ↦ ?_).mono hsub
  exact congrArg Φ ((e.extend (𝓡∂ 3)).left_inv (hsrc w hw)).symm

omit [IsPLManifold (𝓡∂ 3) M] in
/-- The inverse of the coordinates is continuous. -/
theorem IsPLCoordinatesOn.continuousOn_invFunOn [Nonempty M] (h : IsPLCoordinatesOn Φ N P) :
    ContinuousOn (Function.invFunOn Φ N) (Φ '' N) :=
  Canon.continuousOn_invFunOn h.isCompact h.continuous.continuousOn h.injOn

/-- Composed with a piecewise-affine map into the polyhedron, the inverse of the coordinates is
piecewise linear. -/
theorem IsPLCoordinatesOn.isPLMapOn_invFunOn [Nonempty M] (h : IsPLCoordinatesOn Φ N P)
    {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] [FiniteDimensional ℝ E']
    {g : E' → ι → ℝ} {s : Set E'} (hs : IsClosed s) (hg : IsPiecewiseAffineOn g s)
    (hmem : MapsTo g s (Φ '' N)) : IsPLMapOn (𝓡∂ 3) (Function.invFunOn Φ N ∘ g) s := by
  have hc : ContinuousOn (Function.invFunOn Φ N ∘ g) s := h.continuousOn_invFunOn.comp hg.1 hmem
  have hN : ∀ w ∈ s, Function.invFunOn Φ N (g w) ∈ N := fun w hw ↦
    Function.invFunOn_mem (hmem hw)
  have hΦ : ∀ w ∈ s, Φ (Function.invFunOn Φ N (g w)) = g w := fun w hw ↦
    Function.invFunOn_eq (hmem hw)
  have := h.finite.to_subtype
  obtain ⟨G, hG, hGeq⟩ : ∃ G : E' → M,
      IsPLMapOn (𝓡∂ 3) G (⋃ Q : P, s ∩ g ⁻¹' halfSpaceInter Q.1) ∧
      ∀ Q : P, EqOn G (Function.invFunOn Φ N ∘ g) (s ∩ g ⁻¹' halfSpaceInter Q.1) := by
    refine exists_isPLMapOn_glue (g := fun _ ↦ Function.invFunOn Φ N ∘ g)
      (fun Q ↦ hg.1.preimage_isClosed_of_isClosed hs (isClosed_halfSpaceInter Q.1)) (fun Q ↦ ?_)
      fun _ _ _ _ _ ↦ rfl
    obtain ⟨x, L, hL⟩ := h.exists_affine Q.1 Q.2
    have hL' := fun w (hw : w ∈ s ∩ g ⁻¹' halfSpaceInter Q.1) ↦
      hL _ (hN w hw.1) ((hΦ w hw.1).symm ▸ hw.2)
    refine isPLMapOn_of_chart (chart_mem_atlas _ x) (fun w hw ↦ (hL' w hw).1)
      (hc.mono inter_subset_left)
      (((isPiecewiseAffineOn_continuousAffineMap L univ).comp (hg.mono inter_subset_left)
        (mapsTo_univ _ _)).congr fun w hw ↦ ?_)
    have := (hL' w hw).2
    rw [hΦ w hw.1] at this
    exact this.symm
  have hcov : s ⊆ ⋃ Q : P, s ∩ g ⁻¹' halfSpaceInter Q.1 := fun w hw ↦ by
    obtain ⟨Q, hQ, hwQ⟩ := mem_iUnion₂.1 (h.image_eq.subset (hmem hw))
    exact mem_iUnion.2 ⟨⟨Q, hQ⟩, hw, hwQ⟩
  refine (hG.mono hcov).congr fun w hw ↦ ?_
  obtain ⟨Q, hQ⟩ := mem_iUnion.1 (hcov hw)
  exact (hGeq Q hQ).symm

/-- An injective continuous map from an open set of space into the half-space avoids the bounding
plane. -/
theorem pos_of_injOn_halfSpace {V : Set (Fin 3 → ℝ)} (hV : IsOpen V)
    {g : (Fin 3 → ℝ) → Fin 3 → ℝ} (hg : ContinuousOn g V) (hinj : InjOn g V)
    (hpos : ∀ u ∈ V, 0 ≤ g u 0) {u : Fin 3 → ℝ} (hu : u ∈ V) : 0 < g u 0 := by
  refine (hpos u hu).lt_of_ne fun h0 ↦ ?_
  obtain ⟨r, hr, hball⟩ := Metric.isOpen_iff.1 (isOpen_image_of_continuousOn_injOn hV hg hinj) _
    (mem_image_of_mem g hu)
  obtain ⟨w, hw, hwg⟩ : g u - (fun _ ↦ r / 2) ∈ g '' V := hball (by
    rw [Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, pi_norm_const,
      Real.norm_of_nonneg (by positivity)]
    linarith)
  have := hpos w hw
  rw [hwg, Pi.sub_apply, ← h0] at this
  linarith

/-- The interior of the domain of coordinates gives charts of the polyhedron, in which the boundary
of the manifold lies in the bounding plane. -/
theorem IsPLCoordinatesOn.exists_chart [Nonempty M] (h : IsPLCoordinatesOn Φ N P) {z : M}
    (hz : z ∈ interior N) :
    ∃ U f, IsPLChartOn 3 (Φ '' N) U f ∧ Φ z ∈ U ∧ Φ '' N ∩ U ⊆ Φ '' interior N ∧
      (f (Φ z) 0 = 0 ↔ z ∈ (𝓡∂ 3).boundary M) := by
  let c := chartAt (EuclideanHalfSpace 3) z
  let e := c.extend (𝓡∂ 3)
  let σ := EuclideanSpace.equiv (Fin 3) ℝ
  let ψ := Function.invFunOn Φ N
  have hψ : ∀ y ∈ N, ψ (Φ y) = y := fun y hy ↦ h.injOn.leftInvOn_invFunOn hy
  let D : Set M := interior N ∩ c.source
  have hDopen : IsOpen D := isOpen_interior.inter c.open_source
  have hDN : D ⊆ N := fun y hy ↦ interior_subset hy.1
  obtain ⟨U, hU, hUeq⟩ := continuousOn_iff'.1 h.continuousOn_invFunOn D hDopen
  have hXU : Φ '' N ∩ U = Φ '' D := by
    rw [inter_comm, ← hUeq]
    ext v
    constructor
    · rintro ⟨hv, y, hy, rfl⟩
      rw [mem_preimage, show Function.invFunOn Φ N (Φ y) = y from hψ y hy] at hv
      exact mem_image_of_mem _ hv
    · rintro ⟨y, hy, rfl⟩
      exact ⟨by rw [mem_preimage, show Function.invFunOn Φ N (Φ y) = y from hψ y (hDN hy)];
                exact hy, mem_image_of_mem _ (hDN hy)⟩
  have hsrc : ∀ y ∈ D, y ∈ e.source := fun y hy ↦ by simpa [e] using hy.2
  let f : (ι → ℝ) → Fin 3 → ℝ := fun v ↦ σ (e (ψ v))
  have hfΦ : ∀ y ∈ D, f (Φ y) = σ (e y) := fun y hy ↦ by simp only [f, hψ y (hDN hy)]
  have hmem : ∀ v ∈ Φ '' D, v ∈ Φ '' N ∧ ψ v ∈ D := by
    rintro _ ⟨y, hy, rfl⟩
    exact ⟨mem_image_of_mem _ (hDN hy), by rw [hψ y (hDN hy)]; exact hy⟩
  refine ⟨U, f, ⟨hU, ?_, ?_, ?_⟩, ?_, hXU.subset.trans (image_mono inter_subset_left), ?_⟩
  · rw [hXU]
    have hec : ContinuousOn (e ∘ ψ) (Φ '' D) :=
      c.continuousOn_extend.comp (h.continuousOn_invFunOn.mono (image_mono hDN))
        fun v hv ↦ hsrc _ (hmem v hv).2
    have := h.finite.to_subtype
    refine (isPiecewiseAffineOn_continuousAffineMap σ.toContinuousLinearMap.toContinuousAffineMap
      univ).comp (f := e ∘ ψ) ?_ (mapsTo_univ _ _)
    refine isPiecewiseAffineOn_of_finite_cover (s := fun Q : P ↦ halfSpaceInter Q.1)
      (fun Q ↦ isClosed_halfSpaceInter _) (fun v hv ↦ ?_) fun Q ↦ ?_
    · obtain ⟨Q, hQ, hvQ⟩ := mem_iUnion₂.1 (h.image_eq.subset (hmem v hv).1)
      exact mem_iUnion.2 ⟨⟨Q, hQ⟩, hvQ⟩
    obtain ⟨x, L, hL⟩ := h.exists_affine Q.1 Q.2
    have hx : ∀ v ∈ Φ '' D ∩ halfSpaceInter Q.1,
        ψ v ∈ (chartAt (EuclideanHalfSpace 3) x).source ∧
          L v = extChartAt (𝓡∂ 3) x (ψ v) := by
      rintro _ ⟨⟨y, hy, rfl⟩, hv⟩
      rw [hψ y (hDN hy)]
      exact hL y (hDN hy) hv
    have hbij : ∀ v ∈ Φ '' D ∩ halfSpaceInter Q.1,
        L v ∈ (extChartAt (𝓡∂ 3) x).target ∧ (extChartAt (𝓡∂ 3) x).symm (L v) = ψ v := fun v hv ↦ by
      have hs : ψ v ∈ (extChartAt (𝓡∂ 3) x).source := by simpa using (hx v hv).1
      rw [(hx v hv).2]
      exact ⟨(extChartAt (𝓡∂ 3) x).map_source hs, (extChartAt (𝓡∂ 3) x).left_inv hs⟩
    refine ((isPiecewiseAffineOn_extend_transition (I := 𝓡∂ 3)
      (chart_mem_atlas (EuclideanHalfSpace 3) x)
      (chart_mem_atlas _ z)).comp (isPiecewiseAffineOn_continuousAffineMap L _) ?_).congr ?_
    · exact fun v hv ↦ ⟨(hbij v hv).1, by
        rw [mem_preimage]; exact (hbij v hv).2.symm ▸ (hmem v hv.1).2.2⟩
    · exact fun v hv ↦ congrArg e (hbij v hv).2.symm
  · rw [hXU]
    have hcont : ContinuousOn f (Φ '' D) := σ.continuous.comp_continuousOn
      (c.continuousOn_extend.comp (h.continuousOn_invFunOn.mono (image_mono hDN))
        fun v hv ↦ hsrc _ (hmem v hv).2)
    have hr : ∀ w : f '' (Φ '' D), σ.symm w.1 ∈ e.target := by
      rintro ⟨_, v, hv, rfl⟩
      simpa [f] using e.map_source (hsrc _ (hmem v hv).2)
    have hg : Continuous fun w : f '' (Φ '' D) ↦ Φ (e.symm (σ.symm w.1)) :=
      h.continuous.comp ((c.continuousOn_extend_symm (I := 𝓡∂ 3)).comp_continuous
        (σ.symm.continuous.comp continuous_subtype_val) hr)
    have hcodc : Continuous fun v : (Φ '' D : Set (ι → ℝ)) ↦
        (⟨f v, mem_image_of_mem f v.2⟩ : f '' (Φ '' D)) :=
      (continuousOn_iff_continuous_domRestrict.1 hcont).subtype_mk _
    refine IsEmbedding.subtypeVal.comp (IsEmbedding.of_comp hcodc hg ?_)
    convert (IsEmbedding.subtypeVal : IsEmbedding (Subtype.val : (Φ '' D : Set (ι → ℝ)) → ι → ℝ))
    funext v
    obtain ⟨y, hy, hyv⟩ := v.2
    change Φ (e.symm (σ.symm (f v))) = v
    rw [← hyv, hfΦ y hy, ContinuousLinearEquiv.symm_apply_apply, e.left_inv (hsrc y hy)]
  · obtain ⟨W, hW, hWeq⟩ : ∃ W, IsOpen W ∧ e '' D = W ∩ range (𝓡∂ 3) := by
      obtain ⟨W, hW, hWeq⟩ := ((𝓡∂ 3).isClosedEmbedding.isInducing.isOpen_iff).1
        ((c.isOpen_image_iff_of_subset_source inter_subset_right).2 hDopen)
      refine ⟨W, hW, ?_⟩
      rw [c.extend_coe, image_comp, ← hWeq, image_preimage_eq_inter_range]
    refine ⟨σ.symm ⁻¹' W, hW.preimage σ.symm.continuous, ?_⟩
    rw [hXU, image_image, image_congr hfΦ, ← image_image σ e, hWeq,
      range_modelWithCornersEuclideanHalfSpace]
    ext v
    constructor
    · rintro ⟨u, ⟨huW, hu0⟩, rfl⟩
      exact ⟨by simpa using huW, hu0⟩
    · rintro ⟨hvW, hv0⟩
      exact ⟨σ.symm v, ⟨hvW, hv0⟩, by simp⟩
  · exact (hXU.superset ⟨z, ⟨hz, mem_chart_source _ _⟩, rfl⟩).2
  · rw [hfΦ z ⟨hz, mem_chart_source _ _⟩, ← manifoldBoundary_eq_boundary,
      OpenPartialHomeomorph.mem_manifoldBoundary_iff c (mem_chart_source _ _),
      mem_manifoldBoundary_halfSpace_iff]
    rfl

omit [IsPLManifold (𝓡∂ 3) M] in
/-- A boundary point of the manifold in a subset of the polyhedron is a boundary point of that
subset. -/
theorem IsPLCoordinatesOn.mem_plBoundary [Nonempty M] (h : IsPLCoordinatesOn Φ N P)
    {X : Set (ι → ℝ)} (hX : IsPLManifoldSet 3 X) (hXN : X ⊆ Φ '' N) {z : M} (hz : z ∈ N)
    (hzX : Φ z ∈ X) (hb : z ∈ (𝓡∂ 3).boundary M) : Φ z ∈ plBoundary 3 X := by
  obtain ⟨U, f, hf, hzU⟩ := hX _ hzX
  obtain ⟨W, hW, hfW⟩ := hf.exists_isOpen
  refine ⟨hzX, U, f, hf, hzU, by_contra fun h0 ↦ ?_⟩
  have hfz := hfW.subset (mem_image_of_mem f ⟨hzX, hzU⟩)
  have hpos : 0 < f (Φ z) 0 := lt_of_le_of_ne hfz.2 fun h ↦ h0 h.symm
  let c := chartAt (EuclideanHalfSpace 3) z
  have : Nonempty (ι → ℝ) := ⟨0⟩
  let q := Function.invFunOn f (X ∩ U)
  let ψ := Function.invFunOn Φ N
  let V₀ := W ∩ {v | 0 < v 0}
  have hV₀ : IsOpen V₀ := hW.inter (isOpen_lt continuous_const (continuous_apply 0))
  have hV₀sub : V₀ ⊆ f '' (X ∩ U) := fun v hv ↦
    hfW.superset ⟨hv.1, le_of_lt (show 0 < v 0 from hv.2)⟩
  have hq : ∀ v ∈ V₀, q v ∈ X ∩ U ∧ f (q v) = v := fun v hv ↦
    ⟨Function.invFunOn_mem (hV₀sub hv), Function.invFunOn_eq (hV₀sub hv)⟩
  have hk : ContinuousOn (ψ ∘ q) V₀ := h.continuousOn_invFunOn.comp
    (hf.continuousOn_invFunOn.mono hV₀sub)
    fun v hv ↦ hXN (hq v hv).1.1
  let V := V₀ ∩ (ψ ∘ q) ⁻¹' c.source
  have hV : IsOpen V := hk.isOpen_inter_preimage hV₀ c.open_source
  have hfzV₀ : f (Φ z) ∈ V₀ := ⟨hfz.1, hpos⟩
  have hqz : q (f (Φ z)) = Φ z :=
    (injOn_iff_injective.2 hf.isEmbedding.injective).leftInvOn_invFunOn ⟨hzX, hzU⟩
  have hψz : ψ (q (f (Φ z))) = z := by rw [hqz]; exact h.injOn.leftInvOn_invFunOn hz
  let g : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦
    EuclideanSpace.equiv (Fin 3) ℝ (extChartAt (𝓡∂ 3) z (ψ (q v)))
  have hinj : InjOn g V := fun v hv w hw hvw ↦ by
    have h1 := (extChartAt (𝓡∂ 3) z).injOn (by simpa using hv.2) (by simpa using hw.2)
      ((EuclideanSpace.equiv (Fin 3) ℝ).injective hvw)
    have h2 : q v = q w := by
      rw [← Function.invFunOn_eq (hXN (hq v hv.1).1.1),
        ← Function.invFunOn_eq (hXN (hq w hw.1).1.1)]
      exact congrArg Φ h1
    rw [← (hq v hv.1).2, ← (hq w hw.1).2, h2]
  have := pos_of_injOn_halfSpace hV
    ((EuclideanSpace.equiv (Fin 3) ℝ).continuous.comp_continuousOn
      ((continuousOn_extChartAt z).comp (hk.mono inter_subset_left)
        fun v hv ↦ by simpa using hv.2)) hinj
    (fun v _ ↦ ((chartAt (EuclideanHalfSpace 3) z) (ψ (q v))).2)
    (u := f (Φ z)) ⟨hfzV₀, by simp [hψz, c]⟩
  refine this.ne' ?_
  change extChartAt (𝓡∂ 3) z (ψ (q (f (Φ z)))) 0 = 0
  rw [hψz]
  rw [← manifoldBoundary_eq_boundary,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff c (mem_chart_source _ _),
    mem_manifoldBoundary_halfSpace_iff] at hb
  exact hb

omit [IsPLManifold (𝓡∂ 3) M] in
/-- At a point near which a subset fills the polyhedron, its boundary points come from boundary
points of the manifold. -/
theorem IsPLCoordinatesOn.mem_boundary [Nonempty M] (h : IsPLCoordinatesOn Φ N P)
    {X : Set (ι → ℝ)} {z : M} (hz : z ∈ interior N) (hzX : X ∈ 𝓝[Φ '' N] Φ z)
    (hb : Φ z ∈ plBoundary 3 X) : z ∈ (𝓡∂ 3).boundary M := by
  obtain ⟨-, U, f, hf, hzU, hf0⟩ := hb
  obtain ⟨W, hW, hfW⟩ := hf.exists_isOpen
  let c := chartAt (EuclideanHalfSpace 3) z
  by_contra hint
  rw [← manifoldBoundary_eq_boundary,
    OpenPartialHomeomorph.mem_manifoldBoundary_iff c (mem_chart_source _ _),
    mem_manifoldBoundary_halfSpace_iff] at hint
  have hpos : 0 < (c z).1 0 := lt_of_le_of_ne (c z).2 (Ne.symm hint)
  obtain ⟨G, hG, hzG, hGX⟩ := mem_nhdsWithin.1 hzX
  let σ := EuclideanSpace.equiv (Fin 3) ℝ
  let e := extChartAt (𝓡∂ 3) z
  let A : Set M := interior N ∩ c.source ∩ Φ ⁻¹' (G ∩ U)
  have hA : IsOpen A := (isOpen_interior.inter c.open_source).inter
    ((hG.inter hf.isOpen).preimage h.continuous)
  obtain ⟨T, hT, hTeq⟩ : ∃ T, IsOpen T ∧ e '' A = T ∩ range (𝓡∂ 3) := by
    obtain ⟨T, hT, hTeq⟩ := ((𝓡∂ 3).isClosedEmbedding.isInducing.isOpen_iff).1
      ((c.isOpen_image_iff_of_subset_source fun y hy ↦ hy.1.2).2 hA)
    refine ⟨T, hT, ?_⟩
    change (c.extend (𝓡∂ 3)) '' A = _
    rw [c.extend_coe, image_comp, ← hTeq, image_preimage_eq_inter_range]
  let V : Set (Fin 3 → ℝ) := σ.symm ⁻¹' T ∩ {v | 0 < v 0}
  have hV : IsOpen V := (hT.preimage σ.symm.continuous).inter
    (isOpen_lt continuous_const (continuous_apply 0))
  have hVA : ∀ v ∈ V, ∃ y ∈ A, e y = σ.symm v ∧ Φ (e.symm (σ.symm v)) ∈ X ∩ U ∧
      e.symm (σ.symm v) = y ∧ y ∈ N := fun v hv ↦ by
    obtain ⟨y, hy, hye⟩ := hTeq.superset ⟨hv.1, by
      rw [range_modelWithCornersEuclideanHalfSpace]; exact le_of_lt (show 0 < v 0 from hv.2)⟩
    have hys : e.symm (σ.symm v) = y := by rw [← hye]; exact e.left_inv (by simpa [e] using hy.1.2)
    refine ⟨y, hy, hye, ?_, hys, interior_subset hy.1.1⟩
    rw [hys]
    exact ⟨hGX ⟨hy.2.1, mem_image_of_mem _ (interior_subset hy.1.1)⟩, hy.2.2⟩
  let g : (Fin 3 → ℝ) → Fin 3 → ℝ := fun v ↦ f (Φ (e.symm (σ.symm v)))
  have hg : ContinuousOn g V := hf.isPiecewiseAffineOn.1.comp (h.continuous.comp_continuousOn
    ((continuousOn_extChartAt_symm z).comp σ.symm.continuous.continuousOn fun v hv ↦ by
      obtain ⟨y, hy, hye, -⟩ := hVA v hv
      exact hye ▸ e.map_source (by simpa [e] using hy.1.2))) fun v hv ↦ by
    obtain ⟨y, -, -, h1, -⟩ := hVA v hv
    exact h1
  have hinj : InjOn g V := fun v hv w hw hvw ↦ by
    obtain ⟨y, -, hye, h1, hys, hyN⟩ := hVA v hv
    obtain ⟨y', -, hye', h1', hys', hyN'⟩ := hVA w hw
    have h2 := (injOn_iff_injective.2 hf.isEmbedding.injective) h1 h1' hvw
    rw [hys, hys'] at h2
    exact σ.symm.injective (by rw [← hye, ← hye', h.injOn hyN hyN' h2])
  have hzV : σ (e z) ∈ V := ⟨by
    simpa using (hTeq.subset (mem_image_of_mem e
      ⟨⟨hz, mem_chart_source _ _⟩, hzG, hzU⟩)).1, hpos⟩
  have := pos_of_injOn_halfSpace hV hg hinj (fun v hv ↦ by
    obtain ⟨y, -, -, h1, -⟩ := hVA v hv
    exact (hfW.subset (mem_image_of_mem f h1)).2) hzV
  refine this.ne' ?_
  simp only [g, ContinuousLinearEquiv.symm_apply_apply,
    show e.symm (e z) = z from e.left_inv (mem_extChartAt_source z), hf0]

end Canon
