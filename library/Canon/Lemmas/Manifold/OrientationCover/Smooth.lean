/-
The orientation double cover of a manifold as an oriented manifold.
-/
import Canon.Lemmas.Bordism.Covering.Charts
import Canon.Lemmas.Covering.FiniteCoveringManifold
import Canon.Lemmas.Manifold.OrientationCover.OrientableOpen
import Canon.Lemmas.Manifold.OrientationPreserves

/-!
# The orientation double cover as an oriented manifold

The orientation double cover `Manifold.TwistedIBundle.Cover I S` of a manifold `S` is a covering
space of `S` (`Manifold.TwistedIBundle.Cover.isCoveringMap_proj`).  This file gives it the charts
of `S` pulled back along the projection, so that it is a manifold over the same model and the
projection is a local diffeomorphism, and proves what is used of it:

* it is Hausdorff, σ-compact and without boundary when `S` is, and its projection is a closed
  map, indeed a proper map;
* the deck involution is smooth, and the differentials of the projection and of the deck
  involution are the identity of the model vector space, which all tangent spaces are;
* it carries the tautological orientation, whose value at a point `(x, o)` is `o`, and the deck
  involution reverses it;
* it is connected when `S` is connected and not orientable.

Its triviality over orientable open subsets of `S` is in
`Canon.Lemmas.Manifold.OrientationCover.OrientableOpen`.

## Main definitions and results

* `Manifold.TwistedIBundle.Cover.chartedSpace`, `Manifold.TwistedIBundle.Cover.isManifold`: the
  manifold structure.
* `Manifold.TwistedIBundle.Cover.isLocalDiffeomorph_proj`,
  `Manifold.TwistedIBundle.Cover.isProperMap_proj`: the projection.
* `Manifold.TwistedIBundle.Cover.contMDiff_deck`, `Manifold.TwistedIBundle.Cover.mfderiv_deck`:
  the deck involution.
* `Manifold.TwistedIBundle.Cover.orientation`, `Manifold.TwistedIBundle.Cover.reverses_deck`: the
  tautological orientation.
* `Manifold.TwistedIBundle.Cover.connectedSpace_of_not_isOrientableB`: connectedness.
* `Surface.exists_orientation_double_cover`: the statement for surfaces over the half-plane
  whose points lie in `Type`.
-/

open scoped Manifold Topology ContDiff
open Module Set

noncomputable section

namespace Manifold

namespace TwistedIBundle.Cover

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I 1 S]

/-! ### The manifold structure -/

/-- The charts of the orientation double cover: the charts of the manifold, composed with the
local inverses of the projection. -/
instance chartedSpace : ChartedSpace H (Cover I S) :=
  (isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph.pullbackChartedSpace

/-- The orientation double cover of a `C^n` manifold is a `C^n` manifold over the same model. -/
instance isManifold {n : WithTop ℕ∞} [IsManifold I n S] : IsManifold I n (Cover I S) :=
  (isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph.isManifold_pullbackChartedSpace I n

/-- The projection of the orientation double cover is a local diffeomorphism. -/
theorem isLocalDiffeomorph_proj {n : WithTop ℕ∞} [IsManifold I n S] :
    IsLocalDiffeomorph I I n (proj : Cover I S → S) :=
  (isCoveringMap_proj (I := I)
    (S := S)).isLocalHomeomorph.isLocalDiffeomorph_pullbackChartedSpace I n

/-- The projection of the orientation double cover is as smooth as the manifold. -/
theorem contMDiff_proj {n : WithTop ℕ∞} [IsManifold I n S] :
    ContMDiff I I n (proj : Cover I S → S) :=
  isLocalDiffeomorph_proj.contMDiff

/-- The orientation double cover of a Hausdorff manifold is Hausdorff. -/
instance t2Space [T2Space S] : T2Space (Cover I S) :=
  (isCoveringMap_proj (I := I) (S := S)).t2Space

/-- The projection of the orientation double cover is an open map. -/
theorem isOpenMap_proj : IsOpenMap (proj : Cover I S → S) :=
  (isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph.isOpenMap

/-- For a set of the orientation double cover that the deck involution maps into itself, the
complement of its image in the manifold is the image of its complement. -/
theorem compl_image_proj {A : Set (Cover I S)} (hA : ∀ ξ ∈ A, deck ξ ∈ A) :
    (proj '' A)ᶜ = proj '' Aᶜ := by
  ext x
  constructor
  · intro hx
    obtain ⟨ξ, rfl⟩ := surjective_proj (I := I) x
    exact ⟨ξ, fun h => hx ⟨ξ, h, rfl⟩, rfl⟩
  · rintro ⟨ξ, hξ, rfl⟩ ⟨η, hη, hηξ⟩
    rcases eq_or_eq_deck_of_proj_eq hηξ with rfl | rfl
    · exact hξ hη
    · exact hξ (by simpa [deck_deck] using hA _ hη)

/-- The projection of the orientation double cover is a closed map. -/
theorem isClosedMap_proj : IsClosedMap (proj : Cover I S → S) := by
  intro A hA
  have h : proj '' A = proj '' (A ∪ deck ⁻¹' A) := by
    ext x
    constructor
    · rintro ⟨ξ, hξ, rfl⟩
      exact ⟨ξ, Or.inl hξ, rfl⟩
    · rintro ⟨ξ, hξ | hξ, rfl⟩
      · exact ⟨ξ, hξ, rfl⟩
      · exact ⟨deck ξ, hξ, proj_deck ξ⟩
  have hinv : ∀ ξ ∈ A ∪ deck ⁻¹' A, deck ξ ∈ A ∪ deck ⁻¹' A := by
    rintro ξ (hξ | hξ)
    · exact Or.inr (by simpa [deck_deck] using hξ)
    · exact Or.inl hξ
  rw [h, ← isOpen_compl_iff, compl_image_proj hinv]
  exact isOpenMap_proj _ (hA.union (hA.preimage continuous_deck)).isOpen_compl

/-- The projection of the orientation double cover is a proper map: it is closed and its fibres
have two points. -/
theorem isProperMap_proj : IsProperMap (proj : Cover I S → S) := by
  refine isProperMap_iff_isClosedMap_and_compact_fibers.2
    ⟨continuous_proj, isClosedMap_proj, fun x => ?_⟩
  obtain ⟨ξ, rfl⟩ := surjective_proj (I := I) x
  have h : (proj ⁻¹' {proj ξ} : Set (Cover I S)) = {ξ, deck ξ} := by
    ext η
    constructor
    · intro hη
      rcases eq_or_eq_deck_of_proj_eq (mem_singleton_iff.1 hη) with rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rintro (rfl | rfl)
      · rfl
      · exact proj_deck ξ
  rw [h]
  exact (Set.toFinite _).isCompact

/-- The part of the orientation double cover over a compact set is compact. -/
theorem isCompact_preimage_proj {K : Set S} (hK : IsCompact K) :
    IsCompact (proj ⁻¹' K : Set (Cover I S)) :=
  isProperMap_proj.isCompact_preimage hK

/-- The orientation double cover of a σ-compact manifold is σ-compact. -/
instance sigmaCompactSpace [SigmaCompactSpace S] : SigmaCompactSpace (Cover I S) :=
  ⟨⟨fun n => proj ⁻¹' compactCovering S n,
    fun n => isCompact_preimage_proj (isCompact_compactCovering S n), by
      rw [← preimage_iUnion, iUnion_compactCovering, preimage_univ]⟩⟩

/-- A point of the orientation double cover is an interior point exactly when its base point
is. -/
theorem isInteriorPoint_iff (ξ : Cover I S) :
    I.IsInteriorPoint ξ ↔ I.IsInteriorPoint (proj ξ) :=
  (isLocalDiffeomorph_proj (n := 1) ξ).isInteriorPoint_iff one_ne_zero

/-- The orientation double cover of a manifold without boundary has no boundary. -/
instance boundarylessManifold [BoundarylessManifold I S] :
    BoundarylessManifold I (Cover I S) :=
  ⟨fun ξ => (isInteriorPoint_iff ξ).2 (BoundarylessManifold.isInteriorPoint' _)⟩

/-- The deck involution of the orientation double cover is as smooth as the manifold. -/
theorem contMDiff_deck {n : WithTop ℕ∞} [IsManifold I n S] :
    ContMDiff I I n (deck : Cover I S → Cover I S) := by
  intro ξ
  obtain ⟨Φ, hΦ, hΦp⟩ := isLocalDiffeomorph_proj (I := I) (S := S) (n := n) (deck ξ)
  have hev : ∀ᶠ η in 𝓝 ξ, deck η = Φ.symm (proj η) := by
    filter_upwards [continuous_deck.continuousAt.preimage_mem_nhds
      (Φ.open_source.mem_nhds hΦ)] with η hη
    have h1 : Φ (deck η) = proj η := by
      rw [← hΦp hη]
      exact proj_deck η
    rw [← h1]
    exact (Φ.left_inv hη).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hev
  have h2 : proj ξ ∈ Φ.target := by
    have h3 : Φ (deck ξ) = proj ξ := by
      rw [← hΦp hΦ]
      exact proj_deck ξ
    rw [← h3]
    exact Φ.map_source hΦ
  exact (Φ.contMDiffOn_invFun.contMDiffAt (Φ.open_target.mem_nhds h2)).comp ξ (contMDiff_proj ξ)

/-! ### Charts and differentials -/

/-- The preferred chart of the orientation double cover at `ξ` is the preferred chart of the
manifold at the base point of `ξ`, after the projection. -/
theorem chartAt_apply (ξ η : Cover I S) : chartAt H ξ η = chartAt H (proj ξ) (proj η) := by
  have h := (Classical.choose_spec
    ((isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph ξ)).2
  change chartAt H (proj ξ) ((Classical.choose
    ((isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph ξ)) η) = _
  rw [← congrFun h η]

/-- The projection maps the domain of the preferred chart at `ξ` into the domain of the preferred
chart at the base point of `ξ`. -/
theorem proj_mem_chart_source {ξ η : Cover I S} (h : η ∈ (chartAt H ξ).source) :
    proj η ∈ (chartAt H (proj ξ)).source := by
  have h' := (Classical.choose_spec
    ((isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph ξ)).2
  have h2 : η ∈ ((Classical.choose
      ((isCoveringMap_proj (I := I) (S := S)).isLocalHomeomorph ξ)).trans
        (chartAt H (proj ξ))).source := h
  rw [OpenPartialHomeomorph.trans_source] at h2
  have h3 := h2.2
  rw [mem_preimage, ← congrFun h' η] at h3
  exact h3

/-- The extended chart of the orientation double cover at `ξ` is the extended chart of the
manifold at the base point of `ξ`, after the projection. -/
theorem extChartAt_apply (ξ η : Cover I S) :
    extChartAt I ξ η = extChartAt I (proj ξ) (proj η) := by
  rw [extChartAt_coe, extChartAt_coe, Function.comp_apply, Function.comp_apply, chartAt_apply]

/-- On the target of the extended chart at `ξ`, the projection of the inverse of this chart is
the inverse of the extended chart at the base point. -/
theorem proj_extChartAt_symm (ξ : Cover I S) {z : E} (hz : z ∈ (extChartAt I ξ).target) :
    proj ((extChartAt I ξ).symm z) = (extChartAt I (proj ξ)).symm z := by
  have h1 : (extChartAt I ξ).symm z ∈ (extChartAt I ξ).source := (extChartAt I ξ).map_target hz
  have h2 : proj ((extChartAt I ξ).symm z) ∈ (extChartAt I (proj ξ)).source := by
    rw [extChartAt_source] at h1 ⊢
    exact proj_mem_chart_source h1
  have h3 : extChartAt I (proj ξ) (proj ((extChartAt I ξ).symm z)) = z := by
    rw [← extChartAt_apply]
    exact (extChartAt I ξ).right_inv hz
  conv_rhs => rw [← h3]
  exact ((extChartAt I (proj ξ)).left_inv h2).symm

/-- The differential of the projection of the orientation double cover is the identity of the
model vector space, which all tangent spaces are. -/
theorem mfderiv_proj (ξ : Cover I S) :
    (mfderiv I I (proj : Cover I S → S) ξ : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt I I (proj : Cover I S → S) ξ :=
    (contMDiff_proj (n := 1) ξ).mdifferentiableAt one_ne_zero
  rw [hd.mfderiv]
  have hev : writtenInExtChartAt I I ξ (proj : Cover I S → S) =ᶠ[𝓝[range I] (extChartAt I ξ ξ)]
      id := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) ξ] with z hz
    change extChartAt I (proj ξ) (proj ((extChartAt I ξ).symm z)) = z
    rw [← extChartAt_apply]
    exact (extChartAt I ξ).right_inv hz
  have hpt : writtenInExtChartAt I I ξ (proj : Cover I S → S) (extChartAt I ξ ξ) =
      id (extChartAt I ξ ξ) := by
    change extChartAt I (proj ξ) (proj ((extChartAt I ξ).symm (extChartAt I ξ ξ))) = _
    rw [← extChartAt_apply]
    exact (extChartAt I ξ).right_inv ((extChartAt I ξ).map_source (mem_extChartAt_source ξ))
  rw [hev.fderivWithin_eq hpt]
  exact fderivWithin_id (I.uniqueDiffWithinAt_image)

/-- The derivatives of the changes of coordinates of the orientation double cover are those of
the manifold. -/
theorem tangentCoordChange_eq (η ξ : Cover I S) :
    tangentCoordChange I η ξ η = tangentCoordChange I (proj η) (proj ξ) (proj η) := by
  rw [tangentCoordChange_def, tangentCoordChange_def]
  have hev : (extChartAt I ξ ∘ (extChartAt I η).symm) =ᶠ[𝓝[range I] (extChartAt I η η)]
      (extChartAt I (proj ξ) ∘ (extChartAt I (proj η)).symm) := by
    filter_upwards [extChartAt_target_mem_nhdsWithin (I := I) η] with z hz
    change extChartAt I ξ ((extChartAt I η).symm z) =
      extChartAt I (proj ξ) ((extChartAt I (proj η)).symm z)
    rw [extChartAt_apply, proj_extChartAt_symm η hz]
  have hpt : extChartAt I η η = extChartAt I (proj η) (proj η) := extChartAt_apply η η
  rw [hev.fderivWithin_eq (by
    change extChartAt I ξ ((extChartAt I η).symm (extChartAt I η η)) =
      extChartAt I (proj ξ) ((extChartAt I (proj η)).symm (extChartAt I η η))
    rw [extChartAt_apply, proj_extChartAt_symm η
      ((extChartAt I η).map_source (mem_extChartAt_source η))]), hpt]

/-- The differential of the deck involution of the orientation double cover is the identity of
the model vector space. -/
theorem mfderiv_deck (ξ : Cover I S) :
    (mfderiv I I (deck : Cover I S → Cover I S) ξ : E →L[ℝ] E) = ContinuousLinearMap.id ℝ E := by
  have hd : MDifferentiableAt I I (deck : Cover I S → Cover I S) ξ :=
    (contMDiff_deck (n := 1) ξ).mdifferentiableAt one_ne_zero
  have hp : MDifferentiableAt I I (proj : Cover I S → S) (deck ξ) :=
    (contMDiff_proj (n := 1) (deck ξ)).mdifferentiableAt one_ne_zero
  have h1 : mfderiv I I ((proj : Cover I S → S) ∘ deck) ξ =
      (mfderiv I I (proj : Cover I S → S) (deck ξ)).comp (mfderiv I I deck ξ) :=
    mfderiv_comp ξ hp hd
  have h2 : (proj : Cover I S → S) ∘ deck = proj := funext proj_deck
  rw [h2] at h1
  have key : ∀ P D P' : E →L[ℝ] E, P = ContinuousLinearMap.id ℝ E →
      P' = ContinuousLinearMap.id ℝ E → P = P'.comp D → D = ContinuousLinearMap.id ℝ E := by
    rintro P D P' rfl rfl h
    rw [ContinuousLinearMap.id_comp] at h
    exact h.symm
  exact key _ _ _ (mfderiv_proj ξ) (mfderiv_proj (deck ξ)) h1

/-! ### The tautological orientation -/

/-- The tautological orientation of the orientation double cover: at the point `ξ = (x, o)` it
is the local orientation `o`, the tangent space of the double cover at `ξ` and the tangent space
of the manifold at `x` being the same model vector space. -/
def orientation : Orientation I (Cover I S) where
  toFun ξ := (orient ξ : _root_.Orientation ℝ E (Fin (finrank ℝ E)))
  locally_const ξ₀ := by
    filter_upwards [sheet_mem_nhds ξ₀ (Filter.univ_mem (f := 𝓝 (proj ξ₀)))] with ξ hξ
    obtain ⟨-, A, hA, hAo⟩ := hξ
    have hA' : ∀ v : E, (A : E ≃ₗ[ℝ] E) v =
        tangentCoordChange I (proj ξ) (proj ξ₀) (proj ξ) v := hA
    refine ⟨(A : E ≃ₗ[ℝ] E), fun v => ?_, hAo⟩
    rw [tangentCoordChange_eq]
    exact hA' v

/-- The tautological orientation at a point is the local orientation that the point carries. -/
theorem orientation_toFun (ξ : Cover I S) :
    ((orientation (I := I) (S := S)).toFun ξ : _root_.Orientation ℝ E (Fin (finrank ℝ E))) =
      orient ξ := rfl

/-- The deck involution reverses the tautological orientation of the orientation double
cover. -/
theorem reverses_deck :
    (orientation (I := I) (S := S)).Reverses orientation (deck : Cover I S → Cover I S) := by
  unfold Orientation.Reverses
  rw [Orientation.preserves_iff]
  intro ξ
  refine ⟨LinearEquiv.refl ℝ E, fun v => ?_, ?_⟩
  · have h := mfderiv_deck (I := I) ξ
    exact (congrArg (fun L : E →L[ℝ] E => L v) h).symm
  · have h1 : _root_.Orientation.map (Fin (finrank ℝ E)) (LinearEquiv.refl ℝ E) (orient ξ) =
        orient ξ :=
      DFunLike.congr_fun (_root_.Orientation.map_refl (R := ℝ) (M := E) (Fin (finrank ℝ E))) _
    change _root_.Orientation.map (Fin (finrank ℝ E)) (LinearEquiv.refl ℝ E) (orient ξ) =
      -orient (deck ξ)
    rw [orient_deck]
    exact h1.trans (neg_neg (orient ξ)).symm

/-! ### Connectedness -/

/-- If the deck involution moves every point of a closed-open set out of it and every point of
its complement into it, the manifold is orientable: the set is the image of a continuous section
of the projection. -/
theorem isOrientableB_of_isClopen [FiniteDimensional ℝ E] {U : Set (Cover I S)}
    (hU : IsClopen U) (h1 : ∀ ξ ∈ U, deck ξ ∉ U) (h2 : ∀ ξ, ξ ∉ U → deck ξ ∈ U) :
    IsOrientableB I S := by
  have hex : ∀ x : S, ∃ ξ : Cover I S, ξ ∈ U ∧ proj ξ = x := fun x => by
    obtain ⟨ξ, rfl⟩ := surjective_proj (I := I) x
    by_cases hξ : ξ ∈ U
    · exact ⟨ξ, hξ, rfl⟩
    · exact ⟨deck ξ, h2 ξ hξ, proj_deck ξ⟩
  choose s hsU hs using hex
  have huniq : ∀ ξ ∈ U, s (proj ξ) = ξ := fun ξ hξ => by
    rcases eq_or_eq_deck_of_proj_eq (hs (proj ξ)) with h | h
    · exact h
    · exact absurd (h ▸ hsU (proj ξ)) (h1 ξ hξ)
  have hcont : Continuous s := by
    refine continuous_def.2 fun W hW => ?_
    have hWU : s ⁻¹' W = proj '' (W ∩ U) := by
      ext x
      constructor
      · intro hx
        exact ⟨s x, ⟨hx, hsU x⟩, hs x⟩
      · rintro ⟨ξ, ⟨hξW, hξU⟩, rfl⟩
        change s (proj ξ) ∈ W
        rw [huniq ξ hξU]
        exact hξW
    rw [hWU]
    exact isOpenMap_proj _ (hW.inter hU.isOpen)
  obtain ⟨o, -⟩ := exists_orientation_of_section hcont hs
  exact ⟨o⟩

/-- **The orientation double cover of a connected manifold that is not orientable is
connected.** -/
theorem connectedSpace_of_not_isOrientableB [FiniteDimensional ℝ E] [ConnectedSpace S]
    (h : ¬ IsOrientableB I S) : ConnectedSpace (Cover I S) := by
  have hne : Nonempty (Cover I S) := by
    obtain ⟨x⟩ := (inferInstance : Nonempty S)
    obtain ⟨ξ, -⟩ := surjective_proj (I := I) x
    exact ⟨ξ⟩
  have hpre : PreconnectedSpace (Cover I S) := by
    refine preconnectedSpace_iff_clopen.2 fun U hU => ?_
    -- the points whose fibre lies in `U`, and those whose fibre lies in the complement
    have hdeck : IsClopen (deck ⁻¹' U : Set (Cover I S)) := hU.preimage continuous_deck
    have hA : IsClopen (proj '' (U ∩ deck ⁻¹' U) : Set S) := by
      have hinv : ∀ ξ ∈ U ∩ deck ⁻¹' U, deck ξ ∈ U ∩ deck ⁻¹' U := fun ξ hξ =>
        ⟨hξ.2, by simpa [deck_deck] using hξ.1⟩
      refine ⟨?_, isOpenMap_proj _ (hU.isOpen.inter hdeck.isOpen)⟩
      rw [← isOpen_compl_iff, compl_image_proj hinv]
      exact isOpenMap_proj _ (hU.inter hdeck).isClosed.isOpen_compl
    have hB : IsClopen (proj '' (Uᶜ ∩ deck ⁻¹' Uᶜ) : Set S) := by
      have hinv : ∀ ξ ∈ Uᶜ ∩ deck ⁻¹' Uᶜ, deck ξ ∈ Uᶜ ∩ deck ⁻¹' Uᶜ := fun ξ hξ =>
        ⟨hξ.2, by simpa [deck_deck] using hξ.1⟩
      refine ⟨?_, isOpenMap_proj _ (hU.compl.isOpen.inter hdeck.compl.isOpen)⟩
      rw [← isOpen_compl_iff, compl_image_proj hinv]
      exact isOpenMap_proj _ (hU.compl.inter hdeck.compl).isClosed.isOpen_compl
    rcases isClopen_iff.1 hA with hA0 | hA1
    · rcases isClopen_iff.1 hB with hB0 | hB1
      · -- every fibre has one point in `U`: a section
        exfalso
        refine h (isOrientableB_of_isClopen hU (fun ξ hξ hd => ?_) fun ξ hξ => ?_)
        · have : proj ξ ∈ (proj '' (U ∩ deck ⁻¹' U) : Set S) := ⟨ξ, ⟨hξ, hd⟩, rfl⟩
          rw [hA0] at this
          exact this
        · by_contra hd
          have : proj ξ ∈ (proj '' (Uᶜ ∩ deck ⁻¹' Uᶜ) : Set S) := ⟨ξ, ⟨hξ, hd⟩, rfl⟩
          rw [hB0] at this
          exact this
      · -- every fibre lies in the complement
        refine Or.inl (eq_empty_iff_forall_notMem.2 fun ξ hξ => ?_)
        have hmem : proj ξ ∈ (proj '' (Uᶜ ∩ deck ⁻¹' Uᶜ) : Set S) := hB1 ▸ mem_univ _
        obtain ⟨η, ⟨hη1, hη2⟩, hηξ⟩ := hmem
        rcases eq_or_eq_deck_of_proj_eq hηξ with rfl | rfl
        · exact hη1 hξ
        · exact hη2 (by simpa [deck_deck] using hξ)
    · -- every fibre lies in `U`
      refine Or.inr (eq_univ_iff_forall.2 fun ξ => ?_)
      have hmem : proj ξ ∈ (proj '' (U ∩ deck ⁻¹' U) : Set S) := hA1 ▸ mem_univ _
      obtain ⟨η, ⟨hη1, hη2⟩, hηξ⟩ := hmem
      rcases eq_or_eq_deck_of_proj_eq hηξ with rfl | rfl
      · exact hη1
      · simpa [deck_deck] using hη2
  exact ⟨hne⟩

end TwistedIBundle.Cover

end Manifold

open Manifold Manifold.TwistedIBundle in
/-- **The oriented double cover of a surface.**  Let `M` be a σ-compact Hausdorff surface without
boundary over the half-plane model, with points in `Type`.  Its orientation double cover `F` is a
surface of the same kind which is oriented, with a smooth involution `τ` without fixed points
that reverses the orientation, and a projection `p : F → M` which is a covering map, a local
diffeomorphism and a proper map, and whose fibres are the orbits `{ξ, τ ξ}` of `τ`.

Over every orientable open subset `V` of `M` the covering is trivial: it has a continuous
section, and the part of `F` over `V` is the union of two disjoint open sets exchanged by `τ`.
Hence a preconnected open set `A` of `F` with a map to the plane, continuous on `A`, which takes
the same value at two points of `A` exactly when they lie in one orbit of `τ`, does not meet
`τ '' A`.  If `M` is connected and not orientable, `F` is connected. -/
theorem Surface.exists_orientation_double_cover (M : Type) [TopologicalSpace M] [T2Space M]
    [SigmaCompactSpace M] [ChartedSpace (EuclideanHalfSpace 2) M] [IsManifold (𝓡∂ 2) ∞ M]
    [BoundarylessManifold (𝓡∂ 2) M] :
    ∃ (F : Type) (_ : TopologicalSpace F) (_ : T2Space F) (_ : SigmaCompactSpace F)
      (_ : ChartedSpace (EuclideanHalfSpace 2) F) (_ : IsManifold (𝓡∂ 2) ∞ F)
      (_ : BoundarylessManifold (𝓡∂ 2) F) (o : Manifold.Orientation (𝓡∂ 2) F) (p : F → M)
      (τ : F → F),
      ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ p ∧ IsLocalDiffeomorph (𝓡∂ 2) (𝓡∂ 2) ∞ p ∧
        Function.Surjective p ∧ ContMDiff (𝓡∂ 2) (𝓡∂ 2) ∞ τ ∧ (∀ x, τ (τ x) = x) ∧
        (∀ x, τ x ≠ x) ∧ (∀ x, p (τ x) = p x) ∧ (∀ x y, p x = p y → y = x ∨ y = τ x) ∧
        (∀ K : Set M, IsCompact K → IsCompact (p ⁻¹' K)) ∧
        (∀ V : TopologicalSpace.Opens M, IsOrientableB (𝓡∂ 2) V →
          ∃ s : V → F, Continuous s ∧ ∀ x, p (s x) = x) ∧
        (∀ V : TopologicalSpace.Opens M, IsOrientableB (𝓡∂ 2) V →
          ∃ W : Set F, IsOpen W ∧ IsOpen (τ '' W) ∧ Disjoint W (τ '' W) ∧
            W ∪ τ '' W = p ⁻¹' (V : Set M)) ∧
        (∀ A : Set F, IsOpen A → IsPreconnected A →
          (∃ Φ : F → EuclideanSpace ℝ (Fin 2), ContinuousOn Φ A ∧
            ∀ x ∈ A, ∀ y ∈ A, (Φ x = Φ y ↔ y = x ∨ y = τ x)) → Disjoint A (τ '' A)) ∧
        IsCoveringMap p ∧ IsProperMap p ∧ o.Reverses o τ ∧
        (ConnectedSpace M → ¬ IsOrientableB (𝓡∂ 2) M → ConnectedSpace F) :=
  ⟨Cover (𝓡∂ 2) M, inferInstance, inferInstance, inferInstance, inferInstance, inferInstance,
    inferInstance, Cover.orientation, Cover.proj, Cover.deck, Cover.contMDiff_proj,
    Cover.isLocalDiffeomorph_proj, Cover.surjective_proj, Cover.contMDiff_deck, Cover.deck_deck,
    Cover.deck_ne, Cover.proj_deck, fun _ _ h => Cover.eq_or_eq_deck_of_proj_eq h.symm,
    fun _ hK => Cover.isCompact_preimage_proj hK,
    fun V ⟨oV⟩ => ⟨fun x => Cover.sectionOfOpens V oV x,
      (Cover.continuousOn_sectionOfOpens V oV).domRestrict,
      fun x => Cover.proj_sectionOfOpens V oV x⟩,
    fun V hV => Cover.exists_isOpen_sheets V hV,
    fun _ hA hAc ⟨_, hΦ, hinj⟩ => Cover.disjoint_image_deck_of_injective_plane hA hAc hΦ
      fun x hx y hy => (hinj x hx y hy).trans
        ⟨fun h => h.elim (fun h => h ▸ rfl) fun h => h ▸ (Cover.proj_deck x).symm,
          fun h => Cover.eq_or_eq_deck_of_proj_eq h.symm⟩,
    Cover.isCoveringMap_proj, Cover.isProperMap_proj, Cover.reverses_deck,
    fun _ h => Cover.connectedSpace_of_not_isOrientableB h⟩
