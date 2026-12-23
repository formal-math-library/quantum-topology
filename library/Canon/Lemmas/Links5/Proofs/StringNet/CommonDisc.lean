/-
Topological discs with one boundary are moved to one piecewise-linear disc.
-/
import Canon.Lemmas.BordismPresentation.StringNet.Cells.ChartDisc
import Canon.Lemmas.Links5.Proofs.StringNet.Orientation
import Canon.Other.Proofs.Lemmas.Manifold.Surface.Adapted.PlaneDiscTheorem
import Canon.Other.Proofs.Lemmas.Manifold.Surface.DiscNeighbourhood
import Canon.Other.Proofs.Lemmas.QuantumInvariant.StringNet.Position.Moves

/-!
# Discs with one boundary become one piecewise-linear disc

Topological discs of an oriented piecewise-linear surface with the same image and the same values on
the sides of the square are moved to one piecewise-linear disc, by families of moves that end in the
same map outside the discs. One of them extends to a plane in the surface. In this plane the others
are changes of the square inside, and the disc theorem carries the square to a small
piecewise-linear disc.

## Main results

* `Links5.StringNet.exists_isOpenEmbedding_eqOn_unitSquare`: a disc in a surface extends to a plane.
* `Links5.StringNet.isMoveFamily_of_isPlaneMotion`: motions of a plane in a surface.
* `Links5.StringNet.exists_isPlaneMotion_disc`: the square is moved to a piecewise-linear disc.
* `Links5.StringNet.exists_common_disc`: discs with one boundary are moved to one disc.
-/

open Set Filter Topology Function TopologicalSpace
open scoped Manifold

noncomputable section

namespace Links5.StringNet

open BordismPresentation.StringNet (SurfaceOrientation IsEmbeddedDisc unitSquare openUnitSquare)
open BordismPresentation.StringNets (squareCentre squareCentre_mem isCompact_unitSquare
  isPiece_unitSquare interior_unitSquare openUnitSquare_subset isOpen_openUnitSquare)
open Canon (IsPlaneMotion)
open Canon.StringNet (IsEmbeddedSquare IsMoveFamily chartTransfer)

universe s

variable {S : Type s} [TopologicalSpace S] [ChartedSpace ℂ S]

/-- A compact part of a surface lies in an open part with a countable base. -/
theorem exists_isOpen_secondCountableTopology {K : Set S} (hK : IsCompact K) :
    ∃ O : Set S, IsOpen O ∧ K ⊆ O ∧ SecondCountableTopology O := by
  obtain ⟨t, ht⟩ := hK.elim_finite_subcover (fun x : S => (chartAt ℂ x).source)
    (fun x => (chartAt ℂ x).open_source) fun x _ => mem_iUnion.2 ⟨x, mem_chart_source ℂ x⟩
  refine ⟨_, isOpen_biUnion fun x _ => (chartAt ℂ x).open_source, ht, ?_⟩
  set O := ⋃ x ∈ t, (chartAt ℂ x).source
  have h : ∀ x : t, SecondCountableTopology ((Subtype.val : O → S) ⁻¹' (chartAt ℂ x.1).source) :=
    fun x => by
      have := (chartAt ℂ x.1).secondCountableTopology_source
      exact ((IsInducing.subtypeVal.comp IsInducing.subtypeVal).codRestrict
        (s := (chartAt ℂ x.1).source) fun y => y.2).secondCountableTopology
  refine secondCountableTopology_of_countable_cover
    (fun x : t => (chartAt ℂ x.1).open_source.preimage continuous_subtype_val)
    (eq_univ_of_forall fun y => ?_)
  obtain ⟨x, hx, hy⟩ := mem_iUnion₂.1 y.2
  exact mem_iUnion.2 ⟨⟨x, hx⟩, hy⟩

/-- **A disc in a surface extends to a plane** in every open set around it. -/
theorem exists_isOpenEmbedding_eqOn_unitSquare [T2Space S] {U : Set S} (hU : IsOpen U) {h : ℂ → S}
    (hc : ContinuousOn h unitSquare) (hi : InjOn h unitSquare) (hm : MapsTo h unitSquare U) :
    ∃ P : ℂ → S, IsOpenEmbedding P ∧ EqOn P h unitSquare ∧ range P ⊆ U := by
  classical
  obtain ⟨O, hO, hKO, hsc⟩ := exists_isOpen_secondCountableTopology
    (isCompact_unitSquare.image_of_continuousOn hc)
  obtain ⟨φ, -, hφ, -⟩ := exists_homeomorph_image_interior_closure_frontier_eq_unitBall
    isPiece_unitSquare.convex ⟨squareCentre, by
      rw [interior_unitSquare]
      exact squareCentre_mem⟩ isCompact_unitSquare.isBounded
  rw [isCompact_unitSquare.isClosed.closure_eq] at hφ
  have hφm : MapsTo φ.symm (Metric.closedBall 0 1) unitSquare := fun z hz => by
    obtain ⟨x, hx, rfl⟩ := hφ.symm.le hz
    simpa using hx
  have hmem : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, h (φ.symm z) ∈ O := fun z hz =>
    hKO (mem_image_of_mem h (hφm hz))
  let g : ℂ → O := fun z => if hz : z ∈ Metric.closedBall (0 : ℂ) 1 then ⟨_, hmem z hz⟩ else
    ⟨_, hmem 0 (Metric.mem_closedBall_self zero_le_one)⟩
  have hg : ∀ z ∈ Metric.closedBall (0 : ℂ) 1, (g z : S) = h (φ.symm z) := fun z hz => by
    simp only [g, dif_pos hz]
  have hgd : Canon.IsDiscMap g := by
    refine ⟨IsInducing.subtypeVal.continuousOn_iff.2 ?_, fun z hz w hw e => ?_⟩
    · exact (hc.comp φ.symm.continuous.continuousOn hφm).congr hg
    · refine φ.symm.injective (hi (hφm hz) (hφm hw) ?_)
      rw [← hg z hz, ← hg w hw, e]
  have hS : Canon.HasPlaneCharts S := fun x => ⟨chartAt ℂ x, mem_chart_source ℂ x⟩
  obtain ⟨Ψ, hΨ, hsub, hΨU⟩ := hgd.exists_isOpenEmbedding_plane (hS.subtype hO)
    (hU.preimage continuous_subtype_val) (by
      rintro _ ⟨z, hz, rfl⟩
      rw [mem_preimage, hg z hz]
      exact hm (hφm hz))
  have hΨS : IsOpenEmbedding (Subtype.val ∘ Ψ) := hO.isOpenEmbedding_subtypeVal.comp hΨ
  set Q := hΨS.toOpenPartialHomeomorph
  have hQ : MapsTo h unitSquare Q.target := fun z hz => by
    obtain ⟨w, hw⟩ := hsub (mem_image_of_mem g (hφ.le (mem_image_of_mem φ hz)))
    rw [IsOpenEmbedding.toOpenPartialHomeomorph_target]
    refine ⟨w, ?_⟩
    rw [comp_apply, hw, hg _ (hφ.le (mem_image_of_mem φ hz)), φ.symm_apply_apply]
  obtain ⟨E, hE, hEe⟩ := Canon.exists_isOpenEmbedding_eqOn_convex isPiece_unitSquare.convex
    isCompact_unitSquare ⟨squareCentre, by
      rw [interior_unitSquare]
      exact squareCentre_mem⟩ (Q.continuousOn_symm.comp hc hQ) (Q.symm.injOn.comp hi hQ)
  refine ⟨Subtype.val ∘ Ψ ∘ E, hΨS.comp hE, fun z hz => ?_, ?_⟩
  · have := Q.right_inv (hQ hz)
    rw [← comp_assoc, comp_apply, hEe hz]
    exact this
  · rintro _ ⟨z, rfl⟩
    exact hΨU (mem_range_self _)

omit [ChartedSpace ℂ S] in
/-- A compactly supported motion of the plane, carried into a part of a surface by a positive chart
defined on the whole plane, is a family of moves. -/
theorem isMoveFamily_of_isPlaneMotion [T2Space S] {o : Canon.SurfaceOrientation S}
    {U : Set S} {P : OpenPartialHomeomorph ℂ S} (hsrc : P.source = univ)
    (hP : ∀ z, o.IsPositiveAt P z) (hU : P.target ⊆ U) {τ : unitInterval → ℂ → ℂ}
    (hτ : IsPlaneMotion univ τ) :
    IsMoveFamily o U ∅ fun t => chartTransfer P (τ (projIcc 0 1 zero_le_one t)) := by
  obtain ⟨K, hK, -, hKf⟩ := hτ.exists_support
  have hs : K ⊆ P.source := hsrc ▸ subset_univ K
  exact Canon.StringNet.exists_isMoveFamily_chartTransfer P (fun z _ => hP z) hs hK
    (by
      rintro _ ⟨z, hz, rfl⟩
      exact ⟨hU (P.map_source (hs hz)), notMem_empty _⟩)
    (hτ.continuous.comp (((continuous_projIcc (h := zero_le_one (α := ℝ))).comp
      continuous_fst).prodMk continuous_snd))
    (fun t => (hτ.bijective _).1) (fun z => by simpa using hτ.zero z) fun t z hz => hKf _ z hz

/-- An injective continuous map of the square into itself that fixes the sides extends by the
identity to a homeomorphism of the plane. -/
theorem exists_homeomorph_of_unitSquare {k : ℂ → ℂ} (hc : ContinuousOn k unitSquare)
    (hi : InjOn k unitSquare) (hm : MapsTo k unitSquare unitSquare)
    (hf : ∀ z ∈ unitSquare \ openUnitSquare, k z = z) :
    ∃ K : ℂ ≃ₜ ℂ, EqOn K k unitSquare ∧ ∀ z ∉ unitSquare, K z = z := by
  classical
  have hcl : IsClosed unitSquare := isCompact_unitSquare.isClosed
  have hfix : ∀ z ∉ unitSquare, unitSquare.piecewise k id z = z := fun z hz =>
    piecewise_eq_of_notMem _ _ _ hz
  have hKc : Continuous (unitSquare.piecewise k id) := by
    refine continuous_piecewise (fun z hz => ?_) (by rwa [hcl.closure_eq])
      continuous_id.continuousOn
    rw [hcl.frontier_eq, interior_unitSquare] at hz
    exact hf z hz
  have hKi : Injective (unitSquare.piecewise k id) :=
    (injective_piecewise_iff _).2 ⟨hi, injective_id.injOn, fun x hx y hy e =>
      hy (show id y ∈ unitSquare from e ▸ hm hx)⟩
  have hb := Canon.bijective_of_fix_off_compact hKc hKi isCompact_unitSquare hfix
  exact ⟨IsHomeomorph.homeomorph (unitSquare.piecewise k id) ⟨hKc, fun V hV =>
    Canon.isOpen_image_of_continuousOn_injOn hV hKc.continuousOn hb.1.injOn, hb⟩,
    fun z hz => piecewise_eq_of_mem _ _ _ hz, hfix⟩

variable [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] {σ : SurfaceOrientation S} {U : Set S}

omit [HasGroupoid S (PL.plGroupoid 𝓘(ℝ, ℂ))] in
/-- A disc in an oriented surface extends to a positive plane in every open set around it. -/
theorem exists_isOpenEmbedding_isPositiveAt (hU : IsOpen U) {h : ℂ → S}
    (hh : IsEmbeddedSquare (topOrientation σ) U h) :
    ∃ P : ℂ → S, IsOpenEmbedding P ∧ EqOn P h unitSquare ∧ range P ⊆ U ∧
      ∀ z, (topOrientation σ).IsPositiveAt P z := by
  have := σ.t2Space
  obtain ⟨P, hP, hPh, hPU⟩ := exists_isOpenEmbedding_eqOn_unitSquare hU hh.continuousOn hh.injOn
    hh.mapsTo
  exact ⟨P, hP, hPh, hPU, fun z => Canon.SurfaceOrientation.IsPositiveAt.of_isPreconnected
    isOpen_univ isPreconnected_univ hP.continuous.continuousOn hP.injective.injOn
    (fun _ _ => mem_manifoldInterior _) (mem_univ squareCentre) (mem_univ z)
    ((hh.positive _ squareCentre_mem).congr (eventually_of_mem
      (isOpen_openUnitSquare.mem_nhds squareCentre_mem) fun z hz =>
        (hPh (openUnitSquare_subset hz)).symm))⟩

/-- A motion of a positive plane in the surface carries the square onto a piecewise-linear disc. -/
theorem exists_isPlaneMotion_disc {P : ℂ → S} (hP : IsOpenEmbedding P)
    (hpos : ∀ z, (topOrientation σ).IsPositiveAt P z) :
    ∃ (τ : unitInterval → ℂ → ℂ) (g : ℂ → S), IsPlaneMotion univ τ ∧
      IsEmbeddedDisc σ (range P) g ∧ ∀ z ∈ unitSquare, P (τ 1 z) = g z := by
  have := σ.t2Space
  set Q := hP.toOpenPartialHomeomorph P
  have hQt : Q.target = range P := hP.toOpenPartialHomeomorph_target P
  obtain ⟨G, -, -, hGO, hG⟩ := BordismPresentation.StringNets.exists_chartDisc (σ := σ)
    (hP.isOpen_range.mem_nhds (mem_range_self (0 : ℂ))) isCompact_unitSquare squareCentre
  let b : ℂ →ᵃ[ℝ] ℂ := AffineMap.const ℝ ℂ squareCentre + ((1 / 8 : ℝ) • LinearMap.id).toAffineMap
  have hb : ∀ z, b z = (1 / 8 : ℂ) * z + squareCentre := fun z => by
    simp [b]
    ring
  have hbm : ∀ z ∈ Metric.closedBall (0 : ℂ) 2, b z ∈ openUnitSquare := fun z hz => by
    have h1 := abs_le.1 ((Complex.abs_re_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    have h2 := abs_le.1 ((Complex.abs_im_le_norm z).trans (mem_closedBall_zero_iff.1 hz))
    have h3 : b z = ⟨z.re / 8 + 1 / 2, z.im / 8 + 1 / 2⟩ := by
      rw [hb]
      apply Complex.ext <;> simp [squareCentre] <;> ring
    rw [h3]
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩
  have hsq : unitSquare ⊆ Metric.closedBall (0 : ℂ) (3 / 2) := fun z hz => by
    rw [mem_closedBall_zero_iff, ← sq_le_sq₀ (norm_nonneg z) (by norm_num), Complex.sq_norm,
      Complex.normSq_apply]
    nlinarith [hz.1.1, hz.1.2, hz.2.1, hz.2.2]
  have hsq2 : unitSquare ⊆ Metric.closedBall (0 : ℂ) 2 :=
    hsq.trans (Metric.closedBall_subset_closedBall (by norm_num))
  have hGd := isEmbeddedSquare (hG (AffineMap.id ℝ ℂ) (by simp) (mapsTo_id _))
  have hGc : ContinuousOn G unitSquare := hGd.continuousOn
  have hGi : InjOn G unitSquare := hGd.injOn
  have hbo : MapsTo b (Metric.closedBall 0 2) unitSquare := fun z hz =>
    openUnitSquare_subset (hbm z hz)
  have hbc : Continuous b := b.continuous_of_finiteDimensional
  have hbi : Injective b := fun z w e => by simpa [hb] using e
  have hGQ : MapsTo G unitSquare Q.target := fun z hz => hQt ▸ hGO hz
  obtain ⟨τ, hτ, hτG⟩ := Canon.exists_planeMotion_discs (e := id) (e' := Q.symm ∘ G ∘ b)
    continuousOn_id (injOn_id _) (fun w _ => Canon.isPlaneOrientationPreservingAt_id w)
    (Q.continuousOn_symm.comp (hGc.comp hbc.continuousOn hbo) fun z hz => hGQ (hbo hz))
    (Q.symm.injOn.comp (hGi.comp hbi.injOn hbo) fun z hz => hGQ (hbo hz)) fun w hw => by
      have hw' := hbm w (Metric.ball_subset_closedBall hw)
      refine Canon.SurfaceOrientation.isPlaneOrientationPreservingAt_chart_comp
        (o := topOrientation σ) (e := Q.symm) (h := G ∘ b) (hpos _) ?_
        (hGQ (openUnitSquare_subset hw'))
      refine Canon.SurfaceOrientation.IsPositiveAt.comp (hGd.positive _ hw') ?_ hbc.continuousAt
        (isOpen_openUnitSquare.mem_nhds hw') (hGc.mono openUnitSquare_subset)
        (hGi.mono openUnitSquare_subset)
      exact (Canon.isPlaneOrientationPreservingAt_affine (a := 1 / 8) (by norm_num) squareCentre
        w).congr (Eventually.of_forall fun z => (hb z).symm)
  refine ⟨τ, G ∘ b, hτ, hG b (by simp [b, LinearMap.det_smul]) fun z hz => hbo (hsq2 hz),
    fun z hz => ?_⟩
  have e := hτG z (hsq hz)
  rw [id] at e
  rw [e]
  exact Q.right_inv (hGQ (hbo (hsq2 hz)))

/-- **Discs with one boundary become one piecewise-linear disc.**  Topological discs with the same
image and the same values on the sides are moved to one piecewise-linear disc, up to given
homeomorphisms `κ i` of the square that fix its sides. Outside the discs all moves end in the same
map, and outside `U` they do nothing. -/
theorem exists_common_disc (hU : IsOpen U) {n : ℕ} (i₀ : Fin n) {h : Fin n → ℂ → S}
    (hh : ∀ i, IsEmbeddedSquare (topOrientation σ) U (h i))
    (hside : ∀ i j, EqOn (h i) (h j) (unitSquare \ openUnitSquare))
    (himage : ∀ i j, h i '' unitSquare = h j '' unitSquare) {κ : Fin n → ℂ ≃ₜ ℂ}
    (hκ : ∀ i, ∀ z ∉ openUnitSquare, κ i z = z) :
    ∃ (g : ℂ → S) (H : Fin n → ℝ → S → S), IsEmbeddedDisc σ U g ∧
      (∀ i, IsMoveFamily (topOrientation σ) U ∅ (H i)) ∧ (∀ i t, ∀ x ∉ U, H i t x = x) ∧
      (∀ i, ∀ z ∈ unitSquare, H i 1 (h i z) = g (κ i z)) ∧
      ∀ i j, ∀ x ∉ h i₀ '' unitSquare, H i 1 x = H j 1 x := by
  have := σ.t2Space
  -- a plane around the disc
  obtain ⟨P, hP, hPh, hPU, hpos⟩ := exists_isOpenEmbedding_isPositiveAt hU (hh i₀)
  set Q := hP.toOpenPartialHomeomorph P
  have hQt : Q.target = range P := hP.toOpenPartialHomeomorph_target P
  have hQs : ∀ z, Q.symm (P z) = z := fun z => Q.left_inv (mem_univ z)
  -- a piecewise-linear disc in the plane, moved onto the square
  obtain ⟨τ, g, hτ, hg, hτg⟩ := exists_isPlaneMotion_disc hP hpos
  -- the changes of the square
  have hk : ∀ i, ∃ K : ℂ ≃ₜ ℂ, (∀ z ∈ unitSquare, P (K z) = h i z) ∧ ∀ z ∉ unitSquare, K z = z := by
    intro i
    have hm : ∀ z ∈ unitSquare, ∃ w ∈ unitSquare, P w = h i z := fun z hz => by
      obtain ⟨w, hw, e⟩ := (himage i i₀).le (mem_image_of_mem (h i) hz)
      exact ⟨w, hw, (hPh hw).trans e⟩
    have hmt : MapsTo (h i) unitSquare Q.target := fun z hz => by
      obtain ⟨w, hw, e⟩ := hm z hz
      exact hQt ▸ ⟨w, e⟩
    obtain ⟨K, hK, hKf⟩ := exists_homeomorph_of_unitSquare
      (Q.continuousOn_symm.comp (hh i).continuousOn hmt) (Q.symm.injOn.comp (hh i).injOn hmt)
      (fun z hz => by
        obtain ⟨w, hw, e⟩ := hm z hz
        rw [comp_apply, ← e, hQs]
        exact hw)
      fun z hz => by rw [comp_apply, hside i i₀ hz, ← hPh hz.1, hQs]
    exact ⟨K, fun z hz => by rw [hK hz]; exact Q.right_inv (hmt hz), hKf⟩
  choose K hK hKf using hk
  have hKs : ∀ i, ∀ z ∉ unitSquare, (K i).symm z = z := fun i z hz => by
    rw [(K i).symm_apply_eq, hKf i z hz]
  have hκf : ∀ i, ∀ z ∉ unitSquare, κ i z = z := fun i z hz =>
    hκ i z fun hz' => hz (openUnitSquare_subset hz')
  have hκm : ∀ i, ∀ z ∈ unitSquare, κ i z ∈ unitSquare := fun i z hz => by
    by_contra hne
    exact hne (by rwa [(κ i).injective (hκf i _ hne)])
  -- the motions
  obtain ⟨A, hA, -, hAf⟩ := hτ.exists_support
  obtain ⟨r, hr⟩ := (hA.union isCompact_unitSquare).isBounded.subset_closedBall 0
  have hρ : ∀ i, ∃ ρ, IsPlaneMotion univ ρ ∧ ρ 1 = fun z => τ 1 (κ i ((K i).symm z)) := fun i =>
    Canon.exists_motion_of_bijective (a := 0) (r := r)
      ((hτ.continuous.comp (Continuous.prodMk_right 1)).comp
        ((κ i).continuous.comp (K i).symm.continuous))
      ((hτ.bijective 1).comp ((κ i).bijective.comp (K i).symm.bijective))
      (fun z hz => by
        rw [sub_zero] at hz
        have hz' : z ∉ A ∪ unitSquare := fun hm =>
          absurd (mem_closedBall_zero_iff.1 (hr hm)) (not_le.2 hz)
        rw [mem_union, not_or] at hz'
        show τ 1 (κ i ((K i).symm z)) = z
        rw [hKs i z hz'.2, hκf i z hz'.2, hAf 1 z hz'.1])
      (subset_univ _)
  choose ρ hρ hρ1 using hρ
  have hH : ∀ i z, chartTransfer Q (ρ i (projIcc 0 1 zero_le_one (1 : ℝ))) (P z) =
      P (τ 1 (κ i ((K i).symm z))) := fun i z => by
    refine (Canon.StringNet.chartTransfer_apply Q (mem_univ z)).trans ?_
    rw [projIcc_right, show ρ i ⟨1, _⟩ = _ from hρ1 i]
    rfl
  refine ⟨g, fun i t => chartTransfer Q (ρ i (projIcc 0 1 zero_le_one t)), hg.mono hPU, fun i =>
    isMoveFamily_of_isPlaneMotion rfl hpos (hQt ▸ hPU) (hρ i), fun i t x hx =>
      if_neg fun h => hx (hPU (hQt ▸ h)), fun i z hz => ?_, fun i j x hx => ?_⟩
  · show chartTransfer _ _ (h i z) = _
    rw [← hK i z hz, hH, (K i).symm_apply_apply]
    exact hτg _ (hκm i z hz)
  · by_cases hxP : x ∈ range P
    · obtain ⟨w, rfl⟩ := hxP
      have hw : w ∉ unitSquare := fun hw => hx ⟨w, hw, (hPh hw).symm⟩
      show chartTransfer _ _ _ = chartTransfer _ _ _
      rw [hH, hH, hKs i w hw, hKs j w hw, hκf i w hw, hκf j w hw]
    · rw [← hQt] at hxP
      exact (if_neg hxP).trans (if_neg hxP).symm

end Links5.StringNet

end
