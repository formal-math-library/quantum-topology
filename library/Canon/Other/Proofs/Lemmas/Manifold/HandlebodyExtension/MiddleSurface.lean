import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.CuttingTransport
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.OfSlabs
import Canon.Other.Proofs.Lemmas.Manifold.MorseFlow.Handlebody.Complement
import Canon.Other.Proofs.Lemmas.Manifold.Surgery.Layered.Setting
import Canon.Other.Proofs.Lemmas.Manifold.SubtypeHalfSpaceChart

/-!
# The side below a middle surface can be cut into a ball along the cores

Below a time above all tubes the slabs of the saddles of index one leave a closed ball, so the side
below a middle surface has a cutting map along the cores of its saddle bands.

## Main results

* `HeegaardFlow.MiddleSurface.isTopologicalManifoldWithBoundary_sideBelow`;
* `HeegaardFlow.MiddleSurface.SaddleBands.nonempty_cuttingMap`.
-/

noncomputable section

open Set Filter Function Real Metric Topology
open scoped Manifold ContDiff Topology

namespace Canon.HeegaardFlow.MiddleSurface

variable {M : ClosedOrientedManifold 3} {H : HeegaardFlow M} (m : H.MiddleSurface)

/-- Near a level of the collar a chart shows the side below as a half-space. -/
theorem exists_chart_sideBelow (c : ℝ) (p : m.surface.carrier) (t : ℝ) :
    ∃ Ψ : OpenPartialHomeomorph M.carrier (EuclideanSpace ℝ (Fin 3)),
      m.collar (p, t) ∈ Ψ.source ∧ Ψ (m.collar (p, t)) 0 = c - t ∧
        ∀ x ∈ Ψ.source, x ∈ m.sideBelow c ↔ 0 ≤ Ψ x 0 := by
  have := m.connectedSpace
  have : Nonempty (m.surface.carrier × ℝ) := ⟨(p, t)⟩
  have hemb : IsOpenEmbedding m.collar := IsLocalHomeomorph.isOpenEmbedding_of_injective
    m.isLocalDiffeomorph.isLocalHomeomorph m.injective
  set K := hemb.toOpenPartialHomeomorph m.collar
  let L : EuclideanSpace ℝ (Fin 2) × ℝ ≃ₜ EuclideanSpace ℝ (Fin 3) :=
    { toFun := fun a => !₂[c - a.2, a.1 0, a.1 1]
      invFun := fun v => (!₂[v 1, v 2], c - v 0)
      left_inv := fun a => Prod.ext (PiLp.ext fun l => by fin_cases l <;> simp) (by simp)
      right_inv := fun v => PiLp.ext fun l => by fin_cases l <;> simp
      continuous_toFun := by fun_prop
      continuous_invFun := by fun_prop }
  set Ψ := (K.symm.trans ((chartAt (EuclideanSpace ℝ (Fin 2)) p).prod
    (OpenPartialHomeomorph.refl ℝ))).trans L.toOpenPartialHomeomorph
  have hK : ∀ a, K.symm (m.collar a) = a := fun a =>
    hemb.toOpenPartialHomeomorph_left_inv m.collar
  have hsrc : ∀ x ∈ Ψ.source, ∃ a : m.surface.carrier × ℝ, m.collar a = x ∧ Ψ x 0 = c - a.2 := by
    intro x hx
    simp only [Ψ, OpenPartialHomeomorph.trans_source, mem_inter_iff] at hx
    obtain ⟨a, rfl⟩ : x ∈ range m.collar := by simpa [K] using hx.1.1
    exact ⟨a, rfl, by simp [Ψ, L, hK]⟩
  refine ⟨Ψ, ?_, by simp [Ψ, L, hK], fun x hx => ?_⟩
  · simp [Ψ, hK, K]
  · obtain ⟨a, rfl, ha⟩ := hsrc x hx
    rw [m.collar_mem_sideBelow_iff, ha, sub_nonneg]

/-- The side below a time is a manifold with boundary, its boundary the level of that time. -/
theorem isTopologicalManifoldWithBoundary_sideBelow (c : ℝ) :
    IsTopologicalManifoldWithBoundary 3 (m.sideBelow c) ∧
      Subtype.val '' manifoldBoundary 3 (m.sideBelow c) = m.collar '' (univ ×ˢ {c}) := by
  have : SecondCountableTopology M.carrier :=
    ChartedSpace.secondCountable_of_sigmaCompact (EuclideanSpace ℝ (Fin 3)) M.carrier
  have hlev : ∀ (p : m.surface.carrier) (t : ℝ) (ht : t ≤ c),
      ∃ e : OpenPartialHomeomorph (m.sideBelow c) (EuclideanHalfSpace 3),
        (⟨m.collar (p, t), m.collar_mem_sideBelow_iff.2 ht⟩ : m.sideBelow c) ∈ e.source ∧
        (e ⟨m.collar (p, t), m.collar_mem_sideBelow_iff.2 ht⟩).val 0 = c - t := fun p t ht => by
    obtain ⟨Ψ, h1, h2, h3⟩ := m.exists_chart_sideBelow c p t
    obtain ⟨e, he, he'⟩ := exists_subtype_halfSpace_chart Ψ h3
      (x := ⟨m.collar (p, t), m.collar_mem_sideBelow_iff.2 ht⟩) h1
    exact ⟨e, he, by rw [he']; exact h2⟩
  have hint : ∀ x : m.sideBelow c, (x : M.carrier) ∈ H.lowGraph →
      x ∈ manifoldInterior 3 (m.sideBelow c) := fun x hx => by
    let O : TopologicalSpace.Opens M.carrier :=
      ⟨H.lowGraph ∪ m.collar '' (univ ×ˢ Iio c), m.isOpen_lowSide_shift c⟩
    have hsub : (O : Set M.carrier) ⊆ m.sideBelow c :=
      union_subset_union subset_rfl (image_mono (prod_mono subset_rfl Iio_subset_Iic_self))
    have : Nonempty O := ⟨⟨x, .inl hx⟩⟩
    let j : O → m.sideBelow c := fun z => ⟨z, hsub z.2⟩
    have hj : IsOpenEmbedding j := ⟨IsEmbedding.subtypeVal.codRestrict _ fun z => hsub z.2, by
      convert O.isOpen.preimage (continuous_subtype_val (p := (· ∈ m.sideBelow c))) using 1
      ext y
      exact ⟨fun ⟨z, hz⟩ => hz ▸ z.2, fun hy => ⟨⟨y, hy⟩, rfl⟩⟩⟩
    refine ⟨((hj.toOpenPartialHomeomorph j).symm.trans
      (O.openPartialHomeomorphSubtypeCoe this)).trans
      (chartAt (EuclideanSpace ℝ (Fin 3)) (x : M.carrier)), ?_⟩
    have hjx : (hj.toOpenPartialHomeomorph j).symm x = ⟨x, .inl hx⟩ := by
      conv_lhs => rw [show x = j ⟨x, .inl hx⟩ from rfl]
      exact hj.toOpenPartialHomeomorph_left_inv j
    simp only [OpenPartialHomeomorph.trans_source, mem_inter_iff, mem_preimage,
      OpenPartialHomeomorph.coe_trans, comp_apply, hjx]
    exact ⟨⟨⟨⟨x, .inl hx⟩, trivial, rfl⟩, trivial⟩, mem_chart_source _ _⟩
  refine ⟨⟨inferInstance, inferInstance, fun x => ?_⟩, subset_antisymm ?_ ?_⟩
  · rcases x.2 with hx | ⟨⟨p, t⟩, ⟨-, ht⟩, e'⟩
    · exact exists_halfSpace_chart_of_mem_manifoldInterior (hint x hx)
    · obtain ⟨e, he, -⟩ := hlev p t ht
      exact ⟨e, by convert he using 1; exact Subtype.ext e'.symm⟩
  · rintro _ ⟨x, hx, rfl⟩
    rcases x.2 with hx' | ⟨⟨p, t⟩, ⟨-, ht⟩, e'⟩
    · exact absurd (hint x hx') hx
    · obtain ⟨e, he, he0⟩ := hlev p t ht
      have hxe : x = ⟨m.collar (p, t), m.collar_mem_sideBelow_iff.2 ht⟩ := Subtype.ext e'.symm
      rw [hxe, OpenPartialHomeomorph.mem_manifoldBoundary_iff e he,
        mem_manifoldBoundary_halfSpace_iff, he0, sub_eq_zero] at hx
      exact ⟨(p, c), ⟨trivial, rfl⟩, hx ▸ e'⟩
  · rintro _ ⟨⟨p, t⟩, ⟨-, rfl : t = c⟩, rfl⟩
    refine ⟨⟨m.collar (p, t), m.collar_mem_sideBelow_iff.2 le_rfl⟩, ?_, rfl⟩
    obtain ⟨e, he, he0⟩ := hlev p t le_rfl
    rw [OpenPartialHomeomorph.mem_manifoldBoundary_iff e he, mem_manifoldBoundary_halfSpace_iff,
      he0, sub_self]

variable {m}

namespace SaddleBands

variable (B : m.SaddleBands) {c : ℝ} (hc : B.IsAboveTubes c)
include hc

/-- A slab meets the level just over its rim. -/
theorem slab_mem_level_iff (q : H.zeros 1) (w : SlabDomain) :
    B.slab q c w ∈ m.collar '' (univ ×ˢ {c}) ↔ ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 := by
  have := m.connectedSpace
  by_cases hz : (w.1 : EuclideanSpace ℝ (Fin 2)) = 0
  · refine iff_of_false (fun ⟨a, _, e⟩ => ?_) (by simp [hz])
    exact (m.mem_range_iff.1 (e ▸ mem_range_self a)).1 (B.slab_mem_lowGraph q c hz)
  have hT : 0 < c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1) :=
    sub_pos.2 (hc q _ _ (B.abs_slabLevel_le_thickness w) (B.norm_rimVector q hz))
  rw [B.slab_eq_collar q c hz]
  simp only [m.injective.mem_set_image, mem_prod, mem_univ, true_and, mem_singleton_iff]
  by_cases h : ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ ≤ 1 / 2
  · refine iff_of_false (fun e => ?_) (by linarith)
    linarith [B.slabTime_nonpos_of_le q (c := c) h]
  · rw [slabTime, if_neg h]
    refine ⟨fun e => ?_, fun e => by rw [e]; ring⟩
    have := mul_right_cancel₀ hT.ne'
      ((by linarith : (2 * ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ - 1) *
        (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1)) =
          1 * (c - B.tubeTime q (B.slabLevel w) (B.rimVector q w.1))))
    linarith

omit hc in
/-- The middle of the rim of a slab is the core, at the time of the level. -/
theorem image_slab_rim (q : H.zeros 1) :
    B.slab q c '' {w | ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 ∧ (w.2 : ℝ) = 0} =
      (fun p => m.collar (p, c)) '' (B.core q).range := by
  have hr := B.radius_pos q
  have hval : ∀ w : SlabDomain, ‖(w.1 : EuclideanSpace ℝ (Fin 2))‖ = 1 → (w.2 : ℝ) = 0 →
      B.slab q c w = m.collar (m.foot (B.chartPoint q 0 (B.rimVector q w.1)), c) := by
    intro w hn hs
    have hz : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun e => by simp [e] at hn
    have hl : B.slabLevel w = 0 := by simp [slabLevel, hs]
    rw [B.slab_eq_collar q c hz, hl, slabTime, if_neg (by rw [hn]; norm_num), hl, hn]
    congr 2
    ring
  ext x
  constructor
  · rintro ⟨w, ⟨hn, hs⟩, rfl⟩
    have hz : (w.1 : EuclideanSpace ℝ (Fin 2)) ≠ 0 := fun e => by simp [e] at hn
    obtain ⟨a, ha⟩ := exists_saddleTube_eq_axialPoint (η := B.thickness) (σ := 0) hr
      (by simp [B.thickness_pos.le]) B.thickness_pos (B.norm_rimVector q hz)
    rw [zero_div, tan_zero] at ha
    refine ⟨_, ⟨a, rfl⟩, ?_⟩
    rw [hval w hn hs, chartPoint, ← ha]
    rfl
  · rintro ⟨_, ⟨a, rfl⟩, rfl⟩
    set v : EuclideanSpace ℝ (Fin 2) :=
      !₂[saddleTube (B.radius q) B.thickness (a, 0) 1, saddleTube (B.radius q) B.thickness (a, 0) 2]
    have hv : saddleTube (B.radius q) B.thickness (a, 0) = axialPoint 0 v := by
      ext l; fin_cases l <;> simp [saddleTube, axialPoint, v]
    have hvn : ‖v‖ = B.radius q / 2 := by
      rw [EuclideanSpace.norm_eq, Fin.sum_univ_two,
        sqrt_eq_iff_eq_sq (by positivity) (by positivity)]
      simp only [v, saddleTube, norm_eq_abs, sq_abs, Matrix.cons_val_zero, Matrix.cons_val_one]
      simp
      linear_combination (B.radius q / 2) ^ 2 * sin_sq_add_cos_sq (2 * π * a)
    set z : EuclideanSpace ℝ (Fin 2) := (B.radius q / 2)⁻¹ • v
    have hz : ‖z‖ = 1 := by
      rw [norm_smul, hvn, norm_inv, norm_eq_abs, abs_of_pos (half_pos hr),
        inv_mul_cancel₀ (half_pos hr).ne']
    refine ⟨(⟨z, mem_closedBall_zero_iff.2 hz.le⟩, ⟨0, by norm_num⟩), ⟨hz, rfl⟩, ?_⟩
    rw [hval (⟨z, mem_closedBall_zero_iff.2 hz.le⟩, ⟨0, by norm_num⟩) hz rfl]
    have hrim : B.rimVector q z = v := by
      rw [rimVector, hz, div_one, smul_inv_smul₀ (half_pos hr).ne']
    simp only [hrim, chartPoint, ← hv]
    rfl

/-- The side below the time has a cutting map along the cores at that time. -/
theorem nonempty_cuttingMap_sideBelow {g : ℕ} (e : Fin g ≃ H.zeros 1) :
    Nonempty (CuttingMap (m.sideBelow c) (m.collar '' (univ ×ˢ {c}))
      fun i => (fun p => m.collar (p, c)) '' (B.core (e i)).range) := by
  have := m.connectedSpace
  obtain ⟨hman, hbd⟩ := m.isTopologicalManifoldWithBoundary_sideBelow c
  have hs : SlabsInBody (fun i => B.slab (e i) c) (m.sideBelow c) (m.collar '' (univ ×ˢ {c})) :=
    { isManifold := hman
      isCompact := m.isCompact_sideBelow c
      boundary_eq := hbd
      isEmbedding := fun i => ((B.continuous_slab (e i)).isClosedEmbedding fun w w' h =>
        (B.slab_injective (e i) hc h).2).isEmbedding
      range_subset := fun i => range_subset_iff.2 (B.slab_mem_sideBelow hc (e i))
      mem_iff := fun i w => B.slab_mem_level_iff hc (e i) w
      disjoint := fun i j hij => Set.disjoint_left.2 fun x ⟨w, hw⟩ ⟨w', hw'⟩ =>
        hij (e.injective (B.slab_injective (e i) hc (hw.trans hw'.symm)).1) }
  have hcomp : slabComplement (fun i => B.slab (e i) c) (m.sideBelow c) = B.slabFreePart c := by
    simp only [slabComplement, slabFreePart, slabInterior, openSlab]
    exact congrArg _ (e.surjective.iUnion_comp fun q => B.slab q c '' {w | |(w.2 : ℝ)| < 1})
  obtain ⟨p₀⟩ : Nonempty m.surface.carrier := inferInstance
  refine hs.nonempty_cuttingMap ⟨m.collar (p₀, c), m.collar_mem_sideBelow_iff.2 le_rfl⟩
    (fun z hz => ?_) ?_ fun i => B.image_slab_rim (e i)
  · obtain ⟨E, hE⟩ := H.exists_isBasinChart
    obtain ⟨φ, -⟩ := B.exists_homeomorph_slabFreePart hc hE
    rw [hcomp] at hz ⊢
    have hpre : IsPreconnected (B.slabFreePart c) := by
      have : PreconnectedSpace (closedBall (0 : EuclideanSpace ℝ (Fin 3)) 1) :=
        Subtype.preconnectedSpace (convex_closedBall _ _).isPreconnected
      have h := isPreconnected_range (continuous_subtype_val.comp φ.continuous)
      rwa [range_comp, φ.surjective.range_eq, image_univ, Subtype.range_coe] at h
    rw [hpre.connectedComponentIn hz]
    exact ⟨φ.symm⟩
  · have hset : m.collar '' (univ ×ˢ {c}) \
        ⋃ i, (fun p => m.collar (p, c)) '' (B.core (e i)).range =
        (fun p => m.collar (p, c)) '' (⋃ i, (B.core (e i)).range)ᶜ := by
      have hinj : Injective fun p => m.collar (p, c) := fun p p' h =>
        congrArg Prod.fst (m.injective h)
      rw [← image_iUnion, compl_eq_univ_sdiff, image_sdiff hinj,
        show m.collar '' (univ ×ˢ {c}) = (fun p => m.collar (p, c)) '' univ by
          rw [prod_singleton, image_image]]
    rw [hset]
    exact (B.cutVertex e).isCutSystem.2.isPreconnected.image _
      (m.isLocalDiffeomorph.contMDiff.continuous.comp
        (continuous_id.prodMk continuous_const)).continuousOn

end SaddleBands

/-- The side below a middle surface has a cutting map along the cores of its bands. -/
theorem SaddleBands.nonempty_cuttingMap (B : m.SaddleBands) {g : ℕ} (e : Fin g ≃ H.zeros 1) :
    Nonempty (CuttingMap (closure m.lowSide) (m.collar '' (univ ×ˢ {0}))
      fun i => (fun p => m.collar (p, 0)) '' (B.core (e i)).range) := by
  obtain ⟨c, hc⟩ := B.exists_isAboveTubes
  obtain ⟨P⟩ := B.nonempty_cuttingMap_sideBelow hc e
  have hinj : Injective (H.flow (-c)) := fun x y h => by
    have := congrArg (H.flow c) h
    rwa [H.isFlow.apply_neg, H.isFlow.apply_neg] at this
  have hfc : Continuous (H.flow (-c)) :=
    H.isFlow.continuous.comp (continuous_const.prodMk continuous_id)
  have P' := P.transport (f := H.flow (-c)) hfc.continuousOn hinj.injOn
  have hU : H.flow (-c) '' m.sideBelow c = closure m.lowSide := by
    rw [m.sideBelow_eq, image_preimage_eq _ fun x => ⟨H.flow c x, H.isFlow.neg_apply c x⟩]
  have hlev : ∀ p, H.flow (-c) (m.collar (p, c)) = m.collar (p, 0) := fun p => by
    rw [m.flow_collar, neg_add_cancel]
  have hF : H.flow (-c) '' (m.collar '' (univ ×ˢ {c})) = m.collar '' (univ ×ˢ {0}) := by
    simp only [prod_singleton, image_image, hlev]
  rw [hU, hF] at P'
  simp only [image_image, hlev] at P'
  exact ⟨P'⟩

end Canon.HeegaardFlow.MiddleSurface
