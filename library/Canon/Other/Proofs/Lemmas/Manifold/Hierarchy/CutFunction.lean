import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.CutProfile
import Canon.Other.Proofs.Lemmas.Manifold.Hierarchy.SurfaceSlab

/-!
# The function of a rounded cut

The product of the collar profile and the slab profile vanishes near the boundary and on the
surface, and one half is a regular value of it: in the collar over the rim the two factors turn
along independent directions.

## Main definitions

* `Canon.CutFrame.cutFunction`

## Main results

* `Canon.CutFrame.contMDiff_cutFunction`, `Canon.CutFrame.exists_mfderiv_cutFunction_ne_zero`
-/

noncomputable section

open Set Filter Topology
open scoped Manifold ContDiff

namespace Canon

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M]

omit [IsManifold (𝓡∂ 3) ∞ M] in
open scoped Classical in
/-- A smooth function on an open set, one outside a closed part, extends smoothly by one. -/
theorem contMDiff_ite_one {O K : Set M} {u : M → ℝ} (hO : IsOpen O) (hK : IsClosed K)
    (hKO : K ⊆ O) (hu : ContMDiffOn (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ u O) (h1 : ∀ x ∈ O, x ∉ K → u x = 1) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ fun x => if x ∈ O then u x else 1 := by
  intro x
  by_cases hx : x ∈ O
  · exact (hu.contMDiffAt (hO.mem_nhds hx)).congr_of_eventuallyEq
      (eventuallyEq_of_mem (hO.mem_nhds hx) fun y hy => if_pos hy)
  · exact contMDiffAt_const.congr_of_eventuallyEq (eventuallyEq_of_mem
      (hK.isOpen_compl.mem_nhds fun h => hx (hKO h)) fun y hy => by
        by_cases hyO : y ∈ O
        · exact (if_pos hyO).trans (h1 y hyO hy)
        · exact if_neg hyO)

namespace CutFrame

variable {S : Set M} (D : CutFrame S)

/-- The projection of the collar kills some direction, as it goes to the boundary. -/
theorem exists_ker_proj {x : M} (hx : x ∈ range D.collar) :
    ∃ v : EuclideanSpace ℝ (Fin 3), v ≠ 0 ∧ mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj x v = 0 := by
  by_contra! hno
  set L : EuclideanSpace ℝ (Fin 3) →L[ℝ] EuclideanSpace ℝ (Fin 3) :=
    mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj x
  have hinj : Function.Injective L.toLinearMap := (injective_iff_map_eq_zero _).2 fun v hv => by
    by_contra h0
    exact hno v h0 hv
  have hsurj : Function.Surjective L := LinearMap.injective_iff_surjective.1 hinj
  have hO := D.isCollar.isOpenEmbedding.isOpen_range
  set c := chartAt (EuclideanHalfSpace 3) (D.proj x)
  have hxc : D.proj x ∈ c.source := mem_chart_source _ _
  have hd : c.MDifferentiable (𝓡∂ 3) (𝓡∂ 3) := mdifferentiable_chart _
  obtain ⟨w, hw⟩ := (hd.mfderiv_bijective hxc).2 (EuclideanSpace.single (0 : Fin 3) (1 : ℝ))
  obtain ⟨v, hv⟩ := hsurj w
  have hp : MDifferentiableAt (𝓡∂ 3) (𝓡∂ 3) D.proj x :=
    (D.isCollar.smooth_proj.contMDiffAt (hO.mem_nhds hx)).mdifferentiableAt (by simp)
  have h := ((EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)).hasMFDerivAt.comp x
    ((𝓡∂ 3).hasMFDerivAt.comp x
      (((hd.mdifferentiableAt hxc).hasMFDerivAt).comp x hp.hasMFDerivAt)))
  have hev : (fun _ => (0 : ℝ)) =ᶠ[𝓝 x]
      fun y => EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3) ((𝓡∂ 3) (c (D.proj y))) := by
    filter_upwards [hO.mem_nhds hx, hp.continuousAt.preimage_mem_nhds
      (c.open_source.mem_nhds hxc)] with y hy hyc
    obtain ⟨p, rfl⟩ := hy
    symm
    exact (mem_boundary_iff_chart_zero c hyc).1 (by
      rw [D.isCollar.proj_apply, ← manifoldBoundary_eq_boundary]
      exact p.1.2)
  have h0 := hasMFDerivAt_unique (h.congr_of_eventuallyEq hev) (hasMFDerivAt_const (0 : ℝ) x)
  have h1 := DFunLike.congr_fun h0 v
  replace h1 : EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 3)
      (mfderiv (𝓡∂ 3) (𝓡∂ 3) c (D.proj x) (L v)) = 0 := h1
  rw [hv, hw] at h1
  simp at h1

/-- Some direction killed by the projection raises the height. -/
theorem exists_vertical {x : M} (hx : x ∈ range D.collar) :
    ∃ v : EuclideanSpace ℝ (Fin 3), mfderiv (𝓡∂ 3) (𝓡∂ 3) D.proj x v = 0 ∧
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x v ≠ (0 : ℝ) := by
  obtain ⟨v, hv, h⟩ := D.exists_ker_proj hx
  exact ⟨v, h, fun h' => hv (D.isCollar.injective_mfderiv x hx v h h')⟩

open scoped Classical in
/-- The factor of the collar. -/
def collarFactor (x : M) : ℝ :=
  if x ∈ range D.collar then collarProfile D.depth (D.height x) else 1

open scoped Classical in
/-- The factor of the slab. -/
def slabFactor (x : M) : ℝ :=
  if x ∈ range D.slab then slabProfile (D.level x) else 1

/-- The function that the cut side is the superlevel set of, at one half. -/
def cutFunction (x : M) : ℝ :=
  D.collarFactor x * D.slabFactor x

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem collarFactor_collar (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
    D.collarFactor (D.collar p) = collarProfile D.depth p.2 := by
  rw [collarFactor, if_pos (mem_range_self p), D.isCollar.height_apply]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem slabFactor_slab (p : S × Ioo (-3 : ℝ) 3) :
    D.slabFactor (D.slab p) = slabProfile p.2 := by
  rw [slabFactor, if_pos (mem_range_self p), D.level_slab]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem collarFactor_mem (x : M) : D.collarFactor x ∈ Icc (0 : ℝ) 1 := by
  rw [collarFactor]
  split_ifs
  exacts [⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨zero_le_one, le_rfl⟩]

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem slabFactor_mem (x : M) : D.slabFactor x ∈ Icc (0 : ℝ) 1 := by
  rw [slabFactor]
  split_ifs
  exacts [⟨Real.smoothTransition.nonneg _, Real.smoothTransition.le_one _⟩,
    ⟨zero_le_one, le_rfl⟩]

variable [T2Space M] [CompactSpace M]

omit D [T2Space M] in
theorem compactSpace_boundary : CompactSpace (manifoldBoundary 3 M) := by
  refine isCompact_iff_compactSpace.1 (IsClosed.isCompact ?_)
  rw [manifoldBoundary_eq_boundary]
  exact (𝓡∂ 3).isClosed_boundary (n := ∞) (by simp)

omit [T2Space M] in
/-- The part of the collar up to a height below one is compact. -/
theorem isCompact_collar_le {T : ℝ} (hT : T < 1) : IsCompact (D.collar '' {p | (p.2 : ℝ) ≤ T}) := by
  have := compactSpace_boundary (M := M)
  have h : IsCompact {t : Ico (0 : ℝ) 1 | (t : ℝ) ≤ T} := by
    refine Subtype.isCompact_iff.2 ?_
    convert isCompact_Icc (a := (0 : ℝ)) (b := T) using 1
    ext t
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ ⟨u.2.1, hu⟩,
      fun ht => ⟨⟨t, ht.1, ht.2.trans_lt hT⟩, ht.2, rfl⟩⟩
  refine IsCompact.image ?_ D.isCollar.isOpenEmbedding.continuous
  convert (isCompact_univ (X := manifoldBoundary 3 M)).prod h using 1
  ext p
  simp

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] in
/-- A closed part of the slab is compact. -/
theorem isCompact_slab_le (hS : IsClosed S) {b : ℝ} (hb : b < 3) :
    IsCompact (D.slab '' {p | |(p.2 : ℝ)| ≤ b}) := by
  have : CompactSpace S := isCompact_iff_compactSpace.1 hS.isCompact
  have h : IsCompact {t : Ioo (-3 : ℝ) 3 | |(t : ℝ)| ≤ b} := by
    refine Subtype.isCompact_iff.2 ?_
    convert isCompact_Icc (a := -b) (b := b) using 1
    ext t
    exact ⟨fun ⟨u, hu, e⟩ => e ▸ abs_le.1 hu,
      fun ht => ⟨⟨t, by linarith [ht.1], by linarith [ht.2]⟩, abs_le.2 ht, rfl⟩⟩
  refine IsCompact.image ?_ D.isOpenEmbedding.continuous
  convert (isCompact_univ (X := S)).prod h using 1
  ext p
  simp

theorem contMDiff_collarFactor : ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D.collarFactor :=
  contMDiff_ite_one D.isCollar.isOpenEmbedding.isOpen_range
    (D.isCompact_collar_le D.depth_lt).isClosed (image_subset_range _ _)
    ((contDiff_collarProfile D.depth).contMDiff.comp_contMDiffOn D.isCollar.smooth_height)
    fun _ ⟨p, hp⟩ h => hp ▸ collarProfile_eq_one D.depth_pos ((D.isCollar.height_apply p).symm ▸
      le_of_not_ge fun hle => h ⟨p, hle, hp⟩)

omit [IsManifold (𝓡∂ 3) ∞ M] in
theorem contMDiff_slabFactor (hS : IsClosed S) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D.slabFactor :=
  contMDiff_ite_one D.isOpenEmbedding.isOpen_range
    (D.isCompact_slab_le hS (show (3 / 2 : ℝ) < 3 by norm_num)).isClosed (image_subset_range _ _)
    (contDiff_slabProfile.contMDiff.comp_contMDiffOn D.smooth_level)
    fun _ ⟨p, hp⟩ h => hp ▸ slabProfile_eq_one ((D.level_slab p).symm ▸
      le_of_not_ge fun hle => h ⟨p, hle, hp⟩)

theorem contMDiff_cutFunction (hS : IsClosed S) :
    ContMDiff (𝓡∂ 3) 𝓘(ℝ, ℝ) ∞ D.cutFunction :=
  D.contMDiff_collarFactor.mul (D.contMDiff_slabFactor hS)

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The function vanishes on the surface. -/
theorem cutFunction_eq_zero {x : M} (hx : x ∈ S) : D.cutFunction x = 0 := by
  rw [cutFunction, show x = D.slab (⟨x, hx⟩, ⟨0, by norm_num⟩) from (D.slab_zero ⟨x, hx⟩).symm,
    D.slabFactor_slab]
  simp [slabProfile]

omit [IsManifold (𝓡∂ 3) ∞ M] [T2Space M] [CompactSpace M] in
/-- The support of the function lies off the boundary. -/
theorem tsupport_cutFunction_subset : tsupport D.cutFunction ⊆ (𝓡∂ 3).interior M := by
  have hO : IsOpen (D.collar '' {p | (p.2 : ℝ) < D.depth / 2}) :=
    D.isCollar.isOpenEmbedding.isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)
  refine (closure_minimal (fun x hx => ?_) hO.isClosed_compl).trans fun x hx => ?_
  · rintro ⟨p, hp, rfl⟩
    refine hx ?_
    rw [cutFunction, collarFactor_collar, collarProfile_eq_zero D.depth_pos (le_of_lt hp),
      zero_mul]
  · rw [← ModelWithCorners.compl_boundary, mem_compl_iff, ← manifoldBoundary_eq_boundary]
    intro hb
    exact hx ⟨(⟨x, hb⟩, ⟨0, by simp⟩), half_pos D.depth_pos, D.isCollar.apply_zero _⟩

/-- The derivative of the collar factor, where that is not zero. -/
theorem exists_hasMFDerivAt_collarFactor {x : M} (h0 : D.collarFactor x ≠ 0) :
    D.collarFactor x = 1 ∧ HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.collarFactor x 0 ∨
      ∃ p, D.collar p = x ∧ (p.2 : ℝ) ≤ D.depth ∧ ∃ a : ℝ, a ≠ 0 ∧
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.collarFactor x
          (a • mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height x) := by
  by_cases hx : x ∈ range D.collar
  · obtain ⟨p, rfl⟩ := hx
    have hnh := D.isCollar.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)
    have hh := ((D.isCollar.smooth_height.contMDiffAt hnh).mdifferentiableAt (by simp)).hasMFDerivAt
    have hev : D.collarFactor =ᶠ[𝓝 (D.collar p)] collarProfile D.depth ∘ D.height :=
      eventuallyEq_of_mem hnh fun y hy => if_pos hy
    have hcomp : ∀ a, HasDerivAt (collarProfile D.depth) a p.2 →
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.collarFactor (D.collar p)
          (a • mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.collar p)) := fun a ha => by
      have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) (collarProfile D.depth) (D.height (D.collar p))
          (ContinuousLinearMap.toSpanSingleton ℝ a) := by
        rw [D.isCollar.height_apply]
        exact ha.hasFDerivAt.hasMFDerivAt
      refine ((hf.comp _ hh).congr_of_eventuallyEq hev).congr_mfderiv (ContinuousLinearMap.ext ?_)
      intro v
      show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.collar p) v) • a =
        a * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.collar p) v)
      exact mul_comm _ _
    rw [collarFactor_collar] at h0 ⊢
    by_cases h1 : collarProfile D.depth p.2 = 1
    · refine .inl ⟨h1, ?_⟩
      have hd := (((contDiff_collarProfile D.depth).differentiable (by simp)) p.2).hasDerivAt
      rw [IsLocalMax.deriv_eq_zero (f := collarProfile D.depth) (Eventually.of_forall fun t =>
        (Real.smoothTransition.le_one _).trans h1.ge)] at hd
      exact (hcomp 0 hd).congr_mfderiv (zero_smul _ _)
    · obtain ⟨a, ha, hd⟩ := exists_pos_hasDerivAt_collarProfile D.depth_pos h0 h1
      exact .inr ⟨p, rfl, le_of_not_ge fun h => h1 (collarProfile_eq_one D.depth_pos h), a, ha,
        hcomp a hd⟩
  · refine .inl ⟨if_neg hx, (hasMFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (eventuallyEq_of_mem ((D.isCompact_collar_le D.depth_lt).isClosed.isOpen_compl.mem_nhds
        fun h => hx (image_subset_range _ _ h)) fun y hy => ?_)⟩
    rw [collarFactor]
    split_ifs with hy'
    · obtain ⟨p, rfl⟩ := hy'
      rw [D.isCollar.height_apply]
      exact collarProfile_eq_one D.depth_pos (le_of_not_ge fun hle => hy ⟨p, hle, rfl⟩)
    · rfl

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- The derivative of the slab factor, where that is not zero. -/
theorem exists_hasMFDerivAt_slabFactor (hS : IsClosed S) {x : M} (h0 : D.slabFactor x ≠ 0) :
    D.slabFactor x = 1 ∧ HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.slabFactor x 0 ∨
      x ∈ range D.slab ∧ ∃ a : ℝ, a ≠ 0 ∧ HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.slabFactor x
        (a • mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level x) := by
  by_cases hx : x ∈ range D.slab
  · obtain ⟨p, rfl⟩ := hx
    have hnh := D.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p)
    have hh := ((D.smooth_level.contMDiffAt hnh).mdifferentiableAt (by simp)).hasMFDerivAt
    have hev : D.slabFactor =ᶠ[𝓝 (D.slab p)] slabProfile ∘ D.level :=
      eventuallyEq_of_mem hnh fun y hy => if_pos hy
    have hcomp : ∀ a, HasDerivAt slabProfile a p.2 →
        HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.slabFactor (D.slab p)
          (a • mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.slab p)) := fun a ha => by
      have hf : HasMFDerivAt 𝓘(ℝ, ℝ) 𝓘(ℝ, ℝ) slabProfile (D.level (D.slab p))
          (ContinuousLinearMap.toSpanSingleton ℝ a) := by
        rw [D.level_slab]
        exact ha.hasFDerivAt.hasMFDerivAt
      refine ((hf.comp _ hh).congr_of_eventuallyEq hev).congr_mfderiv (ContinuousLinearMap.ext ?_)
      intro v
      show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.slab p) v) • a =
        a * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.slab p) v)
      exact mul_comm _ _
    rw [slabFactor_slab] at h0 ⊢
    by_cases h1 : slabProfile p.2 = 1
    · refine .inl ⟨h1, ?_⟩
      have hd := ((contDiff_slabProfile.differentiable (by simp)) p.2).hasDerivAt
      rw [IsLocalMax.deriv_eq_zero (f := slabProfile) (Eventually.of_forall fun t =>
        (Real.smoothTransition.le_one _).trans h1.ge)] at hd
      exact (hcomp 0 hd).congr_mfderiv (zero_smul _ _)
    · have hq : (p.2 : ℝ) ≠ 0 := fun h => h0 (by simp [h, slabProfile])
      obtain ⟨a, ha, hd⟩ := exists_pos_hasDerivAt_slabProfile hq h1
      exact .inr ⟨mem_range_self p, a, ha, hcomp a hd⟩
  · refine .inl ⟨if_neg hx, (hasMFDerivAt_const (1 : ℝ) x).congr_of_eventuallyEq
      (eventuallyEq_of_mem ((D.isCompact_slab_le hS (show (3 / 2 : ℝ) < 3 by norm_num)
        ).isClosed.isOpen_compl.mem_nhds fun h => hx (image_subset_range _ _ h)) fun y hy => ?_)⟩
    rw [slabFactor]
    split_ifs with hy'
    · obtain ⟨p, rfl⟩ := hy'
      rw [D.level_slab]
      exact slabProfile_eq_one (le_of_not_ge fun hle => hy ⟨p, hle, rfl⟩)
    · rfl

/-- One half is a regular value of the function. -/
theorem exists_mfderiv_cutFunction_ne_zero (hS : IsClosed S) {x : M}
    (hx : D.cutFunction x = 1 / 2) :
    ∃ v : EuclideanSpace ℝ (Fin 3),
      mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction x v ≠ (0 : ℝ) := by
  have hmul : D.collarFactor x * D.slabFactor x = 1 / 2 := hx
  have hc : D.collarFactor x ≠ 0 := fun h => by rw [h, zero_mul] at hmul; norm_num at hmul
  have hs : D.slabFactor x ≠ 0 := fun h => by rw [h, mul_zero] at hmul; norm_num at hmul
  have hd : ∀ (A B : EuclideanSpace ℝ (Fin 3) →L[ℝ] ℝ),
      HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.collarFactor x A →
      HasMFDerivAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.slabFactor x B → ∀ v : EuclideanSpace ℝ (Fin 3),
        D.collarFactor x * B v + D.slabFactor x * A v ≠ 0 →
          mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.cutFunction x v ≠ (0 : ℝ) := fun A B hA hB v hv => by
    rw [show D.cutFunction = D.collarFactor * D.slabFactor from rfl, (hA.mul hB).mfderiv]
    exact hv
  rcases D.exists_hasMFDerivAt_collarFactor hc with ⟨hc1, hA⟩ | ⟨p, rfl, hp, a, ha, hA⟩
  · rcases D.exists_hasMFDerivAt_slabFactor hS hs with ⟨hs1, -⟩ | ⟨hxk, b, hb, hB⟩
    · rw [hc1, hs1] at hmul
      norm_num at hmul
    · obtain ⟨v, hv⟩ := D.regular x hxk
      refine ⟨v, hd 0 _ hA hB v ?_⟩
      show D.collarFactor x * (b * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level x v)) +
        D.slabFactor x * 0 ≠ 0
      rw [mul_zero, add_zero]
      exact mul_ne_zero hc (mul_ne_zero hb hv)
  · obtain ⟨v, hv, hvh⟩ := D.exists_vertical (mem_range_self p)
    refine ⟨v, ?_⟩
    rcases D.exists_hasMFDerivAt_slabFactor hS hs with ⟨-, hB⟩ | ⟨hxk, b, -, hB⟩
    · refine hd _ 0 hA hB v ?_
      show D.collarFactor (D.collar p) * 0 + D.slabFactor (D.collar p) *
        (a * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.collar p) v)) ≠ 0
      rw [mul_zero, zero_add]
      exact mul_ne_zero hs (mul_ne_zero ha hvh)
    · refine hd _ _ hA hB v ?_
      -- the level does not change in the vertical direction
      have hpk := (D.collar_mem_slab p hp).1 hxk
      have hlev : mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.collar p) v = (0 : ℝ) := by
        have hpr := ((D.isCollar.smooth_proj.contMDiffAt
          (D.isCollar.isOpenEmbedding.isOpen_range.mem_nhds (mem_range_self p))
            ).mdifferentiableAt (by simp)).hasMFDerivAt
        have hl : MDifferentiableAt (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj (D.collar p)) := by
          rw [D.isCollar.proj_apply]
          exact (D.smooth_level.contMDiffAt (D.isOpenEmbedding.isOpen_range.mem_nhds hpk)
            ).mdifferentiableAt (by simp)
        rw [((hl.hasMFDerivAt.comp _ hpr).congr_of_eventuallyEq
          (EventuallyEq.symm (D.level_proj p hp hpk))).mfderiv]
        exact (congrArg (mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.proj (D.collar p))) hv).trans
          (map_zero _)
      show D.collarFactor (D.collar p) *
        (b * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.collar p) v)) +
          D.slabFactor (D.collar p) *
        (a * (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.height (D.collar p) v)) ≠ 0
      rw [show (show ℝ from mfderiv (𝓡∂ 3) 𝓘(ℝ, ℝ) D.level (D.collar p) v) = 0 from hlev,
        mul_zero, mul_zero, zero_add]
      exact mul_ne_zero hs (mul_ne_zero ha hvh)

end CutFrame

end Canon
