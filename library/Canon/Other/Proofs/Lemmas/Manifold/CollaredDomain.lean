import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Manifold.StandardOrientation

/-!
# Compact domains of Euclidean space with collared boundary

A compact set of `ℝ^(d+1)`, together with an injective local diffeomorphism `T × ℝ → ℝ^(d+1)`
which carries exactly `T × [0, ∞)` into it and whose zero section is all that separates it from
being open, is a manifold on the collar model `ℝ^d × [0, ∞)`, with collar `T × [0, ∞)`, boundary
`T` and the orientation of space.

## Main definitions

* `Canon.Manifold.CollaredDomain`: such a domain; `Space`, `val`, `collar`, `orientation`,
  `retract` and `lift`, which read points and tangent vectors of space in the domain.

## Main results

* `Canon.Manifold.CollaredDomain.contMDiffWithinAt_of_val`: a map into the domain is smooth when
  it is smooth into space.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology

noncomputable section

namespace Canon.Manifold

/-- A compact set of `ℝ^(d+1)` with a collar map of its boundary. -/
structure CollaredDomain (d : ℕ) (T : Type) [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin d)) T] where
  /-- The set. -/
  carrier : Set (EuclideanSpace ℝ (Fin (d + 1)))
  /-- The extended collar. -/
  collarMap : T × ℝ → EuclideanSpace ℝ (Fin (d + 1))
  isCompact_carrier : IsCompact carrier
  injective_collarMap : Injective collarMap
  isLocalDiffeomorph_collarMap :
    IsLocalDiffeomorph ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) ∞ collarMap
  mem_carrier_iff : ∀ p, collarMap p ∈ carrier ↔ 0 ≤ p.2
  isOpen_diff : IsOpen (carrier \ collarMap '' {p | p.2 = 0})

namespace CollaredDomain

variable {d : ℕ} {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin d)) T]
  (D : CollaredDomain d T)

/-- The set as a space. -/
def Space : Type :=
  D.carrier

instance : TopologicalSpace D.Space :=
  inferInstanceAs (TopologicalSpace D.carrier)

instance : T2Space D.Space :=
  inferInstanceAs (T2Space D.carrier)

instance : CompactSpace D.Space :=
  isCompact_iff_compactSpace.1 D.isCompact_carrier

/-- The inclusion into space. -/
def val (z : D.Space) : EuclideanSpace ℝ (Fin (d + 1)) :=
  Subtype.val z

theorem val_injective : Injective D.val :=
  Subtype.val_injective

theorem continuous_val : Continuous D.val :=
  continuous_subtype_val

theorem isEmbedding_val : IsEmbedding D.val :=
  IsEmbedding.subtypeVal

theorem val_mem (z : D.Space) : D.val z ∈ D.carrier :=
  Subtype.property z

theorem range_val : range D.val = D.carrier :=
  Subtype.range_val

/-- A map into space which is an open embedding and sends exactly the range of `i` into the set
restricts to an open embedding into it. -/
theorem isOpenEmbedding_mk {A B : Type*} [TopologicalSpace A] [TopologicalSpace B]
    {g : B → EuclideanSpace ℝ (Fin (d + 1))} {i : A → B} {f : A → D.Space}
    (hg : IsOpenEmbedding g) (hi : IsEmbedding i) (hgi : D.val ∘ f = g ∘ i)
    (hrange : ∀ b, g b ∈ D.carrier → b ∈ range i) : IsOpenEmbedding f := by
  refine ⟨(IsEmbedding.of_comp_iff D.isEmbedding_val).1 (hgi ▸ hg.isEmbedding.comp hi), ?_⟩
  have : range f = D.val ⁻¹' range g := by
    ext z
    refine ⟨?_, fun ⟨b, hb⟩ ↦ ?_⟩
    · rintro ⟨a, rfl⟩
      exact ⟨i a, (congrFun hgi a).symm⟩
    · obtain ⟨a, rfl⟩ := hrange b (hb ▸ D.val_mem z)
      exact ⟨a, D.val_injective ((congrFun hgi a).trans hb)⟩
  rw [this]
  exact hg.isOpen_range.preimage D.continuous_val

/-- The collar. -/
def collar (p : T × EuclideanHalfSpace 1) : D.Space :=
  ⟨D.collarMap (p.1, halfLineCoord p.2), (D.mem_carrier_iff _).2 (halfLineCoord_nonneg p.2)⟩

theorem val_collar (p : T × EuclideanHalfSpace 1) :
    D.val (D.collar p) = D.collarMap (p.1, halfLineCoord p.2) :=
  rfl

theorem isOpenEmbedding_collar : IsOpenEmbedding D.collar := by
  refine D.isOpenEmbedding_mk (i := Prod.map id halfLineCoord)
    (D.isLocalDiffeomorph_collarMap.isOpenEmbedding D.injective_collarMap) ?_ rfl fun q hq ↦
      ⟨(q.1, halfLineMk q.2),
        Prod.ext rfl ((halfLineCoord_mk _).trans (max_eq_left ((D.mem_carrier_iff q).1 hq)))⟩
  refine IsEmbedding.id.prodMap (.of_comp continuous_halfLineCoord continuous_halfLineMk ?_)
  convert IsEmbedding.id
  exact funext halfLineMk_coord

variable (d) in
/-- A linear identification of `ℝ^d × ℝ` with `ℝ^(d+1)`. -/
def spaceEquiv : (EuclideanSpace ℝ (Fin d) × ℝ) ≃L[ℝ] EuclideanSpace ℝ (Fin (d + 1)) :=
  ContinuousLinearEquiv.ofFinrankEq (by simp)

/-- The open half-space read as the whole space. -/
def spaceChart (p : CollarGluing.strip (EuclideanSpace ℝ (Fin d))) :
    EuclideanSpace ℝ (Fin (d + 1)) :=
  spaceEquiv d (CollarGluing.stripLog p)

theorem isLocalDiffeomorph_spaceChart :
    IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞ (spaceChart (d := d)) := fun p ↦ by
  refine (CollarGluing.isLocalDiffeomorph_stripLog (J := 𝓡 d) p).comp _ _ ?_
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact (spaceEquiv d).toDiffeomorph.isLocalDiffeomorph _

theorem injective_spaceChart : Injective (spaceChart (d := d)) :=
  (spaceEquiv d).injective.comp CollarGluing.stripLog_injective

/-- The part of the half-space over the interior of the domain. -/
def innerSource : Opens (CollarGluing.strip (EuclideanSpace ℝ (Fin d))) :=
  ⟨spaceChart ⁻¹' (D.carrier \ D.collarMap '' {p | p.2 = 0}),
    D.isOpen_diff.preimage isLocalDiffeomorph_spaceChart.contMDiff.continuous⟩

/-- The interior piece. -/
def inner (p : D.innerSource) : D.Space :=
  ⟨spaceChart p.1, p.2.1⟩

theorem isLocalDiffeomorph_val_inner :
    IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞ (D.val ∘ D.inner) := fun p ↦
  (D.innerSource.isLocalDiffeomorph_val p).comp _ _ (isLocalDiffeomorph_spaceChart _)

theorem injective_val_inner : Injective (D.val ∘ D.inner) :=
  injective_spaceChart.comp Subtype.val_injective

theorem isOpenEmbedding_inner : IsOpenEmbedding D.inner :=
  D.isOpenEmbedding_mk (i := id)
    (D.isLocalDiffeomorph_val_inner.isOpenEmbedding D.injective_val_inner)
    IsEmbedding.id rfl fun b _ ↦ ⟨b, rfl⟩

theorem exists_inner_eq {z : D.Space} (hz : D.val z ∉ D.collarMap '' {p | p.2 = 0}) :
    ∃ p, D.inner p = z := by
  obtain ⟨p, hp⟩ := CollarGluing.stripLog_surjective ((spaceEquiv d).symm (D.val z))
  have hp' : spaceChart p = D.val z := by
    rw [spaceChart, hp, ContinuousLinearEquiv.apply_symm_apply]
  have hmem : p ∈ D.innerSource := by
    show spaceChart p ∈ D.carrier \ _
    rw [hp']
    exact ⟨D.val_mem z, hz⟩
  exact ⟨⟨p, hmem⟩, D.val_injective hp'⟩

theorem val_mem_image_zero_iff {z : D.Space} :
    D.val z ∈ D.collarMap '' {p | p.2 = 0} ↔ z ∈ D.collar '' {p | p.2 = 0} := by
  refine ⟨fun ⟨⟨u, t⟩, ht, h⟩ ↦ ?_, fun ⟨⟨u, s⟩, hs, h⟩ ↦ ?_⟩
  · obtain rfl : t = 0 := ht
    refine ⟨(u, halfLineMk 0), halfLineCoord_eq_zero.1 ?_, D.val_injective ?_⟩
    · simp [halfLineCoord_mk]
    · rw [D.val_collar, halfLineCoord_mk, max_self]
      exact h
  · exact ⟨(u, halfLineCoord s), halfLineCoord_eq_zero.2 hs, h ▸ rfl⟩

/-! ### The smooth structure -/

/-- The two pieces. -/
def cover : D.innerSource ⊕ T × EuclideanHalfSpace 1 → D.Space :=
  Sum.elim D.inner D.collar

theorem isLocalHomeomorph_cover : IsLocalHomeomorph D.cover := by
  intro x
  rcases x with p | p
  · have h : IsLocalHomeomorphOn (D.cover ∘ Sum.inl) univ :=
      D.isOpenEmbedding_inner.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inl.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ p, rfl⟩
  · have h : IsLocalHomeomorphOn (D.cover ∘ Sum.inr) univ :=
      D.isOpenEmbedding_collar.isLocalHomeomorph.isLocalHomeomorphOn
    exact h.of_comp_right IsOpenEmbedding.inr.isLocalHomeomorph.isLocalHomeomorphOn _
      ⟨p, mem_univ p, rfl⟩

theorem surjective_cover : Surjective D.cover := fun z ↦ by
  by_cases hz : D.val z ∈ D.collarMap '' {p | p.2 = 0}
  · obtain ⟨p, -, hp⟩ := D.val_mem_image_zero_iff.1 hz
    exact ⟨.inr p, hp⟩
  · obtain ⟨p, hp⟩ := D.exists_inner_eq hz
    exact ⟨.inl p, hp⟩

theorem isLocalDiffeomorphAt_val_collar {p : T × EuclideanHalfSpace 1}
    (hp : 0 < halfLineCoord p.2) :
    IsLocalDiffeomorphAt ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞ (D.val ∘ D.collar) p :=
  (((Diffeomorph.refl (𝓡 d) T ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorphAt_halfLineCoord hp)).comp _ _ (D.isLocalDiffeomorph_collarMap _)

theorem hasSmoothLifts_cover : HasSmoothLifts ((𝓡 d).prod (𝓡∂ 1)) ∞ D.cover := by
  refine HasSmoothLifts.sumElim D.isOpenEmbedding_inner.injective.hasSmoothLifts
    D.isOpenEmbedding_collar.injective.hasSmoothLifts fun q p h ↦ ?_
  have hv : D.val (D.collar q) = D.val (D.inner p) := congrArg D.val h
  have hq : 0 < halfLineCoord q.2 :=
    (halfLineCoord_nonneg _).lt_of_ne fun hq ↦ p.2.2 ⟨(q.1, halfLineCoord q.2), hq.symm, hv⟩
  have h₁ := D.isLocalDiffeomorph_val_inner p
  have h₂ := h₁.localInverse_isLocalDiffeomorphAt
  rw [show (D.val ∘ D.inner) p = (D.val ∘ D.collar) q from hv.symm] at h₂
  have hsrc : (D.val ∘ D.collar) q ∈ h₁.localInverse.source := by
    rw [show (D.val ∘ D.collar) q = (D.val ∘ D.inner) p from hv]
    exact h₁.localInverse_mem_source
  refine ⟨h₁.localInverse ∘ D.val ∘ D.collar,
    (D.isLocalDiffeomorphAt_val_collar hq).comp _ _ h₂, ?_, ?_⟩
  · exact D.injective_val_inner ((h₁.localInverse_right_inv hsrc).trans hv)
  · filter_upwards [(D.continuous_val.comp D.isOpenEmbedding_collar.continuous).continuousAt
      |>.preimage_mem_nhds (h₁.localInverse.open_source.mem_nhds hsrc)] with z hz
    exact D.val_injective (h₁.localInverse_right_inv hz)

variable [IsManifold (𝓡 d) ∞ T]

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin d)) (EuclideanHalfSpace 1)) D.Space :=
  D.isLocalHomeomorph_cover.chartedSpace D.surjective_cover

instance : IsManifold ((𝓡 d).prod (𝓡∂ 1)) ∞ D.Space :=
  D.hasSmoothLifts_cover.isManifold D.isLocalHomeomorph_cover D.surjective_cover

theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ D.cover :=
  D.hasSmoothLifts_cover.isLocalDiffeomorph D.isLocalHomeomorph_cover D.surjective_cover

theorem isLocalDiffeomorph_inner :
    IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ D.inner := fun p ↦
  (isLocalDiffeomorph_inl (M' := T × EuclideanHalfSpace 1) p).comp _ _
    (D.isLocalDiffeomorph_cover _)

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ D.collar := fun p ↦
  (isLocalDiffeomorph_inr (M' := D.innerSource) p).comp _ _ (D.isLocalDiffeomorph_cover _)

theorem contMDiff_val : ContMDiff ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞ D.val := fun z ↦ by
  obtain ⟨p | p, rfl⟩ := D.surjective_cover z
  · exact (D.isLocalDiffeomorph_inner p).contMDiffAt_comp_iff_o.1
      (D.isLocalDiffeomorph_val_inner p).contMDiffAt
  · exact (D.isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1
      ((D.isLocalDiffeomorph_collarMap.contMDiff.comp
        (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd))) p)

/-- Away from the zero section the inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val {z : D.Space} (hz : z ∉ D.collar '' {p | p.2 = 0}) :
    IsLocalDiffeomorphAt ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) ∞ D.val z := by
  obtain ⟨p, rfl⟩ := D.exists_inner_eq (mt D.val_mem_image_zero_iff.1 hz)
  exact (D.isLocalDiffeomorph_inner p).of_comp_right (D.isLocalDiffeomorph_val_inner p)

omit [IsManifold (𝓡 d) ∞ T] in
/-- The differential of the coordinate of the half-line, with the first factor fixed. -/
theorem differential_map_halfLineCoord (p : T × EuclideanHalfSpace 1) :
    differential ((𝓡 d).prod (𝓡∂ 1)) ((𝓡 d).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p =
      (ContinuousLinearMap.id ℝ _).prodMap (EuclideanSpace.proj (0 : Fin 1)) := by
  have hcoord : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero
  have h' : differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 = EuclideanSpace.proj (0 : Fin 1) := by
    rw [show halfLineCoord = (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ) ∘ (𝓡∂ 1) from rfl]
    exact (((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp p.2
      (𝓡∂ 1).hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.comp_id _)
  rw [← h']
  exact ((hasMFDerivAt_id (I := 𝓡 d) p.1).prodMap hcoord.hasMFDerivAt).mfderiv.trans
    (by rw [mfderiv_id]; rfl)

omit [IsManifold (𝓡 d) ∞ T] in
/-- The differential of the collar, read in space. -/
theorem differential_val_collar (p : T × EuclideanHalfSpace 1)
    (v : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin 1)) :
    differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) (D.val ∘ D.collar) p v =
      differential ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) D.collarMap (p.1, halfLineCoord p.2)
        (v.1, v.2 0) := by
  rw [show D.val ∘ D.collar = D.collarMap ∘ Prod.map id halfLineCoord from rfl,
    differential_comp ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp))
      (mdifferentiableAt_id.prodMap
        ((contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero)),
    differential_map_halfLineCoord]
  rfl

/-- The inclusion has bijective differentials, also on the boundary. -/
theorem bijective_differential_val (z : D.Space) :
    Bijective (differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D.val z) := by
  by_cases hz : z ∈ D.collar '' {p | p.2 = 0}
  swap
  · exact bijective_differential (D.isLocalDiffeomorphAt_val hz) (by simp)
  obtain ⟨p, -, rfl⟩ := hz
  have hd : Bijective (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) :=
    ⟨fun a b hab ↦ PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0],
      fun a ↦ ⟨WithLp.toLp 2 fun _ ↦ a, rfl⟩⟩
  have hbij : Bijective (differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) (D.val ∘ D.collar) p) := by
    rw [show (differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) (D.val ∘ D.collar) p : _ → _) =
        differential ((𝓡 d).prod 𝓘(ℝ)) (𝓡 (d + 1)) D.collarMap (p.1, halfLineCoord p.2) ∘
          Prod.map id (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ) from
      funext fun v ↦ D.differential_val_collar p v]
    exact (bijective_differential (D.isLocalDiffeomorph_collarMap _) (by simp)).comp
      (bijective_id.prodMap hd)
  rw [differential_comp ((D.contMDiff_val _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))] at hbij
  exact ((bijective_differential (D.isLocalDiffeomorph_collar p) (by simp)).of_comp_iff _).1 hbij

/-- The boundary is the zero section of the collar. -/
theorem boundary_eq :
    ((𝓡 d).prod (𝓡∂ 1)).boundary D.Space = D.collar '' {p | p.2 = 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra h
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((D.isLocalDiffeomorphAt_val h).isInteriorPoint_iff (by simp)).2
        BoundarylessManifold.isInteriorPoint) hz
  · rintro ⟨⟨u, s⟩, hs, rfl⟩
    refine ((D.isLocalDiffeomorph_collar (u, s)).isBoundaryPoint_iff (by simp)).1 ?_
    have : (u, s) ∈ ((𝓡 d).prod (𝓡∂ 1)).boundary (T × EuclideanHalfSpace 1) := by
      rw [boundary_prod_halfLine]
      exact halfLineCoord_eq_zero.2 hs
    exact this

/-- The orientation of space on the domain. -/
def orientation : ManifoldOrientation ((𝓡 d).prod (𝓡∂ 1)) D.Space :=
  (standardOrientation (d + 1)).comap D.val (D.contMDiff_val.of_le (by simp))
    D.bijective_differential_val

theorem isOrientationPreserving_val :
    IsOrientationPreserving D.orientation (standardOrientation (d + 1)) D.val :=
  ManifoldOrientation.isOrientationPreserving_comap _ _ _ _

/-- A chart of space in the domain, read in space, has surjective derivative. -/
theorem surjective_fderiv_val_comp {φ : EuclideanSpace ℝ (Fin (d + 1)) → D.Space}
    {x : EuclideanSpace ℝ (Fin (d + 1))}
    (hφ : IsLocalDiffeomorphAt (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ φ x) :
    Surjective (fderiv ℝ (D.val ∘ φ) x) := by
  have := mfderiv_comp x ((D.contMDiff_val (φ x)).mdifferentiableAt (by simp))
    (hφ.mdifferentiableAt (by simp))
  rw [mfderiv_eq_fderiv] at this
  intro w
  obtain ⟨a, ha⟩ := (D.bijective_differential_val (φ x)).2 w
  obtain ⟨u, hu⟩ := (bijective_differential hφ (by simp)).2 a
  exact ⟨u, (DFunLike.congr_fun this u).trans
    ((congrArg (differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D.val (φ x)) hu).trans ha)⟩

section Maps

variable {E' : Type*} [NormedAddCommGroup E'] [NormedSpace ℝ E'] {H' : Type*} [TopologicalSpace H']
  {J : ModelWithCorners ℝ E' H'} {P : Type*} [TopologicalSpace P] [ChartedSpace H' P]

/-- A map into the domain is smooth when it is smooth into space. -/
theorem contMDiffWithinAt_of_val {f : P → D.Space} {s : Set P} {x : P}
    (h : ContMDiffWithinAt J (𝓡 (d + 1)) ∞ (D.val ∘ f) s x) :
    ContMDiffWithinAt J ((𝓡 d).prod (𝓡∂ 1)) ∞ f s x := by
  have hc : ContinuousWithinAt f s x := D.isEmbedding_val.isInducing.continuousWithinAt_iff.2
    h.continuousWithinAt
  by_cases hz : f x ∈ D.collar '' {p | p.2 = 0}
  swap
  · have h₁ := D.isLocalDiffeomorphAt_val hz
    refine (h₁.localInverse_isLocalDiffeomorphAt.contMDiffAt.comp_contMDiffWithinAt x h)
      |>.congr_of_eventuallyEq ?_ (h₁.localInverse_left_inv h₁.localInverse_mem_target).symm
    filter_upwards [hc.preimage_mem_nhdsWithin
      (h₁.localInverse.open_target.mem_nhds h₁.localInverse_mem_target)] with w hw
    exact (h₁.localInverse_left_inv hw).symm
  obtain ⟨q, -, hq⟩ := hz
  have hfx : D.val (f x) = D.collarMap (q.1, halfLineCoord q.2) := congrArg D.val hq.symm
  have h₁ := D.isLocalDiffeomorph_collarMap (q.1, halfLineCoord q.2)
  have hsrc : (D.val ∘ f) x ∈ h₁.localInverse.source := by
    rw [Function.comp_apply, hfx]
    exact h₁.localInverse_mem_source
  have hev : ∀ᶠ w in 𝓝[s] x, (D.val ∘ f) w ∈ h₁.localInverse.source :=
    h.continuousWithinAt.preimage_mem_nhdsWithin (h₁.localInverse.open_source.mem_nhds hsrc)
  have hnonneg : ∀ w, (D.val ∘ f) w ∈ h₁.localInverse.source →
      0 ≤ (h₁.localInverse ((D.val ∘ f) w)).2 := fun w hw ↦
    (D.mem_carrier_iff _).1 ((h₁.localInverse_right_inv hw).symm ▸ D.val_mem (f w))
  have hG : ContMDiffWithinAt J ((𝓡 d).prod 𝓘(ℝ)) ∞
      (fun w ↦ h₁.localInverse ((D.val ∘ f) w)) s x := by
    have := h₁.localInverse_isLocalDiffeomorphAt.contMDiffAt
    rw [← hfx] at this
    exact this.comp_contMDiffWithinAt x h
  have hmk : ContMDiffWithinAt J (𝓡∂ 1) ∞
      (fun w ↦ halfLineMk (h₁.localInverse ((D.val ∘ f) w)).2)
      (s ∩ {w | (D.val ∘ f) w ∈ h₁.localInverse.source}) x := by
    refine ContMDiffWithinAt.comp x (contMDiffOn_halfLineMk _ (hnonneg x hsrc))
      ((contMDiff_snd.contMDiffAt.comp_contMDiffWithinAt x hG).mono inter_subset_left)
      fun w hw ↦ hnonneg w hw.2
  have key := (D.isLocalDiffeomorph_collar _).contMDiffAt.comp_contMDiffWithinAt x
    (((contMDiff_fst.contMDiffAt.comp_contMDiffWithinAt x hG).mono inter_subset_left).prodMk hmk)
  refine ((key.congr_of_eventuallyEq ?_ ?_).mono_of_mem_nhdsWithin
    (Filter.inter_mem self_mem_nhdsWithin hev))
  · filter_upwards [self_mem_nhdsWithin] with w hw
    refine D.val_injective ?_
    show D.val (f w) = D.collarMap (_, halfLineCoord (halfLineMk _))
    rw [halfLineCoord_mk, max_eq_left (hnonneg w hw.2)]
    exact (h₁.localInverse_right_inv hw.2).symm
  · refine D.val_injective ?_
    show D.val (f x) = D.collarMap (_, halfLineCoord (halfLineMk _))
    rw [halfLineCoord_mk, max_eq_left (hnonneg x hsrc)]
    exact (h₁.localInverse_right_inv hsrc).symm

/-- A map into the domain is smooth on a set when it is smooth there into space. -/
theorem contMDiffOn_of_val {f : P → D.Space} {s : Set P}
    (h : ContMDiffOn J (𝓡 (d + 1)) ∞ (D.val ∘ f) s) :
    ContMDiffOn J ((𝓡 d).prod (𝓡∂ 1)) ∞ f s :=
  fun x hx ↦ D.contMDiffWithinAt_of_val (h x hx)

end Maps

section Lift

variable [Nonempty T]

omit [IsManifold (𝓡 d) ∞ T] in
instance : Nonempty D.Space :=
  ⟨D.collar (Classical.arbitrary T, 0)⟩

/-- A point of space as a point of the domain, with junk outside it. -/
def retract (v : EuclideanSpace ℝ (Fin (d + 1))) : D.Space :=
  invFun D.val v

omit [IsManifold (𝓡 d) ∞ T] in
theorem val_retract {v : EuclideanSpace ℝ (Fin (d + 1))} (hv : v ∈ D.carrier) :
    D.val (D.retract v) = v :=
  invFun_eq (D.range_val.ge hv)

omit [IsManifold (𝓡 d) ∞ T] in
theorem retract_val (z : D.Space) : D.retract (D.val z) = z :=
  leftInverse_invFun D.val_injective z

theorem contMDiffOn_retract :
    ContMDiffOn (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) ∞ D.retract D.carrier :=
  D.contMDiffOn_of_val (contMDiffOn_id.congr fun _ hv ↦ D.val_retract hv)

omit [Nonempty T] in
theorem uniqueMDiffOn_carrier : UniqueMDiffOn (𝓡 (d + 1)) D.carrier := by
  rw [← D.range_val, ← image_univ]
  refine UniqueMDiffOn.image_denseRange' uniqueMDiffOn_univ
    (f' := fun z ↦ mfderiv ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D.val z)
    (fun z _ ↦ ((D.contMDiff_val z).mdifferentiableAt (by simp)).hasMFDerivAt.hasMFDerivWithinAt)
    fun z _ ↦ (D.bijective_differential_val z).2.denseRange

/-- A vector of space at a point of the domain as a tangent vector of the domain. -/
def lift (p v : EuclideanSpace ℝ (Fin (d + 1))) : TangentBundle ((𝓡 d).prod (𝓡∂ 1)) D.Space :=
  tangentMapWithin (𝓡 (d + 1)) ((𝓡 d).prod (𝓡∂ 1)) D.retract D.carrier
    ((tangentBundleModelSpaceHomeomorph (𝓡 (d + 1))).symm (p, v))

omit [IsManifold (𝓡 d) ∞ T] in
theorem lift_proj (p v : EuclideanSpace ℝ (Fin (d + 1))) : (D.lift p v).proj = D.retract p :=
  rfl

omit [IsManifold (𝓡 d) ∞ T] in
theorem val_lift_proj {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ∈ D.carrier)
    (v : EuclideanSpace ℝ (Fin (d + 1))) : D.val (D.lift p v).proj = p :=
  D.val_retract hp

theorem differential_val_lift {p : EuclideanSpace ℝ (Fin (d + 1))} (hp : p ∈ D.carrier)
    (v : EuclideanSpace ℝ (Fin (d + 1))) :
    differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D.val (D.lift p v).proj (D.lift p v).2 = v := by
  have h := mfderiv_comp_mfderivWithin p
    ((D.contMDiff_val (D.retract p)).mdifferentiableAt (by simp))
    ((D.contMDiffOn_retract p hp).mdifferentiableWithinAt (by simp)) (D.uniqueMDiffOn_carrier p hp)
  rw [mfderivWithin_congr (f := id) (f₁ := D.val ∘ D.retract) (fun w hw ↦ D.val_retract hw)
      (D.val_retract hp),
    mfderivWithin_id (D.uniqueMDiffOn_carrier p hp)] at h
  exact (DFunLike.congr_fun h v).symm

/-- Lifts of smooth fields along smooth curves in the domain are smooth. -/
theorem contMDiffOn_lift {c v : ℝ → EuclideanSpace ℝ (Fin (d + 1))} {s : Set ℝ}
    (hc : ContDiffOn ℝ ∞ c s) (hv : ContDiffOn ℝ ∞ v s) (hmem : MapsTo c s D.carrier) :
    ContMDiffOn 𝓘(ℝ) ((𝓡 d).prod (𝓡∂ 1)).tangent ∞ (fun t ↦ D.lift (c t) (v t)) s := by
  refine (D.contMDiffOn_retract.contMDiffOn_tangentMapWithin (m := ∞) le_rfl
    D.uniqueMDiffOn_carrier).comp ?_ fun t ht ↦ hmem ht
  refine contMDiff_tangentBundleModelSpaceHomeomorph_symm.comp_contMDiffOn ?_
  have h := hc.contMDiffOn.prodMk hv.contMDiffOn
  rw [chartedSpaceSelf_prod] at h
  exact h

/-- The velocity of a curve in the domain, read in space. -/
theorem differential_val_mfderivWithin {c : ℝ → EuclideanSpace ℝ (Fin (d + 1))} {s : Set ℝ}
    (hc : ContDiffOn ℝ ∞ c s) (hmem : MapsTo c s D.carrier) (hs : UniqueDiffOn ℝ s) {t : ℝ}
    (ht : t ∈ s) :
    differential ((𝓡 d).prod (𝓡∂ 1)) (𝓡 (d + 1)) D.val (D.retract (c t))
      (mfderivWithin 𝓘(ℝ) ((𝓡 d).prod (𝓡∂ 1)) (fun u ↦ D.retract (c u)) s t (1 : ℝ)) =
        derivWithin c s t := by
  have hcm : ContMDiffOn 𝓘(ℝ) ((𝓡 d).prod (𝓡∂ 1)) ∞ (fun u ↦ D.retract (c u)) s :=
    D.contMDiffOn_retract.comp hc.contMDiffOn hmem
  have h := mfderiv_comp_mfderivWithin t ((D.contMDiff_val _).mdifferentiableAt (by simp))
    ((hcm t ht).mdifferentiableWithinAt (by simp)) (hs t ht).uniqueMDiffWithinAt
  rw [mfderivWithin_congr (f := c) (f₁ := D.val ∘ fun u ↦ D.retract (c u))
    (fun u hu ↦ D.val_retract (hmem hu)) (D.val_retract (hmem ht)),
    mfderivWithin_eq_fderivWithin] at h
  exact (DFunLike.congr_fun h (1 : ℝ)).symm

end Lift

end CollaredDomain

end Canon.Manifold
