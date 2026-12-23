import Canon.Other.Proofs.Lemmas.Manifold.Disc
import Canon.Other.Proofs.Lemmas.Manifold.Orientation.Local
import Canon.Other.Proofs.Lemmas.Manifold.SumCollar

/-!
# Compact planar domains with collared boundary

A compact set of the plane, together with an injective local diffeomorphism `T × ℝ → ℂ` which
carries exactly `T × [0, ∞)` into it and whose zero section is all that separates it from being
open, is a manifold on the collar model `ℝ × [0, ∞)`, with collar `T × [0, ∞)` and boundary `T`.
-/

open scoped Manifold Topology ContDiff
open Function Set TopologicalSpace Topology

noncomputable section

namespace Canon.Manifold

/-- A compact planar set with a collar map of its boundary: an injective local diffeomorphism
that carries exactly the non-negative coordinates into the set, whose zero section is all that
separates the set from being open. -/
def PlanarDomain (T : Type) [TopologicalSpace T]
    [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T] : Type :=
  {D : Set ℂ × (T × ℝ → ℂ) // IsCompact D.1 ∧ Injective D.2 ∧
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ D.2 ∧
    (∀ p, D.2 p ∈ D.1 ↔ 0 ≤ p.2) ∧ IsOpen (D.1 \ D.2 '' {p | p.2 = 0})}

namespace PlanarDomain

variable {T : Type} [TopologicalSpace T] [ChartedSpace (EuclideanSpace ℝ (Fin 1)) T]
  (D : PlanarDomain T)

/-- The set. -/
def carrier : Set ℂ :=
  D.1.1

/-- The extended collar. -/
def collarMap : T × ℝ → ℂ :=
  D.1.2

theorem isCompact_carrier : IsCompact D.carrier :=
  D.2.1

theorem injective_collarMap : Injective D.collarMap :=
  D.2.2.1

theorem isLocalDiffeomorph_collarMap :
    IsLocalDiffeomorph ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) ∞ D.collarMap :=
  D.2.2.2.1

theorem mem_carrier_iff (p : T × ℝ) : D.collarMap p ∈ D.carrier ↔ 0 ≤ p.2 :=
  D.2.2.2.2.1 p

theorem isOpen_diff : IsOpen (D.carrier \ D.collarMap '' {p | p.2 = 0}) :=
  D.2.2.2.2.2

/-- The set as a space. -/
def Surface : Type :=
  D.carrier

instance : TopologicalSpace D.Surface :=
  inferInstanceAs (TopologicalSpace D.carrier)

instance : T2Space D.Surface :=
  inferInstanceAs (T2Space D.carrier)

instance : CompactSpace D.Surface :=
  isCompact_iff_compactSpace.1 D.isCompact_carrier

/-- The inclusion into the plane. -/
def val (z : D.Surface) : ℂ :=
  Subtype.val z

theorem val_injective : Injective D.val :=
  Subtype.val_injective

theorem continuous_val : Continuous D.val :=
  continuous_subtype_val

theorem isEmbedding_val : IsEmbedding D.val :=
  IsEmbedding.subtypeVal

theorem val_mem (z : D.Surface) : D.val z ∈ D.carrier :=
  Subtype.property z

/-- A map into the plane which is an open embedding and sends exactly the range of `i` into the
set restricts to an open embedding into it. -/
theorem isOpenEmbedding_mk {A B : Type*} [TopologicalSpace A] [TopologicalSpace B] {g : B → ℂ}
    {i : A → B} {f : A → D.Surface} (hg : IsOpenEmbedding g) (hi : IsEmbedding i)
    (hgi : D.val ∘ f = g ∘ i) (hrange : ∀ b, g b ∈ D.carrier → b ∈ range i) :
    IsOpenEmbedding f := by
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
def collar (p : T × EuclideanHalfSpace 1) : D.Surface :=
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

/-- The open upper half-plane read as the whole plane. -/
def planeChart (p : CollarGluing.strip (EuclideanSpace ℝ (Fin 1))) : ℂ :=
  CollaredDisc.planeEquiv (CollarGluing.stripLog p)

theorem isLocalDiffeomorph_planeChart :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ planeChart := fun p ↦ by
  refine (CollarGluing.isLocalDiffeomorph_stripLog (J := 𝓡 1) p).comp _ _ ?_
  rw [← modelWithCornersSelf_prod, chartedSpaceSelf_prod]
  exact CollaredDisc.planeEquiv.toDiffeomorph.isLocalDiffeomorph _

theorem injective_planeChart : Injective planeChart :=
  CollaredDisc.planeEquiv.injective.comp CollarGluing.stripLog_injective

/-- The part of the half-plane over the interior of the domain. -/
def innerSource : Opens (CollarGluing.strip (EuclideanSpace ℝ (Fin 1))) :=
  ⟨planeChart ⁻¹' (D.carrier \ D.collarMap '' {p | p.2 = 0}),
    D.isOpen_diff.preimage isLocalDiffeomorph_planeChart.contMDiff.continuous⟩

/-- The interior piece. -/
def inner (p : D.innerSource) : D.Surface :=
  ⟨planeChart p.1, p.2.1⟩

theorem isLocalDiffeomorph_val_inner :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (D.val ∘ D.inner) := fun p ↦
  (D.innerSource.isLocalDiffeomorph_val p).comp _ _ (isLocalDiffeomorph_planeChart _)

theorem injective_val_inner : Injective (D.val ∘ D.inner) :=
  injective_planeChart.comp Subtype.val_injective

theorem isOpenEmbedding_inner : IsOpenEmbedding D.inner := by
  have hg : IsOpenEmbedding (D.val ∘ D.inner) :=
    D.isLocalDiffeomorph_val_inner.isOpenEmbedding D.injective_val_inner
  exact D.isOpenEmbedding_mk (i := id) hg IsEmbedding.id rfl fun b _ ↦ ⟨b, rfl⟩

theorem exists_inner_eq {z : D.Surface} (hz : D.val z ∉ D.collarMap '' {p | p.2 = 0}) :
    ∃ p, D.inner p = z := by
  obtain ⟨p, hp⟩ := CollarGluing.stripLog_surjective (CollaredDisc.planeEquiv.symm (D.val z))
  have hp' : planeChart p = D.val z := by
    rw [planeChart, hp, ContinuousLinearEquiv.apply_symm_apply]
  have hmem : p ∈ D.innerSource := by
    show planeChart p ∈ D.carrier \ _
    rw [hp']
    exact ⟨D.val_mem z, hz⟩
  exact ⟨⟨p, hmem⟩, D.val_injective hp'⟩

theorem val_mem_image_zero_iff {z : D.Surface} :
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
def cover : D.innerSource ⊕ T × EuclideanHalfSpace 1 → D.Surface :=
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
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ (D.val ∘ D.collar) p :=
  (((Diffeomorph.refl (𝓡 1) T ∞).isLocalDiffeomorph p.1).prodMap
    (isLocalDiffeomorphAt_halfLineCoord hp)).comp _ _ (D.isLocalDiffeomorph_collarMap _)

theorem hasSmoothLifts_cover : HasSmoothLifts ((𝓡 1).prod (𝓡∂ 1)) ∞ D.cover := by
  refine HasSmoothLifts.sumElim D.isOpenEmbedding_inner.injective.hasSmoothLifts
    D.isOpenEmbedding_collar.injective.hasSmoothLifts fun q p h ↦ ?_
  have hv : D.val (D.collar q) = D.val (D.inner p) := congrArg D.val h
  have hq : 0 < halfLineCoord q.2 := by
    refine (halfLineCoord_nonneg _).lt_of_ne fun hq ↦ p.2.2 ⟨(q.1, halfLineCoord q.2), hq.symm, ?_⟩
    exact hv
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

variable [IsManifold (𝓡 1) ∞ T]

instance : ChartedSpace (ModelProd (EuclideanSpace ℝ (Fin 1)) (EuclideanHalfSpace 1)) D.Surface :=
  D.isLocalHomeomorph_cover.chartedSpace D.surjective_cover

instance : IsManifold ((𝓡 1).prod (𝓡∂ 1)) ∞ D.Surface :=
  D.hasSmoothLifts_cover.isManifold D.isLocalHomeomorph_cover D.surjective_cover

theorem isLocalDiffeomorph_cover :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ D.cover :=
  D.hasSmoothLifts_cover.isLocalDiffeomorph D.isLocalHomeomorph_cover D.surjective_cover

theorem isLocalDiffeomorph_inner :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ D.inner := fun p ↦
  (isLocalDiffeomorph_inl (M' := T × EuclideanHalfSpace 1) p).comp _ _
    (D.isLocalDiffeomorph_cover _)

theorem isLocalDiffeomorph_collar :
    IsLocalDiffeomorph ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod (𝓡∂ 1)) ∞ D.collar := fun p ↦
  (isLocalDiffeomorph_inr (M' := D.innerSource) p).comp _ _ (D.isLocalDiffeomorph_cover _)

theorem contMDiff_val : ContMDiff ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ D.val := fun z ↦ by
  obtain ⟨p | p, rfl⟩ := D.surjective_cover z
  · exact (D.isLocalDiffeomorph_inner p).contMDiffAt_comp_iff_o.1
      (D.isLocalDiffeomorph_val_inner p).contMDiffAt
  · exact (D.isLocalDiffeomorph_collar p).contMDiffAt_comp_iff_o.1
      ((D.isLocalDiffeomorph_collarMap.contMDiff.comp
        (contMDiff_fst.prodMk (contMDiff_halfLineCoord.comp contMDiff_snd))) p)

/-- Away from the zero section the inclusion is a local diffeomorphism. -/
theorem isLocalDiffeomorphAt_val {z : D.Surface} (hz : z ∉ D.collar '' {p | p.2 = 0}) :
    IsLocalDiffeomorphAt ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) ∞ D.val z := by
  obtain ⟨p, rfl⟩ := D.exists_inner_eq (mt D.val_mem_image_zero_iff.1 hz)
  exact (D.isLocalDiffeomorph_inner p).of_comp_right (D.isLocalDiffeomorph_val_inner p)

/-- The inclusion has bijective differentials, also on the boundary. -/
theorem bijective_differential_val (z : D.Surface) :
    Bijective (differential ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) D.val z) := by
  by_cases hz : z ∈ D.collar '' {p | p.2 = 0}
  swap
  · exact bijective_differential (D.isLocalDiffeomorphAt_val hz) (by simp)
  obtain ⟨p, -, rfl⟩ := hz
  have hcoord : MDifferentiableAt (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 :=
    (contMDiff_halfLineCoord (n := 1)).mdifferentiableAt one_ne_zero
  have hd : Bijective (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2) := by
    have h' : differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2 = EuclideanSpace.proj (0 : Fin 1) := by
      rw [show halfLineCoord = (EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ) ∘ (𝓡∂ 1) from rfl]
      exact (((EuclideanSpace.proj (0 : Fin 1) : _ →L[ℝ] ℝ).hasFDerivAt.hasMFDerivAt).comp p.2
        (𝓡∂ 1).hasMFDerivAt).mfderiv.trans (ContinuousLinearMap.comp_id _)
    rw [h']
    exact ⟨fun a b hab ↦ PiLp.ext fun i ↦ by rwa [Subsingleton.elim i 0],
      fun a ↦ ⟨WithLp.toLp 2 fun _ ↦ a, rfl⟩⟩
  have hid : MDifferentiableAt (𝓡 1) (𝓡 1) id p.1 := mdifferentiableAt_id
  have hprod : differential ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p =
      (ContinuousLinearMap.id ℝ _).prodMap (differential (𝓡∂ 1) 𝓘(ℝ) halfLineCoord p.2) :=
    ((hasMFDerivAt_id (I := 𝓡 1) p.1).prodMap hcoord.hasMFDerivAt).mfderiv.trans
      (by rw [mfderiv_id]; rfl)
  have hcomp : differential ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (D.val ∘ D.collar) p =
      (differential ((𝓡 1).prod 𝓘(ℝ)) 𝓘(ℝ, ℂ) D.collarMap (p.1, halfLineCoord p.2)).comp
        (differential ((𝓡 1).prod (𝓡∂ 1)) ((𝓡 1).prod 𝓘(ℝ)) (Prod.map id halfLineCoord) p) :=
    differential_comp (f := Prod.map id halfLineCoord)
      ((D.isLocalDiffeomorph_collarMap _).mdifferentiableAt (by simp)) (hid.prodMap hcoord)
  have hbij : Bijective (differential ((𝓡 1).prod (𝓡∂ 1)) 𝓘(ℝ, ℂ) (D.val ∘ D.collar) p) := by
    rw [hcomp, hprod]
    exact (bijective_differential (D.isLocalDiffeomorph_collarMap _) (by simp)).comp
      (bijective_id.prodMap hd)
  rw [differential_comp ((D.contMDiff_val _).mdifferentiableAt (by simp))
    ((D.isLocalDiffeomorph_collar p).mdifferentiableAt (by simp))] at hbij
  exact ((bijective_differential (D.isLocalDiffeomorph_collar p) (by simp)).of_comp_iff _).1 hbij

/-- The boundary is the zero section of the collar. -/
theorem boundary_eq :
    ((𝓡 1).prod (𝓡∂ 1)).boundary D.Surface = D.collar '' {p | p.2 = 0} := by
  ext z
  refine ⟨fun hz ↦ ?_, ?_⟩
  · by_contra h
    exact (ModelWithCorners.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (((D.isLocalDiffeomorphAt_val h).isInteriorPoint_iff (by simp)).2
        BoundarylessManifold.isInteriorPoint) hz
  · rintro ⟨⟨u, s⟩, hs, rfl⟩
    refine ((D.isLocalDiffeomorph_collar (u, s)).isBoundaryPoint_iff (by simp)).1 ?_
    have : (u, s) ∈ ((𝓡 1).prod (𝓡∂ 1)).boundary (T × EuclideanHalfSpace 1) := by
      rw [boundary_prod_halfLine]
      exact halfLineCoord_eq_zero.2 hs
    exact this

end PlanarDomain

end Canon.Manifold
