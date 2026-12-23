import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.FacePush
import Canon.Other.Proofs.Lemmas.Manifold.HandlebodyExtension.SlabTransport
import Canon.Other.Proofs.Lemmas.Manifold.PeripheralRigid.CutCore
import Canon.Other.Proofs.Lemmas.Manifold.ThreeSurface.LevelTopology

/-!
# Discs among the surfaces to cut along

A slab of a surface restricts to each clopen part of it. If the other components of the surface are
discs and slabs cut the core of the whole surface into balls, then slabs cut the core of the part
into balls: the slabs of the discs join the others once their faces are cleared.

## Main definitions

* `Canon.CutFrame.restrict`
* `Canon.CutFrame.coreEdge`: the boundary of the core.

## Main results

* `Canon.CutFrame.exists_slabsInBody_cutCore`
* `Canon.CutFrame.exists_slabs_of_discs`
-/

noncomputable section

open Set Metric Function Topology
open scoped Manifold ContDiff

namespace Canon

/-- The space. -/
private abbrev E3 := EuclideanSpace ℝ (Fin 3)

/-- The plane. -/
private abbrev E2 := EuclideanSpace ℝ (Fin 2)

/-- A disc times an interval. -/
private abbrev Slab : Type := closedBall (0 : E2) 1 × Icc (-1 : ℝ) 1

/-- A part of a set whose rest is closed is open in it. -/
theorem isOpen_preimage_of_isClosed_sdiff {X : Type*} [TopologicalSpace X] {S T : Set X}
    (hST : IsClosed (S \ T)) : IsOpen (Subtype.val ⁻¹' T : Set S) := by
  rw [show (Subtype.val ⁻¹' T : Set S) = (Subtype.val ⁻¹' (S \ T))ᶜ from
    Set.ext fun x => ⟨fun hx h => h.2 hx, fun hx => not_not.1 fun h => hx ⟨x.2, h⟩⟩]
  exact (hST.preimage continuous_subtype_val).isOpen_compl

namespace CutFrame

section

variable {M : Type*} [TopologicalSpace M] [ChartedSpace (EuclideanHalfSpace 3) M]
  [IsManifold (𝓡∂ 3) ∞ M] {S : Set M} (D : CutFrame S) {T : Set M}

/-- The boundary of the core: what of the boundary of the manifold lies in it, and the copies of
the surface. -/
def coreEdge : Set M :=
  manifoldBoundary 3 M ∩ D.cutCore ∪ D.slab '' {p | |(p.2 : ℝ)| = 1}

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the collar is joined to its foot by the collar points over the foot below it. -/
theorem exists_collarSegment (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) :
    ∃ C : Set M, IsPreconnected C ∧ (p.1 : M) ∈ C ∧ D.collar p ∈ C ∧
      ∀ x ∈ C, ∃ q, q.1 = p.1 ∧ (q.2 : ℝ) ≤ p.2 ∧ D.collar q = x := by
  let g : Icc (0 : ℝ) p.2 → M := fun s =>
    D.collar (p.1, ⟨s, s.2.1, s.2.2.trans_lt p.2.2.2⟩)
  have : PreconnectedSpace (Icc (0 : ℝ) p.2) := Subtype.preconnectedSpace isPreconnected_Icc
  exact ⟨range g, isPreconnected_range (D.isCollar.isOpenEmbedding.continuous.comp (by fun_prop)),
    ⟨⟨0, le_rfl, p.2.2.1⟩, D.isCollar.apply_zero _⟩, ⟨⟨p.2, p.2.2.1, le_refl _⟩, rfl⟩,
    fun _ ⟨s, hs⟩ => ⟨(p.1, ⟨s, s.2.1, s.2.2.trans_lt p.2.2.2⟩), rfl, s.2.2, hs⟩⟩

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the collar lies in a clopen part of the surface with its foot. -/
theorem collar_mem_part_iff (hTS : T ⊆ S) (hT : IsClosed T) (hST : IsClosed (S \ T))
    (p : manifoldBoundary 3 M × Ico (0 : ℝ) 1) : D.collar p ∈ T ↔ (p.1 : M) ∈ T := by
  obtain ⟨C, hC, h0, h1, hq⟩ := D.exists_collarSegment p
  suffices key : ∀ z ∈ C, z ∈ T → C ⊆ T from
    ⟨fun h => key _ h1 h h0, fun h => key _ h0 h h1⟩
  intro z hz hzT
  have hS : C ⊆ S := fun x hx => by
    obtain ⟨q, hq1, -, rfl⟩ := hq x hx
    obtain ⟨q', hq1', -, rfl⟩ := hq z hz
    exact (D.isCollar.mem_iff q).2 (hq1 ▸ hq1' ▸ (D.isCollar.mem_iff q').1 (hTS hzT))
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hC T (S \ T) hT hST
      (hS.trans (union_sdiff_cancel hTS).ge) (by rw [inter_sdiff_self, inter_empty]) with h | h
  exacts [h, absurd hzT (h hz).2]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- A point of the collar up to the depth lies in the slab over a clopen part with its foot. -/
theorem collar_mem_range_part (hT : IsClosed T) (hST : IsClosed (S \ T))
    {p : manifoldBoundary 3 M × Ico (0 : ℝ) 1} (hp : (p.2 : ℝ) ≤ D.depth) :
    D.collar p ∈ D.slab '' {q | (q.1 : M) ∈ T} ↔ (p.1 : M) ∈ D.slab '' {q | (q.1 : M) ∈ T} := by
  have h1 : IsOpen (D.slab '' {q | (q.1 : M) ∈ T}) := by
    refine D.isOpenEmbedding.isOpenMap _ ?_
    exact (isOpen_preimage_of_isClosed_sdiff hST).preimage continuous_fst
  have h2 : IsOpen (D.slab '' {q | (q.1 : M) ∉ T}) :=
    D.isOpenEmbedding.isOpenMap _
      (hT.isOpen_compl.preimage (continuous_subtype_val.comp continuous_fst))
  obtain ⟨C, hC, hC0, hC1, hq⟩ := D.exists_collarSegment p
  suffices key : ∀ z ∈ C, z ∈ D.slab '' {q | (q.1 : M) ∈ T} →
      C ⊆ D.slab '' {q | (q.1 : M) ∈ T} from
    ⟨fun h => key _ hC1 h hC0, fun h => key _ hC0 h hC1⟩
  intro z hz hzT
  refine hC.subset_left_of_subset_union h1 h2 ?_ ?_ ⟨z, hz, hzT⟩
  · refine disjoint_left.2 fun y hy hy' => ?_
    obtain ⟨r, hr, rfl⟩ := hy
    obtain ⟨r', hr', he⟩ := hy'
    exact hr' (D.isOpenEmbedding.injective he ▸ hr)
  · intro y hy
    obtain ⟨q, hq1, hq2, rfl⟩ := hq y hy
    obtain ⟨q', hq1', hq2', rfl⟩ := hq z hz
    obtain ⟨r, hr⟩ := (D.collar_mem_slab q (hq2.trans hp)).2
      (hq1 ▸ hq1' ▸ (D.collar_mem_slab q' (hq2'.trans hp)).1 (image_subset_range _ _ hzT))
    exact (em ((r.1 : M) ∈ T)).imp (fun h => ⟨r, h, hr⟩) fun h => ⟨r, h, hr⟩

/-- The slab over a clopen part of the surface, with the same collar. -/
def restrict (hTS : T ⊆ S) (hT : IsClosed T) (hST : IsClosed (S \ T)) : CutFrame T :=
  have hrange : range (fun p : T × Ioo (-3 : ℝ) 3 => D.slab (Set.inclusion hTS p.1, p.2)) =
      D.slab '' {q | (q.1 : M) ∈ T} := Set.ext fun x =>
    ⟨fun ⟨p, hp⟩ => ⟨_, p.1.2, hp⟩, fun ⟨q, hq, hqx⟩ => ⟨(⟨q.1, hq⟩, q.2), hqx⟩⟩
  have hsub : range (fun p : T × Ioo (-3 : ℝ) 3 => D.slab (Set.inclusion hTS p.1, p.2)) ⊆
      range D.slab := range_subset_iff.2 fun _ => mem_range_self _
  { collar := D.collar
    proj := D.proj
    height := D.height
    slab := fun p => D.slab (Set.inclusion hTS p.1, p.2)
    level := D.level
    retr := D.retr
    depth := D.depth
    isCollar := { D.isCollar with mem_iff := D.collar_mem_part_iff hTS hT hST }
    boundary_subset := D.boundary_subset
    depth_pos := D.depth_pos
    depth_lt := D.depth_lt
    isOpenEmbedding := D.isOpenEmbedding.comp
      ((IsOpenEmbedding.inclusion hTS (isOpen_preimage_of_isClosed_sdiff hST)).prodMap
        IsOpenEmbedding.id)
    slab_zero := fun s => D.slab_zero (Set.inclusion hTS s)
    level_slab := fun _ => D.level_slab _
    retr_slab := fun _ => D.retr_slab _
    continuousOn_retr := D.continuousOn_retr.mono hsub
    smooth_level := D.smooth_level.mono hsub
    regular := fun z hz => D.regular z (hsub hz)
    slab_mem_boundary := fun _ => D.slab_mem_boundary _
    collar_mem_slab := fun p hp => by
      rw [hrange]
      exact D.collar_mem_range_part hT hST hp
    level_proj := fun p hp h => D.level_proj p hp (hsub h) }

end

section

variable {N : Type} [TopologicalSpace N] [ChartedSpace E3 N] [T2Space N] {h : N → ℝ}
  [ChartedSpace (EuclideanHalfSpace 3) {x // 0 ≤ h x}] {S : Set {x // 0 ≤ h x}} (D : CutFrame S)

/-- Slabs of a side homeomorphic to the core are carried to slabs of the core. -/
theorem exists_slabsInBody_cutCore [Nonempty {x // 0 ≤ h x}] (hh : Chartwise.IsCompactSide h)
    (hbd : manifoldBoundary 3 {x // 0 ≤ h x} = {x : {x // 0 ≤ h x} | h x = 0})
    (hS : IsClosed S) {L : Type} [TopologicalSpace L] [T2Space L] [ChartedSpace E3 L] {k : L → ℝ}
    (hk : Chartwise.IsCompactSide k) (Φ : D.cutCore ≃ₜ {x // 0 ≤ k x}) {m : ℕ}
    {e : Fin m → Slab → L} (he : SlabsInBody e {x | 0 ≤ k x} {x | k x = 0}) :
    ∃ e' : Fin m → Slab → {x // 0 ≤ h x}, SlabsInBody e' D.cutCore D.coreEdge ∧
      ((∀ z ∈ slabComplement e {x | 0 ≤ k x},
          Nonempty (connectedComponentIn (slabComplement e {x | 0 ≤ k x}) z ≃ₜ
            closedBall (0 : E3) 1)) →
        ∀ z ∈ slabComplement e' D.cutCore,
          Nonempty (connectedComponentIn (slabComplement e' D.cutCore) z ≃ₜ
            closedBall (0 : E3) 1)) := by
  classical
  let x₀ : {x // 0 ≤ h x} := Classical.arbitrary _
  let f : L → {x // 0 ≤ h x} := fun y => if hy : 0 ≤ k y then (Φ.symm ⟨y, hy⟩).1 else x₀
  have hf : ∀ y (hy : 0 ≤ k y), f y = (Φ.symm ⟨y, hy⟩).1 := fun y hy => dif_pos hy
  have hfc : ContinuousOn f {x | 0 ≤ k x} := continuousOn_iff_continuous_domRestrict.2
    ((continuous_subtype_val.comp Φ.symm.continuous).congr fun y => (hf y.1 y.2).symm)
  have hfi : InjOn f {x | 0 ≤ k x} := fun a ha b hb hab => by
    rw [hf a ha, hf b hb] at hab
    exact congrArg Subtype.val (Φ.symm.injective (Subtype.ext hab) :)
  have hU : f '' {x | 0 ≤ k x} = D.cutCore := by
    ext x
    refine ⟨?_, fun hx => ⟨(Φ ⟨x, hx⟩).1, (Φ ⟨x, hx⟩).2, ?_⟩⟩
    · rintro ⟨y, hy, rfl⟩
      rw [hf y hy]
      exact (Φ.symm ⟨y, hy⟩).2
    · rw [hf _ (Φ ⟨x, hx⟩).2, Subtype.coe_eta, Φ.symm_apply_apply]
  have hF : f '' {x | k x = 0} = D.coreEdge := by
    ext x
    refine ⟨?_, fun hx => ?_⟩
    · rintro ⟨y, hy : k y = 0, rfl⟩
      rw [hf y hy.ge]
      have := (D.apply_eq_zero_iff_of_homeomorph_cutCore hh hbd hS hk Φ (Φ.symm ⟨y, hy.ge⟩)).1
        (by rw [Φ.apply_symm_apply]; exact hy)
      exact this.imp (fun h' => ⟨h', (Φ.symm ⟨y, hy.ge⟩).2⟩) id
    · have hxc : x ∈ D.cutCore := by
        rcases hx with hx | ⟨p, hp, rfl⟩
        · exact hx.2
        · rintro ⟨q, hq, hqp⟩
          rw [D.isOpenEmbedding.injective hqp] at hq
          exact absurd hp (ne_of_lt hq)
      refine ⟨(Φ ⟨x, hxc⟩).1, (D.apply_eq_zero_iff_of_homeomorph_cutCore hh hbd hS hk Φ
        ⟨x, hxc⟩).2 (hx.imp (fun h' => h'.1) id), ?_⟩
      rw [hf _ (Φ ⟨x, hxc⟩).2, Subtype.coe_eta, Φ.symm_apply_apply]
  refine ⟨fun i => f ∘ e i, hU ▸ hF ▸ he.transport hfc hfi, fun hball z hz => ?_⟩
  rw [← hU] at hz ⊢
  exact he.nonempty_homeomorph_component_transport hfc hfi hball hz

end

section

variable {M : Type*} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanHalfSpace 3) M] [IsManifold (𝓡∂ 3) ∞ M] {S T : Set M}

omit [T2Space M] in
/-- The rim of a disc that is a smooth two-sided surface is where it meets the boundary. -/
theorem mem_boundary_iff_norm_eq_one {A : Set M} (hA : IsSmoothTwoSidedSurface A)
    (φ : closedBall (0 : E2) 1 ≃ₜ A) (z : closedBall (0 : E2) 1) :
    (φ z : M) ∈ manifoldBoundary 3 M ↔ ‖(z : E2)‖ = 1 := by
  rw [← hA.mem_boundary_iff, ← image_manifoldBoundary φ, φ.injective.mem_set_image,
    mem_manifoldBoundary_closedBall_iff]

omit [IsManifold (𝓡∂ 3) ∞ M] in
/-- Slabs that cut the core of a surface into balls give such slabs for the core of a part of it
whose rest consists of discs. -/
theorem exists_slabs_of_discs (D : CutFrame S) (hTS : T ⊆ S) (hT : IsClosed T)
    (hST : IsClosed (S \ T)) {k : ℕ} (φ : Fin k → closedBall (0 : E2) 1 → S)
    (hφc : ∀ i, Continuous (φ i))
    (hφi : Injective fun q : Fin k × closedBall (0 : E2) 1 => φ q.1 q.2)
    (hφr : ⋃ i, range (φ i) = {s : S | (s : M) ∉ T})
    (hφb : ∀ i z, (φ i z : M) ∈ manifoldBoundary 3 M ↔ ‖(z : E2)‖ = 1)
    {l : ℕ} {a : Fin l → Slab → M}
    (hU : SlabsInBody a (D.restrict hTS hT hST).cutCore (D.restrict hTS hT hST).coreEdge)
    {m : ℕ} {e : Fin m → Slab → M} (he : SlabsInBody e D.cutCore D.coreEdge)
    (hball : ∀ z ∈ slabComplement e D.cutCore,
      Nonempty (connectedComponentIn (slabComplement e D.cutCore) z ≃ₜ closedBall (0 : E3) 1)) :
    ∃ (n : ℕ) (e' : Fin n → Slab → M),
      SlabsInBody e' (D.restrict hTS hT hST).cutCore (D.restrict hTS hT hST).coreEdge ∧
      ∀ z ∈ slabComplement e' (D.restrict hTS hT hST).cutCore,
        Nonempty (connectedComponentIn (slabComplement e' (D.restrict hTS hT hST).cutCore) z ≃ₜ
          closedBall (0 : E3) 1) := by
  set D' := D.restrict hTS hT hST
  have hdbl : ∀ t : Icc (-1 : ℝ) 1, 2 * (t : ℝ) ∈ Ioo (-3 : ℝ) 3 := fun t => by
    constructor <;> linarith [t.2.1, t.2.2]
  let d : Fin k → Slab → M := fun i w => D.slab (φ i w.1, ⟨2 * w.2, hdbl w.2⟩)
  have hdi : ∀ {i j w w'}, d i w = d j w' → i = j ∧ w = w' := fun {i j w w'} h => by
    have h' := Prod.mk.injEq .. ▸ D.isOpenEmbedding.injective h
    obtain ⟨h1, h2⟩ := Prod.ext_iff.1 (@hφi (i, w.1) (j, w'.1) h'.1)
    refine ⟨h1, Prod.ext h2 (Subtype.ext ?_)⟩
    exact mul_left_cancel₀ two_ne_zero (congrArg Subtype.val h'.2 :)
  have hdc : ∀ i, Continuous (d i) := fun i => D.isOpenEmbedding.continuous.comp
    (((hφc i).comp continuous_fst).prodMk (Continuous.subtype_mk (by fun_prop) _))
  have hnot : ∀ i z, (φ i z : M) ∉ T := fun i z =>
    hφr.subset (mem_iUnion_of_mem i (mem_range_self z))
  have hne : ∀ i w (p : T × Ioo (-3 : ℝ) 3), d i w ≠ D'.slab p := fun i w p h => by
    have h' : φ i w.1 = Set.inclusion hTS p.1 :=
      congrArg Prod.fst (D.isOpenEmbedding.injective h)
    exact hnot i w.1 (h' ▸ p.1.2)
  have hsub : ∀ i, range (d i) ⊆ D'.cutCore := by
    rintro i _ ⟨w, rfl⟩ ⟨p, -, hp⟩
    exact hne i w p hp.symm
  have hd : SlabsInBody d D'.cutCore D'.coreEdge := by
    refine ⟨hU.isManifold, hU.isCompact, hU.boundary_eq, fun i => ?_, hsub, fun i w => ?_,
      fun i j hij => disjoint_left.2 fun x ⟨w, hw⟩ ⟨w', hw'⟩ => hij (hdi (hw.trans hw'.symm)).1⟩
    · exact ((hdc i).isClosedEmbedding fun w w' h => (hdi h).2).isEmbedding
    · refine ⟨fun h => ?_, fun h => .inl ⟨(D.slab_mem_boundary _).2 ((hφb i w.1).2 h),
        hsub i (mem_range_self w)⟩⟩
      rcases h with h | ⟨p, -, hp⟩
      · exact (hφb i w.1).1 ((D.slab_mem_boundary _).1 h.1)
      · exact absurd hp.symm (hne i w p)
  -- the half slabs of the discs and the band of the part make the band of the surface
  have hcases : ∀ (q : S × Ioo (-3 : ℝ) 3), |(q.2 : ℝ)| ≤ 1 →
      (∃ p, (D'.slab p = D.slab q) ∧ (p.2 : ℝ) = q.2) ∨
      ∃ i w, d i w = D.slab q ∧ |(w.2 : ℝ)| = |(q.2 : ℝ)| / 2 := fun q hq => by
    by_cases hqT : (q.1 : M) ∈ T
    · exact .inl ⟨(⟨q.1, hqT⟩, q.2), rfl, rfl⟩
    · obtain ⟨i, z, hz⟩ := mem_iUnion.1 (hφr.superset hqT)
      refine .inr ⟨i, (z, ⟨q.2 / 2, by
        constructor <;> linarith [(abs_le.1 hq).1, (abs_le.1 hq).2]⟩),
        congrArg D.slab (Prod.ext hz (Subtype.ext (mul_div_cancel₀ _ two_ne_zero))), ?_⟩
      rw [abs_div, abs_two]
  have hcore : D'.cutCore \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2} = D.cutCore := by
    ext x
    refine ⟨fun hx ⟨q, hq, hqx⟩ => ?_, fun hx => ⟨fun ⟨p, hp, hpx⟩ => hx ⟨_, hp, hpx⟩, ?_⟩⟩
    · rcases hcases q (le_of_lt hq) with ⟨p, hp, hp2⟩ | ⟨i, w, hw, hw2⟩
      · exact hx.1 ⟨p, show |(p.2 : ℝ)| < 1 from hp2 ▸ hq, hp.trans hqx⟩
      · exact hx.2 (mem_iUnion.2 ⟨i, w, show |(w.2 : ℝ)| < 1 / 2 by
          rw [hw2]; linarith [show |(q.2 : ℝ)| < 1 from hq], hw.trans hqx⟩)
    · intro hxm
      obtain ⟨i, w, hw : |(w.2 : ℝ)| < 1 / 2, rfl⟩ := mem_iUnion.1 hxm
      exact hx ⟨_, show |2 * (w.2 : ℝ)| < 1 by rw [abs_mul, abs_two]; linarith, rfl⟩
  have hedge : (D'.coreEdge \ ⋃ i, d i '' {w | |(w.2 : ℝ)| < 1 / 2}) ∪
      ⋃ i, d i '' {w | |(w.2 : ℝ)| = 1 / 2} = D.coreEdge := by
    ext x
    constructor
    · rintro (⟨hx | ⟨p, hp, rfl⟩, hxh⟩ | hx)
      · exact .inl ⟨hx.1, hcore.subset ⟨hx.2, hxh⟩⟩
      · exact .inr ⟨_, hp, rfl⟩
      · obtain ⟨i, w, hw : |(w.2 : ℝ)| = 1 / 2, rfl⟩ := mem_iUnion.1 hx
        exact .inr ⟨_, show |2 * (w.2 : ℝ)| = 1 by rw [abs_mul, abs_two, hw]; norm_num, rfl⟩
    · rintro (hx | ⟨q, hq, rfl⟩)
      · exact .inl ⟨.inl ⟨hx.1, (hcore.superset hx.2).1⟩, (hcore.superset hx.2).2⟩
      · rcases hcases q (le_of_eq hq) with ⟨p, hp, hp2⟩ | ⟨i, w, hw, hw2⟩
        · refine .inl ⟨.inr ⟨p, show |(p.2 : ℝ)| = 1 from hp2 ▸ hq, hp⟩, fun hm => ?_⟩
          obtain ⟨i, w, -, hw⟩ := mem_iUnion.1 hm
          exact hne i w p (hw.trans hp.symm)
        · exact .inr (mem_iUnion.2 ⟨i, w, hw2.trans (by rw [show |(q.2 : ℝ)| = 1 from hq]), hw⟩)
  exact hd.exists_slabs_of_halved (e := e) (by rwa [hcore, hedge]) (by rwa [hcore])

end

end CutFrame

end Canon

end
