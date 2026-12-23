/-
The boxes of the handles of a surgery over a part of the manifold.
-/
import Canon.Lemmas.BordismPresentation.Signature.Proofs.FourBound.HandleEnds

/-!
# The boxes of the handles over a part of the manifold

For a set `S` of the manifold which contains the unit tubes of the components in `J`, the box of
`S` is the part of bounded height of the handle cobordism over `S`, the handles of the components
in `J` included. It depends only on these components: the part over an open set `V ⊇ S` which
meets no tube of another component goes to the handle cobordism of the components in `J` alone.

## Main definitions

* `HandleCobordism.smallHandle g i`: the handle over the open unit tube.
* `HandleCobordism.region g V J`: the part of height in `(-4, 4)` over `V`.
* `HandleCobordism.box g S J`: the part of height in `[-7/4, 7/4]` over `S`.
* `HandleCobordism.lift g g₂ V e`: the map to the handle cobordism of a subfamily.

## Main results

* `HandleCobordism.isCompact_box`, `HandleCobordism.box_subset_region`.
* `HandleCobordism.lift_image_box`, `HandleCobordism.preservesAt_lift`.

This file contains lemmas and auxiliary definitions only.
-/

open scoped Manifold ContDiff Topology
open Set Function Filter BordismB
open Canon (coreCircle IsFramedSurgeryGluing exchangeCircles)
open Canon.RokhlinTrace

noncomputable section

namespace BordismPresentation.Signature.HandleCobordism

variable {N N' : ClosedOrientedManifold 3} {ι : Type} {τ : ι → Circle × ℂ → N.carrier}
  {σ : ι → Circle × ℂ → N'.carrier} {ψ : N.carrier → N'.carrier}
  (g : IsFramedSurgeryGluing N.toOther.orientation N'.toOther.orientation τ σ ψ)
  [Nonempty N.carrier]

/-- The handle over the open unit tube. -/
def smallHandle (i : ι) : Set (Carrier g) :=
  handle g i '' {x | ‖x.1‖ * ‖x.2‖ < 1}

/-- The part of height in `(-4, 4)` over a set of the manifold, with the handles of some
components. -/
def region (V : Set N.carrier) (J : Set ι) : Set (Carrier g) :=
  height g ⁻¹' Ioo (-4) 4 ∩
    (level g '' {q | q ∈ levelDomain g ∧ q.2 ∈ V} ∪ ⋃ i ∈ J, smallHandle g i)

/-- The part of height in `[-7/4, 7/4]` which is neither over the complement of a set of the
manifold nor on a small handle of a component outside `J`. -/
def box (S : Set N.carrier) (J : Set ι) : Set (Carrier g) :=
  height g ⁻¹' Icc (-(7 / 4)) (7 / 4) ∩
    (level g '' {q | q ∈ levelDomain g ∧ q.2 ∉ S} ∪ ⋃ i ∈ Jᶜ, smallHandle g i)ᶜ

omit [Nonempty N.carrier] in
/-- The tube point of a point of a small handle lies in the open unit tube. -/
theorem norm_handleTube_lt {x : ℂ × ℂ} (hx : ‖x.1‖ * ‖x.2‖ < 1) :
    ‖(handleTube x).1.2‖ < 1 := by
  simpa [handleTube] using hx

/-- The levels over an open set are open. -/
theorem isOpen_image_level {A : Set (ℝ × N.carrier)} (hA : IsOpen A) :
    IsOpen (level g '' {q | q ∈ levelDomain g ∧ q ∈ A}) := by
  refine isOpen_iff_mem_nhds.2 ?_
  rintro _ ⟨q, ⟨hq, hqA⟩, rfl⟩
  obtain ⟨Φ, hqΦ, hΦ⟩ := isLocalDiffeomorphAt_level g hq
  have he : map (level g) (𝓝 q) = 𝓝 (level g q) := by
    rw [map_congr (eventuallyEq_of_mem (Φ.open_source.mem_nhds hqΦ) hΦ), hΦ hqΦ]
    exact Φ.toOpenPartialHomeomorph.map_nhds_eq hqΦ
  rw [← he]
  exact image_mem_map (((levelDomain g).isOpen.inter hA).mem_nhds ⟨hq, hqA⟩)

/-- The small handles are open. -/
theorem isOpen_smallHandle (i : ι) : IsOpen (smallHandle g i) :=
  (isLocalDiffeomorph_handle g i).isOpenMap _ (isOpen_lt (by fun_prop) continuous_const)

/-- The regions over open sets are open. -/
theorem isOpen_region {V : Set N.carrier} (hV : IsOpen V) (J : Set ι) :
    IsOpen (region g V J) :=
  (isOpen_Ioo.preimage (contMDiff_height g).continuous).inter
    ((isOpen_image_level g (hV.preimage continuous_snd)).union
      (isOpen_biUnion fun i _ => isOpen_smallHandle g i))

/-- The boxes over closed sets are compact. -/
theorem isCompact_box {S : Set N.carrier} (hS : IsClosed S) (J : Set ι) :
    IsCompact (box g S J) :=
  (isCompact_height_Icc g _ _).inter_right
    ((isOpen_image_level g (hS.isOpen_compl.preimage continuous_snd)).union
      (isOpen_biUnion fun i _ => isOpen_smallHandle g i)).isClosed_compl

/-- A level point is on a small handle only over the open unit tube. -/
theorem exists_tube_of_level_mem_smallHandle {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) {i : ι}
    (h : level g q ∈ smallHandle g i) : ∃ w : Circle × ℂ, ‖w.2‖ < 1 ∧ τ i w = q.2 := by
  obtain ⟨x, hx, he⟩ := h
  obtain ⟨-, rfl⟩ := (level_eq_handle_iff g hq).1 he.symm
  exact ⟨_, norm_handleTube_lt hx, rfl⟩

/-- A cocore point is on no level. -/
theorem handle_ne_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) (i : ι) (w : ℂ) :
    handle g i (0, w) ≠ level g q := fun h =>
  ((level_eq_handle_iff g hq).1 h.symm).1 rfl

/-- A cocore point is on the small handle of its component only. -/
theorem handle_mem_smallHandle_iff {i j : ι} {w : ℂ} :
    handle g i (0, w) ∈ smallHandle g j ↔ i = j := by
  constructor
  · rintro ⟨x, -, he⟩
    exact ((handle_eq_iff g).1 he).1.symm
  · rintro rfl
    exact ⟨(0, w), by simp, rfl⟩

section

variable {V S : Set N.carrier} {J : Set ι}

/-- The levels in a region. -/
theorem level_mem_region (hJ : ∀ i ∈ J, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∈ V)
    {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    level g q ∈ region g V J ↔ q.1 ∈ Ioo (-4) 4 ∧ q.2 ∈ V := by
  simp only [region, mem_inter_iff, mem_preimage, height_level g hq, mem_union, mem_iUnion₂]
  refine and_congr_right fun _ => ⟨?_, fun h => .inl ⟨q, ⟨hq, h⟩, rfl⟩⟩
  rintro (⟨r, ⟨hr, hrV⟩, he⟩ | ⟨i, hi, h⟩)
  · exact injOn_level g hr hq he ▸ hrV
  · obtain ⟨w, hw, he⟩ := exists_tube_of_level_mem_smallHandle g hq h
    exact he ▸ hJ i hi w hw

/-- The cocores in a region. -/
theorem handle_mem_region {i : ι} {w : ℂ} :
    handle g i (0, w) ∈ region g V J ↔ ‖w‖ ^ 2 ∈ Ioo (-4) 4 ∧ i ∈ J := by
  simp only [region, mem_inter_iff, mem_preimage, height_handle, mem_union, mem_iUnion₂,
    handle_mem_smallHandle_iff]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine and_congr_right fun _ => ⟨?_, fun h => .inr ⟨i, h, rfl⟩⟩
  rintro (⟨r, ⟨hr, -⟩, he⟩ | ⟨j, hj, rfl⟩)
  · exact absurd he.symm (handle_ne_level g hr i w)
  · exact hj

/-- The levels in a box. -/
theorem level_mem_box (hJ' : ∀ i ∉ J, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∉ S)
    {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) :
    level g q ∈ box g S J ↔ q.1 ∈ Icc (-(7 / 4)) (7 / 4) ∧ q.2 ∈ S := by
  simp only [box, mem_inter_iff, mem_preimage, height_level g hq, mem_compl_iff, mem_union,
    mem_iUnion₂]
  refine and_congr_right fun _ => ⟨fun h => by_contra fun hS => h (.inl ⟨q, ⟨hq, hS⟩, rfl⟩), ?_⟩
  rintro hS (⟨r, ⟨hr, hrS⟩, he⟩ | ⟨i, hi, h⟩)
  · exact hrS (injOn_level g hr hq he ▸ hS)
  · obtain ⟨w, hw, he⟩ := exists_tube_of_level_mem_smallHandle g hq h
    exact hJ' i hi w hw (he ▸ hS)

/-- The cocores in a box. -/
theorem handle_mem_box {i : ι} {w : ℂ} :
    handle g i (0, w) ∈ box g S J ↔ ‖w‖ ^ 2 ∈ Icc (-(7 / 4)) (7 / 4) ∧ i ∈ J := by
  simp only [box, mem_inter_iff, mem_preimage, height_handle, mem_compl_iff, mem_union,
    mem_iUnion₂, handle_mem_smallHandle_iff]
  simp only [norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, sub_zero]
  refine and_congr_right fun _ => ⟨fun h => by_contra fun hi => h (.inr ⟨i, hi, rfl⟩), ?_⟩
  rintro hi (⟨r, ⟨hr, -⟩, he⟩ | ⟨j, hj, rfl⟩)
  · exact handle_ne_level g hr i w he.symm
  · exact hj hi

/-- A box lies in the region over a larger set. -/
theorem box_subset_region (hSV : S ⊆ V) (hJ : ∀ i ∈ J, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∈ V)
    (hJ' : ∀ i ∉ J, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ i w ∉ S) :
    box g S J ⊆ region g V J := fun z hz => by
  obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g z
  · obtain ⟨⟨h1, h2⟩, hS⟩ := (level_mem_box g hJ' hq).1 hz
    exact (level_mem_region g hJ hq).2 ⟨⟨by linarith, by linarith⟩, hSV hS⟩
  · obtain ⟨⟨h1, h2⟩, hi⟩ := (handle_mem_box g).1 hz
    exact (handle_mem_region g).2 ⟨⟨by linarith, by linarith⟩, hi⟩

end

variable {N₂ : ClosedOrientedManifold 3} {ι₂ : Type} {τ₂ : ι₂ → Circle × ℂ → N.carrier}
  {σ₂ : ι₂ → Circle × ℂ → N₂.carrier} {ψ₂ : N.carrier → N₂.carrier}
  (g₂ : IsFramedSurgeryGluing N.toOther.orientation N₂.toOther.orientation τ₂ σ₂ ψ₂)
  (V : Set N.carrier) (e : ι₂ → ι)

open Classical in
/-- The map to the handle cobordism of a subfamily: levels over `V` and cocores go to the same
levels and cocores. -/
def lift (z : Carrier g) : Carrier g₂ :=
  if h : ∃ q, (q ∈ levelDomain g ∧ q.2 ∈ V) ∧ level g q = z then level g₂ h.choose
  else if h : ∃ p : ι₂ × ℂ, handle g (e p.1) (0, p.2) = z then
    handle g₂ h.choose.1 (0, h.choose.2)
  else level g₂ (-1, Classical.arbitrary _)

variable {V e} (he : Injective e) (hτ : ∀ i, τ (e i) = τ₂ i)
  (hJ : ∀ i w, ‖w.2‖ < 1 → τ₂ i w ∈ V)
  (hJ' : ∀ j ∉ range e, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ j w ∉ V)

omit [Nonempty N.carrier] in
include g g₂ hτ hJ' in
/-- Over `V` the domains of the levels agree. -/
theorem mem_levelDomain_iff_of_mem {q : ℝ × N.carrier} (hq : q.2 ∈ V) :
    q ∈ levelDomain g ↔ q ∈ levelDomain g₂ := by
  show (q.1 < 0 ∨ q.2 ∉ ⋃ i, coreCircle (τ i)) ↔ q.1 < 0 ∨ q.2 ∉ ⋃ i, coreCircle (τ₂ i)
  refine or_congr_right (not_congr ⟨fun h => ?_, fun h => ?_⟩)
  · obtain ⟨j, z, hz⟩ := mem_iUnion.1 h
    by_cases hj : j ∈ range e
    · obtain ⟨i, rfl⟩ := hj
      exact mem_iUnion.2 ⟨i, z, by rw [← hτ]; exact hz⟩
    · exact absurd (show τ j (z, 0) ∈ V by rw [show τ j (z, 0) = q.2 from hz]; exact hq)
        (hJ' j hj (z, 0) (by simp))
  · obtain ⟨i, z, hz⟩ := mem_iUnion.1 h
    exact mem_iUnion.2 ⟨e i, z, by rw [hτ]; exact hz⟩

/-- On the levels over `V` the map keeps the level point. -/
theorem lift_level {q : ℝ × N.carrier} (hq : q ∈ levelDomain g) (hqV : q.2 ∈ V) :
    lift g g₂ V e (level g q) = level g₂ q := by
  have h : ∃ r, (r ∈ levelDomain g ∧ r.2 ∈ V) ∧ level g r = level g q := ⟨q, ⟨hq, hqV⟩, rfl⟩
  rw [lift, dif_pos h, injOn_level g h.choose_spec.1.1 hq h.choose_spec.2]

include he hτ hJ in
/-- On the small handles of the subfamily the map keeps the handle point. -/
theorem lift_handle (i : ι₂) {x : ℂ × ℂ} (hx : ‖x.1‖ * ‖x.2‖ < 1) :
    lift g g₂ V e (handle g (e i) x) = handle g₂ i x := by
  by_cases h1 : x.1 = 0
  · obtain ⟨a, w⟩ := x
    obtain rfl : a = 0 := h1
    have hn : ¬∃ q, (q ∈ levelDomain g ∧ q.2 ∈ V) ∧ level g q = handle g (e i) (0, w) :=
      fun ⟨q, hq, h⟩ => handle_ne_level g hq.1 _ _ h.symm
    have h : ∃ p : ι₂ × ℂ, handle g (e p.1) (0, p.2) = handle g (e i) (0, w) := ⟨(i, w), rfl⟩
    rw [lift, dif_neg hn, dif_pos h]
    obtain ⟨h2, h3⟩ := (handle_eq_iff g).1 h.choose_spec
    rw [he h2, (Prod.ext_iff.1 h3).2]
  · rw [handle_eq_level g (e i) h1, handle_eq_level g₂ i h1, hτ]
    refine lift_level g g₂ ?_ (hJ i _ (norm_handleTube_lt hx))
    have := timeTube_mem_levelDomain g (e i) h1
    rwa [timeTube, hτ] at this

include hτ hJ in
/-- The points of the region over `V` of the subfamily. -/
theorem mem_region_cases {z : Carrier g} (hz : z ∈ region g V (range e)) :
    (∃ q, q ∈ levelDomain g ∧ q.2 ∈ V ∧ q.1 ∈ Ioo (-4) 4 ∧ level g q = z) ∨
      ∃ i w, ‖w‖ ^ 2 ∈ Ioo (-4) 4 ∧ handle g (e i) (0, w) = z := by
  obtain ⟨q, hq, rfl⟩ | ⟨j, w, rfl⟩ := exists_level_or_cocore g z
  · obtain ⟨h1, h2⟩ := (level_mem_region g (by rintro _ ⟨i, rfl⟩ v hv; rw [hτ]; exact hJ i v hv)
      hq).1 hz
    exact .inl ⟨q, hq, h2, h1, rfl⟩
  · obtain ⟨h1, ⟨i, rfl⟩⟩ := (handle_mem_region g).1 hz
    exact .inr ⟨i, w, h1, rfl⟩

include he hτ hJ hJ' in
/-- The map is injective on the region. -/
theorem injOn_lift : InjOn (lift g g₂ V e) (region g V (range e)) := by
  intro z hz z' hz' h
  obtain ⟨q, hq, hqV, -, rfl⟩ | ⟨i, w, -, rfl⟩ := mem_region_cases g hτ hJ hz <;>
    obtain ⟨r, hr, hrV, -, rfl⟩ | ⟨j, v, -, rfl⟩ := mem_region_cases g hτ hJ hz'
  · rw [lift_level g g₂ hq hqV, lift_level g g₂ hr hrV] at h
    rw [injOn_level g₂ ((mem_levelDomain_iff_of_mem g g₂ hτ hJ' hqV).1 hq)
      ((mem_levelDomain_iff_of_mem g g₂ hτ hJ' hrV).1 hr) h]
  · rw [lift_level g g₂ hq hqV, lift_handle g g₂ he hτ hJ j (by simp)] at h
    exact absurd h.symm
      (handle_ne_level g₂ ((mem_levelDomain_iff_of_mem g g₂ hτ hJ' hqV).1 hq) j v)
  · rw [lift_level g g₂ hr hrV, lift_handle g g₂ he hτ hJ i (by simp)] at h
    exact absurd h
      (handle_ne_level g₂ ((mem_levelDomain_iff_of_mem g g₂ hτ hJ' hrV).1 hr) i w)
  · rw [lift_handle g g₂ he hτ hJ i (by simp), lift_handle g g₂ he hτ hJ j (by simp)] at h
    obtain ⟨rfl, h'⟩ := (handle_eq_iff g₂).1 h
    rw [h']

include he hτ hJ hJ' in
/-- The box goes to the box of the subfamily. -/
theorem lift_image_box {S : Set N.carrier} (hSV : S ⊆ V) :
    lift g g₂ V e '' box g S (range e) = box g₂ S univ := by
  have hS' : ∀ j ∉ range e, ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ j w ∉ S :=
    fun j hj w hw h => hJ' j hj w hw (hSV h)
  have hS₂ : ∀ i ∉ (univ : Set ι₂), ∀ w : Circle × ℂ, ‖w.2‖ < 1 → τ₂ i w ∉ S :=
    fun i hi => absurd (mem_univ i) hi
  ext y
  constructor
  · rintro ⟨z, hz, rfl⟩
    obtain ⟨q, hq, rfl⟩ | ⟨j, w, rfl⟩ := exists_level_or_cocore g z
    · obtain ⟨h1, h2⟩ := (level_mem_box g hS' hq).1 hz
      rw [lift_level g g₂ hq (hSV h2)]
      exact (level_mem_box g₂ hS₂
        ((mem_levelDomain_iff_of_mem g g₂ hτ hJ' (hSV h2)).1 hq)).2 ⟨h1, h2⟩
    · obtain ⟨h1, ⟨i, rfl⟩⟩ := (handle_mem_box g).1 hz
      rw [lift_handle g g₂ he hτ hJ i (by simp)]
      exact (handle_mem_box g₂).2 ⟨h1, mem_univ i⟩
  · intro hy
    obtain ⟨q, hq, rfl⟩ | ⟨i, w, rfl⟩ := exists_level_or_cocore g₂ y
    · obtain ⟨h1, h2⟩ := (level_mem_box g₂ hS₂ hq).1 hy
      have hq' := (mem_levelDomain_iff_of_mem g g₂ hτ hJ' (hSV h2)).2 hq
      exact ⟨level g q, (level_mem_box g hS' hq').2 ⟨h1, h2⟩, lift_level g g₂ hq' (hSV h2)⟩
    · obtain ⟨h1, -⟩ := (handle_mem_box g₂).1 hy
      exact ⟨handle g (e i) (0, w), (handle_mem_box g).2 ⟨h1, mem_range_self i⟩,
        lift_handle g g₂ he hτ hJ i (by simp)⟩

include he hτ hJ hJ' in
/-- The map is a local diffeomorphism on the region. -/
theorem isLocalDiffeomorphAt_lift (hV : IsOpen V) {z : Carrier g}
    (hz : z ∈ region g V (range e)) :
    IsLocalDiffeomorphAt (𝓡 4) (𝓡 4) ∞ (lift g g₂ V e) z := by
  obtain ⟨q, hq, hqV, -, rfl⟩ | ⟨i, w, -, rfl⟩ := mem_region_cases g hτ hJ hz
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := q)
      (isLocalDiffeomorphAt_level g hq)
      (isLocalDiffeomorphAt_level g₂ ((mem_levelDomain_iff_of_mem g g₂ hτ hJ' hqV).1 hq)) ?_
    filter_upwards [(levelDomain g).isOpen.mem_nhds hq,
      (hV.preimage continuous_snd).mem_nhds (show q.2 ∈ V from hqV)] with r hr hrV
    exact lift_level g g₂ hr hrV
  · refine Manifold.isLocalDiffeomorphAt_of_eventually_comp_eq (w := ((0 : ℂ), w))
      (isLocalDiffeomorph_handle g (e i) _) (isLocalDiffeomorph_handle g₂ i _) ?_
    filter_upwards [(isOpen_lt (f := fun x : ℂ × ℂ => ‖x.1‖ * ‖x.2‖) (by fun_prop)
      continuous_const).mem_nhds (show ‖((0 : ℂ), w).1‖ * ‖((0 : ℂ), w).2‖ < 1 by simp)] with x hx
    exact lift_handle g g₂ he hτ hJ i hx

include he hτ hJ hJ' in
/-- The map preserves orientation on the region. -/
theorem preservesAt_lift (hV : IsOpen V) {z : Carrier g} (hz : z ∈ region g V (range e)) :
    (orientation g).PreservesAt (orientation g₂) (lift g g₂ V e) z := by
  have key : ∀ q : ℝ × N.carrier, q ∈ levelDomain g → q.2 ∈ V → q.1 ∈ Ioo (-4) 4 →
      (orientation g).PreservesAt (orientation g₂) (lift g g₂ V e) (level g q) :=
    fun q hq hqV hq4 => by
      have hq₂ := (mem_levelDomain_iff_of_mem g g₂ hτ hJ' hqV).1 hq
      have hmem : level g q ∈ region g V (range e) := (level_mem_region g
        (by rintro _ ⟨i, rfl⟩ v hv; rw [hτ]; exact hJ i v hv) hq).2 ⟨hq4, hqV⟩
      refine Manifold.Orientation.PreservesAt.of_comp_right (preservesAt_level g hq)
        ((preservesAt_level g₂ hq₂).congr_of_eventuallyEq ?_)
        ((isLocalDiffeomorphAt_lift g g₂ he hτ hJ hJ' hV hmem).mdifferentiableAt (by simp))
        ((isLocalDiffeomorphAt_level g hq).mdifferentiableAt (by simp))
      filter_upwards [(levelDomain g).isOpen.mem_nhds hq,
        (hV.preimage continuous_snd).mem_nhds (show q.2 ∈ V from hqV)] with r hr hrV
      exact (lift_level g g₂ hr hrV).symm
  obtain ⟨q, hq, hqV, hq4, rfl⟩ | ⟨i, w, hw4, rfl⟩ := mem_region_cases g hτ hJ hz
  · exact key q hq hqV hq4
  refine Manifold.Orientation.preservesAt_of_mem_closure_of_isLocalDiffeomorphAt (n := ∞)
    (by simp) (isLocalDiffeomorphAt_lift g g₂ he hτ hJ hJ' hV hz) (mem_closure_of_tendsto
      (f := fun s : ℝ => handle g (e i) ((s : ℂ), w)) (b := 𝓝[>] (0 : ℝ)) ?_ ?_)
  · exact (((isLocalDiffeomorph_handle g (e i)).contMDiff.continuous.comp
      (Complex.continuous_ofReal.prodMk continuous_const)).tendsto' 0 _ (by simp)).mono_left
        nhdsWithin_le_nhds
  · have hsmall : ∀ᶠ s : ℝ in 𝓝[>] (0 : ℝ), ‖(s : ℂ)‖ * ‖w‖ < 1 ∧
        (handleTube ((s : ℂ), w)).2 ∈ Ioo (-4) 4 := by
      have hc1 : Continuous fun s : ℝ => ‖(s : ℂ)‖ * ‖w‖ := by fun_prop
      have hc2 : Continuous fun s : ℝ => (handleTube ((s : ℂ), w)).2 := by
        simp only [handleTube]
        fun_prop
      refine (Eventually.and ?_ ?_).filter_mono nhdsWithin_le_nhds
      · exact (isOpen_lt hc1 continuous_const).mem_nhds (by simp)
      · exact (isOpen_Ioo.preimage hc2).mem_nhds (by simpa [handleTube] using hw4)
    filter_upwards [hsmall, self_mem_nhdsWithin] with s hs (hs0 : (0 : ℝ) < s)
    have h1 : ((s : ℂ), w).1 ≠ 0 := by simp [hs0.ne']
    show (orientation g).PreservesAt _ _ (handle g (e i) ((s : ℂ), w))
    rw [handle_eq_level g (e i) h1]
    refine key _ (timeTube_mem_levelDomain g (e i) h1) ?_ hs.2
    rw [hτ]
    exact hJ i _ (norm_handleTube_lt hs.1)

end BordismPresentation.Signature.HandleCobordism

end
