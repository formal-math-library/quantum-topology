/-
The chart disc of a cone move, for planar and half-planar charts at once.
-/
import Canon.Lemmas.MarkedSurface.Moves.Basic
import Canon.Lemmas.MarkedSurface.Moves.StarFace
import Canon.Lemmas.Jordan.Components
import Canon.Lemmas.Jordan.Ladder

/-!
# The chart disc of a cone move

A cone move at a marked point `m` happens in the unit disc of a planar chart or in the unit half
disc of a half-planar chart.  To treat both cases at once, this file records what the
constructions in the disc use: a parametrisation `ψ` of the closed disc `ψ '' T` by a compact
subset `T` of the plane, and a planar chart `E` of the surface on the open part `ψ '' Ω` of the
disc without its centre (and without the boundary of the surface).

## Main definitions

* `MarkedSurface.IsConePatch`: the data of a cone move in such a parametrised disc.

## Main statements

* `MarkedSurface.IsConePatch.exists_first_crossing`: if the cone move changes the intersection
  with `K`, a ray of `K` meets the new arcs, and there is a first point where it does.
* `MarkedSurface.IsConePatch.exists_face`: the face of the complement of `K ∪ L'` in the disc
  that lies along the ray up to the first crossing, on the side of the arc beyond the crossing.
-/

open Set Metric Topology

namespace MarkedSurface

variable {S : Type*} [TopologicalSpace S]

/-- The data of a cone move from `L` to `L'` relative to `K` at the marked point `m`, in a disc
parametrised by a compact subset `T` of the plane: `ψ` is continuous and injective on `T` and
sends the origin to `m`; `E` is a planar chart of the space with image `Ω`, whose inverse is
`ψ`, where `Ω` lies in the open unit disc and, with the origin, in `T`; the rays of the unit
directions `dK` and `dL` lie in `Ω` up to their end points, which lie in `T`; a Jordan curve in
`Ω` through the origin has its inside in `Ω`; planar pieces of the space near `m` lie in the
domain of `E`; `m` is the only marked point of the disc; `K` and `L` are the stars on `dK` and
`dL` in the disc; `L'` agrees with `L` outside the image of a set in the open unit disc, and in
the disc it consists of arcs from `m` to the end points of the rays of `L`, any two of which
meet in `m` only, and which run in `Ω` between their end points. -/
structure IsConePatch (M K L L' : Set S) (m : S) (dK dL : Finset ℂ) (T Ω : Set ℂ) (ψ : ℂ → S)
    (E : OpenPartialHomeomorph S ℂ) (arc : ℂ → Set S) : Prop where
  /-- The centre is marked. -/
  mem_marked : m ∈ M
  /-- The directions of `K` and of `L` are distinct. -/
  disjoint : Disjoint dK dL
  /-- The directions have norm one. -/
  norm_eq : ∀ v ∈ dK ∪ dL, ‖v‖ = 1
  /-- The parameter set is compact. -/
  isCompact : IsCompact T
  /-- The open part lies in the open unit disc. -/
  subset_ball : Ω ⊆ ball 0 1
  /-- The open part and the origin lie in the parameter set. -/
  insert_subset : insert 0 Ω ⊆ T
  /-- The rays of the directions lie in the open part, between the origin and their ends. -/
  smul_mem : ∀ v ∈ dK ∪ dL, ∀ s : ℝ, 0 < s → s < 1 → (s : ℂ) * v ∈ Ω
  /-- The ends of the rays lie in the parameter set. -/
  dir_mem : ∀ v ∈ dK ∪ dL, v ∈ T
  /-- The parametrisation is continuous. -/
  continuousOn : ContinuousOn ψ T
  /-- The parametrisation is injective. -/
  injOn : InjOn ψ T
  /-- The parametrisation sends the origin to the centre. -/
  apply_zero : ψ 0 = m
  /-- The planar chart maps onto the open part. -/
  target_eq : E.target = Ω
  /-- The inverse of the planar chart is the parametrisation. -/
  symm_apply : ∀ z ∈ Ω, E.symm z = ψ z
  /-- The inside of a compact set through the origin in the open part lies in the open part. -/
  inside_subset : ∀ J : Set ℂ, IsCompact J → J ⊆ insert 0 Ω → (0 : ℂ) ∈ J → Jordan.inside J ⊆ Ω
  /-- Near the centre, the embedded images of open subsets of the plane that miss the centre lie
  in the domain of the planar chart. -/
  planar_subset : ∃ W ∈ 𝓝 m, ∀ (g : ℂ → S) (G : Set ℂ), IsOpen G → ContinuousOn g G →
    InjOn g G → g '' G ⊆ W → m ∉ g '' G → g '' G ⊆ E.source
  /-- The centre is the only marked point of the disc. -/
  inter_marked : ψ '' T ∩ M = {m}
  /-- In the disc, `K` is the star on `dK`. -/
  inter_left : K ∩ ψ '' T = ψ '' (star dK ∩ T)
  /-- In the disc, `L` is the star on `dL`. -/
  inter_right : L ∩ ψ '' T = ψ '' (star dL ∩ T)
  /-- Outside the image of a subset of the open unit disc, `L'` agrees with `L`. -/
  exists_eq : ∃ A ⊆ T ∩ ball 0 1, L' \ ψ '' A = L \ ψ '' A
  /-- The arcs of `L'` join the centre to the ends of the rays of `L`. -/
  isArc : ∀ v ∈ dL, Jordan.IsArc (arc v) m (ψ v)
  /-- Two arcs of `L'` meet in the centre only. -/
  arc_inter : ∀ v ∈ dL, ∀ w ∈ dL, v ≠ w → arc v ∩ arc w = {m}
  /-- In the disc, `L'` is the union of its arcs. -/
  inter_arc : L' ∩ ψ '' T = ⋃ v ∈ dL, arc v
  /-- A point of `L'` in the disc is the centre, lies in the open part, or lies over the unit
  circle. -/
  mem_of_mem : ∀ z ∈ T, ψ z ∈ L' → z = 0 ∨ z ∈ Ω ∨ ‖z‖ = 1

/-- An open quadrant of a disc about the origin is convex. -/
theorem convex_quadrant_of_norm_lt (ρ σ₁ σ₂ : ℝ) :
    Convex ℝ {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} := by
  have h : {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im}
      = ball 0 ρ ∩ ({w : ℂ | 0 < σ₁ * (w / 1).re + 0 * (w / 1).im} ∩
        {w : ℂ | 0 < 0 * (w / 1).re + σ₂ * (w / 1).im}) := by
    ext z
    simp only [mem_ofPred_eq, mem_inter_iff, mem_ball_zero_iff, div_one, zero_mul, add_zero,
      zero_add]
  rw [h]
  exact (convex_ball 0 ρ).inter ((convex_setOf_pos_div 1 σ₁ 0).inter (convex_setOf_pos_div 1 0 σ₂))

namespace IsConePatch

variable {M K L L' : Set S} {m : S} {dK dL : Finset ℂ} {T Ω : Set ℂ} {ψ : ℂ → S}
  {E : OpenPartialHomeomorph S ℂ} {arc : ℂ → Set S}

/-- The origin lies in the parameter set. -/
theorem zero_mem (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) : (0 : ℂ) ∈ T :=
  h.insert_subset (mem_insert _ _)

/-- The open part lies in the parameter set. -/
theorem subset (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) : Ω ⊆ T :=
  fun _ hz => h.insert_subset (mem_insert_of_mem _ hz)

/-- In the disc, `K` is the star on `dK`. -/
theorem mem_left_iff (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {z : ℂ} (hz : z ∈ T) :
    ψ z ∈ K ↔ z ∈ star dK := by
  constructor
  · intro hK
    have h1 : ψ z ∈ K ∩ ψ '' T := ⟨hK, mem_image_of_mem ψ hz⟩
    rw [h.inter_left] at h1
    obtain ⟨w, ⟨hw, hwT⟩, hwz⟩ := h1
    rwa [← h.injOn hwT hz hwz]
  · intro hzK
    have h1 : ψ z ∈ ψ '' (star dK ∩ T) := mem_image_of_mem ψ ⟨hzK, hz⟩
    rw [← h.inter_left] at h1
    exact h1.1

/-- In the disc, `L` is the star on `dL`. -/
theorem mem_right_iff (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {z : ℂ} (hz : z ∈ T) :
    ψ z ∈ L ↔ z ∈ star dL := by
  constructor
  · intro hL
    have h1 : ψ z ∈ L ∩ ψ '' T := ⟨hL, mem_image_of_mem ψ hz⟩
    rw [h.inter_right] at h1
    obtain ⟨w, ⟨hw, hwT⟩, hwz⟩ := h1
    rwa [← h.injOn hwT hz hwz]
  · intro hzL
    have h1 : ψ z ∈ ψ '' (star dL ∩ T) := mem_image_of_mem ψ ⟨hzL, hz⟩
    rw [← h.inter_right] at h1
    exact h1.1

/-- The closed rays of the directions lie in the parameter set. -/
theorem smul_mem_closed (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {v : ℂ}
    (hv : v ∈ dK ∪ dL) {s : ℝ} (hs : s ∈ Icc (0 : ℝ) 1) : (s : ℂ) * v ∈ T := by
  rcases eq_or_lt_of_le hs.1 with h0 | h0
  · rw [← h0, Complex.ofReal_zero, zero_mul]
    exact h.zero_mem
  · rcases eq_or_lt_of_le hs.2 with h1 | h1
    · rw [h1, Complex.ofReal_one, one_mul]
      exact h.dir_mem v hv
    · exact h.subset (h.smul_mem v hv s h0 h1)

/-- The domain of the planar chart is the image of the open part. -/
theorem source_eq (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) : E.source = ψ '' Ω := by
  rw [← E.symm_image_target_eq_source, h.target_eq]
  exact image_congr h.symm_apply

/-- The image of the open part lies in the domain of the planar chart. -/
theorem mem_source (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {z : ℂ} (hz : z ∈ Ω) :
    ψ z ∈ E.source := by
  rw [h.source_eq]
  exact mem_image_of_mem ψ hz

/-- The planar chart inverts the parametrisation on the open part. -/
theorem apply_apply (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {z : ℂ} (hz : z ∈ Ω) :
    E (ψ z) = z := by
  rw [← h.symm_apply z hz]
  exact E.right_inv (h.target_eq ▸ hz)

/-- The arcs of `L'` lie in `L'`. -/
theorem arc_subset (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {v : ℂ} (hv : v ∈ dL) :
    arc v ⊆ L' ∩ ψ '' T :=
  h.inter_arc ▸ subset_biUnion_of_mem (u := fun v => arc v) hv

/-- An arc of `L'` runs in the open part of the disc, up to its centre and its end point. -/
theorem arc_subset_image (h : IsConePatch M K L L' m dK dL T Ω ψ E arc) {v : ℂ} (hv : v ∈ dL) :
    arc v ⊆ ψ '' insert 0 Ω ∪ {ψ v} := by
  intro x hx
  obtain ⟨hxL', z, hzT, rfl⟩ := h.arc_subset hv hx
  rcases h.mem_of_mem z hzT hxL' with rfl | hzΩ | hz1
  · exact Or.inl (mem_image_of_mem ψ (mem_insert _ _))
  · exact Or.inl (mem_image_of_mem ψ (mem_insert_of_mem _ hzΩ))
  · right
    obtain ⟨A, hA, hAL⟩ := h.exists_eq
    have hzA : ψ z ∉ ψ '' A := by
      rintro ⟨a, haA, haz⟩
      have h1 := h.injOn (hA haA).1 hzT haz
      have h2 := mem_ball_zero_iff.1 (hA haA).2
      rw [h1, hz1] at h2
      exact lt_irrefl _ h2
    have hzL : ψ z ∈ L := by
      have h1 : ψ z ∈ L' \ ψ '' A := ⟨hxL', hzA⟩
      rw [hAL] at h1
      exact h1.1
    obtain ⟨w, hw, t, ht, rfl⟩ := (h.mem_right_iff hzT).1 hzL
    have hw1 := h.norm_eq w (Finset.mem_union_right _ hw)
    have ht1 : t = 1 := by
      rwa [norm_mul, hw1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at hz1
    rw [ht1, Complex.ofReal_one, one_mul] at hx ⊢
    by_cases hwv : w = v
    · rw [hwv]
      exact mem_singleton _
    · have h1 : ψ w ∈ arc w ∩ arc v := ⟨(h.isArc w hw).right_mem, hx⟩
      rw [h.arc_inter w hw v hv hwv, mem_singleton_iff, ← h.apply_zero] at h1
      have h2 := h.injOn (h.dir_mem w (Finset.mem_union_right _ hw)) h.zero_mem h1
      rw [h2, norm_zero] at hw1
      exact absurd hw1 zero_ne_one

/-- **The first crossing.**  If the cone move changes the intersection with `K`, then a ray of
`K` in the disc meets `L'` away from the centre, and there is a first point where it does. -/
theorem exists_first_crossing [T2Space S] (h : IsConePatch M K L L' m dK dL T Ω ψ E arc)
    (hL' : IsClosed L') (hT : Transverse M K L') (hne : K ∩ L' ≠ K ∩ L) :
    ∃ u ∈ dK, ∃ t₀ : ℝ, 0 < t₀ ∧ t₀ < 1 ∧ ψ ((t₀ : ℂ) * u) ∈ L' ∧
      ∀ s : ℝ, 0 < s → s < t₀ → ψ ((s : ℂ) * u) ∉ L' := by
  obtain ⟨A, hA, hAL⟩ := h.exists_eq
  -- the two stars meet in the origin only
  have hzero : ∀ z, z ∈ star dK → z ∈ star dL → z = 0 := by
    rintro z ⟨u, hu, t, ht, rfl⟩ ⟨v, hv, t', ht', heq⟩
    have hu1 := h.norm_eq u (Finset.mem_union_left _ hu)
    have hv1 := h.norm_eq v (Finset.mem_union_right _ hv)
    have htt : t = t' := by
      have h1 := congrArg norm heq
      rwa [norm_mul, norm_mul, hu1, hv1, mul_one, mul_one, Complex.norm_real, Complex.norm_real,
        Real.norm_of_nonneg ht, Real.norm_of_nonneg ht'] at h1
    rcases eq_or_lt_of_le ht with h0 | h0
    · rw [← h0, Complex.ofReal_zero, zero_mul]
    · rw [← htt] at heq
      have huv : u = v := mul_left_cancel₀ (Complex.ofReal_ne_zero.2 h0.ne') heq
      exact absurd (huv ▸ hu) (Finset.disjoint_right.1 h.disjoint hv)
  -- a common point of `K` and `L'` in the open disc other than the centre
  obtain ⟨a, haT, ha1, ha0, haK, haL'⟩ :
      ∃ a ∈ T, ‖a‖ < 1 ∧ a ≠ 0 ∧ ψ a ∈ K ∧ ψ a ∈ L' := by
    by_contra hcon
    push Not at hcon
    refine hne (Subset.antisymm ?_ ?_)
    · rintro x ⟨hxK, hxL'⟩
      by_cases hxA : x ∈ ψ '' A
      · obtain ⟨a, haA, rfl⟩ := hxA
        have ha0 : a = 0 := by
          by_contra ha0
          exact hcon a (hA haA).1 (mem_ball_zero_iff.1 (hA haA).2) ha0 hxK hxL'
        have h1 : ψ a ∈ ⋃ v ∈ dL, arc v := h.inter_arc ▸ ⟨hxL', mem_image_of_mem ψ (hA haA).1⟩
        obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 h1
        refine ⟨hxK, (h.mem_right_iff (hA haA).1).2 ?_⟩
        rw [ha0]
        exact ⟨v, hv, 0, le_rfl, by simp⟩
      · have h1 : x ∈ L' \ ψ '' A := ⟨hxL', hxA⟩
        rw [hAL] at h1
        exact ⟨hxK, h1.1⟩
    · rintro x ⟨hxK, hxL⟩
      by_cases hxA : x ∈ ψ '' A
      · obtain ⟨a, haA, rfl⟩ := hxA
        have haT := (hA haA).1
        have ha0 : a = 0 := hzero a ((h.mem_left_iff haT).1 hxK) ((h.mem_right_iff haT).1 hxL)
        obtain ⟨v, hv, -⟩ := (h.mem_right_iff haT).1 hxL
        refine ⟨hxK, ?_⟩
        rw [ha0, h.apply_zero]
        exact (h.arc_subset hv (h.isArc v hv).left_mem).1
      · have h1 : x ∈ L \ ψ '' A := ⟨hxL, hxA⟩
        rw [← hAL] at h1
        exact ⟨hxK, h1.1⟩
  obtain ⟨u, hu, t, ht, rfl⟩ := (h.mem_left_iff haT).1 haK
  have hu' : u ∈ dK ∪ dL := Finset.mem_union_left _ hu
  have hu1 := h.norm_eq u hu'
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have htpos : 0 < t := lt_of_le_of_ne ht fun h0 => ha0 (by rw [← h0]; simp)
  have ht1 : t < 1 := by
    rwa [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht] at ha1
  -- the ray of `u`
  have hκT : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * u ∈ T := fun s hs => h.smul_mem_closed hu' hs
  have hκc : ContinuousOn (fun s : ℝ => ψ ((s : ℂ) * u)) (Icc 0 1) :=
    h.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hκT
  have hκK : ∀ s ∈ Icc (0 : ℝ) 1, ψ ((s : ℂ) * u) ∈ K := fun s hs =>
    (h.mem_left_iff (hκT s hs)).2 ⟨u, hu, s, hs.1, rfl⟩
  have hκm : ∀ s ∈ Icc (0 : ℝ) 1, ψ ((s : ℂ) * u) = m → s = 0 := fun s hs hsm => by
    rw [← h.apply_zero] at hsm
    rcases mul_eq_zero.1 (h.injOn (hκT s hs) h.zero_mem hsm) with h0 | h0
    · exact Complex.ofReal_eq_zero.1 h0
    · exact absurd h0 hu0
  -- the centre is isolated among the common points of `K` and `L'`
  have hmK : m ∈ K := by
    have h1 := hκK 0 (left_mem_Icc.2 zero_le_one)
    rwa [Complex.ofReal_zero, zero_mul, h.apply_zero] at h1
  have hmL' : m ∈ L' := by
    have h1 : ψ ((t : ℂ) * u) ∈ ⋃ v ∈ dL, arc v := h.inter_arc ▸ ⟨haL', mem_image_of_mem ψ haT⟩
    obtain ⟨v, hv, -⟩ := mem_iUnion₂.1 h1
    exact (h.arc_subset hv (h.isArc v hv).left_mem).1
  obtain ⟨U₀, hU₀, hU₀eq⟩ := hT.2 m ⟨hmK, hmL'⟩ h.mem_marked
  have htI : t ∈ Icc (0 : ℝ) 1 := ⟨ht, ht1.le⟩
  have hcl : IsClosed (Icc (0 : ℝ) t ∩
      (fun s : ℝ => ψ ((s : ℂ) * u)) ⁻¹' (L' ∩ (interior U₀)ᶜ)) :=
    (hκc.mono (Icc_subset_Icc le_rfl ht1.le)).preimage_isClosed_of_isClosed isClosed_Icc
      (hL'.inter isOpen_interior.isClosed_compl)
  have hne' : (Icc (0 : ℝ) t ∩
      (fun s : ℝ => ψ ((s : ℂ) * u)) ⁻¹' (L' ∩ (interior U₀)ᶜ)).Nonempty := by
    refine ⟨t, right_mem_Icc.2 ht, haL', fun hint => ?_⟩
    have h1 : ψ ((t : ℂ) * u) ∈ K ∩ L' ∩ U₀ := ⟨⟨haK, haL'⟩, interior_subset hint⟩
    rw [hU₀eq] at h1
    exact htpos.ne' (hκm t htI h1)
  have hbdd : BddBelow (Icc (0 : ℝ) t ∩
      (fun s : ℝ => ψ ((s : ℂ) * u)) ⁻¹' (L' ∩ (interior U₀)ᶜ)) := ⟨0, fun s hs => hs.1.1⟩
  have hmem := hcl.csInf_mem hne' hbdd
  obtain ⟨t₀, ht₀⟩ : ∃ t₀ : ℝ, t₀ = sInf (Icc (0 : ℝ) t ∩
      (fun s : ℝ => ψ ((s : ℂ) * u)) ⁻¹' (L' ∩ (interior U₀)ᶜ)) := ⟨_, rfl⟩
  rw [← ht₀] at hmem
  have ht₀pos : 0 < t₀ := lt_of_le_of_ne hmem.1.1 fun h0 => hmem.2.2 (by
    show ψ ((t₀ : ℂ) * u) ∈ interior U₀
    rw [← h0, Complex.ofReal_zero, zero_mul, h.apply_zero]
    exact mem_interior_iff_mem_nhds.2 hU₀)
  refine ⟨u, hu, t₀, ht₀pos, hmem.1.2.trans_lt ht1, hmem.2.1, fun s hs hst hsL' => ?_⟩
  have hsI : s ∈ Icc (0 : ℝ) 1 := ⟨hs.le, (hst.le.trans hmem.1.2).trans ht1.le⟩
  by_cases hsU : ψ ((s : ℂ) * u) ∈ interior U₀
  · have h1 : ψ ((s : ℂ) * u) ∈ K ∩ L' ∩ U₀ := ⟨⟨hκK s hsI, hsL'⟩, interior_subset hsU⟩
    rw [hU₀eq] at h1
    exact hs.ne' (hκm s hsI h1)
  · have h1 : t₀ ≤ s := ht₀ ▸ csInf_le hbdd ⟨⟨hs.le, hst.le.trans hmem.1.2⟩, hsL', hsU⟩
    exact absurd hst (not_lt.2 h1)

/-- **The face along the ray.**  Let the ray of the direction `u` of `K` meet `L'` for the first
time in the point `p = ψ (t₀ u)`.  Then `p` lies on one of the arcs of `L'`, which is cut at a
point `b` just beyond `p` into an arc `β` from `m` to `b` and an arc `lam`; and there is a face
`V` of the complement of `K ∪ L'` in the planar part of the disc whose closure contains the ray
up to `p`, which is arcwise connected, and from which `b` is reached by an arc `α₃`. -/
theorem exists_face [T2Space S] (h : IsConePatch M K L L' m dK dL T Ω ψ E arc)
    (hKc : IsClosed K) (hL'c : IsClosed L') (hT : Transverse M K L') {u : ℂ} (hu : u ∈ dK)
    {t₀ : ℝ} (ht₀ : 0 < t₀) (ht₀1 : t₀ < 1) (hp : ψ ((t₀ : ℂ) * u) ∈ L')
    (hfirst : ∀ s : ℝ, 0 < s → s < t₀ → ψ ((s : ℂ) * u) ∉ L') :
    ∃ (V β lam α₃ : Set S) (b c₃ : S) (v₀ : ℂ), v₀ ∈ dL ∧ Jordan.IsArc β m b ∧
      Jordan.IsArc lam b (ψ v₀) ∧ β ∪ lam = arc v₀ ∧ β ∩ lam = {b} ∧ b ∉ K ∧
      (K ∩ (β \ {m})).Nonempty ∧ b ∈ E.source ∧ V ⊆ E.source ∧ Disjoint V (K ∪ L') ∧
      (∀ Y : Set S, IsPreconnected Y → Y ⊆ E.source → Disjoint Y (K ∪ L') →
        (Y ∩ V).Nonempty → Y ⊆ V) ∧
      (∀ W ∈ 𝓝 m, ∃ x ∈ W, x ∈ K ∪ L' ∧ x ≠ m ∧ x ∈ closure V) ∧
      (∀ x ∈ V, ∀ y ∈ V, x ≠ y → ∃ A ⊆ V, Jordan.IsArc A x y) ∧
      Jordan.IsArc α₃ c₃ b ∧ α₃ \ {b} ⊆ V := by
  have hu' : u ∈ dK ∪ dL := Finset.mem_union_left _ hu
  have hu1 := h.norm_eq u hu'
  have hu0 : u ≠ 0 := norm_ne_zero_iff.1 (by rw [hu1]; exact one_ne_zero)
  have hκT : ∀ s ∈ Icc (0 : ℝ) 1, (s : ℂ) * u ∈ T := fun s hs => h.smul_mem_closed hu' hs
  have hκc : ContinuousOn (fun s : ℝ => ψ ((s : ℂ) * u)) (Icc 0 1) :=
    h.continuousOn.comp (Continuous.continuousOn (by fun_prop)) hκT
  have hκK : ∀ s ∈ Icc (0 : ℝ) 1, ψ ((s : ℂ) * u) ∈ K := fun s hs =>
    (h.mem_left_iff (hκT s hs)).2 ⟨u, hu, s, hs.1, rfl⟩
  have hκΩ : ∀ s : ℝ, 0 < s → s < 1 → (s : ℂ) * u ∈ Ω := h.smul_mem u hu'
  have hκinj : ∀ s ∈ Icc (0 : ℝ) 1, ∀ s' ∈ Icc (0 : ℝ) 1,
      ψ ((s : ℂ) * u) = ψ ((s' : ℂ) * u) → s = s' := fun s hs s' hs' heq =>
    Complex.ofReal_injective (mul_right_cancel₀ hu0 (h.injOn (hκT s hs) (hκT s' hs') heq))
  have ht₀I : t₀ ∈ Icc (0 : ℝ) 1 := ⟨ht₀.le, ht₀1.le⟩
  have h0I : (0 : ℝ) ∈ Icc (0 : ℝ) 1 := left_mem_Icc.2 zero_le_one
  have hκ0 : ψ (((0 : ℝ) : ℂ) * u) = m := by rw [Complex.ofReal_zero, zero_mul, h.apply_zero]
  have hpK : ψ ((t₀ : ℂ) * u) ∈ K := hκK t₀ ht₀I
  have hpE : ψ ((t₀ : ℂ) * u) ∈ E.source := h.mem_source (hκΩ t₀ ht₀ ht₀1)
  have hpT : ψ ((t₀ : ℂ) * u) ∈ ψ '' T := mem_image_of_mem ψ (hκT t₀ ht₀I)
  -- the arc of `L'` through `p`
  obtain ⟨v₀, hv₀, hpv₀⟩ : ∃ v₀ ∈ dL, ψ ((t₀ : ℂ) * u) ∈ arc v₀ := by
    have h1 : ψ ((t₀ : ℂ) * u) ∈ ⋃ v ∈ dL, arc v := h.inter_arc ▸ ⟨hp, hpT⟩
    obtain ⟨v, hv, hpv⟩ := mem_iUnion₂.1 h1
    exact ⟨v, hv, hpv⟩
  have hv₀' : v₀ ∈ dK ∪ dL := Finset.mem_union_right _ hv₀
  have hpm : ψ ((t₀ : ℂ) * u) ≠ m := fun hpm => ht₀.ne' (hκinj t₀ ht₀I 0 h0I (hpm.trans hκ0.symm))
  have hpv : ψ ((t₀ : ℂ) * u) ≠ ψ v₀ := fun hpv => by
    have h1 := congrArg norm (h.injOn (hκT t₀ ht₀I) (h.dir_mem v₀ hv₀') hpv)
    rw [norm_mul, hu1, mul_one, Complex.norm_real, Real.norm_of_nonneg ht₀.le,
      h.norm_eq v₀ hv₀'] at h1
    exact ht₀1.ne h1
  have hpM : ψ ((t₀ : ℂ) * u) ∉ M := fun hpM => hpm (by
    have h1 : ψ ((t₀ : ℂ) * u) ∈ ψ '' T ∩ M := ⟨hpT, hpM⟩
    rwa [h.inter_marked] at h1)
  -- the chart of the crossing at `p`
  obtain ⟨g, hpg, hg0, hgK, hgL⟩ := hT.1 _ ⟨hpK, hp⟩ hpM
  rw [image_inter_source_eq_iff] at hgK hgL
  obtain ⟨ρ, hρ, hgρ⟩ := exists_pos_forall_dist_lt g hpg (E.open_source.mem_nhds hpE)
  rw [hg0] at hgρ
  have hgρ' : ∀ z : ℂ, ‖z‖ < ρ →
      z ∈ g.target ∧ g.symm z ∈ E.source ∧ g.symm z ∈ g.source ∧ g (g.symm z) = z :=
    fun z hz => hgρ z (by rwa [dist_zero_right])
  have hNp : g.source ∩ g ⁻¹' ball 0 ρ ∈ 𝓝 (ψ ((t₀ : ℂ) * u)) :=
    (g.isOpen_inter_preimage isOpen_ball).mem_nhds
      ⟨hpg, by rw [mem_preimage, hg0]; exact mem_ball_self hρ⟩
  -- the point `b` beyond `p` on the arc, and the pieces of the arc
  obtain ⟨lama, lamb, hlama, hlamb, hlamab, hlamint⟩ :=
    (h.isArc v₀ hv₀).exists_split hpv₀ hpm hpv
  obtain ⟨b, ⟨hbg, hbρ⟩, hblam, hbne⟩ := mem_closure_iff_nhds.1 hlamb.left_mem_closure_diff _ hNp
  have hbp : b ≠ ψ ((t₀ : ℂ) * u) := fun hh => hbne (Or.inl hh)
  have hbv : b ≠ ψ v₀ := fun hh => hbne (Or.inr hh)
  have hbL' : b ∈ L' := (h.arc_subset hv₀ (hlamab ▸ Or.inr hblam)).1
  have hgb_re : (g b).re = 0 := (hgL b hbg).1 hbL'
  have hgb_ne : g b ≠ 0 := fun h0 => hbp (g.injOn hbg hpg (h0.trans hg0.symm))
  have hgb_im : (g b).im ≠ 0 := fun h0 => hgb_ne (Complex.ext hgb_re h0)
  have hbK : b ∉ K := fun hbK => hgb_im ((hgK b hbg).1 hbK)
  have hgbρ : ‖g b‖ < ρ := mem_ball_zero_iff.1 hbρ
  have hbE : b ∈ E.source := by
    have h1 := (hgρ' (g b) hgbρ).2.1
    rwa [g.left_inv hbg] at h1
  obtain ⟨lampb, lam, hlampb, hlam, hlampbun, hlampbint⟩ := hlamb.exists_split hblam hbp hbv
  have hβ : Jordan.IsArc (lama ∪ lampb) m b := hlama.union hlampb
    (Subset.antisymm (fun x hx => hlamint ▸ ⟨hx.1, hlampbun ▸ Or.inl hx.2⟩)
      (singleton_subset_iff.2 ⟨hlama.right_mem, hlampb.left_mem⟩))
  have hun : lama ∪ lampb ∪ lam = arc v₀ := by rw [union_assoc, hlampbun, hlamab]
  have hplam : ψ ((t₀ : ℂ) * u) ∉ lam := fun hpl =>
    hbp (hlampbint ▸ (⟨hlampb.left_mem, hpl⟩ : ψ ((t₀ : ℂ) * u) ∈ lampb ∩ lam) :
      ψ ((t₀ : ℂ) * u) ∈ ({b} : Set S)).symm
  have hint : (lama ∪ lampb) ∩ lam = {b} := by
    rw [union_inter_distrib_right, hlampbint]
    refine union_eq_right.2 fun x hx => ?_
    have h1 : x ∈ lama ∩ lamb := ⟨hx.1, hlampbun ▸ Or.inr hx.2⟩
    rw [hlamint, mem_singleton_iff] at h1
    exact absurd (h1 ▸ hx.2) hplam
  -- a point `x₁` of the ray before `p` in the chart of the crossing
  obtain ⟨δ, hδ, hδN⟩ := Metric.mem_nhdsWithin_iff.1
    ((hκc t₀ ht₀I).preimage_mem_nhdsWithin hNp)
  obtain ⟨s₁, hs₁0, hs₁t, hs₁δ⟩ : ∃ s₁ : ℝ, 0 < s₁ ∧ s₁ < t₀ ∧ t₀ - s₁ < δ :=
    ⟨max (t₀ / 2) (t₀ - δ / 2), lt_max_of_lt_left (by linarith),
      max_lt (by linarith) (by linarith), by linarith [le_max_right (t₀ / 2) (t₀ - δ / 2)]⟩
  have hs₁I : s₁ ∈ Icc (0 : ℝ) 1 := ⟨hs₁0.le, (hs₁t.trans ht₀1).le⟩
  have hx₁N : ψ ((s₁ : ℂ) * u) ∈ g.source ∩ g ⁻¹' ball 0 ρ := hδN
    ⟨by rw [mem_ball, Real.dist_eq, abs_sub_comm, abs_of_pos (by linarith)]; exact hs₁δ, hs₁I⟩
  have hgx₁_im : (g (ψ ((s₁ : ℂ) * u))).im = 0 := (hgK _ hx₁N.1).1 (hκK s₁ hs₁I)
  have hgx₁_ne : g (ψ ((s₁ : ℂ) * u)) ≠ 0 := fun h0 =>
    hs₁t.ne (hκinj s₁ hs₁I t₀ ht₀I (g.injOn hx₁N.1 hpg (h0.trans hg0.symm)))
  have hgx₁_re : (g (ψ ((s₁ : ℂ) * u))).re ≠ 0 := fun h0 => hgx₁_ne (Complex.ext h0 hgx₁_im)
  have hgx₁ρ : ‖g (ψ ((s₁ : ℂ) * u))‖ < ρ := mem_ball_zero_iff.1 hx₁N.2
  obtain ⟨σ₁, hσ₁, hx₁σ⟩ : ∃ σ₁ : ℝ, (σ₁ = 1 ∨ σ₁ = -1) ∧
      0 < σ₁ * (g (ψ ((s₁ : ℂ) * u))).re := by
    rcases lt_or_gt_of_ne hgx₁_re with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  obtain ⟨σ₂, hσ₂, hbσ⟩ : ∃ σ₂ : ℝ, (σ₂ = 1 ∨ σ₂ = -1) ∧ 0 < σ₂ * (g b).im := by
    rcases lt_or_gt_of_ne hgb_im with h1 | h1
    · exact ⟨-1, Or.inr rfl, by linarith⟩
    · exact ⟨1, Or.inl rfl, by linarith⟩
  have hσ₁2 : σ₁ * σ₁ = 1 := by rcases hσ₁ with rfl | rfl <;> norm_num
  have hσ₁abs : |σ₁| = 1 := by rcases hσ₁ with rfl | rfl <;> simp
  have hσ₂2 : σ₂ * σ₂ = 1 := by rcases hσ₂ with rfl | rfl <;> norm_num
  have hσ₂abs : |σ₂| = 1 := by rcases hσ₂ with rfl | rfl <;> simp
  -- the quadrant between the ray and the arc beyond `p`
  have hQ'tar : ∀ z ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im}, z ∈ g.target :=
    fun z hz => (hgρ' z hz.1).1
  have hQE : g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} ⊆ E.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact (hgρ' z hz.1).2.1
  have hQX : Disjoint (g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im})
      (K ∪ L') := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzX
    have h1 := hgρ' z hz.1
    rcases hzX with hzK | hzL
    · have h2 := (hgK _ h1.2.2.1).1 hzK
      rw [h1.2.2.2] at h2
      have h3 := hz.2.2
      rw [show z.im = 0 from h2, mul_zero] at h3
      exact lt_irrefl _ h3
    · have h2 := (hgL _ h1.2.2.1).1 hzL
      rw [h1.2.2.2] at h2
      have h3 := hz.2.1
      rw [show z.re = 0 from h2, mul_zero] at h3
      exact lt_irrefl _ h3
  have hQconn : IsPreconnected
      (g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im}) :=
    (convex_quadrant_of_norm_lt ρ σ₁ σ₂).isPreconnected.image g.symm
      (g.continuousOn_symm.mono hQ'tar)
  -- the short arc `α₃` to `b` in the quadrant
  have hgb_abs : |(g b).im| < ρ := (Complex.abs_im_le_norm _).trans_lt hgbρ
  have hηpos : 0 < (ρ - |(g b).im|) / 2 := by linarith
  have hc₃Q : (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) ∈
      {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} := by
    refine ⟨?_, ?_, hbσ⟩
    · refine (Complex.norm_le_abs_re_add_abs_im _).trans_lt ?_
      show |σ₁ * ((ρ - |(g b).im|) / 2)| + |(g b).im| < ρ
      rw [abs_mul, hσ₁abs, one_mul, abs_of_pos hηpos]
      linarith
    · show 0 < σ₁ * (σ₁ * ((ρ - |(g b).im|) / 2))
      rw [← mul_assoc, hσ₁2, one_mul]
      exact hηpos
  have hc₃ne : (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) ≠ g b := fun h1 => by
    have h2 := congrArg Complex.re h1
    rw [hgb_re] at h2
    have h3 := hc₃Q.2.1
    rw [show (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ).re = 0 from h2, mul_zero] at h3
    exact lt_irrefl _ h3
  have hsegball : segment ℝ (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) (g b) ⊆ ball 0 ρ :=
    (convex_ball 0 ρ).segment_subset (mem_ball_zero_iff.2 hc₃Q.1) hbρ
  have hsegtar : segment ℝ (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) (g b) ⊆ g.target :=
    fun z hz => (hgρ' z (mem_ball_zero_iff.1 (hsegball hz))).1
  have hsegQ : ∀ z ∈ segment ℝ (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) (g b), z ≠ g b →
      z ∈ {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} := by
    intro z hz hzb
    obtain ⟨a, c, ha, hc, hac, rfl⟩ := hz
    have hapos : 0 < a := lt_of_le_of_ne ha fun h0 => hzb (by
      have hc1 : c = 1 := by linarith
      rw [← h0, hc1, zero_smul, one_smul, zero_add])
    refine ⟨mem_ball_zero_iff.1 (hsegball ⟨a, c, ha, hc, hac, rfl⟩), ?_, ?_⟩
    · show 0 < σ₁ * (a • (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) + c • g b).re
      rw [Complex.add_re, Complex.smul_re, Complex.smul_re, hgb_re, smul_eq_mul, smul_eq_mul,
        mul_zero, add_zero]
      have h1 : σ₁ * (a * (σ₁ * ((ρ - |(g b).im|) / 2)))
          = a * ((ρ - |(g b).im|) / 2) * (σ₁ * σ₁) := by ring
      rw [h1, hσ₁2, mul_one]
      exact mul_pos hapos hηpos
    · show 0 < σ₂ * (a • (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) + c • g b).im
      rw [Complex.add_im, Complex.smul_im, Complex.smul_im, smul_eq_mul, smul_eq_mul,
        ← add_mul, hac, one_mul]
      exact hbσ
  have hα₃ : Jordan.IsArc
      (g.symm '' segment ℝ (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) (g b))
      (g.symm ⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩) b := by
    have h1 := (Jordan.isArc_segment hc₃ne).image (g.continuousOn_symm.mono hsegtar)
      (g.symm.injOn.mono hsegtar)
    rwa [g.left_inv hbg] at h1
  have hα₃Q : g.symm '' segment ℝ (⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ : ℂ) (g b) \ {b} ⊆
      g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} := by
    rintro _ ⟨⟨z, hz, rfl⟩, hzb⟩
    exact ⟨z, hsegQ z hz fun h1 => hzb (by rw [h1, g.left_inv hbg]; exact mem_singleton _), rfl⟩
  -- the face `V` of the quadrant, in the coordinates of the planar chart
  have hXc : IsClosed (K ∪ L') := hKc.union hL'c
  have hO'open : IsOpen (E.target ∩ E.symm ⁻¹' (K ∪ L')ᶜ) :=
    E.symm.isOpen_inter_preimage hXc.isOpen_compl
  have hc₃Q' : g.symm ⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩ ∈
      g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} := mem_image_of_mem _ hc₃Q
  have hEQO : E '' (g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im}) ⊆
      E.target ∩ E.symm ⁻¹' (K ∪ L')ᶜ := by
    rintro _ ⟨x, hx, rfl⟩
    refine ⟨E.map_source (hQE hx), ?_⟩
    rw [mem_preimage, E.left_inv (hQE hx)]
    exact fun hxX => hQX.le_bot ⟨hx, hxX⟩
  obtain ⟨V', hV'⟩ : ∃ V' : Set ℂ, V' = connectedComponentIn (E.target ∩ E.symm ⁻¹' (K ∪ L')ᶜ)
      (E (g.symm ⟨σ₁ * ((ρ - |(g b).im|) / 2), (g b).im⟩)) := ⟨_, rfl⟩
  have hV'O : V' ⊆ E.target ∩ E.symm ⁻¹' (K ∪ L')ᶜ := hV' ▸ connectedComponentIn_subset _ _
  have hV'open : IsOpen V' := hV' ▸ hO'open.connectedComponentIn
  have hV'conn : IsPreconnected V' := hV' ▸ isPreconnected_connectedComponentIn
  have hV'comp : ∀ Y : Set ℂ, IsPreconnected Y → Y ⊆ E.target ∩ E.symm ⁻¹' (K ∪ L')ᶜ →
      (Y ∩ V').Nonempty → Y ⊆ V' := by
    rintro Y hY hYO ⟨y, hyY, hyV'⟩
    rw [hV'] at hyV' ⊢
    rw [connectedComponentIn_eq hyV']
    exact hY.subset_connectedComponentIn hyY hYO
  have hEQV : E '' (g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im}) ⊆ V' := by
    rw [hV']
    exact (hQconn.image E (E.continuousOn.mono hQE)).subset_connectedComponentIn
      (mem_image_of_mem E hc₃Q') hEQO
  have hQV : g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} ⊆ E.symm '' V' :=
    fun x hx => ⟨E x, hEQV (mem_image_of_mem E hx), E.left_inv (hQE hx)⟩
  have hVE : E.symm '' V' ⊆ E.source := by
    rintro _ ⟨z, hz, rfl⟩
    exact E.map_target (hV'O hz).1
  have hVX : Disjoint (E.symm '' V') (K ∪ L') := by
    rw [Set.disjoint_left]
    rintro _ ⟨z, hz, rfl⟩ hzX
    exact (hV'O hz).2 hzX
  -- the ray up to `p` lies in the closure of the face
  have hslit : ∀ s ∈ Ioo 0 t₀, (s : ℂ) * u ∈ closure V' := by
    refine forall_mem_closure_of_slit (O := E.target ∩ E.symm ⁻¹' (K ∪ L')ᶜ)
      (fun Y hY hYO hYV => hV'comp Y hY.isPreconnected hYO hYV) (fun s hs => ?_) hu1
      (s₁ := s₁) ⟨hs₁0, hs₁t⟩ ?_
    · have hsΩ : (s : ℂ) * u ∈ Ω := hκΩ s hs.1 (hs.2.trans ht₀1)
      have hG : IsOpen (E.target ∩ E.symm ⁻¹' L'ᶜ) := E.symm.isOpen_inter_preimage hL'c.isOpen_compl
      have hsG : (s : ℂ) * u ∈ E.target ∩ E.symm ⁻¹' L'ᶜ := by
        refine ⟨h.target_eq ▸ hsΩ, ?_⟩
        rw [mem_preimage, h.symm_apply _ hsΩ]
        exact hfirst s hs.1 hs.2
      obtain ⟨ε₁, hε₁, hball₁⟩ := Metric.isOpen_iff.1 hG _ hsG
      obtain ⟨ε₂, hε₂, hsec⟩ := exists_pos_forall_abs_im_lt (D := dK)
        (fun v hv => h.norm_eq v (Finset.mem_union_left _ hv)) hu isOpen_univ (mem_univ u)
        fun _ _ _ _ => mem_univ _
      refine ⟨min ε₁ (min (s / 2) (ε₂ * s / 2)),
        lt_min hε₁ (lt_min (by linarith [hs.1]) (by have := mul_pos hε₂ hs.1; linarith)),
        fun w hw => ?_⟩
      have hw₁ : w ∈ E.target ∩ E.symm ⁻¹' L'ᶜ :=
        hball₁ (ball_subset_ball (min_le_left _ _) hw)
      have hwΩ : w ∈ Ω := h.target_eq ▸ hw₁.1
      have hψw : E.symm w = ψ w := h.symm_apply w hwΩ
      -- the coordinates of `w / u`
      have hwu : w / u = (s : ℂ) + (w - (s : ℂ) * u) / u := by
        field_simp
        ring
      have hdn : ‖(w - (s : ℂ) * u) / u‖ < min ε₁ (min (s / 2) (ε₂ * s / 2)) := by
        rw [norm_div, hu1, div_one, ← dist_eq_norm]
        exact hw
      have him : |(w / u).im| < ε₂ * s / 2 := by
        rw [hwu, Complex.add_im, Complex.ofReal_im, zero_add]
        exact ((Complex.abs_im_le_norm _).trans_lt hdn).trans_le
          ((min_le_right _ _).trans (min_le_right _ _))
      have hre : s / 2 < (w / u).re := by
        rw [hwu, Complex.add_re, Complex.ofReal_re]
        have h1 := (Complex.abs_re_le_norm ((w - (s : ℂ) * u) / u)).trans_lt hdn
        have h2 := (abs_lt.1 h1).1
        have h3 : min ε₁ (min (s / 2) (ε₂ * s / 2)) ≤ s / 2 :=
          (min_le_right _ _).trans (min_le_left _ _)
        linarith
      have hkey : |(w / u).im| < ε₂ * (w / u).re := by
        have h1 : ε₂ * (s / 2) < ε₂ * (w / u).re := mul_lt_mul_of_pos_left hre hε₂
        linarith
      refine ⟨fun hne0 => ⟨hw₁.1, ?_⟩, fun h0 hwV' => ?_⟩
      · rw [mem_preimage, hψw]
        rintro (hwK | hwL)
        · exact hne0 ((hsec w hkey).2 ((h.mem_left_iff (h.subset hwΩ)).1 hwK))
        · exact hw₁.2 (by rw [hψw]; exact hwL)
      · have hwstar : w ∈ star dK := by
          refine ⟨u, hu, (w / u).re, by linarith [hs.1], ?_⟩
          have h1 : ((w / u).re : ℂ) = w / u := Complex.ext (by simp) (by simp [h0])
          rw [h1, div_mul_cancel₀ _ hu0]
        refine (hV'O hwV').2 ?_
        rw [hψw]
        exact Or.inl ((h.mem_left_iff (h.subset hwΩ)).2 hwstar)
    · -- the point `x₁` lies in the closure of the quadrant
      have hx₁E : ψ ((s₁ : ℂ) * u) ∈ E.source := h.mem_source (hκΩ s₁ hs₁0 (hs₁t.trans ht₀1))
      have hz₁Q : g (ψ ((s₁ : ℂ) * u)) ∈
          closure {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im} := by
        refine Metric.mem_closure_iff.2 fun η hη => ?_
        have hτpos : 0 < min (η / 2) ((ρ - ‖g (ψ ((s₁ : ℂ) * u))‖) / 2) :=
          lt_min (by positivity) (by linarith)
        have hτ1 := min_le_left (η / 2) ((ρ - ‖g (ψ ((s₁ : ℂ) * u))‖) / 2)
        have hτ2 := min_le_right (η / 2) ((ρ - ‖g (ψ ((s₁ : ℂ) * u))‖) / 2)
        have hnorm : ‖(((σ₂ * min (η / 2) ((ρ - ‖g (ψ ((s₁ : ℂ) * u))‖) / 2) : ℝ) : ℂ))
            * Complex.I‖ = min (η / 2) ((ρ - ‖g (ψ ((s₁ : ℂ) * u))‖) / 2) := by
          rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Real.norm_eq_abs, abs_mul,
            hσ₂abs, one_mul, abs_of_pos hτpos]
        refine ⟨g (ψ ((s₁ : ℂ) * u)) +
          ((σ₂ * min (η / 2) ((ρ - ‖g (ψ ((s₁ : ℂ) * u))‖) / 2) : ℝ) : ℂ) * Complex.I,
          ⟨?_, ?_, ?_⟩, ?_⟩
        · refine (norm_add_le _ _).trans_lt ?_
          rw [hnorm]
          linarith
        · rw [Complex.add_re, Complex.re_ofReal_mul, Complex.I_re, mul_zero, add_zero]
          exact hx₁σ
        · rw [Complex.add_im, hgx₁_im, zero_add, Complex.im_ofReal_mul, Complex.I_im, mul_one,
            ← mul_assoc, hσ₂2, one_mul]
          exact hτpos
        · rw [dist_eq_norm, sub_add_cancel_left, norm_neg, hnorm]
          linarith
      have hx₁Q : ψ ((s₁ : ℂ) * u) ∈
          closure (g.symm '' {z : ℂ | ‖z‖ < ρ ∧ 0 < σ₁ * z.re ∧ 0 < σ₂ * z.im}) := by
        have h1 := mem_closure_image (g.continuousAt_symm (hgρ' _ hgx₁ρ).1) hz₁Q
        rwa [g.left_inv hx₁N.1] at h1
      have h2 := mem_closure_image (E.continuousAt hx₁E) hx₁Q
      rw [h.apply_apply (hκΩ s₁ hs₁0 (hs₁t.trans ht₀1))] at h2
      exact closure_mono hEQV h2
  refine ⟨E.symm '' V', lama ∪ lampb, lam, _, b, _, v₀, hv₀, hβ, hlam, hun, hint, hbK,
    ⟨_, hpK, Or.inl hlama.right_mem, hpm⟩, hbE, hVE, hVX, ?_, ?_, ?_, hα₃,
    hα₃Q.trans hQV⟩
  · -- the face contains every connected set off `K ∪ L'` that it meets
    rintro Y hY hYE hYX ⟨y, hyY, z', hz'V', rfl⟩
    have hEY : E '' Y ⊆ V' := by
      refine hV'comp _ (hY.image E (E.continuousOn.mono hYE)) ?_
        ⟨z', ⟨_, hyY, E.right_inv (hV'O hz'V').1⟩, hz'V'⟩
      rintro _ ⟨x, hx, rfl⟩
      refine ⟨E.map_source (hYE hx), ?_⟩
      rw [mem_preimage, E.left_inv (hYE hx)]
      exact fun hxX => hYX.le_bot ⟨hx, hxX⟩
    exact fun x hx => ⟨E x, hEY (mem_image_of_mem E hx), E.left_inv (hYE hx)⟩
  · -- points of the ray near `m` lie in the closure of the face
    intro W hW
    obtain ⟨δ', hδ', hδ'W⟩ := Metric.mem_nhdsWithin_iff.1
      ((hκc 0 h0I).preimage_mem_nhdsWithin (by rw [hκ0]; exact hW))
    have hs : 0 < min (t₀ / 2) (δ' / 2) := lt_min (by linarith) (by linarith)
    have hst : min (t₀ / 2) (δ' / 2) < t₀ := (min_le_left _ _).trans_lt (by linarith)
    have hsI : min (t₀ / 2) (δ' / 2) ∈ Icc (0 : ℝ) 1 := ⟨hs.le, (hst.trans ht₀1).le⟩
    have hsΩ := hκΩ _ hs (hst.trans ht₀1)
    refine ⟨ψ (((min (t₀ / 2) (δ' / 2) : ℝ) : ℂ) * u), hδ'W ⟨?_, hsI⟩, Or.inl (hκK _ hsI),
      fun hsm => hs.ne' (hκinj _ hsI 0 h0I (hsm.trans hκ0.symm)), ?_⟩
    · rw [mem_ball, Real.dist_eq, sub_zero, abs_of_pos hs]
      exact (min_le_right _ _).trans_lt (by linarith)
    · have h1 := mem_closure_image (E.continuousAt_symm (h.target_eq ▸ hsΩ))
        (hslit _ ⟨hs, hst⟩)
      rwa [h.symm_apply _ hsΩ] at h1
  · -- the face is arcwise connected
    rintro _ ⟨z, hz, rfl⟩ _ ⟨w, hw, rfl⟩ hxy
    obtain ⟨A', hA'V', hA'⟩ := Jordan.exists_isArc_subset_of_isOpen hV'open hV'conn hz hw
      fun hzw => hxy (by rw [hzw])
    have hA'tar : A' ⊆ E.target := fun a ha => (hV'O (hA'V' ha)).1
    exact ⟨E.symm '' A', image_mono hA'V',
      hA'.image (E.continuousOn_symm.mono hA'tar) (E.symm.injOn.mono hA'tar)⟩

end IsConePatch

end MarkedSurface
