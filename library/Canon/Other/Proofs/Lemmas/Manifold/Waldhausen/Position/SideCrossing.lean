import Canon.Other.Proofs.Lemmas.Topology.SurfaceTree.Sides
import Mathlib.Analysis.Convex.Topology
import Mathlib.Topology.Algebra.Monoid

/-!
# Surfaces that cross in a space with an edge

Two sets `S` and `T` cross in a space with an edge `E` when their common part is compact and has a
tube in which they are the two coordinate levels, the tube being cut by the edge along a line that
lies between them at the points of `E`. Then a collar of `S` has opposite signs on the two halves
of the tube.

## Main definitions

* `Canon.SideCrossingDomain`, `Canon.SideCrossing`
* `Canon.SideCrossing.box`, `Canon.SideCrossing.swap`

## Main results

* `Canon.SideCrossing.exists_box`
* `Canon.SideCrossing.exists_sign`
* `Canon.SideCrossing.frequently_sign`
-/

noncomputable section

open Set Topology Filter

namespace Canon

variable {M : Type*} [TopologicalSpace M]

/-- The coordinates of a tube of the common part of two sets, cut by the edge along the
antidiagonal over the common points in the edge. -/
abbrev SideCrossingDomain (S T E : Set M) : Type _ :=
  {q : ↥(S ∩ T) × ℝ × ℝ //
    |q.2.1| < 1 ∧ |q.2.2| < 1 ∧ ((q.1 : M) ∈ E → 0 ≤ q.2.1 + q.2.2)}

/-- A tube of the common part of `S` and `T`: both are levels of its coordinates, and the edge `E`
cuts it, over the common points in `E` alone, along the antidiagonal. -/
structure SideCrossing (S T E : Set M) where
  /-- The tube. -/
  tube : SideCrossingDomain S T E → M
  /-- The common part is compact. -/
  isCompact_inter : IsCompact (S ∩ T)
  /-- The tube is an open embedding. -/
  isOpenEmbedding_tube : IsOpenEmbedding tube
  /-- The middle of the tube is the common part. -/
  tube_zero : ∀ p, tube ⟨(p, 0, 0), by simp⟩ = p
  /-- The first set is a level of the first coordinate. -/
  mem_left : ∀ q, tube q ∈ S ↔ q.1.2.1 = 0
  /-- The second set is a level of the second coordinate. -/
  mem_right : ∀ q, tube q ∈ T ↔ q.1.2.2 = 0
  /-- The edge is the antidiagonal over its common points. -/
  mem_edge : ∀ q, tube q ∈ E ↔ (q.1.1 : M) ∈ E ∧ q.1.2.1 + q.1.2.2 = 0
  /-- The common points in the edge are open and closed among the common points. -/
  isClopen_edge : IsClopen (Subtype.val ⁻¹' E : Set ↥(S ∩ T))

namespace SideCrossing

variable {S T E : Set M} (C : SideCrossing S T E)

/-- The points of the tube over `G` with coordinates in `J`. -/
def box (G : Set ↥(S ∩ T)) (J : Set (ℝ × ℝ)) : Set M :=
  C.tube '' {q | q.1.1 ∈ G ∧ q.1.2 ∈ J}

/-- A box is monotone in both arguments. -/
theorem box_mono {G G' : Set ↥(S ∩ T)} {J J' : Set (ℝ × ℝ)} (hG : G ⊆ G') (hJ : J ⊆ J') :
    C.box G J ⊆ C.box G' J' :=
  image_mono fun _ hq => ⟨hG hq.1, hJ hq.2⟩

/-- The coordinates of the tube with the two sets exchanged. -/
def swapDomain : SideCrossingDomain T S E ≃ₜ SideCrossingDomain S T E :=
  Homeomorph.subtype
    ((Homeomorph.setCongr (inter_comm T S)).prodCongr (Homeomorph.prodComm ℝ ℝ)) fun q => by
      show _ ↔ |q.2.2| < 1 ∧ |q.2.1| < 1 ∧ ((q.1 : M) ∈ E → 0 ≤ q.2.2 + q.2.1)
      rw [add_comm q.2.2 q.2.1]
      tauto

/-- A crossing with the two sets exchanged. -/
def swap : SideCrossing T S E where
  tube q := C.tube (swapDomain q)
  isCompact_inter := inter_comm S T ▸ C.isCompact_inter
  isOpenEmbedding_tube := C.isOpenEmbedding_tube.comp swapDomain.isOpenEmbedding
  tube_zero p := C.tube_zero ⟨p, inter_comm T S ▸ p.2⟩
  mem_left q := C.mem_right (swapDomain q)
  mem_right q := C.mem_left (swapDomain q)
  mem_edge q := (C.mem_edge (swapDomain q)).trans (by rw [add_comm]; rfl)
  isClopen_edge := by
    have h := C.isClopen_edge.preimage (Homeomorph.setCongr (inter_comm T S)).continuous
    exact h

/-- Membership of a point of the tube in a box is read in the coordinates. -/
theorem tube_mem_box {G : Set ↥(S ∩ T)} {J : Set (ℝ × ℝ)} {q} :
    C.tube q ∈ C.box G J ↔ q.1.1 ∈ G ∧ q.1.2 ∈ J :=
  C.isOpenEmbedding_tube.injective.mem_set_image

/-- A box over a connected set with convex coordinates is preconnected. -/
theorem isPreconnected_box {G : Set ↥(S ∩ T)} (hG : IsPreconnected G) {J : Set (ℝ × ℝ)}
    (hJ : Convex ℝ J) : IsPreconnected (C.box G J) := by
  rcases G.eq_empty_or_nonempty with rfl | ⟨p₀, hp₀⟩
  · simp [box, isPreconnected_empty]
  refine IsPreconnected.image ?_ _ C.isOpenEmbedding_tube.continuous.continuousOn
  have hE : ∀ p ∈ G, ((p : M) ∈ E ↔ (p₀ : M) ∈ E) := fun p hp => by
    by_cases h : (p₀ : M) ∈ E
    · exact iff_of_true (hG.subset_isClopen C.isClopen_edge ⟨p₀, hp₀, h⟩ hp) h
    · exact iff_of_false (hG.subset_isClopen C.isClopen_edge.compl ⟨p₀, hp₀, h⟩ hp) h
  set J' := J ∩ {v : ℝ × ℝ | |v.1| < 1 ∧ |v.2| < 1 ∧ ((p₀ : M) ∈ E → 0 ≤ v.1 + v.2)}
  refine (IsInducing.subtypeVal.isPreconnected_image).1 ?_
  rw [show Subtype.val '' _ = G ×ˢ J' from Set.ext fun q => ⟨?_, fun hq => ?_⟩]
  · refine hG.prod (hJ.inter ?_).isPreconnected
    by_cases h : (p₀ : M) ∈ E
    · simp only [h, true_implies, abs_lt, ofPred_and]
      exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        (((convex_Ioo (-1 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ)).inter
          ((convex_Ici (0 : ℝ)).linear_preimage (LinearMap.fst ℝ ℝ ℝ + LinearMap.snd ℝ ℝ ℝ)))
    · simp only [h, false_implies, and_true, abs_lt, ofPred_and]
      exact ((convex_Ioo (-1 : ℝ) 1).linear_preimage (LinearMap.fst ℝ ℝ ℝ)).inter
        ((convex_Ioo (-1 : ℝ) 1).linear_preimage (LinearMap.snd ℝ ℝ ℝ))
  · rintro ⟨⟨q, h1, h2, h3⟩, ⟨hG', hJ'⟩, rfl⟩
    exact ⟨hG', hJ', h1, h2, fun h => h3 ((hE _ hG').2 h)⟩
  · obtain ⟨hG', hJ', h1, h2, h3⟩ := hq
    exact ⟨⟨q, h1, h2, fun h => h3 ((hE _ hG').1 h)⟩, ⟨hG', hJ'⟩, rfl⟩

include C in
/-- The common part is locally path connected. -/
theorem locallyPathConnectedSpace_inter [LocallyPathConnectedSpace M] :
    LocallyPathConnectedSpace ↥(S ∩ T) := by
  have := C.isOpenEmbedding_tube.locallyPathConnectedSpace
  refine Topology.IsQuotientMap.locallyPathConnectedSpace (f := fun q : SideCrossingDomain S T E => q.1.1)
    (IsQuotientMap.of_inverse (f := fun p => ⟨(p, 0, 0), by simp⟩) ?_ ?_ fun p => rfl)
  · exact (continuous_id.prodMk continuous_const).subtype_mk _
  · exact continuous_fst.comp continuous_subtype_val

/-- A common point has, in each of its neighbourhoods, a square box over a connected open set of
common points that is a neighbourhood of it. -/
theorem exists_box [LocallyPathConnectedSpace M] (z : ↥(S ∩ T)) {O : Set M} (hO : O ∈ 𝓝 (z : M)) :
    ∃ G, IsOpen G ∧ IsPreconnected G ∧ z ∈ G ∧ ∃ ε : ℝ, 0 < ε ∧ ε < 1 ∧
      C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ∈ 𝓝 (z : M) ∧
      C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε) ⊆ O := by
  have := C.locallyPathConnectedSpace_inter
  set z' : SideCrossingDomain S T E := ⟨(z, 0, 0), by simp⟩
  have hpre : C.tube ⁻¹' O ∈ 𝓝 z' :=
    C.isOpenEmbedding_tube.continuous.continuousAt (by rwa [C.tube_zero])
  obtain ⟨U, hU, hUO⟩ := mem_nhds_subtype _ z' _ |>.1 hpre
  rw [nhds_prod_eq] at hU
  obtain ⟨A, hA, B, hB, hAB⟩ := Filter.mem_prod_iff.1 hU
  obtain ⟨G, ⟨hG, hzG, hGc⟩, hGA⟩ := (isOpen_isPathConnected_basis z).mem_iff.1 hA
  obtain ⟨r, hr, hrB⟩ := Metric.mem_nhds_iff.1 hB
  refine ⟨G, hG, hGc.isConnected.isPreconnected, hzG, min r (1 / 2), lt_min hr one_half_pos,
    (min_le_right _ _).trans_lt one_half_lt_one, ?_, ?_⟩
  · rw [show (z : M) = C.tube z' from (C.tube_zero z).symm]
    refine C.isOpenEmbedding_tube.image_mem_nhds.2 ?_
    have h0 : 0 < min r (1 / 2) := lt_min hr one_half_pos
    exact IsOpen.mem_nhds ((hG.prod (isOpen_Ioo.prod isOpen_Ioo)).preimage continuous_subtype_val)
      ⟨hzG, ⟨neg_neg_of_pos h0, h0⟩, neg_neg_of_pos h0, h0⟩
  · rintro _ ⟨q, ⟨hqG, hqJ⟩, rfl⟩
    refine hUO (hAB (mk_mem_prod (hGA hqG) (hrB ?_)))
    rw [Metric.mem_ball, Prod.dist_eq, max_lt_iff, Real.dist_eq, Real.dist_eq]
    simp only [sub_zero, abs_lt]
    obtain ⟨⟨h1, h2⟩, h3, h4⟩ := hqJ
    have := min_le_left r (1 / 2)
    exact ⟨⟨by linarith, by linarith⟩, by linarith, by linarith⟩

/-- Near a common point a collar of the first set has one sign where the first coordinate is
positive and the other where it is negative. -/
theorem exists_sign [LocallyPathConnectedSpace M] (D : TwoSidedCut M) (hD : D.surface = S)
    (z : ↥(S ∩ T)) :
    ∃ σ : ℝ, σ ≠ 0 ∧ ∀ᶠ y in 𝓝 (z : M), y ∉ S → ∃ (q : SideCrossingDomain S T E) (h : y ∈ range D.collar),
      C.tube q = y ∧ 0 < σ * q.1.2.1 * (D.coord ⟨y, h⟩).2 := by
  subst hD
  obtain ⟨G, hG, hGc, hzG, ε, hε, hε1, hnhds, hsub⟩ := C.exists_box z
    (D.isOpenEmbedding.isOpen_range.mem_nhds (D.surface_subset_range z.2.1))
  set B := C.box G (Ioo (-ε) ε ×ˢ Ioo (-ε) ε)
  let c : ↥B → ℝ := fun y => (D.coord ⟨y, hsub y.2⟩).2
  have hc : Continuous c := continuous_snd.comp (D.continuous_coord.comp
    (continuous_subtype_val.subtype_mk _))
  have hc0 : ∀ y : B, c y = 0 ↔ (y : M) ∈ D.surface := fun y => by
    conv_rhs => rw [← show _ = (y : M) from D.collar_coord ⟨y, hsub y.2⟩,
      ← Prod.mk.eta (p := D.coord _), D.collar_mem_surface_iff]
  -- the sign is constant on either half
  have hhalf : ∀ J : Set ℝ, Convex ℝ J → (0 : ℝ) ∉ J → J ⊆ Ioo (-ε) ε →
      ∀ y y' : B, (y : M) ∈ C.box G (J ×ˢ Ioo (-ε) ε) → (y' : M) ∈ C.box G (J ×ˢ Ioo (-ε) ε) →
        0 < c y → 0 < c y' := fun J hJ h0 hJε y y' hy hy' hpos => by
    set H := C.box G (J ×ˢ Ioo (-ε) ε)
    have hHB : H ⊆ B := C.box_mono subset_rfl (prod_mono hJε subset_rfl)
    have hH : IsPreconnected (Subtype.val ⁻¹' H : Set B) := by
      rw [← IsInducing.subtypeVal.isPreconnected_image, Subtype.image_preimage_coe,
        inter_eq_right.2 hHB]
      exact C.isPreconnected_box hGc (hJ.prod (convex_Ioo _ _))
    by_contra! hle
    obtain ⟨w, hw, hw0⟩ := hH.intermediate_value (f := c) hy' hy hc.continuousOn
      ⟨hle, hpos.le⟩
    obtain ⟨q, hq, hqw⟩ := (hw : (w : M) ∈ H)
    exact h0 ((C.mem_left q).1 (hqw ▸ (hc0 w).1 hw0) ▸ hq.2.1)
  have hsplit : ∀ y : B, (y : M) ∉ D.surface → ∃ q, C.tube q = y ∧
      (0 < q.1.2.1 → (y : M) ∈ C.box G (Ioo 0 ε ×ˢ Ioo (-ε) ε)) ∧
      (q.1.2.1 < 0 → (y : M) ∈ C.box G (Ioo (-ε) 0 ×ˢ Ioo (-ε) ε)) ∧ q.1.2.1 ≠ 0 := fun y hy => by
    obtain ⟨q, ⟨hqG, ⟨hq1, hq2⟩, hq3⟩, hqy⟩ := y.2
    exact ⟨q, hqy, fun h => ⟨q, ⟨hqG, ⟨h, hq2⟩, hq3⟩, hqy⟩,
      fun h => ⟨q, ⟨hqG, ⟨hq1, h⟩, hq3⟩, hqy⟩, fun h => hy (hqy ▸ (C.mem_left q).2 h)⟩
  -- points of both signs
  obtain ⟨t, ht, htp, htn⟩ : ∃ t : ℝ, 0 < t ∧ D.collar (⟨z, z.2.1⟩, t) ∈ B ∧
      D.collar (⟨z, z.2.1⟩, -t) ∈ B := by
    have hcont : Continuous fun t : ℝ => D.collar (⟨z, z.2.1⟩, t) :=
      D.isOpenEmbedding.continuous.comp (by fun_prop)
    have h : {t : ℝ | D.collar (⟨z, z.2.1⟩, t) ∈ B} ∈ 𝓝 0 :=
      hcont.tendsto' 0 _ (D.collar_zero ⟨z, z.2.1⟩) hnhds
    obtain ⟨r, hr, hrs⟩ := Metric.mem_nhds_iff.1 h
    exact ⟨r / 2, half_pos hr, hrs (by simp [abs_of_pos hr, hr]),
      hrs (by simp [abs_of_pos hr, hr])⟩
  have hcc : ∀ s (hs : D.collar (⟨z, z.2.1⟩, s) ∈ B), c ⟨_, hs⟩ = s := fun s hs =>
    congrArg Prod.snd (D.isOpenEmbedding.injective (D.collar_coord ⟨_, hsub hs⟩))
  obtain ⟨qp, hqp, hqp1, hqp2, hqp0⟩ := hsplit ⟨_, htp⟩ fun h => ht.ne'
    (D.collar_mem_surface_iff.1 h)
  obtain ⟨qn, hqn, hqn1, hqn2, hqn0⟩ := hsplit ⟨_, htn⟩ fun h => (neg_neg_of_pos ht).ne
    (D.collar_mem_surface_iff.1 h)
  have key : ∀ y : B, ∀ q, C.tube q = y → (y : M) ∉ D.surface →
      0 < qp.1.2.1 * q.1.2.1 → 0 < c y := fun y q hq hy hprod => by
    obtain ⟨q', hq', h1, h2, -⟩ := hsplit y hy
    obtain rfl := C.isOpenEmbedding_tube.injective (hq'.trans hq.symm)
    rcases pos_and_pos_or_neg_and_neg_of_mul_pos hprod with ⟨hp, hq⟩ | ⟨hp, hq⟩
    · exact hhalf _ (convex_Ioo _ _) (by simp) (Ioo_subset_Ioo (by linarith) le_rfl) _ y
        (hqp1 hp) (h1 hq) ((hcc t htp).symm ▸ ht)
    · exact hhalf _ (convex_Ioo _ _) (by simp) (Ioo_subset_Ioo le_rfl hε.le) _ y
        (hqp2 hp) (h2 hq) ((hcc t htp).symm ▸ ht)
  have hopp : qp.1.2.1 * qn.1.2.1 < 0 := by
    rcases (mul_ne_zero hqp0 hqn0).lt_or_gt with h | h
    · exact h
    · have := key ⟨_, htn⟩ qn hqn (fun h => (neg_neg_of_pos ht).ne
        (D.collar_mem_surface_iff.1 h)) h
      rw [hcc] at this
      linarith
  refine ⟨qp.1.2.1, hqp0, ?_⟩
  filter_upwards [hnhds] with y hy hyS
  obtain ⟨q, hq, h1, h2, hq0⟩ := hsplit ⟨y, hy⟩ hyS
  refine ⟨q, hsub hy, hq, ?_⟩
  show 0 < qp.1.2.1 * q.1.2.1 * c ⟨y, hy⟩
  rcases (mul_ne_zero hqp0 hq0).lt_or_gt with h | h
  · refine mul_pos_of_neg_of_neg h (lt_of_le_of_ne (le_of_not_gt fun hpos => ?_)
      fun he => hyS ((hc0 ⟨y, hy⟩).1 he))
    -- its half is that of the negative point
    have hsame : 0 < qn.1.2.1 * q.1.2.1 := by
      nlinarith [mul_pos_of_neg_of_neg hopp h, sq_nonneg qp.1.2.1]
    have : 0 < c ⟨_, htn⟩ := by
      rcases pos_and_pos_or_neg_and_neg_of_mul_pos hsame with ⟨hn, hq⟩ | ⟨hn, hq⟩
      · exact hhalf _ (convex_Ioo _ _) (by simp) (Ioo_subset_Ioo (by linarith) le_rfl) ⟨y, hy⟩ _
          (h1 hq) (hqn1 hn) hpos
      · exact hhalf _ (convex_Ioo _ _) (by simp) (Ioo_subset_Ioo le_rfl hε.le) ⟨y, hy⟩ _
          (h2 hq) (hqn2 hn) hpos
    rw [hcc] at this
    linarith
  · exact mul_pos h (key ⟨y, hy⟩ q hq hyS h)

include C in
/-- At a common point off the edge the second set has points on both sides of a collar of the
first. -/
theorem frequently_sign [LocallyPathConnectedSpace M] (D : TwoSidedCut M) (hD : D.surface = S)
    {z : M} (hz : z ∈ S ∩ T) (hzE : z ∉ E) {c : ℝ} (hc : c ≠ 0) :
    ∃ᶠ y in 𝓝[T] z, ∃ h : y ∈ range D.collar, 0 < c * (D.coord ⟨y, h⟩).2 := by
  obtain ⟨σ, hσ, hev⟩ := C.exists_sign D hD ⟨z, hz⟩
  rw [frequently_iff]
  intro U hU
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter] at hU
  obtain ⟨O, hO, hOU⟩ := hU
  obtain ⟨G, -, -, hzG, ε, hε, hε1, -, hsub⟩ := C.exists_box ⟨z, hz⟩ (inter_mem hO hev)
  obtain ⟨s, hs, hsε⟩ : ∃ s : ℝ, 0 < σ * s * c ∧ |s| < ε := by
    rcases (mul_ne_zero hσ hc).lt_or_gt with h | h
    · exact ⟨-(ε / 2), by nlinarith, by rw [abs_neg, abs_of_pos (half_pos hε)]; linarith⟩
    · exact ⟨ε / 2, by nlinarith, by rw [abs_of_pos (half_pos hε)]; linarith⟩
  have hmem := hsub (C.tube_mem_box (q := ⟨(⟨z, hz⟩, s, 0), hsε.trans hε1, by simp,
    fun h => absurd h hzE⟩).2 ⟨hzG, abs_lt.1 hsε, neg_neg_of_pos hε, hε⟩)
  obtain ⟨q, h, hq, hpos⟩ := hmem.2 fun hS => by
    have := (C.mem_left _).1 hS
    simp only at this
    rw [this, mul_zero, zero_mul] at hs
    exact hs.false
  obtain rfl := C.isOpenEmbedding_tube.injective hq
  exact ⟨_, hOU ⟨hmem.1, (C.mem_right _).2 rfl⟩, h, by
    simp only at hpos
    nlinarith [mul_pos hs hpos, sq_nonneg (σ * s)]⟩

end SideCrossing

end Canon

end
