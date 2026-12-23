/-
The triangles of a triangulated torus in a vector space.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.ConedRefinement
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.Lifts
import Canon.Lemmas.LowDimensionalTopology.Tower.TorusChart.TriangleCoords
import Canon.Lemmas.Port.Combinatorics.TriangleSurface.Basic
import Mathlib.Analysis.Convex.Topology

/-!
# The triangles of a triangulated torus

A complex in a vector space whose space is a torus has no simplex of four vertices, every simplex
is in a triangle, each edge is in two triangles, the triangles at a vertex are joined round it,
and all are joined.  All of this is read in lifts to the plane by invariance of domain.

## Main definitions and results

* `LowDimensionalTopology.Tower.IsTorusComplex`: the complex.
* `LowDimensionalTopology.Tower.IsTorusComplex.degree_eq`, `LowDimensionalTopology.Tower.IsTorusComplex.isConnected`.
-/

open Set Metric Complex
open Port.TriangleSurface (Adj edges degree)

noncomputable section

namespace LowDimensionalTopology.Tower

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] [DecidableEq V]

/-- Simplices of at most four vertices that meet in common faces and fill a torus. -/
structure IsTorusComplex (F : Finset (Finset V)) (X : Set V) : Prop where
  simplex : ∀ s ∈ F, s.Nonempty ∧ s.card ≤ 4 ∧ AffineIndependent ℝ ((↑) : s → V) ∧
    ∀ u ⊆ s, u.Nonempty → u ∈ F
  meet : ∀ s ∈ F, ∀ u ∈ F, convexHull ℝ (s : Set V) ∩ convexHull ℝ (u : Set V) ⊆
    convexHull ℝ ((s : Set V) ∩ u)
  eq_iUnion : X = ⋃ s ∈ F, convexHull ℝ (s : Set V)
  homeomorph : Nonempty (X ≃ₜ Circle × Circle)

omit [DecidableEq V] [NormedSpace ℝ V] in
/-- A lift takes a plane neighbourhood in the set to a neighbourhood. -/
theorem IsLift.image_mem_nhds {X K : Set V} {c : C(ℂ, X)} {φ : V → ℂ} (hφ : IsLift c φ K)
    {g : ℂ → V} {U : Set ℂ} (hU : IsOpen U) (hg : ContinuousOn g U) (hgi : InjOn g U)
    (hgm : MapsTo g U K) {z : ℂ} (hz : z ∈ U) : φ '' (g '' U) ∈ nhds (φ (g z)) := by
  rw [← image_comp]
  exact (Brouwer.isOpen_image_of_injOn hU (hφ.continuousOn.comp hg hgm)
    (hφ.injOn.comp hgi hgm)).mem_nhds (mem_image_of_mem _ hz)

omit [NormedAddCommGroup V] [NormedSpace ℝ V] in
/-- The vertices of a triangle as a set. -/
theorem coe_triple (a b d : V) : (({a, b, d} : Finset V) : Set V) = {a, b, d} := by simp

namespace IsTorusComplex

variable [FiniteDimensional ℝ V] {F : Finset (Finset V)} {X : Set V} (hF : IsTorusComplex F X)
include hF

/-- The triangles. -/
def triangles (_hF : IsTorusComplex F X) : Finset (Finset V) :=
  F.filter fun s => s.card = 3

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- Membership in the triangles. -/
theorem mem_triangles {t : Finset V} : t ∈ hF.triangles ↔ t ∈ F ∧ t.card = 3 := by
  simp [triangles]

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- A simplex lies in the space. -/
theorem hull_subset {s : Finset V} (hs : s ∈ F) : convexHull ℝ (s : Set V) ⊆ X :=
  hF.eq_iUnion ▸ subset_iUnion₂_of_subset s hs subset_rfl

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- The torus has a lattice cover. -/
theorem exists_cover : ∃ c : C(ℂ, X), IsLatticeCover c :=
  IsLatticeCover.exists_of_homeomorph hF.homeomorph.some

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- The centre of a simplex is in the simplex. -/
theorem centre_mem_hull {s : Finset V} (hs : s ∈ F) :
    vertexCentre s ∈ convexHull ℝ (s : Set V) :=
  vertexCentre_mem (hF.simplex s hs).1

omit [FiniteDimensional ℝ V] in
/-- A point with a positive weight at `v` is only in the simplices at `v`. -/
theorem mem_of_weight_ne_zero {s u : Finset V} (hs : s ∈ F) (hu : u ∈ F) {v x : V}
    {ℓ : V →ᵃ[ℝ] ℝ} (hℓ : ∀ w ∈ s, ℓ w = if w = v then 1 else 0)
    (hxs : x ∈ convexHull ℝ (s : Set V)) (hxu : x ∈ convexHull ℝ (u : Set V)) (hx : ℓ x ≠ 0) :
    v ∈ u := by
  by_contra hv
  refine hx (convexHull_min (fun w hw => ?_) ((convex_singleton (0 : ℝ)).affine_preimage ℓ)
    (hF.meet s hs u hu ⟨hxs, hxu⟩))
  obtain ⟨hw1, hw2⟩ := hw
  show ℓ w = 0
  rw [hℓ w hw1, if_neg]
  rintro rfl
  exact hv hw2

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- The centre of a simplex is only in the simplices containing it. -/
theorem subset_of_centre_mem_hull {s u : Finset V} (hs : s ∈ F) (hu : u ∈ F)
    (h : vertexCentre s ∈ convexHull ℝ (u : Set V)) : s ⊆ u :=
  subset_of_vertexCentre_mem (fun s hs => (hF.simplex s hs).2.2.1) hF.meet hs
    (hF.simplex s hs).1 hu h

omit hF [DecidableEq V] [FiniteDimensional ℝ V] in
/-- Near a point only the simplices at it are met. -/
theorem exists_star (x : V) : ∃ O : Set V, IsOpen O ∧ x ∈ O ∧
    ∀ y ∈ O, ∀ s ∈ F, y ∈ convexHull ℝ (s : Set V) → x ∈ convexHull ℝ (s : Set V) := by
  classical
  refine ⟨(⋃ s ∈ F.filter fun s : Finset V => x ∉ convexHull ℝ (s : Set V),
      convexHull ℝ (s : Set V))ᶜ,
    (Set.Finite.isClosed_biUnion (Finset.finite_toSet _)
      fun (s : Finset V) _ => s.finite_toSet.isClosed_convexHull ℝ).isOpen_compl, ?_,
    fun y hy s hs hys => ?_⟩
  · simp only [mem_compl_iff, mem_iUnion, Finset.mem_filter, not_exists]
    exact fun s hs => hs.2
  · by_contra hxs
    exact hy (mem_biUnion (Finset.mem_filter.2 ⟨hs, hxs⟩) hys)

omit hF [DecidableEq V] [FiniteDimensional ℝ V] in
/-- A small disc over a point goes into the simplices at it. -/
theorem exists_disc (c : C(ℂ, X)) (z : ℂ) :
    ∃ δ > 0, δ ≤ 1 / 2 ∧ ∀ w ∈ ball z δ, ∀ s ∈ F, (c w : V) ∈ convexHull ℝ (s : Set V) →
      (c z : V) ∈ convexHull ℝ (s : Set V) := by
  obtain ⟨O, hO, hzO, hstar⟩ := exists_star (F := F) (c z)
  obtain ⟨δ, hδ, hsub⟩ := isOpen_iff.1
    (hO.preimage (continuous_subtype_val.comp c.continuous)) z hzO
  exact ⟨min δ (1 / 2), by positivity, min_le_right _ _, fun w hw =>
    hstar _ (hsub (ball_subset_ball (min_le_left _ _) hw))⟩

omit [DecidableEq V] [FiniteDimensional ℝ V] in
/-- A point of the space is in a simplex. -/
theorem exists_mem (x : X) : ∃ s ∈ F, (x : V) ∈ convexHull ℝ (s : Set V) := by
  simpa [hF.eq_iUnion] using x.2

omit [FiniteDimensional ℝ V] in
/-- Three points of a simplex make a triangle. -/
theorem triangle_mem {s : Finset V} (hs : s ∈ F) {a b d : V} (ha : a ∈ s) (hb : b ∈ s)
    (hd : d ∈ s) : ({a, b, d} : Finset V) ∈ F :=
  (hF.simplex s hs).2.2.2 _ (by simp [Finset.insert_subset_iff, ha, hb, hd]) (by simp)

/-- **No simplex has four vertices.** -/
theorem card_le_three {s : Finset V} (hs : s ∈ F) : s.card ≤ 3 := by
  by_contra h
  obtain ⟨c, hc⟩ := hF.exists_cover
  obtain ⟨a, b, d, r, hab, had, har, hbd, hbr, hdr, rfl⟩ :=
    Finset.card_eq_four.1 (le_antisymm (hF.simplex s hs).2.1 (by omega))
  have ht : ({a, b, d} : Finset V) ∈ F := hF.triangle_mem hs (by simp) (by simp) (by simp)
  obtain ⟨φ, hφ⟩ := hc.exists_lift
    ((Finset.finite_toSet ({a, b, d, r} : Finset V)).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
    (hF.hull_subset hs)
  obtain ⟨μ, hμ⟩ := exists_triCoord hab had hbd (hF.simplex _ ht).2.2.1
  set U : Set ℂ := {z | 0 < z.re ∧ 0 < z.im ∧ z.re + z.im < 1}
  have hU : IsOpen U := (isOpen_lt continuous_const Complex.continuous_re).inter
    ((isOpen_lt continuous_const Complex.continuous_im).inter
      (isOpen_lt (Complex.continuous_re.add Complex.continuous_im) continuous_const))
  have hsub : convexHull ℝ ({a, b, d} : Set V) ⊆ convexHull ℝ (({a, b, d, r} : Finset V) : Set V) :=
    convexHull_mono (by simp [Set.insert_subset_iff])
  have hgm : MapsTo (triMap a b d) U (convexHull ℝ (({a, b, d, r} : Finset V) : Set V)) :=
    fun z hz => hsub (triMap_mem a b d ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩)
  set z₀ : ℂ := ⟨1 / 4, 1 / 4⟩
  have hz₀ : z₀ ∈ U := by simp only [U, mem_ofPred_eq, z₀]; norm_num
  have hev := hφ.image_mem_nhds hU (AffineMap.continuous_of_finiteDimensional _).continuousOn
    (Function.LeftInverse.injective hμ).injOn hgm hz₀
  set y : ℝ → V := fun t => AffineMap.lineMap (triMap a b d z₀) r t
  have hy : MapsTo y (Icc 0 1) (convexHull ℝ (({a, b, d, r} : Finset V) : Set V)) := fun t ht =>
    (convex_convexHull ℝ _).lineMap_mem (hgm hz₀) (subset_convexHull ℝ _ (by simp)) ht
  have hyc : ContinuousWithinAt (φ ∘ y) (Icc 0 1) 0 :=
    (hφ.continuousOn.comp (AffineMap.lineMap_continuous.continuousOn) hy) 0
      (left_mem_Icc.2 zero_le_one)
  have hy0 : y 0 = triMap a b d z₀ := by simp [y]
  have hnhds := hyc.preimage_mem_nhdsWithin (t := φ '' (triMap a b d '' U))
    (by rw [Function.comp_apply, hy0]; exact hev)
  have hIoc : Ioc (0 : ℝ) 1 ∈ nhdsWithin 0 (Ioi 0) := Ioc_mem_nhdsGT zero_lt_one
  obtain ⟨t, ⟨ht0, ht1⟩, htU⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIoc
    (nhdsWithin_le_of_mem (Filter.mem_of_superset hIoc Ioc_subset_Icc_self) hnhds))
  obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := htU
  have he : triMap a b d z = y t := hφ.injOn (hgm hz) (hy ⟨ht0.le, ht1⟩) e
  obtain ⟨ℓ, hℓ⟩ := exists_weight (hF.simplex _ hs).2.2.1 {r}
  simp only [Finset.mem_singleton] at hℓ
  have hy' : ℓ (y t) ≠ 0 := by
    have h0 : ℓ (triMap a b d z₀) = 0 := by
      refine convexHull_min ?_ ((convex_singleton (0 : ℝ)).affine_preimage ℓ)
        (triMap_mem a b d ⟨hz₀.1.le, hz₀.2.1.le, hz₀.2.2.le⟩)
      rintro w (rfl | rfl | rfl) <;> show ℓ _ = 0 <;> rw [hℓ _ (by simp)] <;>
        simp [har, hbr, hdr]
    simp only [y, AffineMap.apply_lineMap, h0, hℓ r (by simp), if_pos]
    simp [AffineMap.lineMap_apply_module, ht0.ne']
  have hrt := hF.mem_of_weight_ne_zero hs ht hℓ (hy ⟨ht0.le, ht1⟩)
    (by rw [← he]; simpa using triMap_mem a b d ⟨hz.1.le, hz.2.1.le, hz.2.2.le⟩) hy'
  simp [har.symm, hbr.symm, hdr.symm] at hrt

/-- **Every simplex is in a triangle.** -/
theorem exists_triangle {s : Finset V} (hs : s ∈ F) : ∃ t ∈ hF.triangles, s ⊆ t := by
  obtain ⟨u, hu, hmax⟩ := Finset.exists_max_image (F.filter (s ⊆ ·)) Finset.card
    ⟨s, Finset.mem_filter.2 ⟨hs, subset_rfl⟩⟩
  obtain ⟨huF, hsu⟩ := Finset.mem_filter.1 hu
  refine ⟨u, hF.mem_triangles.2 ⟨huF, le_antisymm (hF.card_le_three huF) ?_⟩, hsu⟩
  by_contra hlt
  obtain ⟨c, hc⟩ := hF.exists_cover
  obtain ⟨z, hz⟩ := hc.surjective ⟨_, hF.hull_subset huF (hF.centre_mem_hull huF)⟩
  obtain ⟨δ, hδ, hδ', hdisc⟩ := exists_disc (F := F) c z
  have hin : ∀ w ∈ ball z δ, (c w : V) ∈ convexHull ℝ (u : Set V) := fun w hw => by
    obtain ⟨s', hs', hws⟩ := hF.exists_mem (c w)
    have hbar := hdisc w hw s' hs' hws
    rw [hz] at hbar
    have hus := hF.subset_of_centre_mem_hull huF hs' hbar
    rwa [Finset.eq_of_subset_of_card_le hus
      (hmax s' (Finset.mem_filter.2 ⟨hs', hsu.trans hus⟩))]
  obtain ⟨ℓ, hℓ⟩ : ∃ ℓ : V →ᵃ[ℝ] ℝ, InjOn ℓ (convexHull ℝ (u : Set V)) := by
    have hpos := (hF.simplex u huF).1.card_pos
    obtain ⟨a, rfl⟩ | ⟨a, b, hab, rfl⟩ : (∃ a, u = {a}) ∨ ∃ a b, a ≠ b ∧ u = {a, b} := by
      rcases (show u.card = 1 ∨ u.card = 2 by omega) with h | h
      · exact .inl (Finset.card_eq_one.1 h)
      · exact .inr (Finset.card_eq_two.1 h)
    · exact ⟨AffineMap.const ℝ V 0, by simp⟩
    · obtain ⟨ℓ, hℓ⟩ := exists_weight (hF.simplex _ huF).2.2.1 {b}
      refine ⟨ℓ, ?_⟩
      simp only [Finset.coe_pair, convexHull_pair, segment_eq_image_lineMap]
      rintro _ ⟨p, -, rfl⟩ _ ⟨q, -, rfl⟩ e
      rw [AffineMap.apply_lineMap, AffineMap.apply_lineMap, hℓ a (by simp), hℓ b (by simp)] at e
      simp [hab, AffineMap.lineMap_apply_module] at e
      rw [e]
  have hopen : IsOpen ((fun w => ((ℓ (c w) : ℝ) : ℂ)) '' ball z δ) := by
    refine Brouwer.isOpen_image_of_injOn isOpen_ball
      ((Complex.continuous_ofReal.comp (ℓ.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp c.continuous))).continuousOn) fun w hw w' hw' e => ?_
    exact hc.injOn_ball z (ball_subset_ball hδ' hw) (ball_subset_ball hδ' hw')
      (hℓ (hin w hw) (hin w' hw') (Complex.ofReal_injective e))
  obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hopen _ ⟨z, mem_ball_self hδ, rfl⟩
  obtain ⟨w, -, hw⟩ := hball (show ((ℓ (c z) : ℝ) : ℂ) + (ε / 2 : ℝ) * I ∈ _ by
    simp [abs_of_pos hε, hε])
  have := congrArg Complex.im hw
  simp at this
  linarith

omit [FiniteDimensional ℝ V] in
/-- An edge of a triangle is the pair of its ends. -/
theorem exists_third {t : Finset V} (ht : t ∈ hF.triangles) {a b : V} (ha : a ∈ t) (hb : b ∈ t)
    (hab : a ≠ b) : ∃ d, t = {a, b, d} ∧ a ≠ d ∧ b ≠ d := by
  have h3 := (hF.mem_triangles.1 ht).2
  obtain ⟨d, hd⟩ : (t \ {a, b}).Nonempty := Finset.card_pos.1 (by
    rw [Finset.card_sdiff_of_subset (by simp [Finset.insert_subset_iff, ha, hb]), h3,
      Finset.card_pair hab]
    norm_num)
  simp only [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hd
  refine ⟨d, (Finset.eq_of_subset_of_card_le ?_ ?_).symm, (Ne.symm hd.2.1), (Ne.symm hd.2.2)⟩
  · simp [Finset.insert_subset_iff, ha, hb, hd.1]
  · rw [h3, Finset.card_eq_three.2 ⟨a, b, d, hab, Ne.symm hd.2.1, Ne.symm hd.2.2, rfl⟩]

omit [FiniteDimensional ℝ V] in
/-- A point of two triangles on an edge is on the edge. -/
theorem mem_segment_of_mem_mem {a b d r : V} (ht : ({a, b, d} : Finset V) ∈ F)
    (hu : ({a, b, r} : Finset V) ∈ F) (hdr : d ≠ r) (had : a ≠ d) (hbd : b ≠ d) {x : V}
    (hx : x ∈ convexHull ℝ ({a, b, d} : Set V)) (hx' : x ∈ convexHull ℝ ({a, b, r} : Set V)) :
    x ∈ segment ℝ a b := by
  rw [← convexHull_pair]
  refine convexHull_mono ?_ (hF.meet _ ht _ hu ⟨coe_triple a b _ ▸ hx, coe_triple a b _ ▸ hx'⟩)
  rintro v ⟨h1, h2⟩
  simp only [Finset.coe_insert, Finset.coe_singleton, mem_insert_iff, mem_singleton_iff] at h1 h2 ⊢
  rcases h1 with rfl | rfl | rfl
  · exact .inl rfl
  · exact .inr rfl
  · exfalso; simp [hdr, had.symm, hbd.symm] at h2

/-- **An edge is in two triangles.** -/
theorem degree_eq {e : Finset V} (he : e ∈ edges hF.triangles) :
    degree hF.triangles e = 2 := by
  classical
  simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard] at he
  obtain ⟨t, ht, het, he2⟩ := he
  obtain ⟨a, b, hab, rfl⟩ := Finset.card_eq_two.1 he2
  simp only [Finset.insert_subset_iff, Finset.singleton_subset_iff] at het
  obtain ⟨d, rfl, had, hbd⟩ := hF.exists_third ht het.1 het.2 hab
  have hts := (hF.mem_triangles.1 ht).1
  obtain ⟨c, hc⟩ := hF.exists_cover
  obtain ⟨μ, hμ⟩ := exists_triCoord hab had hbd (hF.simplex _ hts).2.2.1
  have hedge : ({a, b} : Finset V) ∈ F :=
    (hF.simplex _ hts).2.2.2 _ (by simp [Finset.insert_subset_iff]) (by simp)
  have hmid : vertexCentre ({a, b} : Finset V) = triMap a b d (1 / 2 : ℝ) := by
    rw [triMap_ofReal, vertexCentre, Finset.sum_pair hab, Finset.card_pair hab,
      AffineMap.lineMap_apply_module]
    norm_num
  have hK : ∀ {x : V}, ({a, b, x} : Finset V) ∈ F →
      ∃ φ, IsLift c φ (convexHull ℝ ({a, b, x} : Set V)) := fun hx =>
    hc.exists_lift ((Set.toFinite _).isCompact_convexHull ℝ) (convex_convexHull ℝ _)
      (coe_triple a b _ ▸ hF.hull_subset hx)
  have hmidmem : ∀ x : V, triMap a b d (1 / 2 : ℝ) ∈ convexHull ℝ ({a, b, x} : Set V) := fun x => by
    rw [triMap_ofReal]
    exact (convex_convexHull ℝ _).lineMap_mem (subset_convexHull ℝ _ (by simp))
      (subset_convexHull ℝ _ (by simp)) ⟨by norm_num, by norm_num⟩
  refine le_antisymm ?_ ?_
  · by_contra hgt
    obtain ⟨q, r, hq, hr, ⟨haq, hbq⟩, ⟨har, hbr⟩, hqd, hrd, hqr⟩ : ∃ q r,
        ({a, b, q} : Finset V) ∈ F ∧ ({a, b, r} : Finset V) ∈ F ∧ (a ≠ q ∧ b ≠ q) ∧
        (a ≠ r ∧ b ≠ r) ∧ q ≠ d ∧ r ≠ d ∧ q ≠ r := by
      set S := hF.triangles.filter fun t => ({a, b} : Finset V) ⊆ t
      have hS : 3 ≤ S.card := by
        have : ¬ S.card ≤ 2 := hgt
        omega
      obtain ⟨t₁, ht₁, t₂, ht₂, h12⟩ :=
        Finset.one_lt_card.1 (show 1 < (S.erase ({a, b, d} : Finset V)).card by
          have := S.card_erase_of_mem (a := ({a, b, d} : Finset V))
            (Finset.mem_filter.2 ⟨ht, by simp [Finset.insert_subset_iff]⟩)
          omega)
      simp only [S, Finset.mem_erase, Finset.mem_filter, Finset.insert_subset_iff,
        Finset.singleton_subset_iff] at ht₁ ht₂
      obtain ⟨q, rfl, haq, hbq⟩ := hF.exists_third ht₁.2.1 ht₁.2.2.1 ht₁.2.2.2 hab
      obtain ⟨r, rfl, har, hbr⟩ := hF.exists_third ht₂.2.1 ht₂.2.2.1 ht₂.2.2.2 hab
      exact ⟨q, r, (hF.mem_triangles.1 ht₁.2.1).1, (hF.mem_triangles.1 ht₂.2.1).1, ⟨haq, hbq⟩,
        ⟨har, hbr⟩, fun h => ht₁.1 (h ▸ rfl), fun h => ht₂.1 (h ▸ rfl), fun h => h12 (h ▸ rfl)⟩
    obtain ⟨φ₁, h₁⟩ := hK hts
    obtain ⟨φ₂, h₂⟩ := hK hq
    obtain ⟨ψ, hψ⟩ := hK hr
    have hinter : convexHull ℝ ({a, b, d} : Set V) ∩ convexHull ℝ ({a, b, q} : Set V) =
        segment ℝ a b := by
      refine Subset.antisymm (fun x hx =>
        hF.mem_segment_of_mem_mem hts hq hqd.symm had hbd hx.1 hx.2) ?_
      rw [← convexHull_pair]
      exact subset_inter (convexHull_mono (by simp [Set.insert_subset_iff]))
        (convexHull_mono (by simp [Set.insert_subset_iff]))
    obtain ⟨φ, hφ, -⟩ := h₁.exists_union hc ((Set.toFinite _).isClosed_convexHull ℝ)
      ((Set.toFinite _).isClosed_convexHull ℝ) h₂
      (hinter ▸ (convex_segment a b).isPreconnected) ⟨a, hinter ▸ left_mem_segment ℝ a b⟩
    obtain ⟨ν, hν⟩ := exists_triCoord hab haq hbq (hF.simplex _ hq).2.2.1
    let g : ℂ → V := fun z =>
      if 0 ≤ z.im then triMap a b d z else triMap a b q ((starRingEnd ℂ) z)
    set W : Set ℂ := {z | |z.im| < z.re ∧ z.re + |z.im| < 1}
    have hW : IsOpen W :=
      (isOpen_lt (continuous_abs.comp Complex.continuous_im) Complex.continuous_re).inter
        (isOpen_lt (Complex.continuous_re.add (continuous_abs.comp Complex.continuous_im))
          continuous_const)
    have hg : Continuous g := by
      refine Continuous.if_le (AffineMap.continuous_of_finiteDimensional _)
        ((AffineMap.continuous_of_finiteDimensional _).comp Complex.continuous_conj)
        continuous_const Complex.continuous_im fun z hz => ?_
      have : z = ((z.re : ℝ) : ℂ) := Complex.ext (by simp) (by simp [← hz])
      rw [this, Complex.conj_ofReal, triMap_ofReal, triMap_ofReal]
    have hplane : ∀ z ∈ W, (0 ≤ z.im → z ∈ planeTriangle) ∧
        (z.im < 0 → (starRingEnd ℂ) z ∈ planeTriangle) := by
      rintro z ⟨h1, h2⟩
      refine ⟨fun h => ⟨(abs_nonneg _).trans h1.le, h, ?_⟩, fun h => ⟨?_, ?_, ?_⟩⟩
      · rw [abs_of_nonneg h] at h2; exact h2.le
      · rw [Complex.conj_re]; exact (abs_nonneg _).trans h1.le
      · rw [Complex.conj_im]; linarith
      · rw [abs_of_neg h] at h2; rw [Complex.conj_re, Complex.conj_im]; exact h2.le
    have hgm : MapsTo g W
        (convexHull ℝ ({a, b, d} : Set V) ∪ convexHull ℝ ({a, b, q} : Set V)) := fun z hz => by
      simp only [g]
      split_ifs with h
      · exact .inl (triMap_mem _ _ _ ((hplane z hz).1 h))
      · exact .inr (triMap_mem _ _ _ ((hplane z hz).2 (not_le.1 h)))
    have hcross : ∀ z ∈ W, ∀ w ∈ W, 0 ≤ z.im → w.im < 0 →
        triMap a b d z ≠ triMap a b q ((starRingEnd ℂ) w) := by
      intro z hz w hw h h' e
      have hm := hF.mem_segment_of_mem_mem hts hq hqd.symm had hbd
        (triMap_mem _ _ _ ((hplane z hz).1 h)) (e ▸ triMap_mem _ _ _ ((hplane w hw).2 h'))
      rw [segment_eq_image_lineMap] at hm
      obtain ⟨p, -, hp⟩ := hm
      have := congrArg ν (hp.trans e)
      rw [← triMap_ofReal a b q p, hν, hν] at this
      have := congrArg Complex.im this
      simp at this
      linarith
    have hgi : InjOn g W := by
      intro z hz w hw e
      simp only [g] at e
      split_ifs at e with h h' h'
      · exact Function.LeftInverse.injective hμ e
      · exact absurd e (hcross z hz w hw h (not_le.1 h'))
      · exact absurd e.symm (hcross w hw z hz h' (not_le.1 h))
      · exact (starRingEnd ℂ).injective (Function.LeftInverse.injective hν e)
    have h12 : ((1 / 2 : ℝ) : ℂ) ∈ W := by norm_num [W]
    have hg0 : g ((1 / 2 : ℝ) : ℂ) = triMap a b d (1 / 2 : ℝ) := by simp [g]
    have hev := hφ.image_mem_nhds hW hg.continuousOn hgi hgm h12
    rw [hg0] at hev
    obtain ⟨ψ', hψ', hψm⟩ := hψ.exists_moved hc (hmidmem r) (hφ.apply_eq _ (.inl (hmidmem d)))
    set y : ℝ → V := fun t => AffineMap.lineMap (triMap a b d (1 / 2 : ℝ)) r t
    have hy : MapsTo y (Icc 0 1) (convexHull ℝ ({a, b, r} : Set V)) := fun t ht =>
      (convex_convexHull ℝ _).lineMap_mem (hmidmem r) (subset_convexHull ℝ _ (by simp)) ht
    have hyc : ContinuousWithinAt (ψ' ∘ y) (Icc 0 1) 0 :=
      (hψ'.continuousOn.comp AffineMap.lineMap_continuous.continuousOn hy) 0
        (left_mem_Icc.2 zero_le_one)
    have hnhds := hyc.preimage_mem_nhdsWithin (t := φ '' (g '' W))
      (by simp only [Function.comp_apply, y, AffineMap.lineMap_apply_zero, hψm]; exact hev)
    have hIoc : Ioc (0 : ℝ) 1 ∈ nhdsWithin 0 (Ioi 0) := Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨t, ⟨ht0, ht1⟩, htU⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIoc
      (nhdsWithin_le_of_mem (Filter.mem_of_superset hIoc Ioc_subset_Icc_self) hnhds))
    obtain ⟨_, ⟨z, hz, rfl⟩, e⟩ := htU
    have he : g z = y t := by
      rw [← hφ.apply_eq _ (hgm hz), e]
      exact hψ'.apply_eq _ (hy ⟨ht0.le, ht1⟩)
    obtain ⟨ℓ, hℓ⟩ := exists_weight (hF.simplex _ hr).2.2.1 {r}
    simp only [Finset.mem_singleton] at hℓ
    have hy' : ℓ (y t) ≠ 0 := by
      simp only [y, triMap_ofReal, AffineMap.apply_lineMap, hℓ a (by simp), hℓ b (by simp),
        hℓ r (by simp), if_pos, if_neg har, if_neg hbr]
      simp [AffineMap.lineMap_apply_module, ht0.ne']
    rcases hgm hz with h | h
    · have := hF.mem_of_weight_ne_zero hr hts hℓ (coe_triple a b _ ▸ hy ⟨ht0.le, ht1⟩)
        (coe_triple a b _ ▸ he ▸ h) hy'
      simp [har.symm, hbr.symm, hrd] at this
    · have := hF.mem_of_weight_ne_zero hr hq hℓ (coe_triple a b _ ▸ hy ⟨ht0.le, ht1⟩)
        (coe_triple a b _ ▸ he ▸ h) hy'
      simp [har.symm, hbr.symm, hqr.symm] at this
  · by_contra hlt
    have huniq : ∀ t' ∈ hF.triangles, ({a, b} : Finset V) ⊆ t' → t' = {a, b, d} := by
      intro t' ht' hsub
      by_contra hne
      exact hlt (Finset.one_lt_card.2 ⟨t', Finset.mem_filter.2 ⟨ht', hsub⟩, {a, b, d},
        Finset.mem_filter.2 ⟨ht, by simp [Finset.insert_subset_iff]⟩, hne⟩)
    obtain ⟨z, hz⟩ := hc.surjective ⟨_, hF.hull_subset hedge (hF.centre_mem_hull hedge)⟩
    obtain ⟨δ, hδ, hδ', hdisc⟩ := exists_disc (F := F) c z
    have hin : ∀ w ∈ ball z δ, (c w : V) ∈ convexHull ℝ ({a, b, d} : Set V) := fun w hw => by
      obtain ⟨s', hs', hws⟩ := hF.exists_mem (c w)
      have hbar := hdisc w hw s' hs' hws
      rw [hz] at hbar
      obtain ⟨t', ht', hst'⟩ := hF.exists_triangle hs'
      rw [← coe_triple, ← huniq t' ht' ((hF.subset_of_centre_mem_hull hedge hs' hbar).trans hst')]
      exact convexHull_mono (by exact_mod_cast hst') hws
    have hopen : IsOpen ((fun w => μ (c w)) '' ball z δ) := by
      refine Brouwer.isOpen_image_of_injOn isOpen_ball ((μ.continuous_of_finiteDimensional.comp
        (continuous_subtype_val.comp c.continuous))).continuousOn fun w hw w' hw' e => ?_
      refine hc.injOn_ball z (ball_subset_ball hδ' hw) (ball_subset_ball hδ' hw') ?_
      obtain ⟨p, -, hp⟩ := (image_triMap a b d).symm.subset (hin w hw)
      obtain ⟨p', -, hp'⟩ := (image_triMap a b d).symm.subset (hin w' hw')
      show (c w : V) = c w'
      rw [← hp, ← hp']
      simp only [← hp, ← hp', hμ] at e
      rw [e]
    obtain ⟨ε, hε, hball⟩ := isOpen_iff.1 hopen _ ⟨z, mem_ball_self hδ, rfl⟩
    have hcentre : μ (c z) = ((1 / 2 : ℝ) : ℂ) := by rw [hz]; simp only [hmid, hμ]
    obtain ⟨w, hw, e⟩ := hball (show μ (c z) - (ε / 2 : ℝ) * I ∈ _ by simp [abs_of_pos hε, hε])
    obtain ⟨p, hp, hpw⟩ := (image_triMap a b d).symm.subset (hin w hw)
    simp only [← hpw, hμ, hcentre] at e
    have := hp.2.1
    rw [e] at this
    simp at this
    linarith

omit [FiniteDimensional ℝ V] in
/-- Triangles sharing two vertices at `v` are next to each other. -/
theorem adj_of_pair {s u : Finset V} (hs : s ∈ hF.triangles) (hu : u ∈ hF.triangles) {v w : V}
    (hvw : v ≠ w) (hvs : v ∈ s) (hws : w ∈ s) (hvu : v ∈ u) (hwu : w ∈ u) :
    Adj hF.triangles (v ∈ ·) s u := by
  refine ⟨hs, hu, {v, w}, ?_, by simp, by simp [Finset.insert_subset_iff, hvs, hws],
    by simp [Finset.insert_subset_iff, hvu, hwu]⟩
  simp only [edges, Finset.mem_biUnion, Finset.mem_powersetCard]
  exact ⟨s, hs, by simp [Finset.insert_subset_iff, hvs, hws], Finset.card_pair hvw⟩

open Relation in
/-- **The triangles at a vertex are joined round it.** -/
theorem star_connected {v : V} {s : Finset V} (hs : s ∈ hF.triangles) (hvs : v ∈ s) {t : Finset V}
    (ht : t ∈ hF.triangles) (hvt : v ∈ t) : ReflTransGen (Adj hF.triangles (v ∈ ·)) s t := by
  classical
  by_contra hcon
  have hvF : ({v} : Finset V) ∈ F :=
    (hF.simplex s (hF.mem_triangles.1 hs).1).2.2.2 _ (by simpa using hvs) (by simp)
  obtain ⟨c, hc⟩ := hF.exists_cover
  obtain ⟨z, hz⟩ := hc.surjective ⟨v, hF.hull_subset hvF (by simp)⟩
  obtain ⟨δ, hδ, hδ', hdisc⟩ := exists_disc (F := F) c z
  set Z : Finset V → Prop := fun u => ReflTransGen (Adj hF.triangles (v ∈ ·)) s u
  set P := hF.triangles.filter fun u => v ∈ u ∧ Z u
  set Q := hF.triangles.filter fun u => v ∈ u ∧ ¬ Z u
  set U := fun R : Finset (Finset V) => ⋃ u ∈ R, convexHull ℝ (u : Set V)
  have hcl : ∀ R, IsClosed (U R) := fun R => (R.finite_toSet).isClosed_biUnion
    fun u _ => u.finite_toSet.isClosed_convexHull ℝ
  have hPQ : U P ∩ U Q ⊆ {v} := by
    rintro x ⟨hxP, hxQ⟩
    simp only [U, P, Q, mem_iUnion, Finset.mem_filter] at hxP hxQ
    obtain ⟨p, ⟨hp, hvp, hZp⟩, hxp⟩ := hxP
    obtain ⟨q, ⟨hq, hvq, hZq⟩, hxq⟩ := hxQ
    have hx := hF.meet p (hF.mem_triangles.1 hp).1 q (hF.mem_triangles.1 hq).1 ⟨hxp, hxq⟩
    have hsub : (p : Set V) ∩ q ⊆ {v} := fun w ⟨h1, h2⟩ => by
      by_contra hwv
      exact hZq (hZp.tail (hF.adj_of_pair hp hq (fun h => hwv h.symm) hvp h1 hvq h2))
    simpa using convexHull_mono hsub hx
  have hnear : ∀ w ∈ ball z δ, (c w : V) ∈ U P ∪ U Q := fun w hw => by
    obtain ⟨s', hs', hws⟩ := hF.exists_mem (c w)
    have hv := hdisc w hw s' hs' hws
    rw [hz] at hv
    obtain ⟨u, hu, hsu⟩ := hF.exists_triangle hs'
    have hvu : v ∈ u := by
      have := hF.subset_of_centre_mem_hull hvF (hF.mem_triangles.1 hu).1
        (by simpa [vertexCentre] using convexHull_mono (by exact_mod_cast hsu) hv)
      simpa using this
    by_cases hZ : Z u
    · exact .inl (mem_biUnion (Finset.mem_filter.2 ⟨hu, hvu, hZ⟩)
        (convexHull_mono (by exact_mod_cast hsu) hws))
    · exact .inr (mem_biUnion (Finset.mem_filter.2 ⟨hu, hvu, hZ⟩)
        (convexHull_mono (by exact_mod_cast hsu) hws))
  have hpre : IsPreconnected (ball z δ \ {z}) := by
    have : ball z δ \ {z} =
        (fun p : ℝ × ℝ => z + p.1 * Complex.exp (p.2 * I)) '' (Ioo 0 δ ×ˢ univ) := by
      ext w
      simp only [Set.mem_sdiff, mem_ball, dist_eq_norm, mem_singleton_iff, mem_image, mem_prod,
        mem_univ, and_true]
      constructor
      · rintro ⟨h1, h2⟩
        refine ⟨(‖w - z‖, (w - z).arg), ⟨norm_pos_iff.2 (sub_ne_zero.2 h2), h1⟩, ?_⟩
        simp [Complex.norm_mul_exp_arg_mul_I]
      · rintro ⟨⟨r, θ⟩, ⟨hr0, hrδ⟩, rfl⟩
        simp [Complex.norm_exp_ofReal_mul_I, abs_of_pos hr0, hrδ, hr0.ne']
    rw [this]
    exact (isPreconnected_Ioo.prod isPreconnected_univ).image _ (by fun_prop)
  have hne : ∀ w ∈ ball z δ \ {z}, (c w : V) ≠ v := fun w hw h => hw.2 <|
    hc.injOn_ball z (ball_subset_ball hδ' hw.1) (mem_ball_self one_half_pos)
      (h.trans (show v = (c z : V) by rw [hz]))
  have hside : (fun w => (c w : V)) '' (ball z δ \ {z}) ⊆ U P ∨
      (fun w => (c w : V)) '' (ball z δ \ {z}) ⊆ U Q := by
    refine isPreconnected_iff_subset_of_disjoint_closed.1 (hpre.image _
      (continuous_subtype_val.comp c.continuous).continuousOn) _ _ (hcl P) (hcl Q) ?_ ?_
    · rintro _ ⟨w, hw, rfl⟩
      exact hnear w hw.1
    · refine eq_empty_iff_forall_notMem.2 fun x hx => ?_
      obtain ⟨⟨w, hw, rfl⟩, hPQ'⟩ := hx
      exact hne w hw (hPQ hPQ')
  have bad : ∀ R R' u, u ∈ R' → u ∈ hF.triangles → v ∈ u → U R ∩ U R' ⊆ {v} →
      (fun w => (c w : V)) '' (ball z δ \ {z}) ⊆ U R → False := by
    intro R R' u hu huT hvu hRR hsub
    obtain ⟨O, hO, hO'⟩ := isOpen_induced_iff.1 (hc.isOpenMap _
      (Metric.isOpen_ball (x := z) (ε := δ)))
    have hvO : v ∈ O := by
      have : (⟨v, hF.hull_subset hvF (by simp)⟩ : X) ∈ Subtype.val ⁻¹' O :=
        hO'.symm.subset ⟨z, mem_ball_self hδ, hz⟩
      exact this
    have hbar := hF.centre_mem_hull (hF.mem_triangles.1 huT).1
    have hnev : vertexCentre u ≠ v := fun h => by
      have := hF.subset_of_centre_mem_hull (hF.mem_triangles.1 huT).1 hvF (h ▸ by simp)
      have := Finset.card_le_card this
      simp [(hF.mem_triangles.1 huT).2] at this
    have hcont : ContinuousAt (fun t : ℝ => AffineMap.lineMap v (vertexCentre u) t) 0 :=
      AffineMap.lineMap_continuous.continuousAt
    have hIoc : Ioc (0 : ℝ) 1 ∈ nhdsWithin 0 (Ioi 0) := Ioc_mem_nhdsGT zero_lt_one
    obtain ⟨t, ⟨ht0, ht1⟩, htO⟩ := Filter.nonempty_of_mem (Filter.inter_mem hIoc
      (nhdsWithin_le_nhds (hcont.preimage_mem_nhds (hO.mem_nhds (by simpa using hvO)))))
    set y := AffineMap.lineMap v (vertexCentre u) t
    have hyu : y ∈ convexHull ℝ (u : Set V) := (convex_convexHull ℝ _).lineMap_mem
      (subset_convexHull ℝ _ hvu) hbar ⟨ht0.le, ht1⟩
    have hyv : y ≠ v := by simp [y, AffineMap.lineMap_eq_left_iff, hnev.symm, ht0.ne']
    obtain ⟨w, hw, hwy⟩ := hO'.subset (show (⟨y, hF.hull_subset (hF.mem_triangles.1 huT).1 hyu⟩ : X)
      ∈ Subtype.val ⁻¹' O from htO)
    refine hyv (hRR ⟨hsub ⟨w, ⟨hw, fun h => ?_⟩, congrArg Subtype.val hwy⟩, mem_biUnion hu hyu⟩)
    rw [mem_singleton_iff.1 h, hz] at hwy
    exact hyv (congrArg Subtype.val hwy).symm
  rcases hside with h | h
  · exact bad P Q t (Finset.mem_filter.2 ⟨ht, hvt, hcon⟩) ht hvt hPQ h
  · exact bad Q P s (Finset.mem_filter.2 ⟨hs, hvs, .refl⟩) hs hvs (inter_comm _ _ ▸ hPQ) h

/-- The triangles fill the space. -/
theorem iUnion_triangles : ⋃ t ∈ hF.triangles, convexHull ℝ (t : Set V) = X := by
  refine Subset.antisymm (iUnion₂_subset fun t ht => hF.hull_subset (hF.mem_triangles.1 ht).1) ?_
  intro x hx
  obtain ⟨s, hs, hxs⟩ := hF.exists_mem ⟨x, hx⟩
  obtain ⟨t, ht, hst⟩ := hF.exists_triangle hs
  exact mem_biUnion ht (convexHull_mono (by exact_mod_cast hst) hxs)

open Relation in
/-- **The triangles are connected.** -/
theorem isConnected : Port.TriangleSurface.IsConnected hF.triangles := by
  classical
  obtain ⟨c, hc⟩ := hF.exists_cover
  have hne : hF.triangles.Nonempty := by
    obtain ⟨s, hs, -⟩ := hF.exists_mem (c 0)
    obtain ⟨t, ht, -⟩ := hF.exists_triangle hs
    exact ⟨t, ht⟩
  refine ⟨hne, fun s hs t ht => ?_⟩
  by_contra hcon
  set Z : Finset V → Prop := fun u => ReflTransGen (Adj hF.triangles fun _ => True) s u
  set U := fun R : Finset (Finset V) => ⋃ u ∈ R, convexHull ℝ (u : Set V)
  have hcl : ∀ R, IsClosed (U R) := fun R => (R.finite_toSet).isClosed_biUnion
    fun u _ => u.finite_toSet.isClosed_convexHull ℝ
  have hdis : U (hF.triangles.filter Z) ∩ U (hF.triangles.filter fun u => ¬ Z u) = ∅ := by
    refine eq_empty_iff_forall_notMem.2 fun x ⟨hxP, hxQ⟩ => ?_
    simp only [U, mem_iUnion, Finset.mem_filter] at hxP hxQ
    obtain ⟨p, ⟨hp, hZp⟩, hxp⟩ := hxP
    obtain ⟨q, ⟨hq, hZq⟩, hxq⟩ := hxQ
    have hx := hF.meet p (hF.mem_triangles.1 hp).1 q (hF.mem_triangles.1 hq).1 ⟨hxp, hxq⟩
    obtain ⟨w, hwp, hwq⟩ := convexHull_nonempty_iff.1 ⟨x, hx⟩
    exact hZq (hZp.trans (ReflTransGen.mono
      (fun _ _ ⟨a, b, e, he, _, h1, h2⟩ => ⟨a, b, e, he, trivial, h1, h2⟩)
      _ _ (hF.star_connected hp hwp hq hwq)))
  have hX : IsPreconnected X := by
    have : range (fun z => (c z : V)) = X := by
      rw [show (fun z => (c z : V)) = Subtype.val ∘ c from rfl, range_comp, hc.surjective.range_eq,
        image_univ, Subtype.range_coe]
    exact this ▸ isPreconnected_range (continuous_subtype_val.comp c.continuous)
  have hcov : X ⊆ U (hF.triangles.filter Z) ∪ U (hF.triangles.filter fun u => ¬ Z u) := by
    intro x hx
    rw [← hF.iUnion_triangles] at hx
    simp only [mem_iUnion] at hx
    obtain ⟨u, hu, hxu⟩ := hx
    exact (em (Z u)).imp (fun h => mem_biUnion (Finset.mem_filter.2 ⟨hu, h⟩) hxu)
      (fun h => mem_biUnion (Finset.mem_filter.2 ⟨hu, h⟩) hxu)
  have mem : ∀ {u}, u ∈ hF.triangles →
      vertexCentre u ∈ X ∧ vertexCentre u ∈ convexHull ℝ (u : Set V) := fun hu => ⟨hF.hull_subset (hF.mem_triangles.1 hu).1
      (hF.centre_mem_hull (hF.mem_triangles.1 hu).1), hF.centre_mem_hull (hF.mem_triangles.1 hu).1⟩
  rcases isPreconnected_iff_subset_of_disjoint_closed.1 hX _ _ (hcl _) (hcl _) hcov
    (by rw [hdis, inter_empty]) with h | h
  · exact eq_empty_iff_forall_notMem.1 hdis (vertexCentre t)
      ⟨h (mem ht).1, mem_biUnion (Finset.mem_filter.2 ⟨ht, hcon⟩) (mem ht).2⟩
  · exact eq_empty_iff_forall_notMem.1 hdis (vertexCentre s)
      ⟨mem_biUnion (Finset.mem_filter.2 ⟨hs, .refl⟩) (mem hs).2, h (mem hs).1⟩

end IsTorusComplex

end LowDimensionalTopology.Tower
