import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.SegmentChain
import Canon.Other.Proofs.Lemmas.Manifold.PL.Facets
import Canon.Other.Proofs.Lemmas.Manifold.PL.TriangleCoords
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Topology.Algebra.Module.Cardinality

/-!
# The edges at a vertex in a given direction

Near a vertex of embedded triangles only the faces that hold it are met, so a segment cut by them
has one edge at each vertex on it in each direction, and a segment all but finitely many of whose
points lie on some edges lies on them.

## Main results

* `Canon.PLDisc.IsEmbedded.eventually_mem_face`
* `Canon.PLDisc.IsCutSegment.exists_germ`
* `Canon.PLDisc.segment_subset_edgeSpace`
-/

noncomputable section

namespace Canon.PLDisc

open Finset TriangleSurface Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable [DecidableEq E] {D : Finset (Finset E)} {a b x u : E}

/-- Near a vertex every face that is met holds it. -/
theorem IsEmbedded.eventually_mem_face (hD : IsEmbedded D id) (hx : x ∈ vertices D) :
    ∀ᶠ m in 𝓝 x, ∀ s ∈ D, ∀ e ⊆ s, m ∈ convexHull ℝ (e : Set E) → x ∈ e := by
  have key : ∀ s ∈ D, ∀ e ∈ s.powerset,
      ∀ᶠ m in 𝓝 x, m ∈ convexHull ℝ (e : Set E) → x ∈ e := fun s hs e he => by
    by_cases hxe : x ∈ e
    · exact .of_forall fun _ _ => hxe
    · obtain ⟨t, ht, hxt⟩ := mem_vertices.1 hx
      filter_upwards [(e.finite_toSet.isClosed_convexHull ℝ).isOpen_compl.mem_nhds fun hm =>
        hxe (hD.mem_of_mem_convexHull hs (mem_powerset.1 he)
          ((mem_inter.1 (hD.mem_of_mem_convexHull ht inter_subset_left hxt
            (hD.convexHull_inter t ht s hs ⟨subset_convexHull ℝ _ ⟨_, hxt, rfl⟩,
              by simpa using convexHull_mono (coe_subset.2 (mem_powerset.1 he)) hm⟩))).2) (by
            simpa using hm))]
        with m hm hm' using absurd hm' hm
  filter_upwards [D.eventually_all.2 fun s hs => s.powerset.eventually_all.2 (key s hs)]
    with m hm s hs e he using hm s hs e (mem_powerset.2 he)

/-- An edge with inner points in a direction from one of its ends is the only one. -/
theorem IsEmbedded.eq_of_germ (hD : IsEmbedded D id) {f g : Finset E} (hf : f ∈ edges D)
    (hg : g ∈ edges D) (hfu : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • u ∈ openFace f)
    (hgu : ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • u ∈ convexHull ℝ (g : Set E)) : f = g := by
  obtain ⟨t, ⟨w, hw, hw₁, hwt⟩, ht⟩ := (hfu.and hgu).exists
  exact hD.edge_eq_of_mem_openFace hf hg hw hw₁ (hwt ▸ ht)

/-- **The edge in a direction.** A segment cut by the triangles has an edge at each vertex on it
that points to either end. -/
theorem IsCutSegment.exists_germ (h : IsCutSegment D a b) (hD : IsEmbedded D id)
    (hx : x ∈ vertices D) (hxs : x ∈ segment ℝ a b) (hxb : x ≠ b) :
    ∃ g ∈ subedges D a b, x ∈ g ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, x + t • (b - x) ∈ openFace g := by
  obtain ⟨t₀, ⟨ht0, ht1⟩, hnear⟩ :=
    (Filter.Eventually.and (Ioo_mem_nhdsGT (zero_lt_one' ℝ))
      (eventually_nhdsGT_add_smul (hD.eventually_mem_face hx) (b - x))).exists
  set y := x + t₀ • (b - x) with hy
  have hys : y ∈ segment ℝ a b := (convex_segment a b).add_smul_sub_mem hxs
    (right_mem_segment ℝ a b) ⟨ht0.le, ht1.le⟩
  obtain ⟨s, hs, hys'⟩ := Set.mem_iUnion₂.1 (h.subset_space hys)
  obtain ⟨g, hgs, -, hyg⟩ := exists_mem_openFace hys'
  have hxg : x ∈ g := hnear s hs g hgs (openFace_subset_convexHull _ hyg)
  obtain ⟨w, hw, hw₁, hwy⟩ := hyg
  have hgseg : (g : Set E) ⊆ segment ℝ a b := fun v hv => by
    refine h.carried s hs (fun v => if v ∈ g then w v else 0)
      ⟨fun v => ?_, fun v hv => if_neg fun h => hv (hgs h), ?_⟩ ?_ v
      (by simpa [mem_coe.1 hv] using hw v hv)
    · split_ifs with hv; exacts [(hw v hv).le, le_rfl]
    · simp [Finset.sum_ite_mem, Finset.inter_eq_right.2 hgs, hw₁]
    · have : ∑ v ∈ s, (if v ∈ g then w v else 0) • v = y := by
        simp [ite_smul, Finset.sum_ite_mem, Finset.inter_eq_right.2 hgs, hwy]
      rwa [this]
  have hgind : AffineIndependent ℝ ((↑) : g → E) :=
    AffineIndependent.mono (by simpa using hD.affineIndependent s hs) (coe_subset.2 hgs)
  have hle : g.card ≤ 2 := by
    classical
    refine (hgind.card_le_card_of_subset_affineSpan (s := g) (t := {a, b}) fun v hv => ?_).trans
      card_le_two
    rw [coe_pair]
    exact convexHull_subset_affineSpan _ (convexHull_pair (𝕜 := ℝ) a b ▸ hgseg hv)
  have hne1 : g.card ≠ 1 := fun h1 => by
    obtain ⟨v, rfl⟩ := card_eq_one.1 h1
    rw [sum_singleton] at hw₁ hwy
    rw [hw₁, one_smul, ← mem_singleton.1 hxg] at hwy
    have : t₀ • (b - x) = 0 := by simpa [hy] using hwy.symm
    exact hxb ((sub_eq_zero.1 ((smul_eq_zero.1 this).resolve_left ht0.ne')).symm)
  obtain ⟨q, hq⟩ := card_eq_one.1 (show (g.erase x).card = 1 by
    rw [card_erase_of_mem hxg]; have := card_pos.2 ⟨x, hxg⟩; omega)
  have hgq : g = {x, q} := by rw [← insert_erase hxg, hq]
  have hqm : q ∈ g.erase x := hq ▸ mem_singleton_self q
  have hxq : x ≠ q := (mem_erase.1 hqm).1.symm
  refine ⟨g, mem_subedges.2 ⟨mem_edges.2 ⟨by rw [hgq, card_pair hxq], s, hs, hgs⟩, hgseg⟩, hxg, ?_⟩
  subst hgq
  rw [sum_pair hxq] at hw₁ hwy
  have hwq := hw q (by simp)
  have hwx := hw x (by simp)
  have hu : t₀ • (b - x) = w q • (q - x) := by
    rw [← add_right_inj x, ← hy, ← hwy, show w x = 1 - w q by linarith]
    module
  filter_upwards [Ioo_mem_nhdsGT ht0] with t ht
  have : x + t • (b - x) = x + (t / t₀ * w q) • (q - x) := by
    rw [← smul_smul (t / t₀), ← hu, smul_smul, div_mul_cancel₀ _ ht0.ne']
  rw [this]
  refine add_smul_mem_openFace_pair hxq (mul_pos (div_pos ht.1 ht0) hwq) ?_
  calc t / t₀ * w q < 1 * w q := mul_lt_mul_of_pos_right ((div_lt_one ht0).2 ht.2) hwq
    _ ≤ 1 := by linarith

omit [DecidableEq E] in
/-- **Covering a segment.** A segment lies on some edges when all but finitely many of its inner
points do. -/
theorem segment_subset_edgeSpace {B : Finset (Finset E)} {X : Set E} (hab : a ≠ b)
    (hX : X.Finite) (h : openSegment ℝ a b \ X ⊆ ⋃ e ∈ B, convexHull ℝ (e : Set E)) :
    segment ℝ a b ⊆ ⋃ e ∈ B, convexHull ℝ (e : Set E) := by
  have hclosed : IsClosed (⋃ e ∈ B, convexHull ℝ (e : Set E)) :=
    B.finite_toSet.isClosed_biUnion fun d _ => d.finite_toSet.isClosed_convexHull ℝ
  have hinj := AffineMap.lineMap_injective ℝ hab
  set f : ℝ → E := ⇑(AffineMap.lineMap a b : ℝ →ᵃ[ℝ] E)
  have hfc : Continuous f := AffineMap.lineMap_continuous
  have hfin : (f ⁻¹' X).Finite := hX.preimage hinj.injOn
  rw [segment_eq_image_lineMap]
  rintro _ ⟨t, ht, rfl⟩
  have hsub : Set.Ioo (0 : ℝ) 1 \ f ⁻¹' X ⊆ f ⁻¹' ⋃ e ∈ B, convexHull ℝ (e : Set E) :=
    fun s hs => h ⟨by rw [openSegment_eq_image_lineMap]; exact ⟨s, hs.1, rfl⟩, hs.2⟩
  refine closure_minimal hsub (hclosed.preimage hfc) ?_
  have hd : Dense ((f ⁻¹' X)ᶜ) := hfin.countable.dense_compl ℝ
  have : Set.Icc (0 : ℝ) 1 ⊆ closure (Set.Ioo (0 : ℝ) 1 \ f ⁻¹' X) := by
    rw [← closure_Ioo zero_ne_one, Set.sdiff_eq]
    exact closure_minimal (hd.open_subset_closure_inter isOpen_Ioo) isClosed_closure
  exact this ht

end Canon.PLDisc
