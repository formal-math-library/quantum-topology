import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.LinkNear
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.StripPieces
import Canon.Other.Proofs.Lemmas.Knot.Flyping.Extraction.Trace
import Canon.Other.Proofs.Lemmas.Manifold.PLDisc.ChainPoint
import Mathlib.Data.Finset.Sort

/-!
# The trace of a surface with known germs along the link

A surface whose boundary is the link has as rim along each edge its boundary vertices in their
order. If at given places on the edges, ends and letters in turn, it meets the cells in a ray into
the white, respectively black, face, if elsewhere on the link it meets them in the link only, and
if it starts above at the over ends, it has a trace.

## Main results

* `Canon.Flyping.FrameCells.exists_rimPlaces`: the boundary vertices in their order.
* `Canon.Flyping.FrameCells.nonempty_trace`: the trace from the germs.
-/

noncomputable section

namespace Canon.Flyping

open Finset TriangleSurface PLDisc Filter Topology

/-- The numbers of a finite set from its least to its greatest, with no gap. -/
theorem exists_strictMono_places {A : Finset ℝ} {a b : ℝ} (ha : a ∈ A) (hb : b ∈ A) (hab : a < b)
    (hA : ∀ t ∈ A, t ∈ Set.Icc a b) :
    ∃ (n : ℕ) (ρ : ℕ → ℝ), 0 < n ∧ ρ 0 = a ∧ ρ n = b ∧ StrictMonoOn ρ (Set.Iic n) ∧
      (∀ i ≤ n, ρ i ∈ A) ∧ (∀ t ∈ A, ∃ i ≤ n, ρ i = t) ∧
      ∀ t ∈ Set.Icc a b, ∃ i < n, ρ i ≤ t ∧ t ≤ ρ (i + 1) := by
  obtain ⟨n, hn⟩ : ∃ n, A.card = n + 1 := Nat.exists_eq_succ_of_ne_zero (card_ne_zero_of_mem ha)
  set f := A.orderEmbOfFin hn
  let ρ : ℕ → ℝ := fun i => f ⟨min i n, by omega⟩
  have hmem : ∀ i, ρ i ∈ A := fun i => orderEmbOfFin_mem A hn _
  have hsurj : ∀ t ∈ A, ∃ i ≤ n, ρ i = t := fun t ht => by
    obtain ⟨j, hj⟩ : t ∈ Set.range f := by rwa [range_orderEmbOfFin, mem_coe]
    exact ⟨j, Nat.lt_succ_iff.1 j.2, (congrArg f (Fin.ext (min_eq_left
      (Nat.lt_succ_iff.1 j.2)))).trans hj⟩
  have hmono : StrictMonoOn ρ (Set.Iic n) := fun i hi j hj hij => f.strictMono
    (show (⟨min i n, _⟩ : Fin (n + 1)) < ⟨min j n, _⟩ by
      simp only [Fin.mk_lt_mk, min_eq_left (Set.mem_Iic.1 hi), min_eq_left (Set.mem_Iic.1 hj), hij])
  have h0 : ρ 0 = a := by
    obtain ⟨i, hi, hia⟩ := hsurj a ha
    refine le_antisymm ?_ (hA _ (hmem 0)).1
    rw [← hia]
    exact hmono.monotoneOn (Set.mem_Iic.2 (Nat.zero_le n)) hi (Nat.zero_le i)
  have hlast : ρ n = b := by
    obtain ⟨i, hi, hib⟩ := hsurj b hb
    refine le_antisymm (hA _ (hmem n)).2 ?_
    rw [← hib]
    exact hmono.monotoneOn hi (Set.mem_Iic.2 le_rfl) hi
  have hpos : 0 < n := Nat.pos_of_ne_zero fun h => by
    rw [h] at hlast
    exact hab.ne (h0.symm.trans hlast)
  refine ⟨n, ρ, hpos, h0, hlast, hmono, fun i _ => hmem i, hsurj, fun t ht => ?_⟩
  have hex : ∃ i, i < n ∧ t ≤ ρ (i + 1) := ⟨n - 1, by omega, by
    rw [Nat.sub_add_cancel hpos, hlast]; exact ht.2⟩
  obtain ⟨hlt, hle⟩ := Nat.find_spec hex
  refine ⟨Nat.find hex, hlt, ?_, hle⟩
  by_contra hgt
  rcases Nat.eq_zero_or_pos (Nat.find hex) with hz | hp
  · rw [hz, h0] at hgt
    exact hgt ht.1
  · refine Nat.find_min hex (Nat.sub_lt hp one_pos) ⟨by omega, ?_⟩
    rw [show Nat.find hex - 1 + 1 = Nat.find hex by omega]
    exact (not_le.1 hgt).le

/-- The open face of two points is their open segment. -/
theorem openFace_pair_eq {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [DecidableEq E]
    {u v : E} (h : u ≠ v) : openFace ({u, v} : Finset E) = openSegment ℝ u v := by
  ext x
  constructor
  · rintro ⟨w, hw, hw₁, rfl⟩
    rw [sum_pair h] at hw₁
    exact ⟨w u, w v, hw u (by simp), hw v (by simp), hw₁, (sum_pair (f := fun y => w y • y) h).symm⟩
  · rintro ⟨r, r', hr, hr', hrr, rfl⟩
    convert add_smul_mem_openFace_pair h hr' (by linarith) using 1
    rw [show r = 1 - r' by linarith]
    module

namespace FrameCells

variable {C : Type*} {F : Frame C} {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [DecidableEq E] (S : FrameCells F E) {T : Finset (Finset E)}

/-- **The boundary vertices in their order.** On a surface with boundary the link of a reduced
frame which has the ends of the edges of the link as boundary vertices, the boundary edges join
neighbouring places of boundary vertices along the edges of the link. -/
theorem exists_rimPlaces (hred : F.IsReduced) (hT : IsEmbedded T id)
    (hbd : (⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) = S.linkSet)
    (hvert : ∀ k, S.link k 0 ∈ vertices (boundary T) ∧
      S.link k (S.linkLength k) ∈ vertices (boundary T)) :
    ∃ (n : C × Bool → ℕ) (ρ : C × Bool → ℕ → ℝ),
      (∀ k, ρ k 0 = 0 ∧ ρ k (n k) = S.linkLength k ∧ StrictMonoOn (ρ k) (Set.Iic (n k)) ∧
        (∀ i ≤ n k, ρ k i ∈ Set.Icc (0 : ℝ) (S.linkLength k)) ∧
        (∀ t ∈ Set.Icc (0 : ℝ) (S.linkLength k),
          chainPoint (S.link k) (S.linkLength k) t ∈ vertices (boundary T) →
          ∃ i ≤ n k, ρ k i = t) ∧
        Set.InjOn (chainPoint (S.link k) (S.linkLength k)) (Set.Icc 0 (S.linkLength k : ℝ)) ∧
        (⋃ e ∈ chainEdges (fun i => chainPoint (S.link k) (S.linkLength k) (ρ k i)) (n k),
            convexHull ℝ (e : Set E)) =
          ⋃ e ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (e : Set E)) ∧
      ∀ e, e ∈ boundary T ↔
        ∃ k, e ∈ chainEdges (fun i => chainPoint (S.link k) (S.linkLength k) (ρ k i)) (n k) := by
  classical
  let cp : C × Bool → ℝ → E := fun k => chainPoint (S.link k) (S.linkLength k)
  have hinj : ∀ k, Set.InjOn (cp k) (Set.Icc 0 (S.linkLength k : ℝ)) := S.chainPoint_link_injOn
  have hchain : ∀ k, cp k '' Set.Icc (0 : ℝ) (S.linkLength k) =
      ⋃ f ∈ chainEdges (S.link k) (S.linkLength k), convexHull ℝ (f : Set E) := fun k => by
    simp only [chainEdges, Finset.set_biUnion_finset_image, coe_pair, convexHull_pair]
    exact chainPoint_image (S.linkLength_pos k)
  have hsep : ∀ {k k' t t'}, t ∈ Set.Ioo (0 : ℝ) (S.linkLength k) →
      t' ∈ Set.Icc (0 : ℝ) (S.linkLength k') → cp k t = cp k' t' → k' = k ∧ t' = t :=
    fun ht ht' h => S.link_apart hred ht ht' h
  have hbdT : ∀ {e}, e ∈ boundary T → e ∈ edges T := fun he => (mem_boundary.1 he).1
  have hVT : ∀ {v}, v ∈ vertices (boundary T) → v ∈ vertices T :=
    fun hv => vertices_boundary_subset hv
  -- an edge of the boundary lies inside one chain
  have hin : ∀ e ∈ boundary T, ∃ k, openFace e ⊆ cp k '' Set.Icc (0 : ℝ) (S.linkLength k) := by
    intro e he
    have hee := hbdT he
    obtain ⟨m, hm⟩ := openFace_nonempty (s := e)
      (card_pos.1 (by rw [(mem_edges.1 hee).1]; norm_num))
    have heL : openFace e ⊆ S.linkSet := fun y hy => hbd.subset
      (Set.mem_biUnion he (openFace_subset_convexHull e hy))
    have hinner : ∀ {k t}, t ∈ Set.Icc (0 : ℝ) (S.linkLength k) → cp k t ∈ openFace e →
        t ∈ Set.Ioo (0 : ℝ) (S.linkLength k) := by
      intro k t ht hy
      refine ⟨ht.1.lt_of_ne fun h => ?_, ht.2.lt_of_ne fun h => ?_⟩
      · exact notMem_openFace_of_mem_vertices hT hee (hVT (hvert k).1)
          (by simpa [cp, ← h, chainPoint_zero] using hy)
      · exact notMem_openFace_of_mem_vertices hT hee (hVT (hvert k).2)
          (by simpa [cp, h, chainPoint_natCast le_rfl] using hy)
    obtain ⟨k, hk⟩ := Set.mem_iUnion.1 (heL hm)
    refine ⟨k, fun y hy => by_contra fun hys => ?_⟩
    set G : Finset (Finset E) := (edges S.triangles).filter fun g =>
      ∃ l, l ≠ k ∧ g ∈ chainEdges (S.link l) (S.linkLength l)
    have hone : ∀ v ∈ openFace e, v ∈ cp k '' Set.Icc (0 : ℝ) (S.linkLength k) →
        v ∉ ⋃ g ∈ G, convexHull ℝ (g : Set E) := fun v hv hvk hvG => by
      obtain ⟨g, hg, hvg⟩ := Set.mem_iUnion₂.1 hvG
      obtain ⟨-, l, hlk, hgl⟩ := mem_filter.1 hg
      obtain ⟨t, ht, rfl⟩ := hvk
      obtain ⟨t', ht', h⟩ := (hchain l).symm.subset (Set.mem_biUnion hgl hvg)
      exact hlk (hsep (hinner ht hv) ht' h.symm).1
    have hG : IsClosed (⋃ g ∈ G, convexHull ℝ (g : Set E)) :=
      G.finite_toSet.isClosed_biUnion fun g _ => g.finite_toSet.isClosed_convexHull ℝ
    have hC : IsClosed (cp k '' Set.Icc (0 : ℝ) (S.linkLength k)) :=
      (isCompact_Icc.image (continuous_chainPoint _ _)).isClosed
    obtain ⟨v, hv, hvG, hvs⟩ := (convex_openFace e).isPreconnected _ _ hG.isOpen_compl
      hC.isOpen_compl
      (fun v hv => (em (v ∈ cp k '' Set.Icc (0 : ℝ) (S.linkLength k))).imp (hone v hv) id)
      ⟨m, hm, hone m hm ((hchain k).symm.subset hk)⟩ ⟨y, hy, hys⟩
    obtain ⟨l, hl⟩ := Set.mem_iUnion.1 (heL hv)
    obtain ⟨g, hg, hvg⟩ := Set.mem_iUnion₂.1 hl
    exact hvG (Set.mem_biUnion (mem_filter.2 ⟨S.link_mem_edges hg, l,
      fun h => hvs (h ▸ (hchain l).symm.subset hl), hg⟩) hvg)
  -- the sorted places
  have hplaces : ∀ k, ∃ (n : ℕ) (ρ : ℕ → ℝ), 0 < n ∧ ρ 0 = 0 ∧ ρ n = S.linkLength k ∧
      StrictMonoOn ρ (Set.Iic n) ∧
      (∀ i ≤ n, ρ i ∈ Set.Icc (0 : ℝ) (S.linkLength k) ∧ cp k (ρ i) ∈ vertices (boundary T)) ∧
      (∀ t ∈ Set.Icc (0 : ℝ) (S.linkLength k), cp k t ∈ vertices (boundary T) →
        ∃ i ≤ n, ρ i = t) ∧
      ∀ t ∈ Set.Icc (0 : ℝ) (S.linkLength k), ∃ i < n, ρ i ≤ t ∧ t ≤ ρ (i + 1) := by
    intro k
    have hfin : {t | t ∈ Set.Icc (0 : ℝ) (S.linkLength k) ∧
        cp k t ∈ vertices (boundary T)}.Finite :=
      Set.Finite.of_finite_image ((vertices (boundary T)).finite_toSet.subset
        (Set.image_subset_iff.2 fun t ht => ht.2)) ((hinj k).mono fun t ht => ht.1)
    obtain ⟨n, ρ, hn, h0, hlast, hmono, hmem, hsurj, hbetween⟩ := exists_strictMono_places
      (A := hfin.toFinset) (a := 0) (b := S.linkLength k)
      (hfin.mem_toFinset.2 ⟨⟨le_rfl, Nat.cast_nonneg _⟩,
        by simpa [cp, chainPoint_zero] using (hvert k).1⟩)
      (hfin.mem_toFinset.2 ⟨⟨Nat.cast_nonneg _, le_rfl⟩,
        by simpa [cp, chainPoint_natCast le_rfl] using (hvert k).2⟩)
      (Nat.cast_pos.2 (S.linkLength_pos k)) fun t ht => (hfin.mem_toFinset.1 ht).1
    exact ⟨n, ρ, hn, h0, hlast, hmono, fun i hi => hfin.mem_toFinset.1 (hmem i hi),
      fun t ht htv => hsurj t (hfin.mem_toFinset.2 ⟨ht, htv⟩), hbetween⟩
  choose n ρ hn h0 hlast hmono hmem hsurj hbetween using hplaces
  have hlt : ∀ {k i j}, i ≤ n k → j ≤ n k → (ρ k i < ρ k j ↔ i < j) := fun hi hj =>
    (hmono _).lt_iff_lt (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj)
  -- an edge of the boundary joins neighbours and is the part of the chain between them
  have hfwd : ∀ e ∈ boundary T, ∃ k i, i < n k ∧ e = {cp k (ρ k i), cp k (ρ k (i + 1))} ∧
      segment ℝ (cp k (ρ k i)) (cp k (ρ k (i + 1))) =
        cp k '' Set.Icc (ρ k i) (ρ k (i + 1)) := by
    intro e he
    obtain ⟨k, hsub⟩ := hin e he
    obtain ⟨u, w, huw, rfl⟩ := card_eq_two.1 (mem_edges.1 (hbdT he)).1
    have hseg : segment ℝ u w ⊆ cp k '' Set.Icc (0 : ℝ) (S.linkLength k) := by
      rw [← closure_openSegment, ← openFace_pair_eq huw]
      exact closure_minimal hsub (isCompact_Icc.image (continuous_chainPoint _ _)).isClosed
    obtain ⟨a, ha, rfl⟩ := hseg (left_mem_segment ℝ _ _)
    obtain ⟨b, hb, rfl⟩ := hseg (right_mem_segment ℝ _ _)
    clear hsub
    wlog hab : a < b generalizing a b
    · obtain ⟨k', i, hi, h, h'⟩ := this b hb a ha huw.symm
        (pair_comm (cp k a) (cp k b) ▸ he) (segment_symm ℝ (cp k a) (cp k b) ▸ hseg)
        ((not_lt.1 hab).lt_of_ne fun e' => huw (by rw [e']))
      exact ⟨k', i, hi, (pair_comm _ _).trans h, h'⟩
    have heq := segment_eq_image_of_subset (continuous_chainPoint _ _).continuousOn (hinj k)
      ha hb hab hseg
    obtain ⟨i, hi, rfl⟩ := hsurj k a ha (mem_vertices.2 ⟨_, he, by simp⟩)
    obtain ⟨i', hi', rfl⟩ := hsurj k b hb (mem_vertices.2 ⟨_, he, by simp⟩)
    have hii : i < i' := (hlt hi hi').1 hab
    refine ⟨k, i, by omega, ?_⟩
    rcases (Nat.succ_le_iff.2 hii).eq_or_lt with rfl | hlt'
    · exact ⟨rfl, heq⟩
    exfalso
    have h1 := (hlt hi (show i + 1 ≤ n k by omega)).2 i.lt_succ_self
    have h2 := (hlt (show i + 1 ≤ n k by omega) hi').2 hlt'
    have hmid : cp k (ρ k (i + 1)) ∈ openSegment ℝ (cp k (ρ k i)) (cp k (ρ k i')) := by
      refine mem_openSegment_of_ne_left_right
        (fun e' => h1.ne (hinj k (hmem k i hi).1 (hmem k _ (by omega)).1 e'))
        (fun e' => h2.ne' (hinj k (hmem k i' hi').1 (hmem k _ (by omega)).1 e')) ?_
      exact heq.symm.subset ⟨_, ⟨h1.le, h2.le⟩, rfl⟩
    rw [← openFace_pair_eq huw] at hmid
    exact notMem_openFace_of_mem_vertices hT (hbdT he) (hVT (hmem k (i + 1) (by omega)).2) hmid
  -- neighbours span an edge of the boundary
  have hback : ∀ {k i}, i < n k → {cp k (ρ k i), cp k (ρ k (i + 1))} ∈ boundary T ∧
      segment ℝ (cp k (ρ k i)) (cp k (ρ k (i + 1))) =
        cp k '' Set.Icc (ρ k i) (ρ k (i + 1)) := by
    intro k i hi
    set c := (ρ k i + ρ k (i + 1)) / 2 with hc
    have h := (hlt hi.le hi).2 i.lt_succ_self
    have hci : ρ k i < c ∧ c < ρ k (i + 1) := ⟨by linarith, by linarith⟩
    have hcI : c ∈ Set.Ioo (0 : ℝ) (S.linkLength k) :=
      ⟨(hmem k i hi.le).1.1.trans_lt hci.1, hci.2.trans_le (hmem k (i + 1) hi).1.2⟩
    obtain ⟨e, he, hce⟩ := Set.mem_iUnion₂.1 (hbd.symm.subset (Set.mem_iUnion.2
      ⟨k, (hchain k).subset ⟨c, Set.Ioo_subset_Icc_self hcI, rfl⟩⟩))
    obtain ⟨k', i', hi', rfl, heq⟩ := hfwd e he
    rw [coe_pair, convexHull_pair, heq] at hce
    obtain ⟨c', hc', hcc⟩ := hce
    obtain ⟨rfl, rfl⟩ := hsep hcI
      ⟨(hmem k' i' hi'.le).1.1.trans hc'.1, hc'.2.trans (hmem k' (i' + 1) hi').1.2⟩ hcc.symm
    have := (hlt hi.le hi').1 (hci.1.trans_le hc'.2)
    have := (hlt hi'.le hi).1 (hc'.1.trans_lt hci.2)
    obtain rfl : i = i' := by omega
    exact ⟨he, heq⟩
  refine ⟨n, ρ, fun k => ⟨h0 k, hlast k, hmono k, fun i hi => (hmem k i hi).1, hsurj k, hinj k,
    ?_⟩, fun e => ⟨fun he => ?_, ?_⟩⟩
  · rw [← hchain k]
    simp only [chainEdges, Finset.set_biUnion_finset_image, coe_pair, convexHull_pair]
    ext x
    simp only [Set.mem_iUnion, mem_range, exists_prop]
    refine ⟨?_, ?_⟩
    · rintro ⟨i, hi, hx⟩
      obtain ⟨t, ht, rfl⟩ := (hback hi).2.subset hx
      exact ⟨t, ⟨(hmem k i hi.le).1.1.trans ht.1, ht.2.trans (hmem k (i + 1) hi).1.2⟩, rfl⟩
    · rintro ⟨t, ht, rfl⟩
      obtain ⟨i, hi, h⟩ := hbetween k t ht
      exact ⟨i, hi, (hback hi).2.symm.subset ⟨t, h, rfl⟩⟩
  · obtain ⟨k, i, hi, rfl, -⟩ := hfwd e he
    exact ⟨k, mem_image.2 ⟨i, mem_range.2 hi, rfl⟩⟩
  · rintro ⟨k, hk⟩
    obtain ⟨i, hi, rfl⟩ := mem_image.1 hk
    exact (hback (mem_range.1 hi)).1

/-- **The trace from the germs.** The places of endpoints and letters are measured along the
edges of the link, from their over ends. -/
theorem nonempty_trace (hred : F.IsReduced) (hT : IsEmbedded T id)
    (hbd : (⋃ e ∈ boundary T, convexHull ℝ (e : Set E)) = S.linkSet)
    (hvert : ∀ k, S.link k 0 ∈ vertices (boundary T) ∧
      S.link k (S.linkLength k) ∈ vertices (boundary T))
    (M : Marks F) (hband : ∀ c, M.band c = false) (endAt : M.Endpoint → ℝ)
    (letterAt : M.Letter → ℝ)
    (hlt : ∀ e (i : Fin (M.numEnds e)) (j : Fin (M.numLetters e)), (i : ℕ) ≤ j →
      endAt ⟨e, i⟩ < letterAt ⟨e, j⟩)
    (hlt' : ∀ e (i : Fin (M.numEnds e)) (j : Fin (M.numLetters e)), (j : ℕ) < i →
      letterAt ⟨e, j⟩ < endAt ⟨e, i⟩)
    (hend : ∀ p : M.Endpoint, endAt p ∈ Set.Ioo (0 : ℝ) (S.linkLength p.1) ∧
      chainPoint (S.link p.1) (S.linkLength p.1) (endAt p) ∈ vertices (boundary T) ∧
      MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
        (⋃ τ ∈ S.white (F.under p.1), convexHull ℝ (τ : Set E)) S.linkSet
        (chainPoint (S.link p.1) (S.linkLength p.1) (endAt p)))
    (hletter : ∀ l : M.Letter, letterAt l ∈ Set.Ioo (0 : ℝ) (S.linkLength l.1) ∧
      chainPoint (S.link l.1) (S.linkLength l.1) (letterAt l) ∈ vertices (boundary T) ∧
      MeetsInRay (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space
        (⋃ τ ∈ S.black l.1, convexHull ℝ (τ : Set E)) S.linkSet
        (chainPoint (S.link l.1) (S.linkLength l.1) (letterAt l)))
    (hplain : ∀ x ∈ S.linkSet,
      (∀ p : M.Endpoint, chainPoint (S.link p.1) (S.linkLength p.1) (endAt p) ≠ x) →
      (∀ l : M.Letter, chainPoint (S.link l.1) (S.linkLength l.1) (letterAt l) ≠ x) →
      MeetsOnlyIn (⋃ t ∈ T, convexHull ℝ (t : Set E)) S.space S.linkSet x)
    (hstart : ∀ k, ∀ᶠ y in 𝓝 (S.link k 0), y ∈ (⋃ t ∈ T, convexHull ℝ (t : Set E)) →
      y ∉ S.space → S.parity y = 0) :
    Nonempty (S.Trace T M) := by
  obtain ⟨n, ρ, hρ, hmem⟩ := S.exists_rimPlaces hred hT hbd hvert
  let rim : C × Bool → ℕ → E := fun k i => chainPoint (S.link k) (S.linkLength k) (ρ k i)
  have hplace : ∀ {k t}, t ∈ Set.Ioo (0 : ℝ) (S.linkLength k) →
      chainPoint (S.link k) (S.linkLength k) t ∈ vertices (boundary T) →
      ∃ i ∈ Set.Ioo 0 (n k), ρ k i = t := by
    intro k t ht htv
    obtain ⟨h0, hlast, hmono, -, hsurj, -⟩ := hρ k
    obtain ⟨i, hi, rfl⟩ := hsurj t (Set.Ioo_subset_Icc_self ht) htv
    refine ⟨i, ⟨Nat.pos_of_ne_zero fun e => ?_, hi.lt_of_ne fun e => ?_⟩, rfl⟩
    · exact ht.1.ne' (by rw [e, h0])
    · exact ht.2.ne (by rw [e, hlast])
  choose endPlace hendPlace hendEq using fun p => hplace (hend p).1 (hend p).2.1
  choose letterPlace hletterPlace hletterEq using fun l => hplace (hletter l).1 (hletter l).2.1
  have hx : ∀ p, rim p.1 (endPlace p) = chainPoint (S.link p.1) (S.linkLength p.1) (endAt p) :=
    fun p => by simp only [rim, hendEq]
  have hy : ∀ l, rim l.1 (letterPlace l) =
      chainPoint (S.link l.1) (S.linkLength l.1) (letterAt l) :=
    fun l => by simp only [rim, hletterEq]
  have hcmp : ∀ {k i j}, i ≤ n k → j ≤ n k → ρ k i < ρ k j → i < j := fun hi hj h =>
    ((hρ _).2.2.1.lt_iff_lt (Set.mem_Iic.2 hi) (Set.mem_Iic.2 hj)).1 h
  have hzero : ∀ k, rim k 0 = S.link k 0 := fun k => by
    simp only [rim, (hρ k).1, chainPoint_zero]
  refine ⟨{ rim := rim, rimLength := n, endPlace := endPlace, letterPlace := letterPlace,
            band_eq := hband, mem_boundary := hmem, rim_zero := hzero,
            rim_last := fun k => by simp only [rim, (hρ k).2.1, chainPoint_natCast le_rfl],
            rim_injOn := fun k i hi j hj h => (hρ k).2.2.1.injOn hi hj
              ((hρ k).2.2.2.2.2.1 ((hρ k).2.2.2.1 i hi) ((hρ k).2.2.2.1 j hj) h),
            rim_space := fun k => (hρ k).2.2.2.2.2.2,
            endPlace_mem := hendPlace, letterPlace_mem := hletterPlace,
            endPlace_lt := fun e i j hij => hcmp (hendPlace ⟨e, i⟩).2.le
              (hletterPlace ⟨e, j⟩).2.le ((hendEq ⟨e, i⟩).trans_lt
                ((hlt e i j hij).trans_eq (hletterEq ⟨e, j⟩).symm)),
            letterPlace_lt := fun e i j hij => hcmp (hletterPlace ⟨e, j⟩).2.le
              (hendPlace ⟨e, i⟩).2.le ((hletterEq ⟨e, j⟩).trans_lt
                ((hlt' e i j hij).trans_eq (hendEq ⟨e, i⟩).symm)),
            end_ray := fun p => ?_, letter_ray := fun l => ?_, plain := fun x hxl hp hl => ?_,
            parity_start := fun k => ?_ }⟩
  · rw [hx]
    obtain ⟨u, hu, hnear⟩ := (hend p).2.2
    exact ⟨u, hu.mono fun ε h => ⟨h.1, by simpa using h.2.1, by simpa using h.2.2⟩,
      hnear.mono fun y h t ht hyt => h (Set.mem_biUnion ht hyt)⟩
  · rw [hy]
    obtain ⟨u, hu, hnear⟩ := (hletter l).2.2
    exact ⟨u, hu.mono fun ε h => ⟨h.1, by simpa using h.2.1, by simpa using h.2.2⟩,
      hnear.mono fun y h t ht hyt => h (Set.mem_biUnion ht hyt)⟩
  · exact Filter.Eventually.mono (hplain x hxl (fun p e => hp p ((hx p).trans e))
      fun l e => hl l ((hy l).trans e)) fun y h t ht hyt => h (Set.mem_biUnion ht hyt)
  · rw [hzero]
    exact (hstart k).mono fun y h t ht hyt => h (Set.mem_biUnion ht hyt)

end FrameCells

end Canon.Flyping
