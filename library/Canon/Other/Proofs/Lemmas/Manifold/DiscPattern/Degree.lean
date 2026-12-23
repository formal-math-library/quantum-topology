import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Cut
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Topology.Algebra.Order.LiminfLimsup

/-!
# The curves of a cut disc on a face

On a face of a placed complex a cut disc in general position leaves a graph of edges. A vertex
has one edge there if it is on the rim of the face and two if it is inside: the edges correspond
to the rays from the vertex in which the disc runs on along the face, and these are the directions
in which the plane of the face crosses the triangles of the first disc at the vertex.

## Main definitions

* `Canon.DiscPattern.faceNbrs`: the neighbours of a vertex on a face.

## Main results

* `Canon.DiscPattern.IsCutDisc.card_faceNbrs_of_rim`: one on the rim.
* `Canon.DiscPattern.IsCutDisc.card_faceNbrs_of_interior`: two inside.
-/

noncomputable section

namespace Canon.DiscPattern

open Finset PLDisc TriangleSurface Filter Topology

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

open scoped Classical in
/-- The vertices of a face joined by an edge of the triangles to a given one. -/
def faceNbrs (x : V → E) (T' : Finset (Finset E)) (F : Finset V) (v : E) : Finset E :=
  {u ∈ vertices T' | ({v, u} : Finset E) ∈ edges T' ∧ u ∈ convexHull ℝ (x '' (F : Set V))}

omit [LinearOrder V] in
theorem mem_faceNbrs {F : Finset V} {u v : E} : u ∈ faceNbrs x T' F v ↔
    ({v, u} : Finset E) ∈ edges T' ∧ u ∈ convexHull ℝ (x '' (F : Set V)) := by
  classical
  simp only [faceNbrs, mem_filter, and_iff_right_iff_imp]
  exact fun h => edge_subset_vertices h.1 (by simp)

/-- Near a point of the disc in a direction, the disc runs on inside a face. -/
private def IsRay (x : V → E) (T : Finset (Finset E)) (F : Finset V) (v r : E) : Prop :=
  r ≠ 0 ∧ ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • r ∈ support T ∩ convexHull ℝ (x '' (F : Set V))

omit [DecidableEq E] in
/-- An affine function along a line. -/
theorem map_add_smul (ℓ : E →ᴬ[ℝ] ℝ) (v r : E) (ε : ℝ) :
    ℓ (v + ε • r) = ℓ v + ε * (ℓ (v + r) - ℓ v) := by
  have := (ℓ : E →ᵃ[ℝ] ℝ).apply_lineMap v (v + r) ε
  simp only [AffineMap.lineMap_apply_module', add_sub_cancel_left, smul_eq_mul] at this
  simpa [add_comm] using this

omit [DecidableEq E] in
private theorem eventually_pos {a b : ℝ} (ha : 0 ≤ a) (hb : a = 0 → 0 < b) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), 0 ≤ a + ε * b := by
  rcases ha.eq_or_lt with h | h
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    rw [← h, zero_add]
    exact (mul_pos hε (hb h.symm)).le
  · have : Tendsto (fun ε : ℝ => a + ε * b) (𝓝[>] 0) (𝓝 a) :=
      (Continuous.tendsto' (by fun_prop) 0 a (by simp)).mono_left nhdsWithin_le_nhds
    exact (this.eventually (eventually_gt_nhds h)).mono fun _ => le_of_lt

omit [DecidableEq E] in
/-- A segment in a convex set. -/
private theorem eventually_mem_of_segment {A : Set E} (hA : Convex ℝ A) {v r : E} {c : ℝ}
    (hc : 0 < c) (hv : v ∈ A) (hr : v + c • r ∈ A) : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • r ∈ A := by
  filter_upwards [Ioo_mem_nhdsGT hc] with ε hε
  have := hA.add_smul_mem hv hr (t := ε / c) ⟨(div_pos hε.1 hc).le, (div_le_one hc).2 hε.2.le⟩
  rwa [smul_smul, div_mul_cancel₀ _ hc.ne'] at this

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T') {s : Finset V} {a b : V} {v r p q w : E}
  {t : Finset E}
include h

omit [LinearOrder V] [DecidableEq E] h in
/-- A ray runs on in a triangle at the point. -/
private theorem exists_mem_of_isRay {S : Finset (Finset E)} (hS : support S = support T)
    {F : Finset V} (hr : IsRay x T F v r) :
    ∃ t ∈ S, v ∈ convexHull ℝ (t : Set E) ∧ ∃ ε > (0 : ℝ),
      v + ε • r ∈ convexHull ℝ (t : Set E) ∧ v + ε • r ∈ convexHull ℝ (x '' (F : Set V)) := by
  classical
  let A : Set E :=
    ⋃ t ∈ S.filter fun t : Finset E => v ∉ convexHull ℝ (t : Set E), convexHull ℝ (t : Set E)
  have hA : IsClosed A := isClosed_biUnion_finset fun t _ =>
    (t.finite_toSet.isCompact_convexHull (𝕜 := ℝ)).isClosed
  have hvA : v ∉ A := by simp [A]
  have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • r ∉ A :=
    ((Continuous.tendsto' (f := fun ε : ℝ => v + ε • r) (by fun_prop) 0 v (by simp)).mono_left
      nhdsWithin_le_nhds).eventually (hA.isOpen_compl.mem_nhds hvA)
  obtain ⟨ε, ⟨hεA, hεT, hεF⟩, hε⟩ := ((hev.and hr.2).and self_mem_nhdsWithin).exists
  obtain ⟨t, ht, hεt⟩ := mem_support.1 (hS.symm ▸ hεT)
  refine ⟨t, ht, ?_, ε, hε, hεt, hεF⟩
  by_contra hvt
  exact hεA (Set.mem_biUnion (mem_filter.2 ⟨ht, hvt⟩) hεt)

/-- A triangle that holds a vertex has it as a vertex. -/
theorem mem_of_mem_hull (hv : v ∈ vertices T') (ht : t ∈ T')
    (hvt : v ∈ convexHull ℝ (t : Set E)) : v ∈ t := by
  obtain ⟨t', ht', hvt'⟩ := mem_vertices.1 hv
  have := h.embedded.convexHull_inter t' ht' t ht
    ⟨by simpa using subset_convexHull ℝ _ (mem_coe.2 hvt'), by simpa using hvt⟩
  exact (mem_inter.1 (h.embedded.mem_of_mem_convexHull ht' inter_subset_left hvt' this)).2

private theorem isRay_of_nbr (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)))
    {u : E} (hu : u ∈ faceNbrs x T' (s.erase a) v) : IsRay x T (s.erase a) v (u - v) := by
  obtain ⟨he, huF⟩ := mem_faceNbrs.1 hu
  obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1 he
  refine ⟨sub_ne_zero.2 fun e => by simp [e] at h2, ?_⟩
  refine (eventually_mem_of_segment (A := convexHull ℝ (t : Set E) ∩
    convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)))
    ((convex_convexHull ℝ _).inter (convex_convexHull ℝ _)) one_pos
    ⟨subset_convexHull ℝ _ (het (by simp)), hvF⟩ ?_).mono fun ε hε =>
      ⟨h.support_eq ▸ mem_support.2 ⟨t, ht, hε.1⟩, hε.2⟩
  rw [one_smul, add_sub_cancel]
  exact ⟨subset_convexHull ℝ _ (het (by simp)), huF⟩

private theorem exists_nbr_of_isRay (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T')
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)))
    (hr : IsRay x T (s.erase a) v r) :
    ∃ u ∈ faceNbrs x T' (s.erase a) v, ∃ c > (0 : ℝ), u - v = c • r := by
  obtain ⟨t, ht, hvt', ε, hε, hqt, hqF⟩ := exists_mem_of_isRay h.support_eq hr
  have hvt := h.mem_of_mem_hull hv ht hvt'
  have hvi : v ∈ inside x (s.erase a) t := mem_inside.2 ⟨hvt, hvF⟩
  have hin := h.inter_subset_inside hs (erase_subset _ _) ht ⟨hqt, hqF⟩
  have hne : v + ε • r ≠ v := by simp [hε.ne', hr.1]
  obtain ⟨u, hu, huv⟩ : ∃ u ∈ inside x (s.erase a) t, u ≠ v := by
    by_contra! hall
    rw [eq_singleton_iff_unique_mem.2 ⟨hvi, hall⟩, coe_singleton, convexHull_singleton] at hin
    exact hne hin
  obtain ⟨hut, huF⟩ := mem_inside.1 hu
  have hpair : inside x (s.erase a) t = {v, u} := by
    refine (eq_of_subset_of_card_le (by simp [insert_subset_iff, hvi, hu]) ?_).symm
    rw [card_pair huv.symm]
    obtain ⟨w, hw, hwF⟩ := h.exists_notMem_face hs ha ht
    exact Nat.le_of_lt_succ ((card_lt_card ((Finset.ssubset_iff_of_subset fun z hz =>
      (mem_inside.1 hz).1).2 ⟨w, hw, fun hwi => hwF (mem_inside.1 hwi).2⟩)).trans_eq
        (h.embedded.card_eq t ht))
  rw [hpair, coe_pair, convexHull_pair] at hin
  obtain ⟨θ', θ, -, hθ, hsum, hθe⟩ := hin
  obtain rfl : θ' = 1 - θ := by linarith
  have he : θ • (u - v) = ε • r := by linear_combination (norm := module) hθe
  have hθ0 : 0 < θ := hθ.lt_of_ne fun e => by
    rw [← e, zero_smul] at he
    exact hne (by rw [← he, add_zero])
  refine ⟨u, mem_faceNbrs.2 ⟨mem_edges_of_subset ht (card_pair huv.symm)
    (by simp [insert_subset_iff, hvt, hut]), huF⟩, ε / θ, div_pos hε hθ0, ?_⟩
  rw [div_eq_inv_mul, mul_smul, ← he, inv_smul_smul₀ hθ0.ne']

private theorem eq_of_proportional {F : Finset V} {u u' : E} (hu : u ∈ faceNbrs x T' F v)
    (hu' : u' ∈ faceNbrs x T' F v) {c : ℝ} (hc : 0 < c) (e : u' - v = c • (u - v)) : u = u' := by
  by_contra hne
  wlog hc1 : c ≤ 1 generalizing c u u'
  · exact this hu' hu (inv_pos.2 hc) (by rw [e, inv_smul_smul₀ hc.ne']) (Ne.symm hne)
      (inv_le_one_of_one_le₀ (not_le.1 hc1).le)
  obtain ⟨h2, t, ht, het⟩ := TriangleSurface.mem_edges.1 (mem_faceNbrs.1 hu).1
  obtain ⟨h2', -⟩ := TriangleSurface.mem_edges.1 (mem_faceNbrs.1 hu').1
  have hseg : u' ∈ convexHull ℝ (({v, u} : Finset E) : Set E) := by
    rw [coe_pair, convexHull_pair]
    refine ⟨1 - c, c, sub_nonneg.2 hc1, hc.le, sub_add_cancel 1 c, ?_⟩
    linear_combination (norm := module) -e
  have hmem := h.mem_of_mem_hull (edge_subset_vertices (mem_faceNbrs.1 hu').1 (by simp)) ht
    (convexHull_mono (coe_subset.2 het) hseg)
  have := h.embedded.mem_of_mem_convexHull ht het hmem (by simpa using hseg)
  rcases mem_insert.1 this with rfl | h'
  · simp at h2'
  · exact hne (mem_singleton.1 h').symm

/-- A triangle that meets a face runs on along it in one line. -/
private theorem exists_line (hs : s ∈ K.tets) {p q w : E} (ht : ({p, q, w} : Finset E) ∈ T)
    (hne : hK.coord hs a p ≠ hK.coord hs a q) {A B C : ℝ} (hA : A + B + C = 1)
    (hv : A • p + B • q + C • w = v) (hv0 : hK.coord hs a v = 0) :
    ∃ gp gq : ℝ, gp + gq + 1 = 0 ∧ gp • p + gq • q + w ≠ 0 ∧
      (∀ ε : ℝ, hK.coord hs a (v + ε • (gp • p + gq • q + w)) = 0) ∧
      ∀ A' B' C' : ℝ, A' + B' + C' = 1 → hK.coord hs a (A' • p + B' • q + C' • w) = 0 →
        A' • p + B' • q + C' • w - v = (C' - C) • (gp • p + gq • q + w) := by
  set ℓ := hK.coord hs a
  have hlin : ∀ A' B' C' : ℝ, A' + B' + C' = 1 →
      ℓ (A' • p + B' • q + C' • w) = A' * ℓ p + B' * ℓ q + C' * ℓ w := fun A' B' C' e => by
    have := map_sum_smul ℓ univ ![p, q, w] (c := ![A', B', C'])
      (by simpa [Fin.sum_univ_three] using e)
    simpa [Fin.sum_univ_three] using this
  have hD : ℓ p - ℓ q ≠ 0 := sub_ne_zero.2 hne
  set gp := (ℓ q - ℓ w) / (ℓ p - ℓ q) with hgp
  set gq := (ℓ w - ℓ p) / (ℓ p - ℓ q) with hgq
  have hg : gp + gq + 1 = 0 := by rw [hgp, hgq]; field_simp; ring
  have hg0 : gp * ℓ p + gq * ℓ q + ℓ w = 0 := by rw [hgp, hgq]; field_simp; ring
  have h0 : A * ℓ p + B * ℓ q + C * ℓ w = 0 := by rw [← hlin A B C hA, hv]; exact hv0
  refine ⟨gp, gq, hg, ?_, fun ε => ?_, fun A' B' C' hA' h0' => ?_⟩
  · intro h0
    have h3 := h.parent_embedded.card_eq _ ht
    have hpq : p ≠ q := fun e => hne (by rw [e])
    have hpw : p ≠ w := fun e => by simp [← e, pair_comm q p, hpq] at h3
    have hqw : q ≠ w := fun e => by simp [← e, hpq] at h3
    let c : E → ℝ := fun z => if z = w then 1 else if z = q then gq else gp
    have := affineIndependent_iff.1 (h.parent_embedded.affineIndependent _ ht) univ
      (fun z => c z) (by
        rw [sum_coe_sort _ c]; simp [c, hpq, hpw, hqw, sum_insert]; linarith) (by
        rw [sum_coe_sort _ fun z => c z • id z]
        simp [c, hpq, hpw, hqw, sum_insert, ← add_assoc, h0]) ⟨w, by simp⟩ (mem_univ _)
    simp [c] at this
  · rw [show v + ε • (gp • p + gq • q + w) =
      (A + ε * gp) • p + (B + ε * gq) • q + (C + ε) • w by rw [← hv]; module,
      hlin _ _ _ (by linear_combination hA + ε * hg)]
    linear_combination h0 + ε * hg0
  · rw [hlin A' B' C' hA'] at h0'
    have e1 : (A' - A) - (C' - C) * gp = 0 := by
      have : ((A' - A) - (C' - C) * gp) * (ℓ p - ℓ q) = 0 := by
        linear_combination h0' - h0 - ℓ q * (hA' - hA) - (C' - C) * hg0 + ℓ q * (C' - C) * hg
      exact (mul_eq_zero.1 this).resolve_right hD
    have eA : A' = A + (C' - C) * gp := by linarith
    have eB : B' = B + (C' - C) * gq := by linear_combination hA' - hA - e1 - (C' - C) * hg
    rw [← hv, eA, eB]
    module

omit h in
private theorem exists_triple {p q w z : E} (hpq : p ≠ q) (hpw : p ≠ w) (hqw : q ≠ w)
    (hz : z ∈ convexHull ℝ ((({p, q, w} : Finset E) : Set E))) :
    ∃ A B C : ℝ, 0 ≤ A ∧ 0 ≤ B ∧ 0 ≤ C ∧ A + B + C = 1 ∧ A • p + B • q + C • w = z := by
  obtain ⟨W, hW, hWz⟩ := exists_weight_of_mem_convexHull (x := id) (t := {p, q, w})
    (by simpa using hz)
  refine ⟨W p, W q, W w, hW.nonneg p, hW.nonneg q, hW.nonneg w, ?_, ?_⟩
  · rw [← hW.sum_eq]; simp [hpq, hpw, hqw, add_assoc]
  · rw [← hWz]; simp [hpq, hpw, hqw, add_assoc]

omit h in
private theorem eventually_mem_triple {p q w z : E} {A B C gp gq gc : ℝ} (hA : 0 ≤ A)
    (hB : 0 ≤ B) (hC : 0 ≤ C) (hA' : A = 0 → 0 < gp) (hB' : B = 0 → 0 < gq) (hC' : C = 0 → 0 < gc)
    (hsum : A + B + C = 1) (hg : gp + gq + gc = 0) (hz : A • p + B • q + C • w = z) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      z + ε • (gp • p + gq • q + gc • w) ∈ convexHull ℝ ((({p, q, w} : Finset E) : Set E)) := by
  filter_upwards [eventually_pos hA hA', eventually_pos hB hB', eventually_pos hC hC']
    with ε h1 h2 h3
  have : z + ε • (gp • p + gq • q + gc • w) =
      ∑ i, ![A + ε * gp, B + ε * gq, C + ε * gc] i • ![p, q, w] i := by
    simp [Fin.sum_univ_three, ← hz]
    module
  rw [this]
  refine (convex_convexHull ℝ _).sum_mem (fun i _ => ?_) ?_ fun i _ => subset_convexHull ℝ _ ?_
  · fin_cases i <;> simp [h1, h2, h3]
  · simp [Fin.sum_univ_three]; linear_combination hsum + ε * hg
  · fin_cases i <;> simp

omit [DecidableEq E] h in
private theorem eventually_mem_face (hs : s ∈ K.tets)
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)))
    (hker : ∀ ε : ℝ, hK.coord hs a (v + ε • r) = 0)
    (hrim : ∀ b ∈ s.erase a, hK.coord hs b v = 0 →
      0 < hK.coord hs b (v + r) - hK.coord hs b v) :
    ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • r ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)) := by
  obtain ⟨hn, -⟩ := (hK.mem_convexHull_iff hs (erase_subset _ _)).1 hvF
  have : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ b ∈ s.erase a, 0 ≤ hK.coord hs b (v + ε • r) := by
    refine (Filter.eventually_all_finset _).2 fun b hb => ?_
    simp only [map_add_smul (hK.coord hs b) v r]
    exact eventually_pos (hn b (mem_of_mem_erase hb)) (hrim b hb)
  filter_upwards [this] with ε hε
  refine (hK.mem_convexHull_iff hs (erase_subset _ _)).2 ⟨fun c hc => ?_, fun c hc hce => ?_⟩
  · rcases eq_or_ne c a with rfl | hca
    exacts [(hker ε).ge, hε c (mem_erase.2 ⟨hca, hc⟩)]
  · obtain rfl : c = a := by_contra fun hca => hce (mem_erase.2 ⟨hca, hc⟩)
    exact hker ε

/-- A vertex with a coordinate zero on a face is inside one of its sides. -/
theorem mem_edge_of_coord_eq_zero (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T')
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) (hb : b ∈ s.erase a)
    (hb0 : hK.coord hs b v = 0) :
    v ∈ convexHull ℝ (x '' (((s.erase a).erase b : Finset V) : Set V)) ∧
      ∀ c ∈ (s.erase a).erase b, 0 < hK.coord hs c v := by
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs (erase_subset _ _)).1 hvF
  have hf : (s.erase a).erase b ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
  refine ⟨(hK.mem_convexHull_iff hs hf).2 ⟨hn, fun c hc hce => ?_⟩,
    fun c hc => (hn c (hf hc)).lt_of_ne fun e => ?_⟩
  · rcases eq_or_ne c b with rfl | hcb
    exacts [hb0, h0 c hc fun hcF => hce (mem_erase.2 ⟨hcb, hcF⟩)]
  · obtain ⟨d, hd⟩ : ∃ d, ((s.erase a).erase b).erase c = {d} :=
      card_eq_one.1 (by simp [hc, hb, ha, K.card_of_mem s hs])
    refine h.ne_vertex hs (hf (mem_of_mem_erase (hd ▸ mem_singleton_self d))) hv ?_
    have hmem : v ∈ convexHull ℝ (x '' (({d} : Finset V) : Set V)) := by
      rw [← hd]
      refine (hK.mem_convexHull_iff hs ((erase_subset _ _).trans hf)).2 ⟨hn, fun g hg hge => ?_⟩
      rcases eq_or_ne g c with rfl | hgc
      · exact e.symm
      rcases eq_or_ne g b with rfl | hgb
      exacts [hb0, h0 g hg fun hgF => hge (mem_erase.2 ⟨hgc, mem_erase.2 ⟨hgb, hgF⟩⟩)]
    simpa using hmem

/-- The rays at a point inside a face that is in an edge of the first disc. -/
private theorem exists_rays_edge (hs : s ∈ K.tets) (ha : a ∈ s) {d : Finset E}
    (hd : d ∈ edges T) (hvd : v ∈ convexHull ℝ (d : Set E))
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) :
    ∃ r₁ r₂, IsRay x T (s.erase a) v r₁ ∧ IsRay x T (s.erase a) v r₂ ∧
      (¬∃ c > (0 : ℝ), r₂ = c • r₁) ∧ ∀ r, IsRay x T (s.erase a) v r →
        ∃ c > (0 : ℝ), r = c • r₁ ∨ r = c • r₂ := by
  obtain ⟨hd2, t₀, ht₀, hdt₀⟩ := TriangleSurface.mem_edges.1 hd
  obtain ⟨p, q, hpq, rfl⟩ := card_eq_two.1 hd2
  have hvd' := hvd
  rw [coe_pair, convexHull_pair] at hvd
  have hsign := h.generic.mul_neg_of_edge_meets hK hs ha hd hvd hvF
  have hne : hK.coord hs a p ≠ hK.coord hs a q := fun e => by
    rw [e] at hsign; exact (mul_self_nonneg _).not_gt hsign
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs (erase_subset _ _)).1 hvF
  have hv0 : hK.coord hs a v = 0 := h0 a ha (notMem_erase _ _)
  obtain ⟨A, B, hA, hB, hAB, hv⟩ := hvd
  have hFne : s.erase a ∈ K.triangles :=
    K.mem_triangles.2 ⟨s, hs, erase_subset _ _, by simp [ha, K.card_of_mem s hs]⟩
  have hApos : 0 < A := hA.lt_of_ne fun e => h.generic.notMem_triangle _ hFne q
    (edge_subset_vertices hd (by simp))
    (by rwa [← show v = q by rw [← hv, ← e, show B = 1 by linarith]; simp])
  have hBpos : 0 < B := hB.lt_of_ne fun e => h.generic.notMem_triangle _ hFne p
    (edge_subset_vertices hd (by simp))
    (by rwa [← show v = p by rw [← hv, ← e, show A = 1 by linarith]; simp])
  -- the point is on no edge of the complex
  have hpos : ∀ b ∈ s.erase a, 0 < hK.coord hs b v := fun b hb => by
    refine (hn b (mem_of_mem_erase hb)).lt_of_ne fun e => ?_
    refine (h.generic.edge_disjoint ((s.erase a).erase b) ?_ _ hd).le_bot ⟨?_, hvd'⟩
    · exact K.mem_edges.2 ⟨s, hs, (erase_subset _ _).trans (erase_subset _ _),
        by simp [hb, ha, K.card_of_mem s hs]⟩
    · refine (hK.mem_convexHull_iff hs ((erase_subset _ _).trans (erase_subset _ _))).2
        ⟨hn, fun c hc hce => ?_⟩
      rcases eq_or_ne c b with rfl | hcb
      · exact e.symm
      · exact h0 c hc fun hcf => hce (mem_erase.2 ⟨hcb, hcf⟩)
  have hdeg : (T.filter fun t => ({p, q} : Finset E) ⊆ t).card = 2 := by
    refine (h.parent_degree_le _ hd).antisymm ?_
    by_contra hlt
    have h1 : degree T {p, q} = 1 := le_antisymm (Nat.le_of_lt_succ (not_le.1 hlt))
      (card_pos.2 ⟨t₀, mem_filter.2 ⟨ht₀, hdt₀⟩⟩)
    exact (h.generic.rim_disjoint s hs _ (mem_filter.2 ⟨hd, h1⟩)).le_bot
      ⟨convexHull_mono (Set.image_mono (coe_subset.2 (erase_subset a s))) hvF, hvd'⟩
  obtain ⟨t₁, t₂, ht12, hfilt⟩ := card_eq_two.1 hdeg
  have key : ∀ t ∈ T, ({p, q} : Finset E) ⊆ t → ∃ r, IsRay x T (s.erase a) v r ∧
      (∀ z ∈ convexHull ℝ (t : Set E), hK.coord hs a z = 0 → ∃ c : ℝ, 0 ≤ c ∧ z - v = c • r) ∧
      ∀ᶠ ε in 𝓝[>] (0 : ℝ), v + ε • r ∈ convexHull ℝ (t : Set E) ∧
        v + ε • r ∉ convexHull ℝ (({p, q} : Finset E) : Set E) := by
    intro t ht hsub
    obtain ⟨w, hwt⟩ : ∃ w, t \ {p, q} = {w} := card_eq_one.1 (by
      rw [card_sdiff_of_subset hsub, h.parent_embedded.card_eq t ht, card_pair hpq])
    obtain ⟨hw', hwpq⟩ := mem_sdiff.1 (hwt ▸ mem_singleton_self w)
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwpq
    obtain rfl : t = {p, q, w} := by
      rw [← union_sdiff_of_subset hsub, hwt]
      ext z; simp
    have hv' : A • p + B • q + (0 : ℝ) • w = v := by rw [zero_smul, add_zero]; exact hv
    obtain ⟨gp, gq, hg, hr0, hker, hline⟩ := h.exists_line hs ht hne (A := A) (B := B) (C := 0)
      (v := v) (by linarith) hv' hv0
    set r := gp • p + gq • q + w
    have hmem : ∀ᶠ ε in 𝓝[>] (0 : ℝ),
        v + ε • r ∈ convexHull ℝ ((({p, q, w} : Finset E) : Set E)) := by
      simpa [r] using eventually_mem_triple hA hB le_rfl (gc := 1)
        (fun e => absurd e hApos.ne') (fun e => absurd e hBpos.ne') (fun _ => one_pos)
        (show A + B + 0 = 1 by linarith) hg hv'
    have hF := eventually_mem_face (r := r) hs hvF hker fun b hb e => absurd e (hpos b hb).ne'
    refine ⟨r, ⟨hr0, (hmem.and hF).mono fun ε hε => ⟨mem_support.2 ⟨_, ht, hε.1⟩, hε.2⟩⟩,
      fun z hz hz0 => ?_, (hmem.and self_mem_nhdsWithin).mono fun ε hε => ⟨hε.1, ?_⟩⟩
    · obtain ⟨A', B', C', -, -, hC', hsum, rfl⟩ :=
        exists_triple hpq (Ne.symm hwpq.1) (Ne.symm hwpq.2) hz
      exact ⟨C', hC', by rw [hline A' B' C' hsum hz0, sub_zero]⟩
    · intro hseg
      rw [coe_pair, convexHull_pair] at hseg
      obtain ⟨A', B', -, -, hsum, he⟩ := hseg
      have := hline A' B' 0 (by linarith) (by rw [zero_smul, add_zero, he]; exact hker ε)
      rw [zero_smul, add_zero, he, add_sub_cancel_left, sub_self, zero_smul] at this
      exact hr0 ((smul_eq_zero.1 this).resolve_left hε.2.ne')
  have hmem : ∀ t ∈ ({t₁, t₂} : Finset (Finset E)), t ∈ T ∧ ({p, q} : Finset E) ⊆ t :=
    fun t ht => mem_filter.1 (hfilt ▸ ht)
  obtain ⟨ht₁, hs₁⟩ := hmem t₁ (by simp)
  obtain ⟨ht₂, hs₂⟩ := hmem t₂ (by simp)
  obtain ⟨r₁, hr₁, hline₁, hev₁⟩ := key t₁ ht₁ hs₁
  obtain ⟨r₂, hr₂, hline₂, hev₂⟩ := key t₂ ht₂ hs₂
  refine ⟨r₁, r₂, hr₁, hr₂, ?_, fun r hr => ?_⟩
  · rintro ⟨c, hc, rfl⟩
    obtain ⟨ε₂, ⟨hε₂, -⟩, hε₂0⟩ := (hev₂.and self_mem_nhdsWithin).exists
    rw [smul_smul] at hε₂
    have h₂ := eventually_mem_of_segment (convex_convexHull ℝ _) (mul_pos hε₂0 hc)
      (convexHull_mono (coe_subset.2 hs₂) hvd') hε₂
    obtain ⟨ε, ⟨⟨hz₁, hz⟩, hz₂⟩⟩ := (hev₁.and h₂).exists
    refine hz (convexHull_mono (coe_subset.2 ?_) (by
      have := h.parent_embedded.convexHull_inter t₁ ht₁ t₂ ht₂
        ⟨by simpa using hz₁, by simpa using hz₂⟩
      rwa [Set.image_id] at this))
    refine (eq_of_subset_of_card_le (subset_inter hs₁ hs₂) ?_).ge
    rw [card_pair hpq]
    refine Nat.le_of_lt_succ ((card_lt_card ((Finset.ssubset_iff_of_subset inter_subset_left).2
      (not_subset.1 fun hsub => ht12 ?_))).trans_eq (h.parent_embedded.card_eq t₁ ht₁))
    exact eq_of_subset_of_card_le (fun z hz => (mem_inter.1 (hsub hz)).2)
      (by rw [h.parent_embedded.card_eq t₁ ht₁, h.parent_embedded.card_eq t₂ ht₂])
  obtain ⟨t, ht, hvt, ε, hε, hεt, hεF⟩ := exists_mem_of_isRay rfl hr
  -- a triangle at the point has the edge
  have hsub : ({p, q} : Finset E) ⊆ t := by
    obtain ⟨W', hW', hWv⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hvt)
    obtain ⟨hW, hWe⟩ := IsWeight.mono (x := id) (u := t₀) (w := Pi.single p A + Pi.single q B)
      (t := {p, q}) ⟨fun z => by
        simp only [Pi.add_apply, Pi.single_apply]
        split_ifs <;> linarith, fun z hz => by
        simp only [mem_insert, mem_singleton, not_or] at hz
        simp [hz.1, hz.2], by simp [sum_pair hpq, hpq, hpq.symm, hAB]⟩ hdt₀
    have e := h.parent_embedded.weight_eq ht₀ ht hW hW' (by
      rw [hWe, hWv, sum_pair hpq]; simp [hpq, hpq.symm, hv])
    simp only [insert_subset_iff, singleton_subset_iff]
    constructor <;> by_contra hz
    · have := congrFun e p
      simp [hW'.eq_zero p hz, hpq, hApos.ne'] at this
    · have := congrFun e q
      simp [hW'.eq_zero q hz, hpq.symm, hBpos.ne'] at this
  have hε0 : hK.coord hs a (v + ε • r) = 0 :=
    ((hK.mem_convexHull_iff hs (erase_subset _ _)).1 hεF).2 a ha (notMem_erase _ _)
  have hor : ∃ rᵢ, (rᵢ = r₁ ∨ rᵢ = r₂) ∧ ∃ c : ℝ, 0 ≤ c ∧ ε • r = c • rᵢ := by
    have htmem : t ∈ T.filter fun t => ({p, q} : Finset E) ⊆ t := mem_filter.2 ⟨ht, hsub⟩
    rw [hfilt, Finset.mem_insert, Finset.mem_singleton] at htmem
    rcases htmem with rfl | rfl
    · obtain ⟨c, hc, e⟩ := hline₁ _ hεt hε0
      exact ⟨r₁, .inl rfl, c, hc, by simpa using e⟩
    · obtain ⟨c, hc, e⟩ := hline₂ _ hεt hε0
      exact ⟨r₂, .inr rfl, c, hc, by simpa using e⟩
  obtain ⟨rᵢ, hor, c, hc, e⟩ := hor
  have hc0 : 0 < c := hc.lt_of_ne fun e0 => hr.1 (by simpa [← e0, hε.ne'] using e)
  refine ⟨c / ε, div_pos hc0 hε, ?_⟩
  have e' : r = (c / ε) • rᵢ := by
    rw [div_eq_inv_mul, mul_smul, ← e, inv_smul_smul₀ hε.ne']
  rcases hor with rfl | rfl
  exacts [.inl e', .inr e']

/-- The rays at a point of a face that is on no edge of the first disc. -/
private theorem exists_rays_plane (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T')
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)))
    (hoff : ∀ d ∈ edges T, v ∉ convexHull ℝ (d : Set E)) :
    ∃ r : E, r ≠ 0 ∧ (∀ r', IsRay x T (s.erase a) v r' → ∃ c : ℝ, c ≠ 0 ∧ r' = c • r) ∧
      (∀ b ∈ s.erase a, hK.coord hs b v = 0 →
        hK.coord hs b (v + r) - hK.coord hs b v ≠ 0) ∧
      ∀ c : ℝ, c ≠ 0 → (∀ b ∈ s.erase a, hK.coord hs b v = 0 →
        0 < c * (hK.coord hs b (v + r) - hK.coord hs b v)) → IsRay x T (s.erase a) v (c • r) := by
  obtain ⟨t, ht, hvt⟩ := mem_support.1 (h.vertices_subset_support (mem_coe.2 hv))
  have huniq : ∀ t' ∈ T, v ∈ convexHull ℝ (t' : Set E) → t' = t := fun t' ht' hvt' => by
    by_contra hne
    obtain ⟨d, hd, hdt, hd2⟩ := exists_subsuperset_card_eq
      (inter_subset_right : t' ∩ t ⊆ t) (n := 2) (Nat.le_of_lt_succ ((card_lt_card
        ((Finset.ssubset_iff_of_subset inter_subset_left).2 (not_subset.1 fun hsub => hne
          (eq_of_subset_of_card_le (fun z hz => (mem_inter.1 (hsub hz)).2)
            (by rw [h.parent_embedded.card_eq t ht, h.parent_embedded.card_eq t' ht']))))).trans_eq
          (h.parent_embedded.card_eq t' ht'))) (by rw [h.parent_embedded.card_eq t ht]; norm_num)
    refine hoff d (mem_edges_of_subset ht hd2 hdt) (convexHull_mono (coe_subset.2 hd) ?_)
    simpa using h.parent_embedded.convexHull_inter t' ht' t ht
      ⟨by simpa using hvt', by simpa using hvt⟩
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs (erase_subset _ _)).1 hvF
  have hv0 : hK.coord hs a v = 0 := h0 a ha (notMem_erase _ _)
  obtain ⟨z, hz, hzne⟩ := h.generic.exists_coord_ne_zero hK h.parent_embedded hs ha ht hvt hvF
  obtain ⟨p, hp, q, hq, hne⟩ : ∃ p ∈ t, ∃ q ∈ t, hK.coord hs a p ≠ hK.coord hs a q := by
    by_contra! hall
    obtain ⟨W, hW, hWv⟩ := exists_weight_of_mem_convexHull (x := id) (by simpa using hvt)
    refine hzne ?_
    have := map_sum_smul (hK.coord hs a) t id hW.sum_eq
    rw [hWv, hv0, sum_congr rfl fun u hu => by rw [id, hall u hu z hz], ← sum_mul, hW.sum_eq,
      one_mul] at this
    exact this.symm
  have hpq : p ≠ q := fun e => hne (by rw [e])
  obtain ⟨w, hwt⟩ : ∃ w, t \ {p, q} = {w} := card_eq_one.1 (by
    rw [card_sdiff_of_subset (by simp [insert_subset_iff, hp, hq]),
      h.parent_embedded.card_eq t ht, card_pair hpq])
  obtain ⟨hw', hwpq⟩ := mem_sdiff.1 (hwt ▸ mem_singleton_self w)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hwpq
  obtain rfl : t = {p, q, w} := by
    rw [← union_sdiff_of_subset (by simp [insert_subset_iff, hp, hq] : {p, q} ⊆ t), hwt]
    ext z; simp
  obtain ⟨A, B, C, hA, hB, hC, hsum, hvABC⟩ :=
    exists_triple hpq (Ne.symm hwpq.1) (Ne.symm hwpq.2) hvt
  have hedge : ∀ (u u' : E) (c c' : ℝ), u ∈ ({p, q, w} : Finset E) →
      u' ∈ ({p, q, w} : Finset E) → u ≠ u' → 0 ≤ c → 0 ≤ c' → c + c' = 1 →
      c • u + c' • u' ≠ v := fun u u' c c' hu hu' hne hc hc' hcc e =>
    hoff {u, u'} (mem_edges_of_subset ht (card_pair hne) (by simp [insert_subset_iff, hu, hu']))
      (by rw [coe_pair, convexHull_pair]; exact ⟨c, c', hc, hc', hcc, e⟩)
  have hApos : 0 < A := hA.lt_of_ne fun e => hedge q w B C (by simp) (by simp) (Ne.symm hwpq.2)
    hB hC (by linarith) (by rw [← hvABC, ← e, zero_smul, zero_add])
  have hBpos : 0 < B := hB.lt_of_ne fun e => hedge p w A C (by simp) (by simp) (Ne.symm hwpq.1)
    hA hC (by linarith) (by rw [← hvABC, ← e, zero_smul, add_zero])
  have hCpos : 0 < C := hC.lt_of_ne fun e => hedge p q A B (by simp) (by simp) hpq
    hA hB (by linarith) (by rw [← hvABC, ← e, zero_smul, add_zero])
  obtain ⟨gp, gq, hg, hr0, hker, hline⟩ := h.exists_line hs ht hne hsum hvABC hv0
  set r := gp • p + gq • q + w with hr
  have hmem : ∀ c : ℝ, ∀ᶠ ε in 𝓝[>] (0 : ℝ),
      v + ε • c • r ∈ convexHull ℝ ((({p, q, w} : Finset E) : Set E)) := fun c => by
    have := eventually_mem_triple (p := p) (q := q) (w := w) hA hB hC (gp := c * gp)
      (gq := c * gq) (gc := c) (fun e => absurd e hApos.ne') (fun e => absurd e hBpos.ne')
      (fun e => absurd e hCpos.ne') hsum (by linear_combination c * hg) hvABC
    simpa [r, smul_add, mul_smul] using this
  refine ⟨r, hr0, fun r' hr' => ?_, fun b hb hb0 hΔ => ?_, fun c hc hrim => ?_⟩
  · obtain ⟨t', ht', hvt', ε, hε, hεt, hεF⟩ := exists_mem_of_isRay rfl hr'
    obtain rfl := huniq t' ht' hvt'
    obtain ⟨A', B', C', -, -, -, hsum', he⟩ :=
      exists_triple hpq (Ne.symm hwpq.1) (Ne.symm hwpq.2) hεt
    have := hline A' B' C' hsum' (by
      rw [he]; exact ((hK.mem_convexHull_iff hs (erase_subset _ _)).1 hεF).2 a ha
        (notMem_erase _ _))
    rw [he, add_sub_cancel_left] at this
    have e : r' = ((C' - C) / ε) • r := by
      rw [div_eq_inv_mul, mul_smul, ← this, inv_smul_smul₀ hε.ne']
    exact ⟨_, fun h0' => hr'.1 (by rw [e, h0', zero_smul]), e⟩
  · -- otherwise the edge runs in the triangle
    obtain ⟨hvf, hpos⟩ := h.mem_edge_of_coord_eq_zero hs ha hv hvF hb hb0
    have hf : (s.erase a).erase b ⊆ s := (erase_subset _ _).trans (erase_subset _ _)
    have hev : ∀ᶠ ε in 𝓝[>] (0 : ℝ), ∀ c ∈ (s.erase a).erase b,
        0 ≤ hK.coord hs c (v + ε • r) := (Filter.eventually_all_finset _).2 fun c hc => by
      simp only [map_add_smul (hK.coord hs c) v r]
      exact eventually_pos (hpos c hc).le fun e => absurd e (hpos c hc).ne'
    obtain ⟨ε, ⟨hεt, hεc⟩, hε0⟩ := (((hmem 1).and hev).and self_mem_nhdsWithin).exists
    rw [one_smul] at hεt
    have hεb : hK.coord hs b (v + ε • r) = 0 := by rw [map_add_smul, hΔ, mul_zero, add_zero, hb0]
    have hzero : ∀ c ∈ s, c ∉ (s.erase a).erase b → hK.coord hs c (v + ε • r) = 0 :=
      fun c hc hce => by
        rcases eq_or_ne c b with rfl | hcb
        · exact hεb
        · obtain rfl : c = a := by_contra fun hca => hce (mem_erase.2 ⟨hcb, mem_erase.2 ⟨hca, hc⟩⟩)
          exact hker ε
    have hεf := (hK.mem_convexHull_iff hs hf).2 ⟨fun c hc => by
      by_cases hce : c ∈ (s.erase a).erase b
      exacts [hεc c hce, (hzero c hc hce).ge], hzero⟩
    have he := h.generic.eq_of_mem_edge h.parent_embedded
      (K.mem_edges.2 ⟨s, hs, hf, by simp [hb, ha, K.card_of_mem s hs]⟩) ht hvt hεt hvf hεf
    exact hr0 ((smul_eq_zero.1 (left_eq_add.1 he)).resolve_left (ne_of_gt hε0))
  · refine ⟨smul_ne_zero hc hr0, ?_⟩
    have hkerc : ∀ ε : ℝ, hK.coord hs a (v + ε • c • r) = 0 := fun ε => by
      rw [smul_smul]; exact hker _
    refine ((hmem c).and (eventually_mem_face hs hvF hkerc fun b hb hb0 => ?_)).mono
      fun ε hε => ⟨mem_support.2 ⟨_, ht, hε.1⟩, hε.2⟩
    have := hrim b hb hb0
    rw [map_add_smul]
    linarith

/-- A vertex on the rim of a face has one neighbour there. -/
theorem card_faceNbrs_of_rim (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T')
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) (hb : b ∈ s.erase a)
    (hb0 : hK.coord hs b v = 0) : (faceNbrs x T' (s.erase a) v).card = 1 := by
  obtain ⟨hvf, hpos⟩ := h.mem_edge_of_coord_eq_zero hs ha hv hvF hb hb0
  have hoff : ∀ d ∈ edges T, v ∉ convexHull ℝ (d : Set E) := fun d hd hvd =>
    (h.generic.edge_disjoint _ (K.mem_edges.2 ⟨s, hs, (erase_subset _ _).trans (erase_subset _ _),
      by simp [hb, ha, K.card_of_mem s hs]⟩) d hd).le_bot ⟨hvf, hvd⟩
  obtain ⟨r, -, hall, hΔ, hmk⟩ := h.exists_rays_plane hs ha hv hvF hoff
  set Δ := hK.coord hs b (v + r) - hK.coord hs b v
  have hΔ0 : Δ ≠ 0 := hΔ b hb hb0
  have hray : IsRay x T (s.erase a) v (Δ • r) := hmk Δ hΔ0 fun c hc hc0 => by
    obtain rfl : c = b := by_contra fun hcb => (hpos c (mem_erase.2 ⟨hcb, hc⟩)).ne' hc0
    exact mul_self_pos.2 hΔ0
  obtain ⟨u₁, hu₁, c₁, hc₁, he₁⟩ := h.exists_nbr_of_isRay hs ha hv hvF hray
  refine card_eq_one.2 ⟨u₁, eq_singleton_iff_unique_mem.2 ⟨hu₁, fun u hu => ?_⟩⟩
  obtain ⟨c, -, hcr⟩ := hall _ (h.isRay_of_nbr hvF hu)
  have hge : 0 ≤ c * Δ := by
    have := ((hK.mem_convexHull_iff hs (erase_subset _ _)).1 (mem_faceNbrs.1 hu).2).1 b
      (mem_of_mem_erase hb)
    rw [show u = v + c • r by rw [← hcr, add_sub_cancel], map_add_smul] at this
    simp only [Δ]
    linarith
  have hc0 : c ≠ 0 := fun e => (h.isRay_of_nbr hvF hu).1 (by rw [hcr, e, zero_smul])
  have hpos' : 0 < c / (c₁ * Δ) := by
    rw [show c / (c₁ * Δ) = c * Δ / (c₁ * (Δ * Δ)) by field_simp]
    exact div_pos (hge.lt_of_ne (mul_ne_zero hc0 hΔ0).symm) (mul_pos hc₁ (mul_self_pos.2 hΔ0))
  refine (h.eq_of_proportional hu₁ hu hpos' ?_).symm
  rw [hcr, he₁, smul_smul, smul_smul, mul_assoc, div_mul_cancel₀ _ (mul_ne_zero hc₁.ne' hΔ0)]

private theorem card_eq_two_of_isRay (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T')
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V))) {r₁ r₂ : E}
    (h₁ : IsRay x T (s.erase a) v r₁) (h₂ : IsRay x T (s.erase a) v r₂)
    (hne : ¬∃ c > (0 : ℝ), r₂ = c • r₁)
    (hall : ∀ r, IsRay x T (s.erase a) v r → ∃ c > (0 : ℝ), r = c • r₁ ∨ r = c • r₂) :
    (faceNbrs x T' (s.erase a) v).card = 2 := by
  obtain ⟨u₁, hu₁, c₁, hc₁, he₁⟩ := h.exists_nbr_of_isRay hs ha hv hvF h₁
  obtain ⟨u₂, hu₂, c₂, hc₂, he₂⟩ := h.exists_nbr_of_isRay hs ha hv hvF h₂
  refine card_eq_two.2 ⟨u₁, u₂, fun e => hne ⟨c₁ / c₂, div_pos hc₁ hc₂, ?_⟩, ?_⟩
  · rw [div_eq_inv_mul, mul_smul, ← he₁, e, he₂, inv_smul_smul₀ hc₂.ne']
  refine subset_antisymm (fun u hu => ?_) (by simp [insert_subset_iff, hu₁, hu₂])
  obtain ⟨c, hc, e | e⟩ := hall _ (h.isRay_of_nbr hvF hu)
  · refine Finset.mem_insert.2 (.inl (h.eq_of_proportional hu₁ hu (div_pos hc hc₁) ?_).symm)
    rw [e, he₁, smul_smul, div_mul_cancel₀ _ hc₁.ne']
  · refine Finset.mem_insert_of_mem (Finset.mem_singleton.2
      (h.eq_of_proportional hu₂ hu (div_pos hc hc₂) ?_).symm)
    rw [e, he₂, smul_smul, div_mul_cancel₀ _ hc₂.ne']

/-- A vertex inside a face has two neighbours there. -/
theorem card_faceNbrs_of_interior (hs : s ∈ K.tets) (ha : a ∈ s) (hv : v ∈ vertices T')
    (hvF : v ∈ convexHull ℝ (x '' ((s.erase a : Finset V) : Set V)))
    (hint : ∀ b ∈ s.erase a, hK.coord hs b v ≠ 0) :
    (faceNbrs x T' (s.erase a) v).card = 2 := by
  by_cases hoff : ∀ d ∈ edges T, v ∉ convexHull ℝ (d : Set E)
  · obtain ⟨r, hr0, hall, -, hmk⟩ := h.exists_rays_plane hs ha hv hvF hoff
    refine h.card_eq_two_of_isRay hs ha hv hvF
      (hmk 1 one_ne_zero fun b hb e => absurd e (hint b hb))
      (hmk (-1) (by norm_num) fun b hb e => absurd e (hint b hb)) ?_ fun r' hr' => ?_
    · rintro ⟨c, hc, e⟩
      rw [smul_smul, mul_one] at e
      have := smul_left_injective ℝ hr0 e
      linarith
    · obtain ⟨c, hc, e⟩ := hall r' hr'
      rcases hc.lt_or_gt with hlt | hgt
      · exact ⟨-c, by linarith, .inr (by rw [e, smul_smul, neg_mul_neg, mul_one])⟩
      · exact ⟨c, hgt, .inl (by rw [e, smul_smul, mul_one])⟩
  · push Not at hoff
    obtain ⟨d, hd, hvd⟩ := hoff
    obtain ⟨r₁, r₂, h₁, h₂, hne, hall⟩ := h.exists_rays_edge hs ha hd hvd hvF
    exact h.card_eq_two_of_isRay hs ha hv hvF h₁ h₂ hne hall

end IsCutDisc

end Canon.DiscPattern
