import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Planar
import Canon.Other.Proofs.Lemmas.Manifold.DiscPattern.Points
import Mathlib.LinearAlgebra.AffineSpace.AffineMap

/-!
# The arcs of a cut disc do not interleave

Two arcs of a cut disc on a face are disjoint paths of segments between points of the rim. In
coordinates of the face with a bottom side that has no end of the first arc, the other arc is
joined off the first one, so its ends are not separated on the rim.

## Main results

* `Canon.DiscPattern.IsCutDisc.before_add_eq_zero`
-/

noncomputable section

namespace Canon.DiscPattern

open Finset TriangleSurface TetraComplex

private abbrev E := EuclideanSpace ℝ (Fin 3)

variable {V : Type*} [LinearOrder V] {K : TetraComplex V} {x : V → E} [DecidableEq E]
  {T T' : Finset (Finset E)}

omit [DecidableEq E] in
/-- The key of a place on the side `r` of a rim. -/
private theorem rimKey_side {σ : Fin 3 → V} (hσ : StrictMono σ) (r : Fin 3) (k : ℤ) :
    rimKey (univ.image σ) (({σ r, σ (r + 1)} : Finset V), k) =
      toLex ((r : ℕ), if r = 2 then -k else k) := by
  have hout : ∀ i, σ i ∉ ({σ r, σ (r + 1)} : Finset V) ↔ i = r + 2 := fun i => by
    simp only [mem_insert, mem_singleton, hσ.injective.eq_iff]
    revert i r; decide
  have hmax : (∀ a ∈ univ.image σ, a ∉ ({σ r, σ (r + 1)} : Finset V) → ∀ b ∈ univ.image σ, b ≤ a) ↔
      r = 0 := by
    simp only [forall_mem_image, mem_univ, true_implies, hout, forall_eq, hσ.le_iff_le]
    clear hout; revert r; decide
  have hmin : (∀ a ∈ univ.image σ, a ∉ ({σ r, σ (r + 1)} : Finset V) → ∀ b ∈ univ.image σ, a ≤ b) ↔
      r = 1 := by
    simp only [forall_mem_image, mem_univ, true_implies, hout, forall_eq, hσ.le_iff_le]
    clear hout hmax; revert r; decide
  simp only [rimKey, hmax, hmin]
  fin_cases r <;> simp

omit [LinearOrder V] [DecidableEq E] in
/-- Comparisons along the upper sides are those along the rim, cut at the bottom side. -/
private theorem ind_upper {j r r' : Fin 3} (hr : r ≠ j) (hr' : r' ≠ j) {t t' : ℝ}
    (ht : t ∈ Set.Ioo (0 : ℝ) 1) (ht' : t' ∈ Set.Ioo (0 : ℝ) 1) :
    ind (((r' : ℕ) : ℝ) + t' - (j : ℕ) + (if r' < j then 2 else -1) <
        ((r : ℕ) : ℝ) + t - (j : ℕ) + (if r < j then 2 else -1)) =
      ind (((r' : ℕ) : ℝ) + t' < (r : ℕ) + t) + ind (r < j) + ind (r' < j) := by
  obtain ⟨h0, h1⟩ := ht
  obtain ⟨h0', h1'⟩ := ht'
  have hle : ∀ r : Fin 3, (0 : ℝ) ≤ (r : ℕ) ∧ ((r : ℕ) : ℝ) ≤ 2 := fun r =>
    ⟨by positivity, by exact_mod_cast Nat.le_of_lt_succ r.2⟩
  have := hle r
  have := hle r'
  by_cases hrj : r < j <;> by_cases hrj' : r' < j
  · simp [ind, hrj, hrj', add_assoc, CharTwo.add_self_eq_zero]
  · have : ((r : ℕ) : ℝ) + 1 ≤ (r' : ℕ) := by
      exact_mod_cast lt_trans hrj ((not_lt.1 hrj').lt_of_ne hr'.symm)
    simp only [ind, hrj, hrj', if_true, if_false, add_zero]
    rw [if_pos (by linarith), if_neg (by linarith), zero_add]
  · have : ((r' : ℕ) : ℝ) + 1 ≤ (r : ℕ) := by
      exact_mod_cast lt_trans hrj' ((not_lt.1 hrj).lt_of_ne hr.symm)
    simp only [ind, hrj, hrj', if_true, if_false, add_zero]
    rw [if_neg (by linarith), if_pos (by linarith), CharTwo.add_self_eq_zero]
  · simp [ind, hrj, hrj']

omit [LinearOrder V] [DecidableEq E] in
/-- Three terms in cyclic order. -/
private theorem sum_cyclic {M : Type*} [AddCommMonoid M] (f : Fin 3 → M) (j : Fin 3) :
    f j + f (j + 1) + f (j + 2) = f 0 + f 1 + f 2 := by
  fin_cases j <;> simp <;> abel

omit [DecidableEq E] in
/-- Terms that occur twice cancel. -/
private theorem cancel_bottom : ∀ i q p : ZMod 2, i + 1 = i + p + q + 1 + q + p := by decide

omit [DecidableEq E] in
/-- Two of three distinct vertices are the ends of one of the three sides. -/
private theorem exists_side {σ : Fin 3 → V} (hσ : StrictMono σ) {e : Finset V}
    (he : e ⊆ univ.image σ) (he2 : e.card = 2) :
    ∃ r : Fin 3, e = {σ r, σ (r + 1)} ∧ σ (r + 2) ∉ e := by
  obtain ⟨w, hw⟩ := card_eq_one.1 (show (univ.image σ \ e).card = 1 by
    rw [card_sdiff_of_subset he, he2, card_image_of_injective _ hσ.injective]; simp)
  obtain ⟨hwF, hwe⟩ := mem_sdiff.1 (hw ▸ mem_singleton_self w)
  obtain ⟨k, -, rfl⟩ := mem_image.1 hwF
  have hk : k + 1 + 2 = k := by clear * - k; revert k; decide
  refine ⟨k + 1, ?_, hk.symm ▸ hwe⟩
  refine eq_of_subset_of_card_le (fun v hv => ?_) ?_
  · obtain ⟨i, -, rfl⟩ := mem_image.1 (he hv)
    have hi : i ≠ k := fun e => hwe (e ▸ hv)
    have : i = k + 1 ∨ i = k + 1 + 1 := by clear * - hi; revert hi i k; decide
    rcases this with rfl | rfl <;> simp
  · rw [he2]; exact card_le_two

omit [LinearOrder V] [DecidableEq E] in
/-- The ends of the edges at the vertices reachable from `a`, counted mod 2 at a vertex. -/
private theorem sum_ind_ends {α : Type*} [Fintype α] [DecidableEq α] (G : SimpleGraph α)
    [DecidableRel G.Adj] (a u : α) [DecidablePred fun e : Sym2 α => G.Reachable a e.out.1]
    [Decidable (G.Reachable a u)] :
    ∑ e ∈ G.edgeFinset.filter (fun e => G.Reachable a e.out.1),
        (ind (e.out.1 = u) + ind (e.out.2 = u)) =
      if G.Reachable a u then (G.degree u : ZMod 2) else 0 := by
  have hout : ∀ e ∈ G.edgeFinset, G.Adj e.out.1 e.out.2 := fun e he => by
    rw [SimpleGraph.mem_edgeFinset, ← e.out_eq] at he
    exact he
  have hmem : ∀ e : Sym2 α, u ∈ e ↔ u = e.out.1 ∨ u = e.out.2 := fun e => by
    conv_lhs => rw [← e.out_eq]
    exact Sym2.mem_iff
  have hstep : ∀ e ∈ G.edgeFinset.filter (fun e => G.Reachable a e.out.1),
      ind (e.out.1 = u) + ind (e.out.2 = u) = if u ∈ e then (1 : ZMod 2) else 0 := fun e he => by
    have hne := (hout e (mem_filter.1 he).1).ne
    by_cases h1 : e.out.1 = u <;> by_cases h2 : e.out.2 = u <;>
      simp_all [ind, eq_comm, CharTwo.add_self_eq_zero]
  rw [sum_congr rfl hstep, sum_boole]
  split_ifs with hu
  · rw [← G.card_incidenceFinset_eq_degree, SimpleGraph.incidenceFinset_eq_filter]
    congr 2
    ext e
    simp only [mem_filter, and_congr_left_iff, and_iff_left_iff_imp]
    intro hue he
    rcases (hmem e).1 hue with rfl | rfl
    exacts [hu, hu.trans (hout e he).symm.reachable]
  · rw [filter_eq_empty_iff.2, card_empty, Nat.cast_zero]
    intro e he hue
    obtain ⟨he, hea⟩ := mem_filter.1 he
    rcases (hmem e).1 hue with rfl | rfl
    exacts [hu hea, hu (hea.trans (hout e he).reachable)]

/-- In a face with vertices `σ` the coordinates whose bottom side joins the vertices `j + 1` and
`j`, sent to `(0, 0)` and `(2, 0)`. -/
private def chart (hK : K.IsEmbeddedAt x) {s : Finset V} (hs : s ∈ K.tets) (σ : Fin 3 → V)
    (j : Fin 3) : E →ᵃ[ℝ] ℝ × ℝ :=
  ((2 : ℝ) • (hK.coord hs (σ j) : E →ᵃ[ℝ] ℝ) + (hK.coord hs (σ (j + 2)) : E →ᵃ[ℝ] ℝ)).prod
    (hK.coord hs (σ (j + 2)) : E →ᵃ[ℝ] ℝ)

section Face

variable (hK : K.IsEmbeddedAt x) {s : Finset V} (hs : s ∈ K.tets) {σ : Fin 3 → V}
  (hσ : StrictMono σ) (hσs : univ.image σ ⊆ s)

omit [DecidableEq E] in
private theorem chart_apply (j : Fin 3) (q : E) : chart hK hs σ j q =
    (2 * hK.coord hs (σ j) q + hK.coord hs (σ (j + 2)) q, hK.coord hs (σ (j + 2)) q) := rfl

include hσ hσs

omit [DecidableEq E] in
private theorem face_coord {q : E}
    (hq : q ∈ convexHull ℝ (x '' ((univ.image σ : Finset V) : Set V))) (j : Fin 3) :
    (∀ i, 0 ≤ hK.coord hs (σ i) q) ∧
      hK.coord hs (σ j) q + hK.coord hs (σ (j + 1)) q + hK.coord hs (σ (j + 2)) q = 1 ∧
      hK.coord hs (σ j) q • x (σ j) + hK.coord hs (σ (j + 1)) q • x (σ (j + 1)) +
        hK.coord hs (σ (j + 2)) q • x (σ (j + 2)) = q := by
  obtain ⟨hn, h0⟩ := (hK.mem_convexHull_iff hs hσs).1 hq
  refine ⟨fun i => hn _ (hσs (mem_image_of_mem σ (mem_univ i))), ?_, ?_⟩
  · rw [sum_cyclic (fun i => hK.coord hs (σ i) q) j,
      ← Fin.sum_univ_three (fun i => hK.coord hs (σ i) q),
      ← sum_image (g := σ) (f := fun v => hK.coord hs v q) hσ.injective.injOn]
    exact (sum_subset hσs fun v hv hvF => h0 v hv hvF).trans (hK.sum_coord hs q)
  · rw [sum_cyclic (fun i => hK.coord hs (σ i) q • x (σ i)) j,
      ← Fin.sum_univ_three (fun i => hK.coord hs (σ i) q • x (σ i)),
      ← sum_image (g := σ) (f := fun v => hK.coord hs v q • x v) hσ.injective.injOn]
    exact (sum_subset hσs fun v hv hvF => by rw [h0 v hv hvF, zero_smul]).trans
      (hK.sum_coord_smul hs q)

omit [DecidableEq E] in
private theorem chart_mem_model {q : E}
    (hq : q ∈ convexHull ℝ (x '' ((univ.image σ : Finset V) : Set V))) (j : Fin 3) :
    chart hK hs σ j q ∈ model := by
  obtain ⟨hn, h1, -⟩ := face_coord hK hs hσ hσs hq j
  simp only [chart_apply, model, Set.mem_ofPred_eq]
  exact ⟨hn _, by linarith [hn j], by linarith [hn (j + 1)]⟩

omit [DecidableEq E] in
private theorem chart_injOn (j : Fin 3) : Set.InjOn (chart hK hs σ j)
    (convexHull ℝ (x '' ((univ.image σ : Finset V) : Set V))) := fun q hq q' hq' e => by
  simp only [chart_apply, Prod.mk.injEq] at e
  obtain ⟨-, h1, hx⟩ := face_coord hK hs hσ hσs hq j
  obtain ⟨-, h1', hx'⟩ := face_coord hK hs hσ hσs hq' j
  rw [← hx, ← hx', show hK.coord hs (σ j) q = hK.coord hs (σ j) q' by linarith [e.1, e.2],
    show hK.coord hs (σ (j + 1)) q = hK.coord hs (σ (j + 1)) q' by linarith [e.1, e.2], e.2]

omit [DecidableEq E] hσ hσs in
private theorem chart_upper {j r : Fin 3} (hr : r ≠ j) {q : E}
    (h0 : hK.coord hs (σ (r + 2)) q = 0)
    (h1 : hK.coord hs (σ r) q + hK.coord hs (σ (r + 1)) q = 1)
    (hp : 0 < hK.coord hs (σ r) q) (hp' : 0 < hK.coord hs (σ (r + 1)) q) :
    (chart hK hs σ j q).1 = ((r : ℕ) : ℝ) + hK.coord hs (σ (r + 1)) q - (j : ℕ) +
        (if r < j then 2 else -1) ∧ (chart hK hs σ j q).2 ≠ 0 ∧
      ((chart hK hs σ j q).2 = (chart hK hs σ j q).1 ∨
        (chart hK hs σ j q).1 + (chart hK hs σ j q).2 = 2) := by
  fin_cases j <;> fin_cases r <;> simp [chart_apply] at * <;>
    refine ⟨by linarith, fun e => by linarith, ?_⟩ <;>
    first | exact .inl (by linarith) | exact .inr (by linarith)

end Face

namespace IsCutDisc

variable {hK : K.IsEmbeddedAt x} (h : IsCutDisc hK T T')
include h

/-- Two edges with a common point have a common end. -/
theorem exists_common_end {d d' : Finset E} (hd : d ∈ edges T') (hd' : d' ∈ edges T') {q : E}
    (hq : q ∈ convexHull ℝ (d : Set E)) (hq' : q ∈ convexHull ℝ (d' : Set E)) :
    ∃ u, u ∈ d ∧ u ∈ d' := by
  obtain ⟨-, t, ht, hdt⟩ := TriangleSurface.mem_edges.1 hd
  obtain ⟨-, t', ht', hdt'⟩ := TriangleSurface.mem_edges.1 hd'
  obtain ⟨W, hW, hWq⟩ := PLDisc.exists_weight_of_mem_convexHull (x := id) (by simpa using hq)
  obtain ⟨W', hW', hWq'⟩ := PLDisc.exists_weight_of_mem_convexHull (x := id) (by simpa using hq')
  obtain ⟨hU, hUe⟩ := hW.mono (x := id) hdt
  obtain ⟨hU', hUe'⟩ := hW'.mono (x := id) hdt'
  obtain rfl := h.embedded.weight_eq ht ht' hU hU' (by rw [hUe, hUe', hWq, hWq'])
  by_contra! hdis
  have := hW.sum_eq
  rw [sum_eq_zero fun v hv => hW'.eq_zero v (hdis v hv)] at this
  exact zero_ne_one this

/-- A vertex in an edge is an end of it. -/
theorem mem_edge_of_mem_hull {d : Finset E} (hd : d ∈ edges T') {u : E} (hu : u ∈ vertices T')
    (hud : u ∈ convexHull ℝ (d : Set E)) : u ∈ d := by
  obtain ⟨-, t, ht, hdt⟩ := TriangleSurface.mem_edges.1 hd
  exact h.embedded.mem_of_mem_convexHull ht hdt
    (h.mem_of_mem_hull hu ht (convexHull_mono (coe_subset.2 hdt) hud)) (by simpa using hud)

private theorem side_coord {s : Finset V} (hs : s ∈ K.tets) {σ : Fin 3 → V} (hσ : StrictMono σ)
    (hσs : univ.image σ ⊆ s) {e : Finset V} {r : Fin 3} (her : e = {σ r, σ (r + 1)}) {u : E}
    (hu : u ∈ faceVerts x T' e) :
    hK.coord hs (σ (r + 2)) u = 0 ∧ hK.coord hs (σ r) u + hK.coord hs (σ (r + 1)) u = 1 ∧
      0 < hK.coord hs (σ r) u ∧ 0 < hK.coord hs (σ (r + 1)) u := by
  have hes : e ⊆ s := by
    rw [her]
    exact (by simp [insert_subset_iff] : ({σ r, σ (r + 1)} : Finset V) ⊆ univ.image σ).trans hσs
  have hne : r ≠ r + 1 ∧ r + 2 ≠ r ∧ r + 2 ≠ r + 1 := by clear * - r; revert r; decide
  have he2 : e.card = 2 := by rw [her, card_pair (hσ.injective.ne hne.1)]
  have hout : σ (r + 2) ∉ e := by
    simp [her, hσ.injective.eq_iff, hne.2.1, hne.2.2]
  obtain ⟨-, h1, -⟩ := face_coord hK hs hσ hσs
    (convexHull_mono (Set.image_mono (coe_subset.2 (by rw [her]; simp [insert_subset_iff])))
      (mem_faceVerts.1 hu).2) r
  have h0 := ((hK.mem_convexHull_iff hs hes).1 (mem_faceVerts.1 hu).2).2 _
    (hσs (mem_image_of_mem σ (mem_univ (r + 2)))) hout
  exact ⟨h0, by rw [h0, add_zero] at h1; exact h1, h.coord_pos hs hes he2 hu (by simp [her]),
    h.coord_pos hs hes he2 hu (by simp [her])⟩

private theorem before_eq {s : Finset V} (hs : s ∈ K.tets) {σ : Fin 3 → V} (hσ : StrictMono σ)
    (hσs : univ.image σ ⊆ s) {y z : Finset V × ℤ} (hy : y ∈ edgePoints K x T')
    (hz : z ∈ edgePoints K x T') {r r' : Fin 3} (ey : y.1 = {σ r, σ (r + 1)})
    (ez : z.1 = {σ r', σ (r' + 1)}) :
    before (univ.image σ) y z =
      ind (((r : ℕ) : ℝ) + hK.coord hs (σ (r + 1)) (pointOf x T' y) <
        (r' : ℕ) + hK.coord hs (σ (r' + 1)) (pointOf x T' z)) := by
  obtain ⟨hvu, hku⟩ := pointOf_spec hy
  obtain ⟨hvw, hkw⟩ := pointOf_spec hz
  obtain ⟨-, hu1, hu2, hu3⟩ := h.side_coord hs hσ hσs ey hvu
  obtain ⟨-, hw1, hw2, hw3⟩ := h.side_coord hs hσ hσs ez hvw
  have hk : rimKey (univ.image σ) y < rimKey (univ.image σ) z ↔
      ((r : ℕ) : ℝ) + hK.coord hs (σ (r + 1)) (pointOf x T' y) <
        (r' : ℕ) + hK.coord hs (σ (r' + 1)) (pointOf x T' z) := by
    rw [show y = (({σ r, σ (r + 1)} : Finset V), y.2) from Prod.ext ey rfl,
      show z = (({σ r', σ (r' + 1)} : Finset V), z.2) from Prod.ext ez rfl,
      rimKey_side hσ, rimKey_side hσ, Prod.Lex.toLex_lt_toLex,
      ← Prod.ext ey rfl (y := (({σ r, σ (r + 1)} : Finset V), y.2)),
      ← Prod.ext ez rfl (y := (({σ r', σ (r' + 1)} : Finset V), z.2))]
    rcases lt_trichotomy r r' with hlt | rfl | hlt
    · refine iff_of_true (.inl hlt) ?_
      have : ((r : ℕ) : ℝ) + 1 ≤ (r' : ℕ) := by exact_mod_cast hlt
      linarith
    · simp only [lt_irrefl, false_or, true_and, add_lt_add_iff_left]
      have hsub : ({σ r, σ (r + 1)} : Finset V) ⊆ s := (by simp [insert_subset_iff] :
        ({σ r, σ (r + 1)} : Finset V) ⊆ univ.image σ).trans hσs
      rw [ey] at hvu hku
      rw [ez] at hvw hkw
      rw [← hku, ← hkw]
      by_cases hr : r = 2
      · subst hr
        have hlt : σ (2 + 1) < σ 2 := hσ (by decide)
        rw [pair_comm] at hvu hvw hsub
        simp only [if_true, neg_lt_neg_iff, pair_comm (σ 2)]
        rw [rank_lt_iff hK hs hlt hsub hvw hvu]
        constructor <;> intro <;> linarith
      · have hlt : σ r < σ (r + 1) := hσ (by clear * - hr; revert hr r; decide)
        simp only [if_neg hr]
        exact rank_lt_iff hK hs hlt hsub hvu hvw
    · refine iff_of_false ?_ ?_
      · rintro (h' | ⟨h', -⟩)
        · exact absurd h' (not_lt.2 hlt.le)
        · exact absurd h' (Fin.val_ne_of_ne hlt.ne')
      · have : ((r' : ℕ) : ℝ) + 1 ≤ (r : ℕ) := by exact_mod_cast hlt
        linarith
  simp only [before, ind, hk]

/-- Being later on the rim, by the chart of a free bottom side. -/
private theorem before_eq_chart {s : Finset V} (hs : s ∈ K.tets) {σ : Fin 3 → V}
    (hσ : StrictMono σ) (hσs : univ.image σ ⊆ s) {y z : Finset V × ℤ}
    (hy : y ∈ edgePoints K x T') (hz : z ∈ edgePoints K x T') {r' r j : Fin 3}
    (ey : y.1 = {σ r', σ (r' + 1)}) (ez : z.1 = {σ r, σ (r + 1)}) (hr' : r' ≠ j)
    (hzy : pointOf x T' z ≠ pointOf x T' y) :
    before (univ.image σ) y z =
      (if (chart hK hs σ j (pointOf x T' z)).2 = 0 then 0
        else ind ((chart hK hs σ j (pointOf x T' z)).1 < (chart hK hs σ j (pointOf x T' y)).1) +
          1 + ind (r < j)) + ind (r' < j) := by
  obtain ⟨c0, c1, cp, cp'⟩ := h.side_coord hs hσ hσs ez (pointOf_spec hz).1
  obtain ⟨d0, d1, dp, dp'⟩ := h.side_coord hs hσ hσs ey (pointOf_spec hy).1
  rw [h.before_eq hs hσ hσs hy hz ey ez]
  rcases eq_or_ne r j with rfl | hr
  · rw [if_pos (by exact c0 : (chart hK hs σ r (pointOf x T' z)).2 = 0), zero_add]
    refine congrArg ind (propext ?_)
    rcases hr'.lt_or_gt with hlt | hlt
    · refine iff_of_true ?_ hlt
      have : ((r' : ℕ) : ℝ) + 1 ≤ (r : ℕ) := by exact_mod_cast hlt
      linarith
    · refine iff_of_false ?_ hlt.not_gt
      have : ((r : ℕ) : ℝ) + 1 ≤ (r' : ℕ) := by exact_mod_cast hlt
      linarith
  obtain ⟨z1, z2, -⟩ := chart_upper hK hs hr c0 c1 cp cp'
  obtain ⟨y1, -, -⟩ := chart_upper hK hs hr' d0 d1 dp dp'
  rw [if_neg z2, z1, y1, ind_upper hr' hr ⟨dp', by linarith⟩ ⟨cp', by linarith⟩]
  have hne : ((r' : ℕ) : ℝ) + hK.coord hs (σ (r' + 1)) (pointOf x T' y) ≠
      (r : ℕ) + hK.coord hs (σ (r + 1)) (pointOf x T' z) := by
    intro e
    have hrr : r' = r := by
      rcases lt_trichotomy r' r with hlt | h' | hlt
      · have : ((r' : ℕ) : ℝ) + 1 ≤ (r : ℕ) := by exact_mod_cast hlt
        linarith
      · exact h'
      · have : ((r : ℕ) : ℝ) + 1 ≤ (r' : ℕ) := by exact_mod_cast hlt
        linarith
    subst hrr
    have hm : ({σ r', σ (r' + 1)} : Finset V) ⊆ univ.image σ := by simp [insert_subset_iff]
    obtain ⟨-, -, hcomby⟩ := face_coord hK hs hσ hσs (convexHull_mono
      (Set.image_mono (coe_subset.2 (ey ▸ hm))) (mem_faceVerts.1 (pointOf_spec hy).1).2) r'
    obtain ⟨-, -, hcombz⟩ := face_coord hK hs hσ hσs (convexHull_mono
      (Set.image_mono (coe_subset.2 (ez ▸ hm))) (mem_faceVerts.1 (pointOf_spec hz).1).2) r'
    refine hzy ?_
    have e1 := add_left_cancel e
    rw [← hcomby, ← hcombz, c0, d0, e1, show hK.coord hs (σ r') (pointOf x T' z) =
      hK.coord hs (σ r') (pointOf x T' y) by linarith]
  have hflip : ∀ {a b : ℝ}, a ≠ b → ind (a < b) = ind (b < a) + 1 := fun {a b} hab => by
    rcases hab.lt_or_gt with hlt | hlt <;>
      simp [ind, hlt, hlt.not_gt, CharTwo.add_self_eq_zero]
  rw [hflip hne]
  exact cancel_bottom _ _ _

omit [LinearOrder V] h in
/-- Paths of segments between reachable vertices. -/
private theorem exists_preconnected {F : Finset V} {c u w : faceVerts x T' F}
    (hcu : (faceGraph x T' F).Reachable c u) (p : (faceGraph x T' F).Walk u w) :
    ∃ S : Set E, IsPreconnected S ∧ u.1 ∈ S ∧ w.1 ∈ S ∧
      ∀ q ∈ S, ∃ a b : faceVerts x T' F, (faceGraph x T' F).Reachable c a ∧
        ((a = b ∧ q = a.1) ∨ ((faceGraph x T' F).Adj a b ∧ q ∈ segment ℝ a.1 b.1)) := by
  induction p with
  | @nil u => exact ⟨{u.1}, isPreconnected_singleton, rfl, rfl,
      fun q hq => ⟨u, u, hcu, .inl ⟨rfl, hq⟩⟩⟩
  | @cons u v w huv p ih =>
    obtain ⟨S, hS, hv, hw, hmem⟩ := ih (hcu.trans huv.reachable)
    refine ⟨segment ℝ u.1 v.1 ∪ S,
      IsPreconnected.union v.1 (right_mem_segment ℝ _ _) hv (convex_segment _ _).isPreconnected hS,
      .inl (left_mem_segment ℝ _ _), .inr hw, ?_⟩
    rintro q (hq | hq)
    exacts [⟨u, v, hcu, .inr ⟨huv, hq⟩⟩, hmem q hq]

/-- The arcs on a face do not interleave. -/
theorem before_add_eq_zero {F : Finset V} (hF : F ∈ K.triangles)
    {y₁ y₂ z₁ z₂ : Finset V × ℤ} (hy₁ : y₁ ∈ edgePoints K x T') (hy₂ : y₂ ∈ edgePoints K x T')
    (hz₁ : z₁ ∈ edgePoints K x T') (hz₂ : z₂ ∈ edgePoints K x T') (hy₁F : y₁.1 ⊆ F)
    (hy₂F : y₂.1 ⊆ F) (hz₁F : z₁.1 ⊆ F) (hz₂F : z₂.1 ⊆ F) {a b c d : faceVerts x T' F}
    (ha : a.1 = pointOf x T' y₁) (hb : b.1 = pointOf x T' y₂) (hc : c.1 = pointOf x T' z₁)
    (hd : d.1 = pointOf x T' z₂) (hab : (faceGraph x T' F).Reachable a b) (hne : a ≠ b)
    (hcd : (faceGraph x T' F).Reachable c d) (hac : ¬(faceGraph x T' F).Reachable a c) :
    before F y₁ z₁ + before F y₂ z₁ + before F y₁ z₂ + before F y₂ z₂ = 0 := by
  classical
  obtain ⟨s, hs, hFs, hF3⟩ := K.mem_triangles.1 hF
  obtain ⟨σ, hσ, himg⟩ : ∃ σ : Fin 3 → V, StrictMono σ ∧ univ.image σ = F :=
    ⟨F.orderEmbOfFin hF3, (F.orderEmbOfFin hF3).strictMono, image_orderEmbOfFin_univ F hF3⟩
  subst himg
  set G := faceGraph x T' (univ.image σ)
  have hvert : ∀ {y : Finset V × ℤ}, y ∈ edgePoints K x T' → y.1.card = 2 := fun hy => by
    obtain ⟨_, -, -, h2⟩ := K.mem_edges.1 (mem_edgePoints.1 hy).1
    exact h2
  obtain ⟨r₁, e₁, -⟩ := exists_side hσ hy₁F (hvert hy₁)
  obtain ⟨r₂, e₂, -⟩ := exists_side hσ hy₂F (hvert hy₂)
  obtain ⟨hv₁, -⟩ := pointOf_spec hy₁
  obtain ⟨hv₂, -⟩ := pointOf_spec hy₂
  rw [← ha] at hv₁
  rw [← hb] at hv₂
  obtain ⟨j, hj₁, hj₂⟩ : ∃ j : Fin 3, r₁ ≠ j ∧ r₂ ≠ j := by
    clear * - r₁ r₂; revert r₁ r₂; decide
  have hrim : ∀ {u : faceVerts x T' (univ.image σ)}, OnRim x (univ.image σ) u → G.Reachable a u →
      u = a ∨ u = b := fun {u} hu hau => or_iff_not_imp_left.2 fun hua =>
    (h.existsUnique_end hF a ⟨y₁.1, hy₁F, hvert hy₁, (mem_faceVerts.1 hv₁).2⟩).unique
      ⟨hua, hu, hau⟩ ⟨hne.symm, ⟨y₂.1, hy₂F, hvert hy₂, (mem_faceVerts.1 hv₂).2⟩, hab⟩
  let φ := chart hK hs σ j
  have hinj := chart_injOn hK hs hσ hFs j
  have hpt : ∀ u : faceVerts x T' (univ.image σ),
      u.1 ∈ convexHull ℝ (x '' ((univ.image σ : Finset V) : Set V)) := fun u =>
    (mem_faceVerts.1 u.2).2
  -- the segments of the first arc
  let I := G.edgeFinset.filter fun e => G.Reachable a e.out.1
  have hout : ∀ e ∈ G.edgeFinset, G.Adj e.out.1 e.out.2 := fun e he => by
    rw [SimpleGraph.mem_edgeFinset, ← e.out_eq] at he
    exact he
  have hseg : ∀ u w : faceVerts x T' (univ.image σ), ∀ q ∈ segment ℝ u.1 w.1,
      q ∈ convexHull ℝ (({u.1, w.1} : Finset E) : Set E) ∧
        q ∈ convexHull ℝ (x '' ((univ.image σ : Finset V) : Set V)) := fun u w q hq =>
    ⟨by rw [coe_pair, convexHull_pair]; exact hq,
      (convex_convexHull ℝ _).segment_subset (hpt u) (hpt w) hq⟩
  have hdeg : ∀ v : ℝ × ℝ, ∑ e : I, (ind (φ e.1.out.1 = v) +
      ind (φ e.1.out.2 = v)) = ind (v = φ a) + ind (v = φ b) := by
    intro v
    by_cases hv : ∃ u : faceVerts x T' (univ.image σ), φ u = v
    · obtain ⟨u, rfl⟩ := hv
      have hiff : ∀ w : faceVerts x T' (univ.image σ), φ w = φ u ↔ w = u := fun w =>
        ⟨fun e => Subtype.ext (hinj (hpt w) (hpt u) e), fun e => by rw [e]⟩
      rw [sum_coe_sort I fun e => ind (φ e.out.1 = φ u) + ind (φ e.out.2 = φ u)]
      simp only [hiff]
      rw [sum_ind_ends G a u]
      simp only [eq_comm (a := φ u.1), hiff]
      rcases h.degree_faceGraph_eq hF u with ⟨hd1, hr⟩ | ⟨hd2, hr⟩
      · by_cases hu : G.Reachable a u
        · rcases hrim hr hu with rfl | rfl <;> simp [hu, hd1, ind, hne, hne.symm, G]
        · have h1 : u ≠ a := fun e => hu (e ▸ SimpleGraph.Reachable.refl _)
          have h2 : u ≠ b := fun e => hu (e ▸ hab)
          simp [hu, ind, h1.symm, h2.symm]
      · have h1 : u ≠ a := fun e => hr (e ▸ ⟨y₁.1, hy₁F, hvert hy₁, (mem_faceVerts.1 hv₁).2⟩)
        have h2 : u ≠ b := fun e => hr (e ▸ ⟨y₂.1, hy₂F, hvert hy₂, (mem_faceVerts.1 hv₂).2⟩)
        simp [hd2, ind, h1.symm, h2.symm, G, show (2 : ZMod 2) = 0 from rfl]
    · push Not at hv
      rw [sum_eq_zero fun e _ => by simp [ind, hv]]
      simp [ind, Ne.symm (hv a), Ne.symm (hv b)]
  have hupper : ∀ {y : Finset V × ℤ} {r : Fin 3}, y ∈ edgePoints K x T' →
      y.1 = {σ r, σ (r + 1)} → r ≠ j →
      (φ (pointOf x T' y)).1 = ((r : ℕ) : ℝ) + hK.coord hs (σ (r + 1)) (pointOf x T' y) - (j : ℕ) +
        (if r < j then 2 else -1) ∧ (φ (pointOf x T' y)).2 ≠ 0 ∧
      ((φ (pointOf x T' y)).2 = (φ (pointOf x T' y)).1 ∨
        (φ (pointOf x T' y)).1 + (φ (pointOf x T' y)).2 = 2) := fun hy ey hr => by
    obtain ⟨c0, c1, cp, cp'⟩ := h.side_coord hs hσ hFs ey (pointOf_spec hy).1
    exact chart_upper hK hs hr c0 c1 cp cp'
  obtain ⟨-, -, hpU⟩ := hupper hy₁ e₁ hj₁
  obtain ⟨-, -, hpU'⟩ := hupper hy₂ e₂ hj₂
  rw [← ha] at hpU
  rw [← hb] at hpU'
  -- no segment of the first arc meets the bottom side
  have hbot : ∀ e : I, ∀ q ∈ segment ℝ (φ e.1.out.1) (φ e.1.out.2), q.2 ≠ 0 := by
    rintro ⟨e, he⟩ _ hq h0
    rw [← image_segment] at hq
    obtain ⟨q, hq, rfl⟩ := hq
    obtain ⟨heG, hea⟩ := mem_filter.1 he
    obtain ⟨hqd, hqF⟩ := hseg _ _ q hq
    have hqe : q ∈ convexHull ℝ (x '' ((({σ j, σ (j + 1)} : Finset V) : Set V))) := by
      refine (hK.mem_convexHull_iff hs ((by simp [insert_subset_iff] :
        ({σ j, σ (j + 1)} : Finset V) ⊆ univ.image σ).trans hFs)).2
        ⟨((hK.mem_convexHull_iff hs hFs).1 hqF).1, fun v hv hve => ?_⟩
      by_cases hvF : v ∈ univ.image σ
      · obtain ⟨i, -, rfl⟩ := mem_image.1 hvF
        simp only [mem_insert, mem_singleton, hσ.injective.eq_iff, not_or] at hve
        obtain rfl : i = j + 2 := by clear * - hve; revert hve i j; decide
        simpa [φ, chart_apply] using h0
      · exact ((hK.mem_convexHull_iff hs hFs).1 hqF).2 v hv hvF
    have hne' : σ j ≠ σ (j + 1) := hσ.injective.ne (by clear * - j; revert j; decide)
    have hed : ({(e.out.1 : E), (e.out.2 : E)} : Finset E) ∈ edges T' := hout e heG
    obtain ⟨-, t, ht, hdt⟩ := TriangleSurface.mem_edges.1 hed
    have hqT : q ∈ support T :=
      h.support_eq ▸ mem_support.2 ⟨t, ht, convexHull_mono (coe_subset.2 hdt) hqd⟩
    have hsub : ({σ j, σ (j + 1)} : Finset V) ⊆ s := (by simp [insert_subset_iff] :
        ({σ j, σ (j + 1)} : Finset V) ⊆ univ.image σ).trans hFs
    have hqV := h.mem_vertices_of_mem_edge hs hsub (card_pair hne') hqT hqe
    have hor : q = e.out.1 ∨ q = e.out.2 := by simpa using h.mem_edge_of_mem_hull hed hqV hqd
    obtain ⟨u, hu, hau⟩ : ∃ u : faceVerts x T' (univ.image σ), u.1 = q ∧ G.Reachable a u := by
      rcases hor with rfl | rfl
      exacts [⟨_, rfl, hea⟩, ⟨_, rfl, hea.trans (hout e heG).reachable⟩]
    subst hu
    have hbad : ∀ {y : Finset V × ℤ} {r : Fin 3}, y ∈ edgePoints K x T' →
        y.1 = {σ r, σ (r + 1)} → r ≠ j → u.1 ≠ pointOf x T' y := fun hy ey hr e' => by
      refine (hupper hy ey hr).2.1 ?_
      rw [← e']
      exact h0
    rcases hrim ⟨_, by simp [insert_subset_iff], card_pair hne', hqe⟩ hau with rfl | rfl
    exacts [hbad hy₁ e₁ hj₁ ha, hbad hy₂ e₂ hj₂ hb]
  obtain ⟨p⟩ := hcd
  obtain ⟨S, hS, hcS, hdS, hmem⟩ := exists_preconnected (SimpleGraph.Reachable.refl c) p
  have hSF : ∀ q ∈ S, q ∈ convexHull ℝ (x '' ((univ.image σ : Finset V) : Set V)) := fun q hq => by
    obtain ⟨u, w, -, ⟨-, rfl⟩ | ⟨-, hq⟩⟩ := hmem q hq
    exacts [hpt u, (hseg u w q hq).2]
  have hoff : ∀ q' ∈ φ '' S, ∀ e : I,
      q' ∉ segment ℝ (φ e.1.out.1) (φ e.1.out.2) := by
    rintro _ ⟨q, hq, rfl⟩ ⟨e, he⟩ hq'
    rw [← image_segment] at hq'
    obtain ⟨q', hq', hqq⟩ := hq'
    obtain ⟨hqd, hqF⟩ := hseg _ _ q' hq'
    obtain rfl := hinj hqF (hSF q hq) hqq
    obtain ⟨heG, hea⟩ := mem_filter.1 he
    obtain ⟨u, w, hcu, hor⟩ := hmem q' hq
    have hd₁ : ({(e.out.1 : E), (e.out.2 : E)} : Finset E) ∈ edges T' := hout e heG
    have hcomm : ∃ v : faceVerts x T' (univ.image σ), G.Reachable c v ∧
        (v = e.out.1 ∨ v = e.out.2) := by
      rcases hor with ⟨-, rfl⟩ | ⟨huw, hquw⟩
      · have := h.mem_edge_of_mem_hull hd₁ (mem_faceVerts.1 u.2).1 hqd
        simp only [mem_insert, mem_singleton] at this
        exact ⟨u, hcu, this.imp Subtype.ext Subtype.ext⟩
      · obtain ⟨v, hv1, hv2⟩ := h.exists_common_end hd₁ huw hqd (hseg u w q' hquw).1
        simp only [mem_insert, mem_singleton] at hv1 hv2
        rcases hv2 with rfl | rfl
        exacts [⟨u, hcu, hv1.imp Subtype.ext Subtype.ext⟩,
          ⟨w, hcu.trans huw.reachable, hv1.imp Subtype.ext Subtype.ext⟩]
    obtain ⟨v, hcv, hv⟩ := hcomm
    refine hac ((?_ : G.Reachable a v).trans hcv.symm)
    rcases hv with rfl | rfl
    exacts [hea, hea.trans (hout e heG).reachable]
  have hrimZ : ∀ {y : Finset V × ℤ}, y ∈ edgePoints K x T' → y.1 ⊆ univ.image σ →
      (φ (pointOf x T' y)).2 = 0 ∨ (φ (pointOf x T' y)).2 = (φ (pointOf x T' y)).1 ∨
        (φ (pointOf x T' y)).1 + (φ (pointOf x T' y)).2 = 2 := fun hy hyF => by
    obtain ⟨r, ey, -⟩ := exists_side hσ hyF (hvert hy)
    rcases eq_or_ne r j with rfl | hr
    · exact .inl (h.side_coord hs hσ hFs ey (pointOf_spec hy).1).1
    · exact .inr (hupper hy ey hr).2.2
  have hplanar := rimCount_eq
    (f := fun e : I => φ e.1.out.1) (g := fun e : I => φ e.1.out.2)
    (fun e => ⟨chart_mem_model hK hs hσ hFs (hpt _) j, chart_mem_model hK hs hσ hFs (hpt _) j⟩)
    hdeg hpU hpU' (fun e => hne (Subtype.ext (hinj (hpt a) (hpt b) e))) hbot
    (hS.image φ φ.continuous_of_finiteDimensional.continuousOn)
    (fun q ⟨z, hz, e⟩ => e ▸ chart_mem_model hK hs hσ hFs (hSF z hz) j) hoff
    ⟨c.1, hcS, rfl⟩ ⟨d.1, hdS, rfl⟩ (hc ▸ hrimZ hz₁ hz₁F) (hd ▸ hrimZ hz₂ hz₂F)
  -- the count on the rim is the count right of a point, up to a constant
  have hkey : ∀ {z : Finset V × ℤ}, z ∈ edgePoints K x T' → z.1 ⊆ univ.image σ →
      pointOf x T' z ≠ a.1 → pointOf x T' z ≠ b.1 →
      before (univ.image σ) y₁ z + before (univ.image σ) y₂ z =
        rimCount (φ a) (φ b) (φ (pointOf x T' z)) + (ind (r₁ < j) + ind (r₂ < j)) := by
    intro z hz hzF hza hzb
    obtain ⟨r, ez, -⟩ := exists_side hσ hzF (hvert hz)
    obtain ⟨c0, c1, cp, cp'⟩ := h.side_coord hs hσ hFs ez (pointOf_spec hz).1
    rw [ha, hb] at *
    rw [h.before_eq_chart hs hσ hFs hy₁ hz e₁ ez hj₁ hza,
      h.before_eq_chart hs hσ hFs hy₂ hz e₂ ez hj₂ hzb, rimCount]
    split_ifs
    · ring
    · generalize ind ((φ (pointOf x T' z)).1 < (φ (pointOf x T' y₁)).1) = p
      generalize ind ((φ (pointOf x T' z)).1 < (φ (pointOf x T' y₂)).1) = q
      generalize ind (r < j) = k
      generalize ind (r₁ < j) = m
      generalize ind (r₂ < j) = n
      revert p q k m n; decide
  have hca : c.1 ≠ a.1 := fun e => hac (by rw [Subtype.ext e])
  have hcb : c.1 ≠ b.1 := fun e => hac (Subtype.ext e ▸ hab)
  have hda : d.1 ≠ a.1 := fun e => hac (by
    have := (⟨p⟩ : G.Reachable c d); rw [Subtype.ext e] at this; exact SimpleGraph.Reachable.symm this)
  have hdb : d.1 ≠ b.1 := fun e => hac (by
    have := (⟨p⟩ : G.Reachable c d); rw [Subtype.ext e] at this; exact hab.trans
      (SimpleGraph.Reachable.symm this))
  rw [add_assoc, hkey hz₁ hz₁F (hc ▸ hca) (hc ▸ hcb), hkey hz₂ hz₂F (hd ▸ hda) (hd ▸ hdb),
    ← hc, ← hd, hplanar]
  exact CharTwo.add_self_eq_zero _

end IsCutDisc

end Canon.DiscPattern
