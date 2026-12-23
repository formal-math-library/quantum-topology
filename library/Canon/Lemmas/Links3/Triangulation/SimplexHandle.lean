/-
The handles of a triangulation in the coordinates of the tetrahedra.
-/
import Canon.Lemmas.NormalSurfaces.Closing.Cells
import Canon.Published3.Triangulation.SimplexHandle

/-!
# Handles in coordinates

What the handles of vertices, edges and triangles are in barycentric coordinates: the balls, columns
and plates of `Canon.Lemmas.NormalSurfaces.Closing.Cells`.

## Main results

* `Published3.mk_mem_simplexHandle_iff`: membership is read in each tetrahedron.
* `Published3.simplexHandle_singleton`, `Published3.simplexHandle_pair`,
  `Published3.simplexHandle_compl`: the handles of vertices, edges and triangles.
-/

open Set TetrahedralGluing NormalSurfaces

namespace Published3

/-- The distance of a point from a face. -/
theorem sum_compl_eq (y : stdSimplex ℝ (Fin 4)) (E : Finset (Fin 4)) :
    ∑ i ∈ Eᶜ, (y : Fin 4 → ℝ) i = 1 - ∑ i ∈ E, (y : Fin 4 → ℝ) i := by
  rw [eq_sub_iff_add_eq', Finset.sum_add_sum_compl]
  exact y.2.2

/-- The coordinates at the corners of a face are positive on its handle. -/
theorem pos_of_mem_handlePart {F : Finset (Fin 4)} {y : stdSimplex ℝ (Fin 4)}
    (hy : y ∈ handlePart F) {i : Fin 4} (hi : i ∈ F) : 0 < (y : Fin 4 → ℝ) i := by
  have h1 := hy.1
  have h2 := hy.2 _ (Finset.erase_ssubset hi)
  have hc : F.card = (F.erase i).card + 1 := (Finset.card_erase_add_one hi).symm
  rw [sum_compl_eq] at h1 h2
  rw [← Finset.add_sum_erase F _ hi, hc, pow_succ] at h1
  have : (0 : ℝ) < (1 / 4) ^ (F.erase i).card := by positivity
  linarith

universe u

variable {τ : Type u} (g : TetrahedralGluing τ)

/-- A face seen from the other side of a face that contains it. -/
theorem simplexSet_map_subset {t : τ} {a : Fin 4} {E : Finset (Fin 4)} (ha : a ∉ E) :
    g.simplexSet t E ⊆
      g.simplexSet (g.partner (t, a)).1 (E.map (g.vertexMap (t, a)).toEmbedding) := by
  rintro _ ⟨y, hy, rfl⟩
  refine ⟨relabelPoint (g.vertexMap (t, a))⁻¹ y, fun i hi => ?_, ?_⟩
  · rw [relabelPoint_apply]
    refine hy _ fun h => hi (Finset.mem_map.2 ⟨_, h, ?_⟩)
    simp
  · exact (Quot.sound ⟨a, hy a ha, rfl, fun c => by simp⟩).symm

/-- A face seen from the other side of a face that contains it. -/
theorem simplexSet_map {t : τ} {a : Fin 4} {E : Finset (Fin 4)} (ha : a ∉ E) :
    g.simplexSet (g.partner (t, a)).1 (E.map (g.vertexMap (t, a)).toEmbedding) =
      g.simplexSet t E := by
  refine Subset.antisymm ?_ (simplexSet_map_subset g ha)
  refine (simplexSet_map_subset g (a := (g.partner (t, a)).2) fun h => ?_).trans ?_
  · obtain ⟨b, hb, e⟩ := Finset.mem_map.1 h
    rw [← g.vertexMap_self (t, a)] at e
    obtain rfl : b = a := (g.vertexMap (t, a)).injective e
    exact ha hb
  · rw [Prod.mk.eta, g.partner_partner, g.vertexMap_partner, Finset.map_map]
    refine (congrArg (g.simplexSet t) ?_).subset
    ext c
    simp

/-- Glued points share the handles. -/
theorem glued_mem_handle {t : τ} {F : Finset (Fin 4)} :
    ∀ p ∈ {p : Σ _ : τ, stdSimplex ℝ (Fin 4) |
        ∃ E, g.simplexSet p.1 E = g.simplexSet t F ∧ p.2 ∈ handlePart E},
      ∀ q, g.Glued p q → q ∈ {p : Σ _ : τ, stdSimplex ℝ (Fin 4) |
        ∃ E, g.simplexSet p.1 E = g.simplexSet t F ∧ p.2 ∈ handlePart E} := by
  rintro p ⟨E, hE, hy⟩ q ⟨a, ha, hq, hc⟩
  have haE : a ∉ E := fun h => (pos_of_mem_handlePart hy h).ne' ha
  obtain ⟨s, z⟩ := q
  obtain rfl : (g.partner (p.1, a)).1 = s := hq
  refine ⟨_, (simplexSet_map g haE).trans hE, ?_⟩
  have hsum : ∀ D : Finset (Fin 4),
      ∑ i ∈ (D.map (g.vertexMap (p.1, a)).toEmbedding)ᶜ, (z : Fin 4 → ℝ) i =
        ∑ i ∈ Dᶜ, (p.2 : Fin 4 → ℝ) i := fun D => by
    rw [sum_compl_eq, sum_compl_eq, Finset.sum_map]
    exact congrArg _ (Finset.sum_congr rfl fun i _ => hc i)
  refine ⟨by rw [hsum, Finset.card_map]; exact hy.1, fun D hD => ?_⟩
  obtain ⟨D, rfl⟩ : ∃ D' : Finset (Fin 4), D'.map (g.vertexMap (p.1, a)).toEmbedding = D :=
    ⟨D.map (g.vertexMap (p.1, a)).symm.toEmbedding, by
      rw [Finset.map_map]
      ext c
      simp⟩
  rw [hsum, Finset.card_map]
  exact hy.2 D (Finset.map_ssubset_map.1 hD)

variable {g}

/-- **Membership in a handle is read in each tetrahedron.** -/
theorem mk_mem_simplexHandle_iff {t s : τ} {F : Finset (Fin 4)} {y : stdSimplex ℝ (Fin 4)} :
    Quot.mk g.Glued ⟨s, y⟩ ∈ simplexHandle g t F ↔
      ∃ E, g.simplexSet s E = g.simplexSet t F ∧ y ∈ handlePart E := by
  constructor
  · rintro ⟨s', E, hE, z, hz, e⟩
    exact mem_of_mk_eq (glued_mem_handle g) (p := ⟨s', z⟩) ⟨E, hE, hz⟩ e
  · rintro ⟨E, hE, hy⟩
    exact ⟨s, E, hE, y, hy, rfl⟩

/-- Points with one image have equally many coordinates different from zero. -/
theorem card_support_eq {p q : Σ _ : τ, stdSimplex ℝ (Fin 4)}
    (h : Quot.mk g.Glued p = Quot.mk g.Glued q) :
    (Finset.univ.filter fun i => (p.2 : Fin 4 → ℝ) i ≠ 0).card =
      (Finset.univ.filter fun i => (q.2 : Fin 4 → ℝ) i ≠ 0).card := by
  refine mem_of_mk_eq (S := {q : Σ _ : τ, stdSimplex ℝ (Fin 4) |
    (Finset.univ.filter fun i => (p.2 : Fin 4 → ℝ) i ≠ 0).card =
      (Finset.univ.filter fun i => (q.2 : Fin 4 → ℝ) i ≠ 0).card}) (fun r hr s ⟨a, _, _, hc⟩ => ?_)
    rfl h
  refine (show _ = _ from hr).trans (Finset.card_equiv (g.vertexMap (r.1, a)) fun i => ?_)
  simp [hc]

/-- The middle of a face. -/
noncomputable def faceCentre {E : Finset (Fin 4)} (hE : E.Nonempty) : stdSimplex ℝ (Fin 4) :=
  ⟨fun i => if i ∈ E then (E.card : ℝ)⁻¹ else 0, fun i => by positivity, by
    rw [Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, nsmul_eq_mul]
    exact mul_inv_cancel₀ (Nat.cast_ne_zero.2 hE.card_pos.ne')⟩

/-- The coordinates of the middle of a face that do not vanish. -/
theorem faceCentre_ne_zero_iff {E : Finset (Fin 4)} (hE : E.Nonempty) (i : Fin 4) :
    (faceCentre hE : Fin 4 → ℝ) i ≠ 0 ↔ i ∈ E := by
  change (if i ∈ E then (E.card : ℝ)⁻¹ else 0) ≠ 0 ↔ i ∈ E
  split_ifs with h
  · exact iff_of_true (inv_ne_zero (Nat.cast_ne_zero.2 hE.card_pos.ne')) h
  · exact iff_of_false (fun h0 => h0 rfl) h

/-- Faces with one image have equally many corners. -/
theorem card_le_of_simplexSet_subset {t s : τ} {E F : Finset (Fin 4)}
    (h : g.simplexSet s E ⊆ g.simplexSet t F) : E.card ≤ F.card := by
  rcases E.eq_empty_or_nonempty with rfl | hE
  · simp
  obtain ⟨w, hw, e⟩ := h ⟨faceCentre hE, fun i hi => by
    by_contra h0
    exact hi ((faceCentre_ne_zero_iff hE i).1 h0), rfl⟩
  have hc := card_support_eq e
  rw [show (Finset.univ.filter fun i => (faceCentre hE : Fin 4 → ℝ) i ≠ 0) = E by
    ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, faceCentre_ne_zero_iff]] at hc
  rw [← hc]
  exact Finset.card_le_card fun i hi => by
    by_contra h0
    exact (Finset.mem_filter.1 hi).2 (hw i h0)

/-- Faces with one image have equally many corners. -/
theorem card_eq_of_simplexSet_eq {t s : τ} {E F : Finset (Fin 4)}
    (h : g.simplexSet s E = g.simplexSet t F) : E.card = F.card :=
  le_antisymm (card_le_of_simplexSet_subset h.le) (card_le_of_simplexSet_subset h.ge)

/-- Closeness to a vertex in coordinates. -/
theorem mem_handlePart_singleton_iff {y : stdSimplex ℝ (Fin 4)} {a : Fin 4} :
    y ∈ handlePart {a} ↔ 3 / 4 ≤ (y : Fin 4 → ℝ) a := by
  rw [handlePart, mem_ofPred_eq, sum_compl_eq, Finset.sum_singleton, Finset.card_singleton, pow_one]
  refine ⟨fun h => by linarith [h.1], fun h => ⟨by linarith, fun E hE => ?_⟩⟩
  rw [Finset.ssubset_singleton_iff.1 hE, sum_compl_eq]
  simp

/-- Closeness to an edge in coordinates. -/
theorem mem_handlePart_pair_iff {y : stdSimplex ℝ (Fin 4)} {i j : Fin 4} (hij : i ≠ j) :
    y ∈ handlePart {i, j} ↔ (y : Fin 4 → ℝ) i ≤ 3 / 4 ∧ (y : Fin 4 → ℝ) j ≤ 3 / 4 ∧
      15 / 16 ≤ (y : Fin 4 → ℝ) i + (y : Fin 4 → ℝ) j := by
  have hsub : ∀ i j : Fin 4, i ≠ j → ∀ E, E ⊂ ({i, j} : Finset (Fin 4)) →
      E = ∅ ∨ E = {i} ∨ E = {j} := by decide
  rw [handlePart, mem_ofPred_eq, sum_compl_eq, Finset.sum_pair hij, Finset.card_pair hij]
  constructor
  · rintro ⟨h1, h2⟩
    have hi := h2 {i} (by simp [Finset.ssubset_iff_subset_ne, Finset.ext_iff, hij.symm])
    have hj := h2 {j} (by simp [Finset.ssubset_iff_subset_ne, Finset.ext_iff, hij])
    simp only [sum_compl_eq, Finset.sum_singleton, Finset.card_singleton] at hi hj
    refine ⟨?_, ?_, ?_⟩ <;> linarith
  · rintro ⟨hi, hj, h⟩
    refine ⟨by linarith, fun E hE => ?_⟩
    rcases hsub i j hij E hE with rfl | rfl | rfl <;> simp only [sum_compl_eq,
      Finset.sum_singleton, Finset.card_singleton, Finset.sum_empty, Finset.card_empty] <;> linarith

/-- Closeness to a triangle in coordinates. -/
theorem mem_handlePart_compl_iff {y : stdSimplex ℝ (Fin 4)} {a : Fin 4} :
    y ∈ handlePart {a}ᶜ ↔ y ∈ plateHalf a := by
  have hsub : ∀ (a : Fin 4) (E : Finset (Fin 4)), E ⊂ {a}ᶜ →
      E = ∅ ∨ (∃ b, b ≠ a ∧ E = {b}) ∨ ∃ b, b ≠ a ∧ E = {a, b}ᶜ := by decide
  have hcard : ∀ a b : Fin 4, b ≠ a → ({a, b}ᶜ : Finset (Fin 4)).card = 2 := by decide
  have hss : ∀ a b : Fin 4, b ≠ a → ({b} : Finset (Fin 4)) ⊂ {a}ᶜ ∧
    ({a, b}ᶜ : Finset (Fin 4)) ⊂ {a}ᶜ := by decide
  rw [handlePart, mem_ofPred_eq, compl_compl, Finset.sum_singleton,
    show ({a}ᶜ : Finset (Fin 4)).card = 3 by simp [Finset.card_compl], plateHalf, mem_ofPred_eq,
    mem_crushedCore_iff]
  have h0 : ∀ c, 0 ≤ (y : Fin 4 → ℝ) c := y.2.1
  constructor
  · rintro ⟨h1, h2⟩
    have hs : ∀ b, b ≠ a → (y : Fin 4 → ℝ) b ≤ 3 / 4 := fun b hb => by
      have := h2 _ (hss a b hb).1
      rw [sum_compl_eq, Finset.sum_singleton, Finset.card_singleton] at this
      linarith
    have hp : ∀ b, b ≠ a → 1 / 16 ≤ (y : Fin 4 → ℝ) a + (y : Fin 4 → ℝ) b := fun b hb => by
      have := h2 _ (hss a b hb).2
      rw [compl_compl, Finset.sum_pair hb.symm, hcard a b hb] at this
      linarith
    refine ⟨⟨fun b => ?_, fun i j hij => ?_⟩, by linarith⟩
    · rcases eq_or_ne b a with rfl | hb
      · linarith
      · exact hs b hb
    · rcases eq_or_ne i a with rfl | hi
      · exact hp j hij.symm
      rcases eq_or_ne j a with rfl | hj
      · linarith [hp i hi]
      obtain ⟨c, d, hic, hid, hjc, hjd, hcd, he⟩ := exists_others i j hij
      have hsum := add_four_eq_one y hij hic hid hjc hjd hcd
      rcases he a with rfl | rfl | rfl | rfl
      · exact absurd rfl hi
      · exact absurd rfl hj
      · linarith [hs d hcd.symm]
      · linarith [hs c hcd]
  · rintro ⟨⟨h1, h2⟩, h3⟩
    refine ⟨by linarith, fun E hE => ?_⟩
    rcases hsub a E hE with rfl | ⟨b, hb, rfl⟩ | ⟨b, hb, rfl⟩
    · simp only [sum_compl_eq, Finset.sum_empty, Finset.card_empty]
      linarith
    · rw [sum_compl_eq, Finset.sum_singleton, Finset.card_singleton]
      linarith [h1 b]
    · rw [compl_compl, Finset.sum_pair hb.symm, hcard a b hb]
      linarith [h2 a b hb.symm]

/-- A face with one corner is a vertex. -/
theorem simplexSet_singleton (t : τ) (a : Fin 4) : g.simplexSet t {a} = {g.vertex t a} := by
  have h : {x : stdSimplex ℝ (Fin 4) | ∀ i ∉ ({a} : Finset (Fin 4)), (x : Fin 4 → ℝ) i = 0} =
      {⟨Pi.single a 1, single_mem_stdSimplex ℝ a⟩} := by
    ext x
    simp only [mem_ofPred_eq, mem_singleton_iff, Finset.mem_singleton]
    constructor
    · intro h
      have hx : ∑ i, (x : Fin 4 → ℝ) i = 1 := x.2.2
      rw [Finset.sum_eq_single a (fun i _ hi => h i hi) (by simp)] at hx
      ext i
      rcases eq_or_ne i a with rfl | hi
      · simpa using hx
      · simpa [hi] using h i hi
    · rintro rfl i hi
      simp [hi]
  rw [TetrahedralGluing.simplexSet, h, image_singleton]
  rfl

section

variable {τ : Type} {g : TetrahedralGluing τ}

/-- Faces with two corners have one image when they are one edge. -/
theorem simplexSet_pair_eq_iff {t s : τ} {i j k l : Fin 4} (hij : i ≠ j) (hkl : k ≠ l) :
    g.simplexSet s {k, l} = g.simplexSet t {i, j} ↔
      g.endPair (s, k, l) = g.endPair (t, i, j) ∨ g.endPair (s, l, k) = g.endPair (t, i, j) := by
  have key : ∀ {s t : τ} {k l i j : Fin 4}, g.endPair (s, k, l) = g.endPair (t, i, j) →
      g.simplexSet s {k, l} = g.simplexSet t {i, j} := fun {s t k l i j} h =>
    congrArg (Quot.lift (r := g.PairGlued) (fun x => g.simplexSet x.1 {x.2.1, x.2.2})
      fun x y ⟨a, hi, hj, e⟩ => by
        subst e
        rw [← simplexSet_map g (t := x.1) (a := a) (E := {x.2.1, x.2.2}) (by simp [hi, hj])]
        simp) h
  refine ⟨fun h => ?_, fun h => h.elim key fun h => ?_⟩
  · -- a point that tells the two ends apart
    let y : stdSimplex ℝ (Fin 4) := ⟨fun c => if c = i then 1 / 3 else if c = j then 2 / 3 else 0,
      fun c => by dsimp only; split_ifs <;> norm_num, by
        rw [← Finset.sum_subset (Finset.subset_univ {i, j}) (fun c _ hc => by
          simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
          simp [hc.1, hc.2]), Finset.sum_pair hij]
        simp only [if_true, if_neg hij.symm]
        norm_num⟩
    have hy : ∀ c, (y : Fin 4 → ℝ) c = if c = i then 1 / 3 else if c = j then 2 / 3 else 0 :=
      fun _ => rfl
    obtain ⟨z, hz, e⟩ := h.ge ⟨y, fun c hc => by
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hc
      rw [hy, if_neg hc.1, if_neg hc.2], rfl⟩
    obtain ⟨u, v, huv, hC, hu, hv⟩ := mem_of_mk_eq (S := {q : Σ _ : τ, stdSimplex ℝ (Fin 4) |
      ∃ u v, u ≠ v ∧ g.endPair (q.1, u, v) = g.endPair (t, i, j) ∧ (q.2 : Fin 4 → ℝ) u = 1 / 3 ∧
        (q.2 : Fin 4 → ℝ) v = 2 / 3}) (fun p hp q ⟨a, ha, hq, hc⟩ => by
        obtain ⟨u, v, huv, hC, hu, hv⟩ := hp
        refine ⟨g.vertexMap (p.1, a) u, g.vertexMap (p.1, a) v,
          (g.vertexMap (p.1, a)).injective.ne huv, ?_, (hc u).trans hu, (hc v).trans hv⟩
        rw [← hq, g.endPair_map (fun e => by rw [← e, ha] at hu; norm_num at hu)
          (fun e => by rw [← e, ha] at hv; norm_num at hv), hC])
      (p := ⟨t, y⟩) ⟨i, j, hij, rfl, by simp [hy], by simp [hy, hij.symm]⟩ e.symm
    have hmem : ∀ c, (z : Fin 4 → ℝ) c ≠ 0 → c = k ∨ c = l := fun c hc => by
      by_contra h0
      exact hc (hz c (by simpa using h0))
    have hu' := hmem u (by rw [show (z : Fin 4 → ℝ) u = 1 / 3 from hu]; norm_num)
    have hv' := hmem v (by rw [show (z : Fin 4 → ℝ) v = 2 / 3 from hv]; norm_num)
    rcases hu' with rfl | rfl <;> rcases hv' with rfl | rfl
    exacts [absurd rfl huv, .inl hC, .inr hC, absurd rfl huv]
  · rw [Finset.pair_comm]
    exact key h

/-- The handle of a vertex is a ball around it. -/
theorem simplexHandle_singleton (t : τ) (a : Fin 4) :
    simplexHandle g t {a} = vertexBall g (g.vertex t a) := by
  ext p
  obtain ⟨⟨s, y⟩, rfl⟩ := Quot.exists_rep p
  rw [mk_mem_simplexHandle_iff, vertexBall, mk_mem_glueImage_iff g (glued_mem_vertexPart g)]
  constructor
  · rintro ⟨E, hE, hy⟩
    obtain ⟨b, rfl⟩ := Finset.card_eq_one.1 ((card_eq_of_simplexSet_eq hE).trans (by simp))
    rw [simplexSet_singleton, simplexSet_singleton, singleton_eq_singleton_iff] at hE
    exact ⟨b, hE, mem_handlePart_singleton_iff.1 hy⟩
  · rintro ⟨b, hb, hy⟩
    refine ⟨{b}, ?_, mem_handlePart_singleton_iff.2 hy⟩
    rw [simplexSet_singleton, simplexSet_singleton]
    exact congrArg _ hb

/-- The handle of an edge is the column along it. -/
theorem simplexHandle_pair (t : τ) {i j : Fin 4} (hij : i ≠ j) :
    simplexHandle g t {i, j} = edgeColumn g (g.endPair (t, i, j)) := by
  ext p
  obtain ⟨⟨s, y⟩, rfl⟩ := Quot.exists_rep p
  rw [mk_mem_simplexHandle_iff, edgeColumn, mk_mem_glueImage_iff g (glued_mem_columnPart g)]
  constructor
  · rintro ⟨E, hE, hy⟩
    obtain ⟨k, l, hkl, rfl⟩ := Finset.card_eq_two.1
      ((card_eq_of_simplexSet_eq hE).trans (Finset.card_pair hij))
    obtain ⟨hk, hl, hs⟩ := (mem_handlePart_pair_iff hkl).1 hy
    rcases (simplexSet_pair_eq_iff hij hkl).1 hE with h | h
    · exact ⟨k, l, hkl, h, hk, hl, hs⟩
    · exact ⟨l, k, hkl.symm, h, hl, hk, by rwa [add_comm]⟩
  · rintro ⟨k, l, hkl, hC, hk, hl, hs⟩
    exact ⟨{k, l}, (simplexSet_pair_eq_iff hij hkl).2 (.inl hC),
      (mem_handlePart_pair_iff hkl).2 ⟨hk, hl, hs⟩⟩

/-- Faces with three corners have one image when they are one triangle. -/
theorem simplexSet_compl_eq_iff {t s : τ} {a b : Fin 4} :
    g.simplexSet s {b}ᶜ = g.simplexSet t {a}ᶜ ↔ (s, b) = (t, a) ∨ (s, b) = g.partner (t, a) := by
  have hne : ({a}ᶜ : Finset (Fin 4)).Nonempty := Finset.card_pos.1 (by simp [Finset.card_compl])
  constructor
  · intro h
    obtain ⟨z, hz, e⟩ := h.ge ⟨faceCentre hne, fun i hi => by
      by_contra h0
      exact hi ((faceCentre_ne_zero_iff hne i).1 h0), rfl⟩
    have hb : (z : Fin 4 → ℝ) b = 0 := hz b (by simp)
    have hy : ∀ c, (faceCentre hne : Fin 4 → ℝ) c = 0 → c = a := fun c hc => by
      by_contra h0
      exact (faceCentre_ne_zero_iff hne c).2 (by simpa using h0) hc
    rcases eq_or_mate_of_mk_eq g hy e.symm with ⟨rfl, rfl⟩ | ⟨hs, hc⟩
    · exact .inl (Prod.ext rfl (hy b hb))
    · refine .inr (Prod.ext hs.symm ?_)
      obtain ⟨c, rfl⟩ := (g.vertexMap (t, a)).surjective b
      rw [hy c ((hc c).symm.trans hb)]
      exact g.vertexMap_self (t, a)
  · rintro (h | h)
    · obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
      rfl
    · rw [← simplexSet_map g (t := t) (a := a) (E := {a}ᶜ) (by simp),
        show s = (g.partner (t, a)).1 from congrArg Prod.fst h,
        show b = g.vertexMap (t, a) a from (congrArg Prod.snd h).trans (g.vertexMap_self _).symm]
      congr 1
      ext c
      simp [Equiv.symm_apply_eq]

/-- The handle of a triangle is the plate on it. -/
theorem simplexHandle_compl [DecidableEq τ] (t : τ) (a : Fin 4) :
    simplexHandle g t {a}ᶜ = facePlate g (t, a) := by
  ext p
  obtain ⟨⟨s, y⟩, rfl⟩ := Quot.exists_rep p
  rw [mk_mem_simplexHandle_iff, facePlate, mk_mem_glueImage_iff g
    (glued_mem_platePart g fun f hf => by
      rcases Finset.mem_insert.1 hf with rfl | hf
      · simp
      · rw [Finset.mem_singleton.1 hf, g.partner_partner]
        simp)]
  constructor
  · rintro ⟨E, hE, hy⟩
    obtain ⟨b, hb⟩ := Finset.card_eq_one.1 (show Eᶜ.card = 1 by
      rw [Finset.card_compl, card_eq_of_simplexSet_eq hE]
      simp [Finset.card_compl])
    obtain rfl : E = {b}ᶜ := by rw [← hb, compl_compl]
    exact ⟨b, by simpa using simplexSet_compl_eq_iff.1 hE, mem_handlePart_compl_iff.1 hy⟩
  · rintro ⟨b, hb, hy⟩
    exact ⟨{b}ᶜ, simplexSet_compl_eq_iff.2 (by simpa using hb), mem_handlePart_compl_iff.2 hy⟩

end

end Published3
