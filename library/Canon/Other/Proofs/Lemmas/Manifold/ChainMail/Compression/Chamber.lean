import Canon.Other.Proofs.Lemmas.Manifold.ChainMail.Compression.Shift
import Canon.Other.Proofs.Lemmas.Manifold.TriangulatedManifold.Oriented
import Mathlib.Data.Fin.Tuple.Sort

/-!
# The regions of the chain mail in ordered coordinates

A chamber of a tetrahedron consists of the points whose four coordinates fall in a given order. In
the coordinates of a chamber, listed from the largest, the height, the lead of the largest
coordinate and the least coordinate are linear, so the regions which they bound are convex there.

## Main definitions

* `Canon.ChainMail.chamber`: the lists `a 0 ≥ a 1 ≥ a 2 ≥ a 3 ≥ 0` of sum one;
* `Canon.ChainMail.chamberMap`: a chamber of a tetrahedron.

## Main results

* `Canon.ChainMail.exists_chamberMap_eq`: every point that is no vertex lies in a chamber;
* `Canon.ChainMail.height_chamberMap`, `exists_mem_vertexCell_chamberMap_iff`,
  `exists_mem_tetCell_chamberMap_iff`: the height and the cells in a chamber.
-/

open Set

noncomputable section

namespace Canon.ChainMail

/-- The lists of four barycentric coordinates in decreasing order. -/
def chamber : Set (Fin 4 → ℝ) :=
  {a | a 1 ≤ a 0 ∧ a 2 ≤ a 1 ∧ a 3 ≤ a 2 ∧ 0 ≤ a 3 ∧ a 0 + a 1 + a 2 + a 3 = 1}

/-- A chamber is convex. -/
theorem convex_chamber : Convex ℝ chamber := by
  rintro a ⟨a0, a1, a2, a3, a4⟩ b ⟨b0, b1, b2, b3, b4⟩ p q hp hq hpq
  simp only [chamber, mem_ofPred_eq, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
  exact ⟨add_le_add (mul_le_mul_of_nonneg_left a0 hp) (mul_le_mul_of_nonneg_left b0 hq),
    add_le_add (mul_le_mul_of_nonneg_left a1 hp) (mul_le_mul_of_nonneg_left b1 hq),
    add_le_add (mul_le_mul_of_nonneg_left a2 hp) (mul_le_mul_of_nonneg_left b2 hq),
    add_nonneg (mul_nonneg hp a3) (mul_nonneg hq b3),
    by linear_combination p * a4 + q * b4 + hpq⟩

/-- The first coordinate of a list is the largest and the last the least. -/
theorem le_of_mem_chamber {a : Fin 4 → ℝ} (ha : a ∈ chamber) (i : Fin 4) :
    a 3 ≤ a i ∧ a i ≤ a 0 := by
  obtain ⟨h0, h1, h2, -, -⟩ := ha
  fin_cases i <;> constructor <;> simp <;> linarith

variable {V : Type} [DecidableEq V] [Fintype V] {T : OrientedSingularManifold V}

/-- The points of a tetrahedron whose coordinates decrease in the order `σ` of its vertices. -/
def chamberMap (t : T.Simplex 3) (σ : Equiv.Perm (Fin 4)) : C(chamber, Space T) :=
  (OrderedSimplicialComplex.Simplex.toRealization t).comp
    ⟨fun a => ⟨fun i => a.1 (σ.symm i), fun i => a.2.2.2.2.1.trans (le_of_mem_chamber a.2 _).1, by
        rw [Equiv.sum_comp σ.symm a.1, Fin.sum_univ_four]
        exact a.2.2.2.2.2⟩,
      Continuous.subtype_mk (f := fun (a : chamber) (i : Fin 4) => a.1 (σ.symm i))
        (continuous_pi fun i => (continuous_apply (σ.symm i)).comp continuous_subtype_val) _⟩

variable {t : T.Simplex 3} {σ : Equiv.Perm (Fin 4)} {a : chamber}

/-- The coordinates of a point of a chamber. -/
@[simp]
theorem chamberMap_apply (i : Fin 4) : (chamberMap t σ a).1 (t (σ i)) = a.1 i := by
  rw [chamberMap, ContinuousMap.comp_apply,
    OrderedSimplicialComplex.Simplex.toRealization_apply]
  exact congrArg a.1 (σ.symm_apply_apply i)

/-- A point of a chamber has no other coordinates. -/
theorem chamberMap_apply_of_notMem {u : V} (hu : u ∉ t.vertices) :
    (chamberMap t σ a).1 u = 0 :=
  OrderedSimplicialComplex.Simplex.toRealization_apply_eq_zero t _ hu

/-- A coordinate of a point of a chamber is one of the list or zero. -/
theorem chamberMap_apply_cases (u : V) :
    (∃ i, u = t (σ i)) ∨ (chamberMap t σ a).1 u = 0 := by
  by_cases hu : u ∈ t.vertices
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    exact Or.inl ⟨σ.symm j, by rw [σ.apply_symm_apply]⟩
  · exact Or.inr (chamberMap_apply_of_notMem hu)

/-- No coordinate exceeds the first of the list. -/
theorem chamberMap_le (u : V) : (chamberMap t σ a).1 u ≤ a.1 0 := by
  rcases chamberMap_apply_cases (t := t) (σ := σ) (a := a) u with ⟨i, rfl⟩ | h
  · rw [chamberMap_apply]
    exact (le_of_mem_chamber a.2 i).2
  · rw [h]
    exact a.2.2.2.2.1.trans (le_of_mem_chamber a.2 0).1

/-- All coordinates but the first are at most the second of the list. -/
theorem chamberMap_le_one {u : V} (hu : u ≠ t (σ 0)) : (chamberMap t σ a).1 u ≤ a.1 1 := by
  obtain ⟨-, h1, h2, h3, -⟩ := a.2
  rcases chamberMap_apply_cases (t := t) (σ := σ) (a := a) u with ⟨i, rfl⟩ | h
  · rw [chamberMap_apply]
    fin_cases i
    · exact absurd rfl hu
    all_goals simp <;> linarith
  · linarith

/-- The third largest coordinate is the third of the list. -/
theorem kth_three_chamberMap : kth 3 (chamberMap t σ a).1 = a.1 2 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := a.2
  have hinj : Function.Injective fun i => t (σ i) := t.injective.comp σ.injective
  refine le_antisymm ((kth_le_iff (h3.trans h2)).2 fun S hS => ?_) ?_
  · by_contra hc
    push Not at hc
    have hsub : S ⊆ {t (σ 0), t (σ 1)} := fun u hu => by
      rcases chamberMap_apply_cases (t := t) (σ := σ) (a := a) u with ⟨i, rfl⟩ | h
      · have hi := hc _ hu
        rw [chamberMap_apply] at hi
        fin_cases i
        · simp
        · simp
        · simp at hi
        · simp at hi; linarith
      · exact absurd (hc u hu) (by rw [h]; linarith)
    have := (Finset.card_le_card hsub).trans Finset.card_le_two
    omega
  · rcases (h3.trans h2).lt_or_eq with hpos | hz
    · refine (le_kth_iff hpos).2 ⟨({0, 1, 2} : Finset (Fin 4)).image fun i => t (σ i), ?_, ?_⟩
      · rw [Finset.card_image_of_injective _ hinj]; rfl
      · intro u hu
        obtain ⟨i, hi, rfl⟩ := Finset.mem_image.1 hu
        rw [chamberMap_apply]
        fin_cases i <;> simp at hi ⊢ <;> linarith
    · exact hz ▸ kth_nonneg _ _

/-- The height of a point of a chamber. -/
theorem height_chamberMap : height (chamberMap t σ a) = a.1 0 + a.1 1 - 2 * a.1 2 := by
  obtain ⟨h0, h1, h2, h3, -⟩ := a.2
  have hinj : Function.Injective fun i => t (σ i) := t.injective.comp σ.injective
  rw [height, cutHeight, ← Finset.sum_subset
    (Finset.subset_univ (Finset.univ.image fun i => t (σ i))) fun u _ hu => ?_,
    Finset.sum_image fun i _ j _ e => hinj e, Fin.sum_univ_four]
  · simp only [upper, kth_three_chamberMap, chamberMap_apply]
    rw [max_eq_left (by linarith), max_eq_left (by linarith), sub_self, max_self,
      max_eq_right (by linarith)]
    ring
  · refine max_eq_right ?_
    rcases chamberMap_apply_cases (t := t) (σ := σ) (a := a) u with ⟨i, rfl⟩ | h
    · exact absurd (Finset.mem_image_of_mem _ (Finset.mem_univ i)) hu
    · rw [h, kth_three_chamberMap]
      linarith

/-- A point of a chamber lies in a cell of a vertex exactly when its height is at least `1/2` and
the first of the list leads the second by `1/4`. -/
theorem exists_mem_vertexCell_chamberMap_iff [Nontrivial V] :
    (∃ v, chamberMap t σ a ∈ vertexCell T v) ↔
      1 / 2 ≤ a.1 0 + a.1 1 - 2 * a.1 2 ∧ a.1 1 + 1 / 4 ≤ a.1 0 := by
  have hh : chamberMap t σ a ∈ highSet T (1 / 2) ↔ 1 / 2 ≤ a.1 0 + a.1 1 - 2 * a.1 2 := by
    rw [mem_highSet_iff_cutHeight (by norm_num)]
    exact ⟨fun h => h.trans_eq height_chamberMap, fun h => h.trans_eq height_chamberMap.symm⟩
  have hne : t (σ 1) ≠ t (σ 0) := fun e => by simpa using σ.injective (t.injective e)
  constructor
  · rintro ⟨v, hv, hlead⟩
    refine ⟨hh.1 hv, ?_⟩
    obtain rfl : v = t (σ 0) := by
      by_contra hv0
      have := hlead _ (Ne.symm hv0)
      rw [chamberMap_apply] at this
      linarith [chamberMap_le (t := t) (σ := σ) (a := a) v]
    simpa using hlead _ hne
  · rintro ⟨hv, hlead⟩
    exact ⟨t (σ 0), hh.2 hv, fun w hw => by
      rw [chamberMap_apply]
      linarith [chamberMap_le_one (a := a) hw]⟩

/-- A point of a chamber lies in a cell of a tetrahedron exactly when its height is at most `2/5`
and the last of the list is at least `3/32`. -/
theorem exists_mem_tetCell_chamberMap_iff [Nontrivial V] :
    (∃ t', chamberMap t σ a ∈ tetCell T t') ↔
      a.1 0 + a.1 1 - 2 * a.1 2 ≤ 2 / 5 ∧ 3 / 32 ≤ a.1 3 := by
  have hl : chamberMap t σ a ∈ lowSet T (2 / 5) ↔ a.1 0 + a.1 1 - 2 * a.1 2 ≤ 2 / 5 := by
    rw [mem_lowSet_iff_cutHeight (by norm_num)]
    exact ⟨fun h => (height_chamberMap (a := a)).symm.trans_le h,
      fun h => (height_chamberMap (a := a)).trans_le h⟩
  constructor
  · rintro ⟨t', hlow, hle⟩
    refine ⟨hl.1 hlow, ?_⟩
    have hsub : t'.vertices ⊆ t.vertices := fun u hu => by
      obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
      by_contra hn
      have := hle j
      rw [chamberMap_apply_of_notMem hn] at this
      norm_num at this
    have heq := Finset.eq_of_subset_of_card_le hsub
      ((t.card_vertices).trans (t'.card_vertices).symm).le
    obtain rfl : t' = t := OrderedSimplicialComplex.Simplex.eq_of_vertices_eq heq
    simpa using hle (σ 3)
  · rintro ⟨hlow, h3⟩
    refine ⟨t, hl.2 hlow, fun j => ?_⟩
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [chamberMap_apply]
    linarith [(le_of_mem_chamber a.2 i).1]

/-- A point with two positive coordinates lies in a chamber. -/
theorem exists_chamberMap_eq {x : Space T} {v w : V} (hvw : v ≠ w) (hv : 0 < x.1 v)
    (hw : 0 < x.1 w) : ∃ (t : T.Simplex 3) (σ : Equiv.Perm (Fin 4)) (a : chamber),
      chamberMap t σ a = x := by
  obtain ⟨s, hs, hx⟩ := mem_iUnion₂.1 x.2
  have h2 : 2 ≤ s.card := Finset.one_lt_card.2
    ⟨v, not_not.1 fun h => hv.ne' (hx.2 v h), w, not_not.1 fun h => hw.ne' (hx.2 w h), hvw⟩
  obtain ⟨s₄, hs₄, hsub, hcard⟩ : ∃ s₄ ∈ T.faces, s ⊆ s₄ ∧ s₄.card = 4 := by
    have htri : ∀ r ∈ T.faces, r.card = 3 → ∃ s₄ ∈ T.faces, r ⊆ s₄ ∧ s₄.card = 4 := by
      intro r hr hc
      obtain ⟨u, hu⟩ := Set.nonempty_of_ncard_ne_zero (s := SimplicialComplex.linkVertices
        T.toAbstractSimplicialComplex r) (by rw [T.isSingularManifold.triangle_link r hr hc]; simp)
      exact ⟨insert u r, hu.2, Finset.subset_insert _ _, by
        rw [Finset.card_insert_of_notMem hu.1, hc]⟩
    rcases (show s.card = 2 ∨ s.card = 3 ∨ s.card = 4 by
      have := T.isSingularManifold.card_le s hs; omega) with h | h | h
    · obtain ⟨u⟩ := (T.isSingularManifold.edge_link_connected s hs h).nonempty
      obtain ⟨s₄, h1, h3, h4⟩ := htri _ u.2.2 (by rw [Finset.card_insert_of_notMem u.2.1, h])
      exact ⟨s₄, h1, (Finset.subset_insert _ _).trans h3, h4⟩
    · exact htri s hs h
    · exact ⟨s, hs, Subset.rfl, h⟩
  obtain ⟨t, ht⟩ := T.toOrderedSimplicialComplex.exists_simplex (n := 3) hs₄ hcard
  have hout : ∀ u ∉ t.vertices, x.1 u = 0 := fun u hu =>
    hx.2 u fun h => hu (ht ▸ hsub h)
  set σ := Tuple.sort fun i => -x.1 (t i)
  have hmono : ∀ i j : Fin 4, i ≤ j → x.1 (t (σ j)) ≤ x.1 (t (σ i)) := fun i j h =>
    neg_le_neg_iff.1 (Tuple.monotone_sort (fun i => -x.1 (t i)) h)
  have hsum : ∑ i, x.1 (t (σ i)) = 1 := by
    rw [Equiv.sum_comp σ fun i => x.1 (t i), ← sum_coord x,
      ← Finset.sum_subset (Finset.subset_univ t.vertices) fun u _ hu => hout u hu]
    exact (Finset.sum_image fun i _ j _ e => t.injective e).symm
  refine ⟨t, σ, ⟨fun i => x.1 (t (σ i)), hmono 0 1 (by decide), hmono 1 2 (by decide),
    hmono 2 3 (by decide), coord_nonneg x _, by rw [← hsum, Fin.sum_univ_four]⟩,
    Subtype.ext (funext fun u => ?_)⟩
  by_cases hu : u ∈ t.vertices
  · obtain ⟨j, -, rfl⟩ := Finset.mem_image.1 hu
    obtain ⟨i, rfl⟩ := σ.surjective j
    rw [chamberMap_apply]
  · rw [chamberMap_apply_of_notMem hu, hout u hu]

/-- A point of height below one lies in a chamber. -/
theorem exists_chamberMap_eq_of_height_lt {x : Space T} (h : height x < 1) :
    ∃ (t : T.Simplex 3) (σ : Equiv.Perm (Fin 4)) (a : chamber), chamberMap t σ a = x := by
  have hpos : 0 < kth 3 x.1 := (cutHeight_lt_one_iff x).1 h
  obtain ⟨S, hS, hle⟩ := exists_card_eq_of_kth_pos hpos
  obtain ⟨v, hv, w, hw, hvw⟩ := Finset.one_lt_card.1 (by omega : 1 < S.card)
  exact exists_chamberMap_eq hvw (hpos.trans_le (hle v hv)) (hpos.trans_le (hle w hw))

end Canon.ChainMail

end
