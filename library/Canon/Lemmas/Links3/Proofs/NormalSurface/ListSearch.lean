import Canon.Lemmas.Links3.NormalSurface.Admissible
import Canon.Lemmas.Links3.Proofs.NormalSurface.ListMatching
import Canon.Manifold3.TopologicalHaken.Proofs.OddDisc.DiscCounts
import Canon.Published3.NormalSurface.FundamentalSolution
import Canon.Published3.NormalSurface.SolutionSpace
import Mathlib.Algebra.Order.Sub.Prod

/-!
# Normal coordinates on lists of tetrahedra

The search for discs works with a list of tetrahedra, each a list of four labels, and a list of
seven numbers for each of them.  Its tests and counts are the official ones: of the corners that a
disc cuts off, of arcs and points, of the matching equations and of admissible and fundamental
vectors.

## Main results

* `Published3.Links.ListSearch.hasNormalCoordinates_iff`: the corners cut off.
* `Published3.Links.ListSearch.cornerCount_eq`, `crossCount_eq`, `pointCount_eq`: arcs and points.
* `Published3.Links.ListSearch.forall_isMatchedAt_iff`, `isAdmissibleList_iff`: admissible vectors.
* `Published3.Links.ListSearch.forall_isTrivialSummand_iff`: fundamental vectors.
-/

open NormalSurfaces NormalSurfaces.Haken NormalSurface TetrahedralGluing TuraevViro

namespace Published3.Links.ListSearch

open ListMatching TriangulationGluing

/-- The vector of a list of seven numbers for each tetrahedron. -/
def vector (m : ℕ) (l : List ℕ) (x : Fin m × Fin 7) : ℕ := l.getD (7 * x.1 + x.2) 0

/-- The corners on the marked side of a disc type are those that the part cuts off. -/
theorem discSide_eq (k : Fin 7) :
    discSide k = Finset.univ.filter fun c : Fin 4 => (c : ℕ) ∈ partCorners k := by
  revert k
  decide

/-- **The corners cut off.**  A set has given normal coordinates when in every tetrahedron it
consists of disjoint discs, of which those of the type `k` cut off the corners `partCorners k`. -/
theorem hasNormalCoordinates_iff {n : ℕ} (G : PartialGluing n) (S : Set G.space)
    (x : Fin n × Fin 7 → ℕ) : HasNormalCoordinates G S x ↔
      ∀ t, ∃ D : (Σ k : Fin 7, Fin (x (t, k))) → Set (stdSimplex ℝ (Fin 4)),
        (∀ p, IsDiscSeparating (Finset.univ.filter fun c : Fin 4 => (c : ℕ) ∈ partCorners p.1)
          (D p)) ∧ Pairwise (fun p q => Disjoint (D p) (D q)) ∧
          {y | Quot.mk G.Glued ⟨t, y⟩ ∈ S} = ⋃ p, D p := by
  simp only [HasNormalCoordinates, discSide_eq]

variable {m N : ℕ} {V : Fin m → Fin 4 → Fin N} (hV : ∀ i, Function.Injective (V i)) (l : List ℕ)
  {i : Fin m} {M : Type*} [TopologicalSpace M] {T : GluedTetrahedra M} {y : DiscWeights T ℕ}
  {t : T.Tet} (hy : ∀ u, y t u = discEntry l i (finSumFinEquiv u))

include hV hy in
/-- **Arcs.**  Let official disc weights have the listed values at a tetrahedron.  Then the arcs
round a corner of a face are the official ones. -/
theorem cornerCount_eq {a p q r : Fin 4} (h : [a, p, q, r].Nodup) :
    cornerCount (labelLists V) l i (V i p) (V i q) (V i r) = y.arcs t a p := by
  have key : ∀ a p : Fin 4, a ≠ p →
      (Finset.univ.filter fun k : Fin 7 => 4 ≤ k.val ∧ (a ∈ discSide k ↔ p ∈ discSide k)) =
        {finSumFinEquiv (.inr (GluedTetrahedra.pairType a p) : Fin 4 ⊕ Fin 3)} := by
    decide
  have hap : a ≠ p := fun e => (List.nodup_cons.1 h).1 (e ▸ List.mem_cons_self)
  rw [cornerCount_labelLists hV l i h, arcsAt, key a p hap, Finset.sum_singleton, DiscWeights.arcs,
    hy, hy]
  rfl

include hV hy in
/-- **Points.**  Let official disc weights have the listed values at a tetrahedron.  Then the points
on an edge of it are the official ones. -/
theorem crossCount_eq {a b : Fin 4} (hab : a ≠ b) :
    crossCount (labelLists V) l i (V i a) (V i b) = y.points t ⟨{a, b}, Finset.card_pair hab⟩ := by
  have h₁ : ∀ a b : Fin 4, a ≠ b → ∀ c : Fin 4,
      (decide (a ∈ discSide (finSumFinEquiv (.inl c : Fin 4 ⊕ Fin 3))) ==
        decide (b ∈ discSide (finSumFinEquiv (.inl c : Fin 4 ⊕ Fin 3)))) =
        !decide (c ∈ ({a, b} : Finset _)) := by
    decide
  have h₂ : ∀ (a b : Fin 4) (h : a ≠ b) (j : Fin 3),
      (decide (a ∈ discSide (finSumFinEquiv (.inr j : Fin 4 ⊕ Fin 3))) ==
        decide (b ∈ discSide (finSumFinEquiv (.inr j : Fin 4 ⊕ Fin 3)))) =
        !decide (j ≠ TetEdge.parameterIndex ⟨{a, b}, Finset.card_pair h⟩) := by
    decide
  rw [crossCount, sumBelow_eq, Finset.sum_range]
  simp only [inPart_labelLists hV]
  refine ((finSumFinEquiv (m := 4) (n := 3)).sum_comp _).symm.trans ?_
  rw [Fintype.sum_sum_type, DiscWeights.points]
  simp only [h₁ a b hab, h₂ a b hab, hy, Bool.cond_not, Bool.cond_decide, ← Finset.sum_filter,
    Finset.filter_univ_mem]

include hV hy in
/-- **Points on an edge of the complex.**  If the tetrahedra form a pseudomanifold and the listed
numbers are admissible, then in every tetrahedron at an edge the official number of points on the
edge is the listed one. -/
theorem pointCount_eq {K : Canon.TetraComplex (Fin N)} (hK : K.IsPseudoManifold)
    (h : IsMemberList (labelLists V) K) (hl : isAdmissibleList (labelLists V) l)
    {a b : Fin 4} (hab : a ≠ b) :
    pointCount (labelLists V) l (V i a) (V i b) = y.points t ⟨{a, b}, Finset.card_pair hab⟩ := by
  have hi : (i : ℕ) < (labelLists V).length := by simp [labelLists]
  have hne : V i a ≠ V i b := (hV i).ne hab
  have hmem : ∀ c, V i c ∈ memberSet N (labelLists V) i := fun c =>
    IsMemberList.mem_memberSet.2 ((hasLabel_labelLists V i (V i c)).2 ((mem_tetraSet V).2 ⟨c, rfl⟩))
  rw [h.pointCount_eq hne, (h.isAdmissibleList_iff.1 hl).edgeWeight_eq hK (h.memberSet_mem hi)
    (by simp [Finset.insert_subset_iff, hmem]) (Finset.card_pair hne), ← h.crossCount_eq hi hne,
    crossCount_eq hV l hy hab]

/-- One kind of quadrilateral in each tetrahedron. -/
theorem isQuadList_iff :
    isQuadList (labelLists V) l = true ↔ HasOneSquareType (vector m l) := by
  have hlen : (labelLists V).length = m := List.length_ofFn
  simp only [isQuadList, hlen, allBelow_iff, Bool.or_eq_true, beq_iff_eq, discEntry]
  constructor
  · intro H i j k hj hk hxj hxk
    have h := H i i.2 (j - 4) (by omega) (k - 4) (by omega)
    rw [Nat.add_sub_cancel' hj, Nat.add_sub_cancel' hk] at h
    rcases h with h | h | h
    exacts [Fin.ext (by omega), absurd h hxj, absurd h hxk]
  · intro H i hi j hj k hk
    by_contra! h
    have := H ⟨i, hi⟩ ⟨4 + j, by omega⟩ ⟨4 + k, by omega⟩ (Nat.le_add_right 4 j)
      (Nat.le_add_right 4 k) h.2.1 h.2.2
    exact h.1 (Nat.add_left_cancel (Fin.mk.inj this))

/-- The places of a list of seven numbers for each tetrahedron. -/
theorem forall_lt_iff {p : ℕ → Prop} :
    (∀ k < 7 * m, p k) ↔ ∀ x : Fin m × Fin 7, p (7 * x.1 + x.2) := by
  refine ⟨fun h x => h _ (by omega), fun h k hk => ?_⟩
  have := h (⟨k / 7, by omega⟩, ⟨k % 7, by omega⟩)
  rwa [show 7 * (k / 7) + k % 7 = k by omega] at this

/-- Every vector is listed. -/
theorem exists_vector_eq (v : Fin m × Fin 7 → ℕ) : ∃ a, vector m a = v := by
  refine ⟨List.ofFn fun k : Fin (7 * m) => v (⟨k / 7, by omega⟩, ⟨k % 7, by omega⟩),
    funext fun x => ?_⟩
  rw [vector, List.getD_eq_getElem _ _ (by rw [List.length_ofFn]; omega), List.getElem_ofFn]
  exact congrArg v (Prod.ext (Fin.ext (by dsimp only; omega)) (Fin.ext (by dsimp only; omega)))

/-- The vector of what is left. -/
theorem vector_restList (a : List ℕ) :
    vector m (restList (labelLists V) l a) = vector m l - vector m a := by
  have hlen : (labelLists V).length = m := List.length_ofFn
  ext x
  rw [vector, restList, hlen, List.getD_eq_getElem _ _ (by simp; omega), List.getElem_map,
    List.getElem_range]
  rfl

variable {G : PartialGluing m} (hG : IsGluingOf V G)
  (htwo : ∀ i a j k, j ≠ i → k ≠ i → triangleSet V i a ⊆ tetraSet V j →
    triangleSet V i a ⊆ tetraSet V k → j = k)

include hV hG htwo

/-- **The matching equations.**  The listed numbers match at all corners of all tetrahedra exactly
when they satisfy the official equations. -/
theorem forall_isMatchedAt_iff :
    (∀ (i k : Fin m) (p q r : Fin 4), isMatchedAt (labelLists V) l i k p q r = true) ↔
      SatisfiesMatching G (vector m l) := by
  have hlen : (labelLists V).length = m := List.length_ofFn
  refine Iff.trans ?_ (isMatchedList_iff hV hG htwo l)
  rw [isMatchedList]
  simp only [allBelow_iff, hlen]
  exact ⟨fun H i hi k hk p hp q hq r hr => H ⟨i, hi⟩ ⟨k, hk⟩ ⟨p, hp⟩ ⟨q, hq⟩ ⟨r, hr⟩,
    fun H i k p q r => H i i.2 k k.2 p p.2 q q.2 r r.2⟩

/-- **Admissible vectors.**  The listed numbers pass the test exactly when they are the coordinates
of a normal surface. -/
theorem isAdmissibleList_iff : isAdmissibleList (labelLists V) l = true ↔
    Published3.NormalSurface.IsAdmissible G (vector m l) := by
  rw [isAdmissibleList, Bool.and_eq_true, isMatchedList_iff hV hG htwo, isQuadList_iff,
    Published3.NormalSurface.isAdmissible_iff]
  rfl

/-- The test of a summand, on vectors. -/
theorem isTrivialSummand_iff (a : List ℕ) : isTrivialSummand (labelLists V) l a = true ↔
    (vector m a ≤ vector m l → Published3.NormalSurface.IsAdmissible G (vector m a) →
      Published3.NormalSurface.IsAdmissible G (vector m l - vector m a) →
        vector m a = 0 ∨ vector m l - vector m a = 0) := by
  have hlen : (labelLists V).length = m := List.length_ofFn
  have hbool : ∀ b₁ b₂ b₃ c₁ c₂ : Bool, (!b₁ || (!(b₂ && b₃) || (c₁ || c₂))) = true ↔
      (b₁ = true → b₂ = true → b₃ = true → c₁ = true ∨ c₂ = true) := by decide
  rw [isTrivialSummand, hbool, isAdmissibleList_iff hV a hG htwo, isAdmissibleList_iff hV _ hG htwo,
    ← vector_restList l a]
  simp only [allBelow_iff, hlen, forall_lt_iff, decide_eq_true_eq, beq_iff_eq]
  simp only [Pi.le_def, funext_iff, Pi.zero_apply]
  rfl

/-- **Fundamental vectors.**  Nonzero admissible numbers are no sum of two others exactly when they
form a fundamental solution of the matching equations, where squares of two different types in one
tetrahedron exclude each other. -/
theorem forall_isTrivialSummand_iff {ι : Type*} (A : Matrix ι (Fin m × Fin 7) ℤ)
    (hA : ∀ v : Fin m × Fin 7 → ℕ, A.mulVec (fun x => (v x : ℤ)) = 0 ↔ SatisfiesMatching G v)
    (hl : isAdmissibleList (labelLists V) l) (h0 : vector m l ≠ 0) :
    (∀ a, isTrivialSummand (labelLists V) l a = true) ↔
      Published3.NormalSurface.IsFundamentalSolution A
        (fun x y => x.1 = y.1 ∧ 4 ≤ x.2 ∧ 4 ≤ y.2 ∧ x.2 ≠ y.2) (vector m l) := by
  obtain ⟨hm, hs⟩ := Published3.NormalSurface.isAdmissible_iff.1
    ((isAdmissibleList_iff hV l hG htwo).1 hl)
  have hle : ∀ {v : Fin m × Fin 7 → ℕ}, v ≤ vector m l → HasOneSquareType v :=
    fun hv t j k hj hk hvj hvk => hs t j k hj hk
      (fun e => hvj (Nat.le_zero.1 (e ▸ hv (t, j)))) fun e => hvk (Nat.le_zero.1 (e ▸ hv (t, k)))
  simp only [isTrivialSummand_iff hV l hG htwo, Published3.NormalSurface.IsFundamentalSolution,
    Published3.NormalSurface.IsHilbertBasisElement, hA, Published3.NormalSurface.isAdmissible_iff]
  constructor
  · refine fun H => ⟨⟨hm, h0, fun v₁ v₂ h₁ h₂ e => ?_⟩, ?_⟩
    swap
    · rintro ⟨t, j⟩ ⟨_, k⟩ ⟨rfl, hj, hk, hjk⟩
      by_contra! h
      exact hjk (hs t j k hj hk h.1 h.2)
    obtain ⟨a, rfl⟩ := exists_vector_eq v₁
    have hsub : vector m l - vector m a = v₂ := by rw [e, add_tsub_cancel_left]
    have := H a (e ▸ le_self_add) ⟨h₁, hle (e ▸ le_self_add)⟩
      (hsub ▸ ⟨h₂, hle (e ▸ le_add_self)⟩)
    rwa [hsub] at this
  · exact fun H a ha h₁ h₂ => H.1.2.2 _ _ h₁.1 h₂.1 (add_tsub_cancel_of_le ha).symm

end Published3.Links.ListSearch
