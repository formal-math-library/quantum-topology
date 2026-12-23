/-
Normal multicurves of an ideal triangulation: the points of a subset on the sides of the faces,
their ranks, and the forced pairing of the end points of disjoint arcs in a triangle.
-/
import Canon.Lemmas.Surface.NormalCurve
import Canon.Lemmas.Surface.IdealTriangulation

/-!
# Points on the sides of the faces and their ranks

Vocabulary for the uniqueness of the normal position of a multicurve with given numbers of
points on the edges (Bonahon–Wong, *Quantum traces*, Proposition 29).  In a triangle, pairwise
disjoint arcs which join two different sides are determined, up to isotopy, by the numbers of
their end points on the three sides: the arc that starts at the end point of a given rank on a
given side ends on a side, and at a rank, which are functions of these numbers.

## Main definitions

* `Surface.IdealTriangulation.sideParams lam C f k`: the parameters of the points of the subset
  `C` on the side `k` of the face `f`.
* `Surface.IdealTriangulation.sideRank lam C f k τ`: the number of points of `C` on that side
  with a parameter smaller than `τ`.
* `Surface.IsForcedPair N k r l r'`: in a triangle with `N 0`, `N 1`, `N 2` end points on its
  sides, the arc from the end point of rank `r` on the side `k` ends at the end point of rank
  `r'` on the side `l`.
-/

open Set

namespace Surface

/-- The *forced pairing* in a triangle whose sides `0, 1, 2` carry `N 0, N 1, N 2` end points of
pairwise disjoint arcs, each joining two different sides: the end point of rank `r` on the side
`k` (there are `r` end points before it on that side, in the direction from the vertex `k` to
the vertex `k + 1`) is joined to the end point of rank `r'` on the side `l`.  Either the arc
goes around the vertex `k + 1`, to the side `k + 1`, and then the `N k - 1 - r` end points
beyond the first end are as many as the `r'` end points before the second one; this happens
exactly when `2 * r + N (k + 1)` is at least `N k + N (k + 2)`.  Or the arc goes around the
vertex `k`, to the side `k + 2`, and then the `r` end points before the first end are as many
as the `N (k + 2) - 1 - r'` end points beyond the second one. -/
def IsForcedPair (N : Fin 3 → ℕ) (k : Fin 3) (r : ℕ) (l : Fin 3) (r' : ℕ) : Prop :=
  (l = k + 1 ∧ r' + r + 1 = N k ∧ N k + N (k + 2) ≤ 2 * r + N (k + 1)) ∨
    (l = k + 2 ∧ r' + r + 1 = N (k + 2) ∧ 2 * r + N (k + 1) < N k + N (k + 2))

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*}

/-- The parameters, on the side `k` of the face `f`, of the points of the subset `C` of the
surface which lie on that side (`Surface.IdealTriangulation.IsSidePoint`). -/
def sideParams (lam : IdealTriangulation S F E) (C : Set S) (f : F) (k : Fin 3) : Set ℝ :=
  {τ | ∃ s ∈ C, lam.IsSidePoint f k τ s}

/-- The *rank* of the parameter `τ` on the side `k` of the face `f` with respect to the subset
`C`: the number of points of `C` on that side with a smaller parameter. -/
noncomputable def sideRank (lam : IdealTriangulation S F E) (C : Set S) (f : F) (k : Fin 3)
    (τ : ℝ) : ℕ :=
  (lam.sideParams C f k ∩ Iio τ).ncard

end IdealTriangulation

/-! ### Ranks in a finite set of real numbers -/

/-- In a finite set of real numbers an element has fewer elements below it than the set has
elements. -/
theorem ncard_inter_Iio_lt {A : Set ℝ} (hA : A.Finite) {τ : ℝ} (hτ : τ ∈ A) :
    (A ∩ Iio τ).ncard < A.ncard :=
  ncard_lt_ncard ⟨inter_subset_left, fun h => lt_irrefl τ (h hτ).2⟩ hA

/-- In a finite set of real numbers, a smaller element has fewer elements below it. -/
theorem ncard_inter_Iio_lt_of_lt {A : Set ℝ} (hA : A.Finite) {τ τ' : ℝ} (hτ : τ ∈ A)
    (h : τ < τ') : (A ∩ Iio τ).ncard < (A ∩ Iio τ').ncard :=
  ncard_lt_ncard ⟨fun _ hx => ⟨hx.1, lt_trans hx.2 h⟩, fun hs => lt_irrefl τ (hs ⟨hτ, h⟩).2⟩
    (hA.subset inter_subset_left)

/-- In a finite set of real numbers, two elements with the same number of elements below them
are equal. -/
theorem injOn_ncard_inter_Iio {A : Set ℝ} (hA : A.Finite) :
    InjOn (fun τ => (A ∩ Iio τ).ncard) A := by
  intro τ hτ τ' hτ' h
  rcases lt_trichotomy τ τ' with hlt | heq | hlt
  · exact absurd h (ncard_inter_Iio_lt_of_lt hA hτ hlt).ne
  · exact heq
  · exact absurd h (ncard_inter_Iio_lt_of_lt hA hτ' hlt).ne'

/-- In a finite set of real numbers, every number below the number of elements is the number
of elements below some element. -/
theorem exists_ncard_inter_Iio_eq {A : Set ℝ} (hA : A.Finite) {r : ℕ} (hr : r < A.ncard) :
    ∃ τ ∈ A, (A ∩ Iio τ).ncard = r := by
  have hst : (Iio A.ncard : Set ℕ).ncard ≤ A.ncard := by
    rw [← Finset.coe_Iio, ncard_coe_finset, Nat.card_Iio]
  obtain ⟨τ, hτ, h⟩ := surj_on_of_inj_on_of_ncard_le (s := A) (t := Iio A.ncard)
    (fun τ _ => (A ∩ Iio τ).ncard) (fun τ hτ => ncard_inter_Iio_lt hA hτ)
    (fun τ τ' hτ hτ' h => injOn_ncard_inter_Iio hA hτ hτ' h) hst (finite_Iio _) r hr
  exact ⟨τ, hτ, h.symm⟩

/-- The elements of a finite set of real numbers below a given element, this element, and the
elements above it make up the set. -/
theorem ncard_inter_Ioi_add {A : Set ℝ} (hA : A.Finite) {τ : ℝ} (hτ : τ ∈ A) :
    (A ∩ Ioi τ).ncard + (A ∩ Iio τ).ncard + 1 = A.ncard := by
  have h1 : A = insert τ ((A ∩ Ioi τ) ∪ (A ∩ Iio τ)) := by
    ext x
    simp only [mem_insert_iff, mem_union, mem_inter_iff, mem_Ioi, mem_Iio]
    constructor
    · intro hx
      rcases lt_trichotomy x τ with h | h | h
      · exact Or.inr (Or.inr ⟨hx, h⟩)
      · exact Or.inl h
      · exact Or.inr (Or.inl ⟨hx, h⟩)
    · rintro (rfl | ⟨hx, -⟩ | ⟨hx, -⟩)
      · exact hτ
      · exact hx
      · exact hx
  have hfin1 : (A ∩ Ioi τ).Finite := hA.subset inter_subset_left
  have hfin2 : (A ∩ Iio τ).Finite := hA.subset inter_subset_left
  have hdisj : Disjoint (A ∩ Ioi τ) (A ∩ Iio τ) :=
    disjoint_left.2 fun x hx hx' => lt_asymm (show τ < x from hx.2) (show x < τ from hx'.2)
  have hnot : τ ∉ (A ∩ Ioi τ) ∪ (A ∩ Iio τ) := by
    rintro (h | h)
    · exact lt_irrefl τ h.2
    · exact lt_irrefl τ h.2
  have h2 := ncard_insert_of_notMem hnot (hfin1.union hfin2)
  rw [← h1, ncard_union_eq hdisj hfin1 hfin2] at h2
  exact h2.symm

namespace IdealTriangulation

variable {S : Type*} [TopologicalSpace S] {F E : Type*} {lam : IdealTriangulation S F E}
  {C : Set S} {f f' : F} {k l : Fin 3} {τ : ℝ}

/-! ### The points of a subset on a side -/

/-- The points of `C` on a side of a face are as many as the points of `C` on its edge. -/
theorem ncard_sideParams (lam : IdealTriangulation S F E) (C : Set S) (f : F) (k : Fin 3) :
    (lam.sideParams C f k).ncard = (C ∩ lam.edgeSet (lam.side f k)).ncard := by
  refine ncard_congr (fun τ hτ => hτ.choose) (fun τ hτ => ?_) (fun τ τ' hτ hτ' h => ?_)
    fun s hs => ?_
  · exact ⟨hτ.choose_spec.1, mem_edgeSet_iff_isSidePoint.2 ⟨f, k, τ, rfl, hτ.choose_spec.2⟩⟩
  · have h1 := hτ.choose_spec.2
    have h2 := hτ'.choose_spec.2
    rw [← h] at h2
    exact h1.param_eq h2
  · obtain ⟨f₁, k₁, t₁, he, hsp⟩ := mem_edgeSet_iff_isSidePoint.1 hs.2
    have key : ∃ σ, lam.IsSidePoint f k σ s := by
      by_cases hfk : (f₁, k₁) = (f, k)
      · obtain ⟨rfl, rfl⟩ := Prod.mk.inj hfk
        exact ⟨t₁, hsp⟩
      · exact ⟨1 - t₁, hsp.opposite hfk he⟩
    obtain ⟨σ, hσ⟩ := key
    have hmem : σ ∈ lam.sideParams C f k := ⟨s, hs.1, hσ⟩
    exact ⟨σ, hmem, hmem.choose_spec.2.eq hσ⟩

/-- The parameters of the points of `C` on the two sides of an edge correspond by
`τ ↦ 1 - τ`. -/
theorem sideParams_opposite (hne : (f, k) ≠ (f', l)) (hs : lam.side f k = lam.side f' l) :
    1 - τ ∈ lam.sideParams C f' l ↔ τ ∈ lam.sideParams C f k := by
  constructor
  · rintro ⟨s, hsC, hsp⟩
    have h := hsp.opposite hne.symm hs.symm
    rw [sub_sub_cancel] at h
    exact ⟨s, hsC, h⟩
  · rintro ⟨s, hsC, hsp⟩
    exact ⟨s, hsC, hsp.opposite hne hs⟩

/-- Across an edge the rank is reversed: the points before a point on one side of the edge are
the points beyond it on the other side. -/
theorem sideRank_opposite (hne : (f, k) ≠ (f', l)) (hs : lam.side f k = lam.side f' l)
    (hfin : (lam.sideParams C f k).Finite) (hτ : τ ∈ lam.sideParams C f k) :
    lam.sideRank C f' l (1 - τ) + lam.sideRank C f k τ + 1 = (lam.sideParams C f k).ncard := by
  have himg : lam.sideParams C f' l ∩ Iio (1 - τ) =
      (fun σ : ℝ => 1 - σ) '' (lam.sideParams C f k ∩ Ioi τ) := by
    ext x
    simp only [mem_inter_iff, mem_Iio, mem_image, mem_Ioi]
    constructor
    · rintro ⟨hx, hlt⟩
      refine ⟨1 - x, ⟨(sideParams_opposite hne hs).1 (by rwa [sub_sub_cancel]), by linarith⟩,
        sub_sub_cancel _ _⟩
    · rintro ⟨σ, ⟨hσ, hlt⟩, rfl⟩
      exact ⟨(sideParams_opposite hne hs).2 hσ, by linarith⟩
  have hinj : Function.Injective fun σ : ℝ => 1 - σ := fun x y h => by
    simpa using h
  unfold sideRank
  rw [himg, ncard_image_of_injective _ hinj]
  exact ncard_inter_Ioi_add hfin hτ

/-- The rank of a point of `C` on a side is smaller than the number of points of `C` on that
side. -/
theorem sideRank_lt (hfin : (lam.sideParams C f k).Finite) (hτ : τ ∈ lam.sideParams C f k) :
    lam.sideRank C f k τ < (lam.sideParams C f k).ncard :=
  ncard_inter_Iio_lt hfin hτ

/-- Two points of `C` on a side with the same rank are equal. -/
theorem sideRank_injOn (hfin : (lam.sideParams C f k).Finite) :
    InjOn (lam.sideRank C f k) (lam.sideParams C f k) :=
  injOn_ncard_inter_Iio hfin

/-- Every rank below the number of points of `C` on a side is the rank of one of them. -/
theorem exists_sideRank_eq (hfin : (lam.sideParams C f k).Finite) {r : ℕ}
    (hr : r < (lam.sideParams C f k).ncard) :
    ∃ τ ∈ lam.sideParams C f k, lam.sideRank C f k τ = r :=
  exists_ncard_inter_Iio_eq hfin hr

end IdealTriangulation

end Surface
