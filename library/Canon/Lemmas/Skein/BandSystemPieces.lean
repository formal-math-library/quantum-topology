/-
The annuli and rectangles of a system of bands are determined by its set of points.
-/
import Canon.Lemmas.Skein.ComponentCount
import Canon.Skein.BoundaryTangle

/-!
# The pieces of a system of bands

The annuli and the rectangles of a system of bands are the connected components of its set of
points, and the rectangles are those which meet the boundary.  So two parametrisations of one
system have the same annuli and the same rectangles.

## Main results

* `Skein.IsBandSystem.exists_equiv_piece`: the bijection between the bands of two
  parametrisations.
-/

open Set
open scoped Manifold ContDiff

namespace Skein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {H : Type*} [TopologicalSpace H]
  {J : ModelWithCorners ℝ E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  {n m n' m' : ℕ} {c : Fin n → ℝ × ℝ → M} {a : Fin m → ℝ × ℝ → M}
  {c' : Fin n' → ℝ × ℝ → M} {a' : Fin m' → ℝ × ℝ → M}

/-- The pieces of a system of bands: its annuli and its rectangles. -/
def systemPiece (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) : Fin n ⊕ Fin m → Set M
  | .inl i => band c i
  | .inr j => a j '' bandRect

omit [TopologicalSpace M] in
/-- A system of bands is the union of its pieces. -/
theorem iUnion_systemPiece (c : Fin n → ℝ × ℝ → M) (a : Fin m → ℝ × ℝ → M) :
    ⋃ x, systemPiece c a x = bandSystemSet c a := by
  rw [bandSystemSet, bandSet_eq_iUnion, iUnion_sum]
  rfl

/-- The pieces of a system of bands are connected. -/
theorem IsBandSystem.isConnected_systemPiece (h : IsBandSystem J c a) (x : Fin n ⊕ Fin m) :
    IsConnected (systemPiece c a x) := by
  cases x with
  | inl i => exact h.1.isConnected_band i
  | inr j =>
    exact ((isConnected_Icc zero_le_one).prod (isConnected_Icc (by norm_num))).image _
      (h.2.1 j).continuousOn

/-- The pieces of a system of bands are compact. -/
theorem IsBandSystem.isCompact_systemPiece (h : IsBandSystem J c a) (x : Fin n ⊕ Fin m) :
    IsCompact (systemPiece c a x) := by
  cases x with
  | inl i => exact h.1.isCompact_band i
  | inr j => exact (isCompact_Icc.prod isCompact_Icc).image_of_continuousOn (h.2.1 j).continuousOn

/-- The pieces of a system of bands are pairwise disjoint. -/
theorem IsBandSystem.pairwise_disjoint_systemPiece (h : IsBandSystem J c a) :
    Pairwise (Function.onFun Disjoint (systemPiece c a)) := by
  have hc : ∀ i, band c i ⊆ bandSet c := fun i => by
    rw [bandSet_eq_iUnion]
    exact subset_iUnion _ i
  have ha : ∀ j, a j '' bandRect ⊆ arcBandSet a := fun j =>
    subset_iUnion (fun j => a j '' bandRect) j
  rintro (i | j) (i' | j') hne
  · exact h.1.pairwise_disjoint_band fun e => hne (congrArg _ e)
  · exact h.2.2.2.2.2.mono (hc i) (ha j')
  · exact (h.2.2.2.2.2.mono (hc i') (ha j)).symm
  · refine Set.disjoint_left.2 ?_
    rintro _ ⟨p, hp, rfl⟩ ⟨p', hp', e⟩
    exact hne (congrArg _ (h.2.2.2.1 j' j p' hp' p hp e).1.symm)

/-- A piece of a system of bands is a rectangle exactly when it meets the boundary. -/
theorem IsBandSystem.nonempty_systemPiece_inter_boundary_iff (h : IsBandSystem J c a)
    (x : Fin n ⊕ Fin m) : (systemPiece c a x ∩ J.boundary M).Nonempty ↔ x.isRight := by
  cases x with
  | inl i =>
    simp only [Sum.isRight_inl, Bool.false_eq_true, iff_false]
    rintro ⟨_, ⟨p, ⟨-, hp⟩, rfl⟩, hb⟩
    exact (J.isInteriorPoint_iff_not_isBoundaryPoint _).1
      (h.1.2.2.2.2 i p.1 p.2 (abs_le.2 hp)) hb
  | inr j =>
    have h0 : ((0 : ℝ), (0 : ℝ)) ∈ bandRect :=
      ⟨⟨le_rfl, zero_le_one⟩, ⟨by norm_num, by norm_num⟩⟩
    exact iff_of_true ⟨_, mem_image_of_mem _ h0, (h.2.2.2.2.1 j _ h0).2 (Or.inl rfl)⟩ rfl

/-- Two parametrisations of one system of bands have the same annuli and the same rectangles, up
to a bijection of the indices. -/
theorem IsBandSystem.exists_equiv_piece [T2Space M] (h : IsBandSystem J c a)
    (h' : IsBandSystem J c' a') (hset : bandSystemSet c a = bandSystemSet c' a') :
    ∃ e : Fin n ⊕ Fin m ≃ Fin n' ⊕ Fin m', ∀ x,
      systemPiece c a x = systemPiece c' a' (e x) ∧ (e x).isRight = x.isRight := by
  obtain ⟨e, he⟩ := FinitePieces.exists_equiv h.isConnected_systemPiece
    (fun x => (h.isCompact_systemPiece x).isClosed) h.pairwise_disjoint_systemPiece
    h'.isConnected_systemPiece (fun x => (h'.isCompact_systemPiece x).isClosed)
    h'.pairwise_disjoint_systemPiece (by rw [iUnion_systemPiece, iUnion_systemPiece, hset])
  refine ⟨e, fun x => ⟨he x, Bool.eq_iff_iff.2 ?_⟩⟩
  rw [← h.nonempty_systemPiece_inter_boundary_iff, he x,
    h'.nonempty_systemPiece_inter_boundary_iff]

end Skein
