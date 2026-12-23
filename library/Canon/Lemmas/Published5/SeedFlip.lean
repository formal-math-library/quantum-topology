import Canon.Lemmas.FareySet.AdjacencyMutation
import Canon.Lemmas.FareySet.FlipInnerEdge
import Canon.Lemmas.Published5.SchwartzAction.Coordinates
import Canon.Lemmas.Published5.SeedLaurent

/-!
# Flips of triangulations as mutations of seeds

A flip between triangulations without self-folded triangles is a mutation: the coordinate change of
Chekhov and Fock sends the coordinates of the new triangulation to the cluster coordinates after the
mutation at the exchanged edge.  So if no flip leads to a self-folded triangle, an element of the
quantum Teichmüller space that is a Laurent polynomial for every triangulation is one for every
seed.

## Main results

* `Published5.apply_seedCoordinate_of_isFlip`: a flip is a mutation.
* `Published5.isNondegenerate_of_subsingleton`: polygons have no self-folded triangles.
* `Published5.mem_seedLaurent_of_forall_mem_polynomialCore`: from triangulations to seeds.
-/

open Skein Skein.QuantumTorus FareySet FareySet.IdealTriangulation Cluster

noncomputable section

namespace Published5

/-- One mutation of an integer matrix, read in the rational numbers. -/
private theorem mutateExchange_intCast {I : Type*} [DecidableEq I] (B : Matrix I I ℤ) (k i j : I) :
    CoordinateSeed.mutateExchange (fun i j => (B i j : ℚ)) k i j =
      (matrixMutation id B k i j : ℚ) := by
  have key (a b : ℤ) : (|a| * b + a * |b|) / 2 = if 0 < a * b then |a| * b else 0 := by
    split_ifs with h
    · rcases mul_pos_iff.1 h with ⟨ha, hb⟩ | ⟨ha, hb⟩
      · rw [abs_of_pos ha, abs_of_pos hb]
        omega
      · rw [abs_of_neg ha, abs_of_neg hb, mul_neg, neg_mul]
        omega
    · have h0 : |a| * b + a * |b| = 0 := by
        rcases mul_nonpos_iff.1 (not_lt.1 h) with ⟨ha, hb⟩ | ⟨ha, hb⟩
        · rw [abs_of_nonneg ha, abs_of_nonpos hb]
          ring
        · rw [abs_of_nonpos ha, abs_of_nonneg hb]
          ring
      rw [h0, Int.zero_ediv]
  by_cases h : i = k ∨ j = k
  · simp [CoordinateSeed.mutateExchange, matrixMutation, h]
  · simp only [CoordinateSeed.mutateExchange, matrixMutation, Matrix.of_apply, id, h, if_false, key]
    by_cases h' : 0 < B i k * B k j
    · rw [if_pos h', if_pos (by exact_mod_cast h')]
      push_cast
      rfl
    · rw [if_neg h', if_neg (by exact_mod_cast h'), add_zero]

variable {S : Type*} [TopologicalSpace S] {G : Type*} {C : Type*} [Group G] [CircularOrder C]
  [MulAction G C] {E : Type*} [TopologicalSpace E] [MulAction G E] [SimplyConnectedSpace E]
  {p : E → S} {cusp : C → Filter E} {ι : Type*} [Fintype ι] [DecidableEq ι] {R : Type*} [CommRing R]
  [IsDomain R] {κ : Rˣ}

/-- **A flip is a mutation.** The coordinate change to a flip at the edge `k`, without self-folded
triangles, sends the coordinates after the mutations `ks` to those after the mutation at `k` and the
mutations `ks`. -/
theorem apply_seedCoordinate_of_isFlip {T T' : IdealTriangulation G p cusp ι}
    (hT : T.IsNondegenerate) (hT' : T'.IsNondegenerate) {k : {i // T.IsInnerEdge i}}
    (hk : T.IsFlip T' k) {Θ : ∀ T T' : IdealTriangulation G p cusp ι,
      T'.InnerFractionAlgebra R κ ≃ₐ[R] T.InnerFractionAlgebra R κ} (hΘ : IsCoordinateChange κ Θ)
    {τ : {i // T.IsInnerEdge i} ≃ {i // T'.IsInnerEdge i}} (hτ : ∀ i, (τ i).1 = i.1)
    (ks : List {i // T.IsInnerEdge i}) (i : {i // T.IsInnerEdge i}) :
    Θ T T' (seedCoordinate κ T' (ks.map τ) (τ i)) = seedCoordinate κ T (k :: ks) i := by
  have := T.isFareyAction
  have hk' := (hk.isInnerEdge_iff k).1 k.2
  obtain ⟨hΘk, hΘi⟩ := hΘ.apply_of_forall_isSelfFoldedTriangle k.2 hk' hk
    (fun a b c h => absurd h (SchwartzAction.not_isSelfFoldedTriangle hT a b c))
    fun a b c h => absurd h (SchwartzAction.not_isSelfFoldedTriangle hT' a b c)
  have hadj := hk.adjacency_eq_matrixMutation (isNondegenerate_iff.1 hT) (isNondegenerate_iff.1 hT')
  have h1 := map_coordinatesAlong
    (Θ T T' : T'.InnerFractionAlgebra R κ →+* T.InnerFractionAlgebra R κ)
    (algebraMap R _ (κ⁻¹ : Rˣ)) (fun j k => (T'.adjacency j.1 k.1 : ℚ))
    (fun j => T'.innerFractionGen κ j.1 j.2) (ks.map τ) (τ i)
  have h2 := coordinatesAlong_comp (algebraMap R (T.InnerFractionAlgebra R κ) (κ⁻¹ : Rˣ))
    (fun j k => (T'.adjacency j.1 k.1 : ℚ)) (fun j => Θ T T' (T'.innerFractionGen κ j.1 j.2))
    τ.injective ks i
  refine (h1.trans (congrArg (fun q => coordinatesAlong q _ _ _ _) ((Θ T T').commutes _))).trans
    (h2.symm.trans ?_)
  rw [seedCoordinate, coordinatesAlong]
  congr 1
  · funext a b
    have h3 := mutateExchange_intCast (Matrix.of T.adjacency) k.1 a.1 b.1
    rw [← hadj] at h3
    rw [hτ, hτ]
    refine h3.symm.trans ?_
    simp only [CoordinateSeed.mutateExchange, Subtype.val_inj, Matrix.of_apply]
    congr
  · funext a
    rw [show τ a = ⟨a.1, (hk.isInnerEdge_iff a).1 a.2⟩ from Subtype.ext (hτ a)]
    change _ = seedCoordinate κ T [k] a
    rcases eq_or_ne a k with rfl | ha
    · rw [seedCoordinate, coordinatesAlong, coordinatesAlong, if_pos rfl]
      exact hΘk
    · have h3 (n : ℕ) := coordinatesAlong_singleton (R := R) (κ := κ) T.edgeFormInner_self ha n
      simp only [edgeFormInner_single, dilogPoly_eq_prod_range] at h3
      have hak : a.1 ≠ k.1 := fun h => ha (Subtype.ext h)
      rcases le_or_gt 0 (T.adjacency a k) with h0 | h0
      · rw [(hΘi a a.2 _ hak).1 h0]
        exact ((h3 _).1 (Int.toNat_of_nonneg h0).symm).symm
      · rw [(hΘi a a.2 _ hak).2 h0]
        exact ((h3 _).2 (by omega)).symm

omit [Fintype ι] [DecidableEq ι] in
/-- The triangulations of a polygon have no self-folded triangles. -/
theorem isNondegenerate_of_subsingleton [Subsingleton G] (T : IdealTriangulation G p cusp ι) :
    T.IsNondegenerate := by
  rintro i ⟨⟨v, x, y⟩, h1, h2, h3, -⟩
  obtain ⟨g, hg⟩ := T.exists_smul_eq _ _ i h2 h3
  obtain rfl : g = 1 := Subsingleton.elim _ _
  obtain rfl : x = y := by
    rcases (by simpa using hg : x = y ∨ v = y ∧ x = v) with h | ⟨h, h'⟩
    exacts [h, h'.trans h]
  exact h1.not_btw btw_rfl_left

/-- If flips do not lead to self-folded triangles, an element of the quantum Teichmüller space that
is a Laurent polynomial in the coordinates of every triangulation without self-folded triangles is
one in those of every seed. -/
theorem mem_seedLaurent_of_forall_mem_polynomialCore
    (h : ∀ (T T' : IdealTriangulation G p cusp ι) (k : ι), T.IsNondegenerate → T.IsFlip T' k →
      T'.IsNondegenerate)
    {x : quantumTeichmullerSpace G p cusp ι κ}
    (hx : ∀ T : IdealTriangulation G p cusp ι, T.IsNondegenerate →
      x ∈ polynomialCore G p cusp ι κ T)
    {T : IdealTriangulation G p cusp ι} (hT : T.IsNondegenerate)
    (ks : List {i // T.IsInnerEdge i}) : x.1 T ∈ seedLaurent κ T ks := by
  obtain ⟨Θ, hΘ⟩ := exists_isCoordinateChange G p cusp ι R κ
  generalize hn : ks.length = n
  induction n generalizing T with
  | zero =>
    rw [List.length_eq_zero_iff.1 hn, seedLaurent_nil]
    exact hx T hT
  | succ n ih =>
    obtain ⟨k, ks, rfl⟩ := List.exists_cons_of_length_eq_add_one hn
    have := T.isFareyAction
    obtain ⟨T', hk⟩ := (T.exists_isFlip_iff k).2 ⟨k.2, isNondegenerate_iff.1 hT k⟩
    have hT' := h T T' k hT hk
    let τ : {i // T.IsInnerEdge i} ≃ {i // T'.IsInnerEdge i} :=
      Equiv.subtypeEquivRight hk.isInnerEdge_iff
    rw [quantumTeichmullerSpace.apply_eq hΘ x T T']
    refine apply_mem_seedLaurent_of_forall (f := (Θ T T' : _ →ₐ[R] _))
      (fun i => ⟨τ.symm i, ?_⟩) (ih hT' (ks.map τ) (by simpa using hn))
    have h1 := apply_seedCoordinate_of_isFlip hT hT' hk hΘ (τ := τ) (fun _ => rfl) ks (τ.symm i)
    rwa [τ.apply_symm_apply] at h1

end Published5

end
