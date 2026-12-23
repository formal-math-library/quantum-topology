import Canon.Other.Proofs.Lemmas.Manifold.Torsion.ExteriorFlags
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagSimplices
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.MiddleSides
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.OffWeight

/-!
# Segments between the barycentres of flags

In a subdivision along flags the segment between the barycentres of a flag and of its facet lies in
the last simplex, at weight at least a quarter off any set in which the last faces are not.

## Main results

* `Canon.SmoothTriangulation.IsFlagSubdivision.segment_simplexOf_mem`
* `Canon.SmoothTriangulation.linkingValues_neg`
-/

noncomputable section

open Set
open scoped Manifold

namespace Canon.SmoothTriangulation

variable {M : Type} [TopologicalSpace M] [T2Space M]
  [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M] [IsManifold (𝓡 3) 1 M] [Nonempty M]
  {T T' : SmoothTriangulation 3 M}
  {F : Fin T'.numVertices → Finset (Fin T.numVertices)} {C : Finset (Fin T.numVertices)}

omit [T2Space M] in
open Classical in
/-- The points of the segment from the barycentre of a facet to that of the flag lie in the last
simplex of the flag, at weight at least a quarter. -/
theorem IsFlagSubdivision.segment_simplexOf_mem (h : T.IsFlagSubdivision T' F)
    {r s : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1) (fun s => ¬s.1 ⊆ C) 3}
    (hrs : EndingFlag.incidence r s ≠ 0) (x : stdSimplex ℝ (Fin 2)) :
    T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
        x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s)) ∈ T.simplex s.last.1 ∧
      1 / 4 ≤ T'.offWeight (Finset.univ.filter fun v => ¬F v ⊆ C)
        (T'.extend (x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
          x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s))) := by
  have hrange : ∀ t : {s // s ∈ T.complex.faces}, ∃ v, F v = t.1 := fun t => h.exists_vertex t.2
  have hsub : EndingFlag.simplexOf F r ⊆ EndingFlag.simplexOf F s := fun v hv => by
    obtain ⟨j, hj⟩ := EndingFlag.mem_simplexOf.1 hv
    obtain ⟨j', -, hj'⟩ := Finset.mem_image.1 (EndingFlag.mem_image_seq_of_incidence hrs
      (Finset.mem_image_of_mem (r.seq rfl) (Finset.mem_univ j)))
    exact EndingFlag.mem_simplexOf.2 ⟨j', hj.trans (congrArg Subtype.val hj'.symm)⟩
  have hface : EndingFlag.simplexOf F s ∈ T'.complex.faces :=
    h.mem_faces_iff.2 ⟨EndingFlag.simplexOf_nonempty hrange,
      fun _ hv _ hw => EndingFlag.subset_or_subset_of_mem hv hw⟩
  have hbs := simplexBarycentre_mem_closedSimplex (T'.complex.isRelLowerSet_faces hface).1
  have hbr : simplexBarycentre (EndingFlag.simplexOf F r) ∈
      closedSimplex (EndingFlag.simplexOf F s) :=
    closedSimplex_mono hsub
      (simplexBarycentre_mem_closedSimplex (EndingFlag.simplexOf_nonempty hrange))
  set y := x.1 0 • simplexBarycentre (EndingFlag.simplexOf F r) +
    x.1 1 • simplexBarycentre (EndingFlag.simplexOf F s) with hydef
  have hx : x.1 0 + x.1 1 = 1 := by simpa [Fin.sum_univ_two] using x.2.2
  have hy : y ∈ closedSimplex (EndingFlag.simplexOf F s) :=
    ⟨convex_stdSimplex ℝ _ hbr.1 hbs.1 (x.2.1 0) (x.2.1 1) hx, fun v hv => by
      simp [y, hbr.2 v hv, hbs.2 v hv]⟩
  let p : geometricRealization T'.complex := ⟨y, mem_iUnion₂.2 ⟨_, hface, hy⟩⟩
  have hp : T'.extend y = T'.homeo p := T'.extend_apply p
  have hw : T'.weights (T'.homeo p) = y := by simp [Triangulation.weights, p]
  rw [hp]
  refine ⟨?_, ?_⟩
  · rw [Triangulation.mem_simplex_iff_weights]
    refine ⟨T.weights_mem_stdSimplex _, fun i hi => ?_⟩
    rw [h.weights_eq, hw, Finset.sum_apply]
    refine Finset.sum_eq_zero fun v _ => ?_
    by_cases hv : v ∈ EndingFlag.simplexOf F s
    · simp [simplexBarycentre, show i ∉ F v from fun h' =>
        hi ((EndingFlag.first_subset_of_mem hv).2 h')]
    · simp [hy.2 v hv]
  · set D := Finset.univ.filter fun v => ¬F v ⊆ C
    have hsum : ∀ f : EndingFlag (fun r s : {s // s ∈ T.complex.faces} => r.1 ⊂ s.1)
        (fun s => ¬s.1 ⊆ C) 3,
        1 / 4 ≤ ∑ v ∈ D, simplexBarycentre (EndingFlag.simplexOf F f) v := fun f => by
      obtain ⟨v, hv⟩ := hrange f.last
      have hvm : v ∈ EndingFlag.simplexOf F f :=
        EndingFlag.mem_simplexOf.2 ⟨Fin.last _, by rw [f.seq_last]; exact hv⟩
      have hvD : v ∈ D := Finset.mem_filter.2 ⟨Finset.mem_univ _, hv ▸ f.mem_last⟩
      have hnn : ∀ u, 0 ≤ simplexBarycentre (EndingFlag.simplexOf F f) u := fun u =>
        (simplexBarycentre_mem_closedSimplex ⟨v, hvm⟩).1.1 u
      refine le_trans ?_ (Finset.single_le_sum (fun u _ => hnn u) hvD)
      rw [simplexBarycentre, if_pos hvm, EndingFlag.card_simplexOf hrange h.injective, one_div]
      refine inv_anti₀ (by positivity) ?_
      exact_mod_cast Nat.succ_le_succ f.deg_le
    have he : T'.offWeight D (T'.homeo p) = x.1 0 * ∑ v ∈ D,
        simplexBarycentre (EndingFlag.simplexOf F r) v + x.1 1 * ∑ v ∈ D,
        simplexBarycentre (EndingFlag.simplexOf F s) v := by
      rw [offWeight, Homeomorph.symm_apply_apply]
      simp [p, y, Finset.mul_sum, Finset.sum_add_distrib]
    rw [he]
    nlinarith [mul_le_mul_of_nonneg_left (hsum r) (x.2.1 0),
      mul_le_mul_of_nonneg_left (hsum s) (x.2.1 1)]

omit [Nonempty M] [T2Space M] in
/-- Linking values of paths in a simplex change sign with the direction. -/
theorem linkingValues_neg {L : Link} {e : ↥(L.sphereImage)ᶜ ≃ₜ ↥(T.simplex C)ᶜ}
    {W : ↥(T.simplex C)ᶜ → ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    {θ : ↥(T.simplex C)ᶜ → Fin L.numComponents → ℤ}
    (hW : ∀ s ∈ T.complex.faces, ∀ (x y : ↥(T.simplex C)ᶜ) (γ : Path x y),
      (∀ t, (γ t : M) ∈ T.simplex s) → ∀ i,
        W x y i = -L.linkingCocycle i (Hurewicz.pathSimplex (γ.map e.symm.continuous)) +
          θ y i - θ x i)
    {s : Finset (Fin T.numVertices)} (hs : s ∈ T.complex.faces) {x y : ↥(T.simplex C)ᶜ}
    (hx : (x : M) ∈ T.simplex s) (hy : (y : M) ∈ T.simplex s) : -W y x = W x y := by
  have h0 : W x x = 0 := add_eq_left.1 (IsFlagSubdivision.linkingValues_add hW hs hx hx hx)
  rw [neg_eq_iff_add_eq_zero, add_comm, IsFlagSubdivision.linkingValues_add hW hs hx hy hx, h0]

end Canon.SmoothTriangulation

end
