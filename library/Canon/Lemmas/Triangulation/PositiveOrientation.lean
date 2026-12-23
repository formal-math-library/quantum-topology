import Canon.Lemmas.Checks.Triangulation.TopDimension
import Canon.Lemmas.Links3.Manifold.LocalCycleClass
import Canon.Lemmas.ShortProofs.TuraevViro.BordismTriangulation.RelativeFields.PositivePermutation
import Canon.Lemmas.ShortProofs.TuraevViro.ClosedValues.FundamentalCycle
import Canon.Lemmas.Triangulation.ClosedManifoldOrientation
import Canon.Lemmas.Triangulation.PositiveOrderings

/-!
# The orientation of a triangulation whose signs tell the positive orderings

An ordering of the vertices of a top simplex of a triangulated oriented manifold is positive when it
agrees with the orientation of the manifold.  On a closed manifold the signs that tell which top
simplices are positively ordered by the numbers of their vertices are an orientation of the
triangulation: every simplex of codimension one is in the boundary of exactly two top simplices,
once with the sign `1` and once with the sign `-1`.

## Main results

* `TriangulationB.exists_orientation_sign_eq_one_iff_isPositiveOrdering`
-/

open AlgebraicTopology Module
open scoped Manifold

namespace TriangulationB

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H} {M : Type} [TopologicalSpace M]
  [ChartedSpace H M] [IsManifold I 1 M] [T2Space M] [BoundarylessManifold I M] {d : ℕ}

/-- The generators of the local homology that an orientation of the tangent spaces gives. -/
private theorem exists_rOrientation (hd : finrank ℝ E = d + 1) (o : Manifold.Orientation I M) :
    ∃ μ : TopManifold.ROrientation ℤ (d + 1) M, ∀ x, ∃ z : singularChain M (d + 1),
      Manifold.IsLocalCycleAt o z x ∧ relChainClass {x}ᶜ (d + 1) z = (μ.toFun x).val := by
  have h0 : finrank ℝ E ≠ 0 := by omega
  rw [← hd]
  obtain ⟨μ, hμ, -⟩ := SharedLemmasB.existsUnique_isHomologicalForm h0 o
  exact ⟨μ, fun x => Published3.exists_isLocalCycleAt_of_hasSimplexClass (hμ x)⟩

/-- Some orientation of the triangulation gives every top simplex the sign of its positive
orderings. -/
private theorem exists_orientation_sign_eq (hM : TopManifold.IsClosedManifold (d + 1) M)
    (hd : finrank ℝ E = d + 1) (o : Manifold.Orientation I M) (T : TriangulationB M) :
    ∃ oT : T.Orientation (d + 1), ∀ (s : T.Simplex (d + 1)) (π : Equiv.Perm (Fin (d + 2))),
      T.IsPositiveOrdering o (s.vertex ∘ π) → Equiv.Perm.sign π = oT.sign s := by
  obtain ⟨μ, hμ⟩ := exists_rOrientation hd o
  obtain ⟨e, he⟩ := Orientation.exists_equiv_rOrientation hM T
  refine ⟨e.symm μ, fun s π h => ?_⟩
  obtain ⟨t⟩ := Checks.openSimplex_nonempty (d + 1)
  have hloc := ShortProofs.TVClosedValues.isLocalCycleAt_single_of_isPositiveOrdering hd s π h t
  obtain ⟨z, hz, hzμ⟩ := hμ (s.toSingular (stdSimplex.map π (barycentric t)))
  have h1 := he (e.symm μ) s (stdSimplex.map π (barycentric t)) fun i => by
    rw [ShortProofs.TVClosedValues.map_perm_apply]
    exact (ShortProofs.TVClosedValues.barycentric_pos t _).ne'
  rw [e.apply_symm_apply, ← hzμ, Published3.relChainClass_eq_of_isLocalCycleAt hd
    BoundarylessManifold.isInteriorPoint hz hloc] at h1
  by_contra hne
  refine Published3.relChainClass_ne_neg_of_isLocalCycleAt hd (by omega) hloc (h1.trans ?_)
  rw [Int.units_ne_iff_eq_neg.1 (Ne.symm hne), Units.val_neg, Finsupp.single_neg,
    ← neg_one_zsmul (Finsupp.single _ _), relChainClass_zsmul
      (Published3.singularChainBoundary_mem_of_isLocalCycleAt hd hloc), neg_one_zsmul]

/-- **The orientation of a triangulation by positive orderings.**  Let `M` be a closed manifold of
dimension `d + 1` oriented by `o`, and let every top simplex of the triangulation `T` of `M` have a
positive ordering.  Then `T` has an orientation in which a top simplex has the sign `1` just when
the increasing order of its vertices is positive.  So every `d`-simplex is in the boundary of
exactly two top simplices, once with the sign `1` and once with the sign `-1`: as the `i`-th face of
`s` it has the sign `(-1) ^ i * sign s`. -/
theorem exists_orientation_sign_eq_one_iff_isPositiveOrdering [CompactSpace M]
    (hd : finrank ℝ E = d + 1) {o : Manifold.Orientation I M} {T : TriangulationB M}
    (hT : T.IsSmoothlyOrientable o id (d + 1)) :
    ∃ oT : T.Orientation (d + 1),
      (∀ s : T.Simplex (d + 1), oT.sign s = 1 ↔ T.IsPositiveOrdering o s.vertex) ∧
      ∀ t : T.Simplex d, ∃ (s s' : T.Simplex (d + 1)) (i i' : Fin (d + 2)), s ≠ s' ∧
        (∀ r : T.Simplex (d + 1), t.1 ⊆ r.1 ↔ r = s ∨ r = s') ∧
        s.face i = t ∧ (-1) ^ (i : ℕ) * oT.sign s = 1 ∧
        s'.face i' = t ∧ (-1) ^ (i' : ℕ) * oT.sign s' = -1 := by
  have hM : TopManifold.IsClosedManifold (d + 1) M := hd ▸
    TopManifold.isClosedManifold_of_compactSpace fun x =>
      SharedLemmasB.exists_euclideanChart (I := I) x
  obtain ⟨oT, hoT⟩ := exists_orientation_sign_eq hM hd o T
  refine ⟨oT, fun s => ⟨fun hs => ?_, fun h => (hoT s 1 h).symm.trans (map_one _)⟩,
    (exists_orientation_sign_eq_iff hM T oT.sign).1 ⟨oT, rfl⟩⟩
  obtain ⟨v, hv, hpos⟩ := (hT s.1 s.2.1).2 s.2.2
  obtain ⟨s', π, rfl⟩ := Simplex.exists_vertex_comp_eq hpos.1 (hv ▸ s.2.1)
  obtain rfl : s' = s := Subtype.ext ((s'.image_vertex_comp π).symm.trans hv)
  have := (hpos.comp_perm π⁻¹).1 (by rw [Equiv.Perm.sign_inv, hoT s' π hpos, hs])
  rwa [Function.comp_assoc, ← Equiv.Perm.coe_mul, mul_inv_cancel] at this

end TriangulationB
