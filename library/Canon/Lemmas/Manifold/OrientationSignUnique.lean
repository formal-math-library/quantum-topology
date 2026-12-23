/-
The signs of the simplices of a triangulation are determined by the orientation of the
manifold.
-/
import Canon.Lemmas.Manifold.FundamentalCycleRigid
import Canon.Lemmas.Triangulation.SimplexLocalHomology
import Canon.StateSum.ManifoldInvariant

/-!
# The signs of an oriented triangulation are determined

Let `T` be a triangulation of a manifold `M` without boundary, of positive dimension, and let
`o` be an orientation of `M`.  Signs on the top-dimensional simplices of `T` whose signed sum
is a fundamental cycle of `(M, o)` are unique: at the barycentre of a simplex the cycle is
homologous, relative to the complement of the point, to the simplex with its sign, and a
fundamental cycle represents a generator of the local homology there.

* `TriangulationB.Orientation.sign_eq_of_isFundamentalCycle`: the signs agree.
* `TriangulationB.Orientation.eq_of_isFundamentalCycle`: the two sign functions with their
  cycle conditions are equal.
-/

open scoped Manifold
open Module AlgebraicTopology

namespace TriangulationB

/-- The signed sum of the simplices of an oriented triangulation is homologous, relative to the
complement of the barycentre of a simplex `s`, to `s` with its sign: no other simplex of the
dimension of `s` passes through that point. -/
theorem Orientation.homologousRel_singularChain_single {X : Type} [TopologicalSpace X]
    {T : TriangulationB X} {d : ℕ} (oT : T.Orientation d) (s : T.Simplex d) :
    HomologousRel {s.toSingular stdSimplex.barycenter}ᶜ oT.singularChain
      (Finsupp.single s.toSSet ((oT.sign s : ℤˣ) : ℤ)) := by
  classical
  have hb : ∀ i, (stdSimplex.barycenter : stdSimplex ℝ (Fin (d + 1))) i ≠ 0 := fun i =>
    inv_ne_zero (Nat.cast_ne_zero.2 Fintype.card_ne_zero)
  have hrest : ∑ t ∈ Finset.univ.erase s, Finsupp.single t.toSSet ((oT.sign t : ℤˣ) : ℤ) ∈
      singularChainsIn X {s.toSingular stdSimplex.barycenter}ᶜ d := by
    refine Submodule.sum_mem _ fun t ht => ?_
    refine single_mem_singularChainsIn_of_forall_mem _ (fun y hy => ?_) _
    have hy' : t.toSingular y = s.toSingular stdSimplex.barycenter := by
      rw [← hy, Simplex.toSSet]
      exact (congrArg (fun f : C(stdSimplex ℝ (Fin (d + 1)), X) => f y)
        (SingularSimplex.toMap_ofMap t.toSingular)).symm
    exact (Finset.mem_erase.1 ht).1 (Simplex.eq_of_toSingular_eq hb hy')
  refine ⟨0, _, Submodule.neg_mem _ hrest, ?_⟩
  rw [map_zero, Orientation.singularChain, ← Finset.add_sum_erase _ _ (Finset.mem_univ s)]
  abel

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {M : Type} [TopologicalSpace M] [ChartedSpace H M] [IsManifold I 1 M] [T2Space M]
  [BoundarylessManifold I M] {o : Manifold.Orientation I M} {T : TriangulationB M} {d : ℕ}

/-- Two families of signs on the simplices of dimension `d + 1` of a triangulation of a
manifold without boundary whose signed sums are fundamental cycles for the same orientation
give every simplex the same sign. -/
theorem Orientation.sign_eq_of_isFundamentalCycle (oT oT' : T.Orientation (d + 1))
    (h : Manifold.IsFundamentalCycle o oT.singularChain)
    (h' : Manifold.IsFundamentalCycle o oT'.singularChain) (s : T.Simplex (d + 1)) :
    oT.sign s = oT'.sign s := by
  have hx : I.IsInteriorPoint (s.toSingular stdSimplex.barycenter) :=
    BoundarylessManifold.isInteriorPoint
  have hloc := h.2.2 _ hx
  have h1 := oT.homologousRel_singularChain_single s
  have h2 := oT'.homologousRel_singularChain_single s
  have h12 := Manifold.IsLocalCycleAt.homologousRel h.1 hx hloc (h'.2.2 _ hx)
  by_contra hne
  have hneg : oT'.sign s = -oT.sign s := by
    rcases Int.units_eq_one_or (oT.sign s) with e | e <;>
      rcases Int.units_eq_one_or (oT'.sign s) with e' | e'
    · exact absurd (e.trans e'.symm) hne
    · rw [e, e']
    · rw [e, e', neg_neg]
    · exact absurd (e.trans e'.symm) hne
  rw [hneg, Units.val_neg, Finsupp.single_neg] at h2
  obtain ⟨w, u, hu, hw⟩ := h1.add (h12.trans h2)
  refine Manifold.IsLocalCycleAt.zsmul_not_homologousRel_zero h.1 hx hloc (N := 2)
    (by norm_num) ⟨w, u, hu, ?_⟩
  rw [hw, add_neg_cancel, two_smul]

/-- Two orientations of a triangulation of a manifold without boundary, in the combinatorial
form, whose signed sums are fundamental cycles for the same orientation of the manifold are
equal. -/
theorem Orientation.eq_of_isFundamentalCycle (oT oT' : T.Orientation (d + 1))
    (h : Manifold.IsFundamentalCycle o oT.singularChain)
    (h' : Manifold.IsFundamentalCycle o oT'.singularChain) : oT = oT' := by
  have hs : oT.sign = oT'.sign := funext (Orientation.sign_eq_of_isFundamentalCycle oT oT' h h')
  cases oT
  cases oT'
  cases hs
  rfl

end TriangulationB
