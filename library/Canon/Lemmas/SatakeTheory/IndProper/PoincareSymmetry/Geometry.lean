import Canon.Lemmas.AlgebraicGeometry.OpenDenseDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothDimension
import Canon.Lemmas.AlgebraicGeometry.SmoothGeometricallyReduced
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.LineComparison
import Mathlib.AlgebraicGeometry.AlgClosed.Basic

/-!
# Geometric inputs of Poincaré symmetry

A proper closed subset of an integral scheme with a smooth open piece of dimension `d` has
dimension less than `d`, the projective line is integral, and a non-empty open of a variety over
an algebraically closed field contains a rational point.

## Main results

* `SatakeTheory.topologicalKrullDim_lt_of_isOpen`
* `SatakeTheory.isIntegral_lineVariety`
* `SatakeTheory.exists_point_mem`
-/

universe u

open CategoryTheory AlgebraicGeometry TopologicalSpace Topology ClassicalLanglands
  ClassicalLanglands.ProperComparison

attribute [local instance] MvPolynomial.gradedAlgebra

noncomputable section

namespace SatakeTheory

/-- A proper closed subset of an irreducible space of dimension at most `n` has smaller
dimension. -/
theorem topologicalKrullDim_lt_of_isClosed {T : Type*} [TopologicalSpace T] [IrreducibleSpace T]
    {Z : Set T} (hZ : IsClosed Z) (hne : Z ≠ Set.univ) {n : ℕ}
    (hT : topologicalKrullDim T ≤ n) : topologicalKrullDim Z < n := by
  by_contra hlt
  obtain ⟨l, hl⟩ := Order.le_krullDim_iff.1 (le_of_not_gt hlt)
  let m := l.map _ (IrreducibleCloseds.map_strictMono_of_isInducing
    (f := ((↑) : Z → T)) IsInducing.subtypeVal)
  let top : IrreducibleCloseds T := ⟨Set.univ, IrreducibleSpace.isIrreducible_univ T, isClosed_univ⟩
  have htop : m.last < top := by
    refine lt_of_le_of_ne (fun _ _ => trivial) fun h => hne (Set.eq_univ_of_univ_subset ?_)
    refine (congrArg SetLike.coe h).symm.subset.trans (closure_minimal ?_ hZ)
    rintro _ ⟨x, -, rfl⟩
    exact x.2
  have h := (Order.LTSeries.length_le_krullDim (m.snoc top htop)).trans hT
  simp [m, hl] at h
  norm_cast at h
  omega

variable {k : Type u} [Field k]

/-- A proper closed subset of an integral scheme having a non-empty open piece smooth of relative
dimension `d` has dimension less than `d`. -/
theorem topologicalKrullDim_lt_of_isOpen [IsAlgClosed k] {X : Scheme.{u}} [IsIntegral X]
    (a : X ⟶ Spec (.of k)) [LocallyOfFiniteType a] (U : X.Opens) (hU : (U : Set X).Nonempty)
    (d : ℕ) [SmoothOfRelativeDimension d (U.ι ≫ a)] {Z : Set X} (hZ : IsClosed Z)
    (hne : Z ≠ Set.univ) : topologicalKrullDim Z < d := by
  have : Nonempty U.toScheme := hU.to_subtype
  refine topologicalKrullDim_lt_of_isClosed hZ hne ?_
  calc topologicalKrullDim X
      = topologicalKrullDim (Set.univ : Set X) :=
        ((Homeomorph.Set.univ X).isHomeomorph.topologicalKrullDim_eq).symm
    _ ≤ topologicalKrullDim ↑(Set.univ ∩ (U : Set X)) :=
        topologicalKrullDim_le_inter_of_isOpen a isClosed_univ
          (IrreducibleSpace.isIrreducible_univ X) U.isOpen (by simpa using hU)
    _ ≤ topologicalKrullDim U.toScheme :=
        (IsEmbedding.inclusion (Set.inter_subset_right (s := Set.univ))).isInducing
          |>.topologicalKrullDim_le
    _ = d := topologicalKrullDim_eq_of_smoothOfRelativeDimension (U.ι ≫ a) d

/-- The projective line is integral. -/
instance isIntegral_lineVariety : IsIntegral (lineVariety (k := k)).obj.left := by
  let 𝒜 := AlgebraicGeometry.grading 1 k
  have hbot : ¬HomogeneousIdeal.irrelevant 𝒜 ≤ ⊥ := fun h =>
    MvPolynomial.X_ne_zero (0 : Fin 2) (R := k) (Ideal.mem_bot.1
      (show MvPolynomial.X (0 : Fin 2) ∈ (⊥ : HomogeneousIdeal 𝒜).toIdeal from
        h (HomogeneousIdeal.mem_irrelevant_of_mem _ one_pos
          (MvPolynomial.isHomogeneous_X k (0 : Fin 2)))))
  let η : ProjectiveSpectrum 𝒜 := ⟨⊥, by simpa using Ideal.isPrime_bot, hbot⟩
  have : IrreducibleSpace (lineVariety (k := k)).obj.left := by
    show IrreducibleSpace (ProjectiveSpectrum 𝒜)
    have h : closure {η} = Set.univ := Set.eq_univ_of_forall fun x =>
      (ProjectiveSpectrum.le_iff_mem_closure _ _ _).1
        (show η.asHomogeneousIdeal ≤ x.asHomogeneousIdeal from bot_le)
    refine (irreducibleSpace_def _).2 ?_
    rw [Set.top_eq_univ, ← h]
    exact isIrreducible_singleton.closure
  have := isReduced_of_smooth (lineVariety (k := k)).obj.hom
  exact isIntegral_of_irreducibleSpace_of_isReduced _

/-- A non-empty open of a variety over an algebraically closed field contains a point. -/
theorem exists_point_mem [IsAlgClosed k] {X : SmoothVariety k} (U : X.obj.left.Opens)
    (hU : (U : Set X.obj.left).Nonempty) : ∃ x : point ⟶ X, pointImage x ∈ U := by
  have := LocallyOfFiniteType.jacobsonSpace X.obj.hom
  obtain ⟨p, hpU, hp⟩ := nonempty_inter_closedPoints hU U.isOpen.isLocallyClosed
  refine ⟨ObjectProperty.homMk (Over.homMk (pointOfClosedPoint X.obj.hom p hp)
    (pointOfClosedPoint_comp X.obj.hom p hp)), ?_⟩
  exact Set.mem_of_eq_of_mem (pointOfClosedPoint_apply X.obj.hom p hp _) hpU

end SatakeTheory
