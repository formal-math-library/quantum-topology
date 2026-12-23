import Canon.Lemmas.MainEquivalence.Nilpotency.NilpotentCoadjoint
import Canon.Lemmas.MainEquivalence.OpenCell.Minors

/-!
# The filtration of a cocharacter

A cocharacter of a torus of a group filters every representation by its weights.  For a faithful
representation the points that keep the filtration are those of the attractor of the cocharacter; if
the group is semisimple and keeps the filtration, the cocharacter is zero.

## Main results

* `HopfAlgebra.WeightRep.forall_attractorIdeal_iff`: the points that keep the filtration.
* `HopfAlgebra.WeightRep.eq_zero_of_forall_lt`: semisimple groups keep no such filtration.
-/

noncomputable section

universe u

open SatakeTheory.Parabolic PositiveGradedBialgebra Matrix Multiplicative WithConv

namespace HopfAlgebra.WeightRep

variable {k H X : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [AddCommGroup X]
  {T : H →ₐc[k] AddMonoidAlgebra k X} {n : ℕ} (V : WeightRep T n)

/-- **The attractor of a cocharacter as the stabiliser of a filtration.** -/
theorem forall_attractorIdeal_iff
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) (l : X →+ ℤ)
    {R : Type u} [CommRing R] [Algebra k R] (g : WithConv (H →ₐ[k] R)) :
    (∀ a ∈ attractorIdeal (innerAction T) l, g.ofConv a = 0) ↔
      ∀ i j, l (V.χ i) < l (V.χ j) → g.ofConv (V.c i j) = 0 := by
  refine ⟨fun h i j hij => h _ (Ideal.subset_span ⟨_, by rw [map_sub]; omega,
    V.c_mem_grading i j⟩), fun h => ?_⟩
  refine (SatakeTheory.Parabolic.forall_attractorIdeal_iff (innerAction T) l
    (Points.ofAlgHom k H g.ofConv)).2 fun a => ?_
  have ha : a ∈ Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) := hV ▸ trivial
  induction ha using Algebra.adjoin_induction with
  | mem x hx =>
    obtain ⟨⟨i, j⟩, rfl⟩ := hx
    rw [pointHom_orbit_of_mem _ _ _ (V.c_mem_grading i j)]
    rcases lt_or_ge (l (V.χ i)) (l (V.χ j)) with hij | hij
    · have h0 : pointHom (Points.ofAlgHom k H g.ofConv) (V.c i j) = 0 := h i j hij
      exact ⟨0, by rw [h0, map_zero, map_zero, zero_mul]⟩
    · refine ⟨Polynomial.monomial (l (V.χ i - V.χ j)).toNat
        (pointHom (Points.ofAlgHom k H g.ofConv) (V.c i j)), ?_⟩
      rw [Polynomial.toLaurent_C_mul_T, Int.toNat_of_nonneg (by rw [map_sub]; omega)]
  | algebraMap r => exact ⟨Polynomial.C (algebraMap k R r), by
      rw [AlgHom.commutes, Polynomial.toLaurent_C]; rfl⟩
  | add x y _ _ hx hy =>
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hx, hy
    exact ⟨p + q, by rw [map_add, map_add, hp, hq]⟩
  | mul x y _ _ hx hy =>
    obtain ⟨⟨p, hp⟩, q, hq⟩ := hx, hy
    exact ⟨p * q, by rw [map_mul, map_mul, hp, hq]⟩

variable [IsAlgClosed k] [CharZero k] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]

/-- **A semisimple group keeps the filtration of no cocharacter.** -/
theorem eq_zero_of_forall_lt [LieAlgebra.IsKilling k (PointDerivation k H)]
    (hG : IsReductive k H) (hT : Function.Surjective T)
    (hV : Algebra.adjoin k (Set.range fun p : Fin n × Fin n => V.c p.1 p.2) = ⊤) {l : X →+ ℤ}
    (hl : ∀ i j, l (V.χ i) < l (V.χ j) → V.c i j = 0) : l = 0 := by
  let l' : X →+ k := (Int.castAddHom k).comp l
  have h1 (ξ : PointDerivation k H) : ⁅torusLie T l', ξ⁆ = 0 := by
    have h2 : toTangent ⁅torusLie T l', ξ⁆ = 0 := hG.eq_zero_of_forall_trace hV fun w => by
      have h3 : V.tangentMat (toTangent ⁅torusLie T l', ξ⁆) =
        V.formMat (toConv (PointDerivation.toForm k H ⁅torusLie T l', ξ⁆)) := rfl
      rw [h3, V.formMat_lie, V.formMat_torusLie]
      refine Finset.sum_eq_zero fun i _ => ?_
      rw [diag_apply, mul_apply]
      refine Finset.sum_eq_zero fun j _ => ?_
      rw [Matrix.sub_apply, diagonal_mul, mul_diagonal, V.formMat_apply, V.tangentMat_apply]
      rcases lt_trichotomy (l (V.χ i)) (l (V.χ j)) with h | h | h
      · simp [hl i j h]
      · simp [l', h, mul_comm]
      · simp [hl j i h]
    exact PointDerivation.ext fun a => LinearMap.congr_fun (congrArg Subtype.val h2) a
  have h2 : torusLie T l' = 0 := by
    have : LieAlgebra.ad k (PointDerivation k H) (torusLie T l') = 0 := LinearMap.ext h1
    refine (LieAlgebra.IsKilling.killingForm_nondegenerate k (PointDerivation k H)).1 _ fun ξ => ?_
    rw [killingForm_apply_apply, this]
    simp
  have h3 : l' = 0 := torusLieHom_injective T hT (h2.trans (map_zero (torusLieHom T)).symm)
  exact AddMonoidHom.ext fun x => by simpa [l'] using DFunLike.congr_fun h3 x

end HopfAlgebra.WeightRep
