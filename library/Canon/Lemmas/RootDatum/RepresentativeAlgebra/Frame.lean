import Canon.Lemmas.RootDatum.RepresentativeAlgebra.LieAlgebra

/-!
# The triangular frame of the group of a based root datum

The derivations of the operators of the simple roots are a triangular frame of the group of a
based root datum for its torus. So every based root datum is that of a connected algebraic group
with a triangular frame.

## Main results

* `RootPairing.Base.FunctionRing.triangularFrame`: the frame.
-/

noncomputable section

open Function HopfAlgebra

attribute [local instance] UniversalEnvelopingAlgebra.hopfAlgebra
attribute [local instance 100] LieRing.ofAssociativeRing

namespace RootPairing.Base.FunctionRing

universe u

variable {ι X Y : Type u} [AddCommGroup X] [AddCommGroup Y] {P : RootDatum ι X Y}
  [Fintype ι] [P.IsReduced] [Module.Free ℤ X] [Module.Finite ℤ X]
  (k : Type u) [Field k] [CharZero k] (b : P.Base)

/-- The derivations of the operators of the simple roots, as a triangular frame of the group of
the based root datum. -/
def triangularFrame : TriangularFrame (torus k b) b where
  e i := lieMap k b (FreeLieAlgebra.of k (Sum.inl i))
  f i := lieMap k b (FreeLieAlgebra.of k (Sum.inr (Sum.inl i)))
  surjective := torus_surjective
  lie_torus_e l i := lie_torusLie_lieMap l (Sum.inl i)
  lie_torus_f l i := by
    rw [lie_torusLie_lieMap l (Sum.inr (Sum.inl i))]
    simp [genWeight]
  lie_e_f i j := by
    classical
    convert lie_lieMap_e_f (k := k) i j
  lieSpan_eq_top := by
    refine eq_top_iff.2 fun ξ h => ?_
    clear h
    obtain ⟨x, rfl⟩ : ξ ∈ LinearMap.range (lieMap k b).toLinearMap := by
      rw [range_lieMap]
      exact Submodule.mem_top
    induction x using freeLie_induction (b := b) with
    | hof s =>
      refine LieSubalgebra.subset_lieSpan ?_
      rcases s with i | i | y
      · exact Or.inl (Or.inr ⟨i, rfl⟩)
      · exact Or.inr ⟨i, rfl⟩
      · exact Or.inl (Or.inl ⟨_, (lieMap_genY y).symm⟩)
    | h0 =>
      rw [map_zero]
      exact zero_mem _
    | hadd x y hx hy =>
      rw [map_add]
      exact add_mem hx hy
    | hsmul c x hx =>
      rw [map_smul]
      exact SMulMemClass.smul_mem c hx
    | hlie x y hx hy =>
      rw [LieHom.coe_toLinearMap, LieHom.map_lie]
      exact LieSubalgebra.lie_mem _ hx hy

end RootPairing.Base.FunctionRing
