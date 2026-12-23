import Canon.Lemmas.StatementNotions.WebsterWilliamson.Dual.DualHomology
import Canon.Lemmas.StatementNotions.WebsterWilliamson.WeightShifts

/-!
# Weights and the dual complex, on charts

## Main definitions

* `WebsterWilliamson.Charts.HasDualWeightGE v K`: the dual of `K` has weights at most `-v`.
* `WebsterWilliamson.Charts.IsDualPure v K`: the complex `K` is pure of weight `v`.
-/

open CategoryTheory DerivedCategory

namespace WebsterWilliamson

open Charts

variable {n : ℕ} {w : List (Fin (n - 1) × Bool)} {k : Type} [Field k] [Fintype k] {F : Type}
  [Field F] [Algebra k F] [IsAlgClosure k F] {ℓ : ℕ} [Fact ℓ.Prime] [NeZero (ℓ : k)]
  {E : IntermediateField ℚ_[ℓ] (AlgebraicClosure ℚ_[ℓ])} [FiniteDimensional ℚ_[ℓ] E]

/-- The complex `K` has weights at least `v`: the dual complex has weights at most `-v`. -/
def Charts.HasDualWeightGE (v : ℤ) : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasLattice fun L ↦ ∀ j, HasPointwiseWeights ((Weil.dualHomology _ F _ ℓ j).obj
    (.op ((toSystem _ F _).mapDerivedPlus.obj L))) (Set.Iic (-v + j))

/-- The complex `K` is pure of weight `v`: it has weights at most `v` and at least `v`. -/
def Charts.IsDualPure (v : ℤ) : ObjectProperty (RationalComplex (braidStack w k) F E) :=
  HasWeightLE v ⊓ HasDualWeightGE v

variable {v : ℤ} {K : RationalComplex (braidStack w k) F E}

instance : (IsDualPure v : ObjectProperty
    (RationalComplex (braidStack w k) F E)).IsClosedUnderIsomorphisms :=
  inferInstanceAs (HasWeightLE v ⊓ HasLattice _).IsClosedUnderIsomorphisms

theorem Charts.HasDualWeightGE.shift (h : HasDualWeightGE v K) (a : ℤ) :
    HasDualWeightGE (v + a) (K⟦a⟧) :=
  HasLattice.shift h a fun L L' e h j ↦ by
    let T := (toSystem (braidStack w k) F (IntegerRing E)).mapDerivedPlus
    obtain ⟨i⟩ := Weil.nonempty_shift_dualHomology_iso (S := braidStack w k) (F := F)
      (R := IntegerRing E) (ℓ := ℓ) (sub_add_cancel j a)
    have h' := h (j - a)
    rw [show -v + (j - a) = -(v + a) + j by ring] at h'
    exact h'.of_iso ((Weil.dualHomology _ F _ ℓ j).mapIso
      (T.mapIso e ≪≫ (T.commShiftIso a).app L).symm.op ≪≫ i.app (.op (T.obj L)))

theorem Charts.IsDualPure.shift (h : IsDualPure v K) (a : ℤ) : IsDualPure (v + a) (K⟦a⟧) :=
  ⟨h.1.shift a, h.2.shift a⟩

end WebsterWilliamson
