/-
An Ising braided category over every algebraically closed field of characteristic zero.
-/
import Canon.Lemmas.QuantumSl2.IsingFusion
import Canon.Lemmas.TensorCat.SmallModel
import Canon.Lemmas.TensorCat.FPdimCatEquivalence
import Canon.Lemmas.TensorCat.PointedEquivalence
import Canon.TensorCat.IsingBraided
import Mathlib.RingTheory.RootsOfUnity.AlgebraicallyClosed

/-!
# Existence of Ising braided categories

* `TensorCat.exists_isIsingBraided`: over an algebraically closed field of characteristic zero
  in `Type v` there is an Ising braided category with objects in `Type (v + 1)` and morphisms in
  `Type v`.  It is the quotient category of quantum `sl₂` at a parameter `s` with `s ^ 4` a
  primitive fourth root of unity, moved to a model with objects in that universe.
-/

open CategoryTheory MonoidalCategory

universe w v u

namespace TensorCat

/-- An equivalence of monoidal categories carries a braiding back: a fusion category that is
tensor equivalent to a braided one has a braiding for which some equivalence is braided. -/
theorem IsTensorEquivalent.exists_braidedCategory (k : Type w) [Field k] {C : Type u}
    [Category.{v} C] [Preadditive C] [Linear k C] [MonoidalCategory C] {D : Type*}
    [Category D] [Preadditive D] [Linear k D] [MonoidalCategory D] [BraidedCategory D]
    (h : IsTensorEquivalent k C D) :
    ∃ _ : BraidedCategory C, IsBraidedEquivalent k C D := by
  obtain ⟨F, hM, hT, hE⟩ := h
  have := hE
  let b : BraidedCategory C := BraidedCategory.ofFullyFaithful F
  let hB : F.Braided :=
    { hM with
      braided := fun X Y => by
        change Functor.LaxMonoidal.μ F X Y ≫ F.map (F.preimage _) = _
        simp }
  exact ⟨b, F, hB, hT, hE⟩

/-- Over an algebraically closed field of characteristic zero there is an Ising braided
category, with objects one universe above the morphisms. -/
theorem exists_isIsingBraided (k : Type v) [Field k] [IsAlgClosed k] [CharZero k] :
    ∃ (I : Type (v + 1)) (_ : Category.{v} I) (_ : Preadditive I) (_ : Linear k I)
      (_ : MonoidalCategory I) (_ : BraidedCategory I) (_ : IsFusion k I), IsIsingBraided k I := by
  obtain ⟨i, hi⟩ := HasEnoughRootsOfUnity.prim (M := k) (n := 4)
  obtain ⟨a, ha⟩ := IsAlgClosed.exists_pow_nat_eq i (show 0 < 4 by norm_num)
  have ha0 : a ≠ 0 := by
    rintro rfl
    exact hi.ne_zero (by norm_num) (by simpa using ha.symm)
  let s : kˣ := Units.mk0 a ha0
  have hs : IsPrimitiveRoot ((s : k) ^ 4) 4 := by simpa [s, ha] using hi
  have hD := QuantumSl2.FundamentalQuotient.isFusion (by norm_num) hs
  obtain ⟨I, hI, hP, hL, hM, hF, he⟩ :=
    exists_small_isFusion_isTensorEquivalent.{v, v, v + 1} k (QuantumSl2.FundamentalQuotient s)
  obtain ⟨hB, -⟩ := IsTensorEquivalent.exists_braidedCategory k he
  refine ⟨I, hI, hP, hL, hM, hB, hF, ?_, fun hp => ?_⟩
  · rw [FPdimCat_eq_of_isTensorEquivalent k he,
      QuantumSl2.FundamentalQuotient.FPdimCat_of_four hs]
  · exact QuantumSl2.FundamentalQuotient.not_isPointed_of_four hs
      ((isPointed_iff_of_isTensorEquivalent he).1 hp)

end TensorCat
