/-
Scaling the skein algebra of a marked surface by the numbers of ends.
-/
import Canon.Lemmas.Skein.MullerMonomials.Grading

/-!
# Scaling the skein algebra by the numbers of ends

The skein algebra of a marked surface is graded by the numbers of ends over a family of unions of
components of the end locus. So a character of the degrees gives an endomorphism of the algebra that
multiplies the class of every tangle by the value of the character at its degree.

## Main results

* `Skein.MullerSkein.exists_algHom_smul`.
-/

open scoped Manifold ContDiff

namespace Skein.MullerSkein

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  {S : Type*} [TopologicalSpace S] [ChartedSpace H S] [IsManifold I ∞ S] [T2Space S]
  (o : Manifold.Orientation I S) {P : Set S} {R : Type*} [CommRing R] (q : Rˣ)
  {ι : Type*} {C : ι → Set S}

/-- **A character of the numbers of ends scales the skein algebra**: there is an endomorphism of the
algebra that multiplies homogeneous elements by the value of the character at their degree. -/
theorem exists_algHom_smul (hC : ∀ i, ∀ x ∈ P, x ∈ C i → connectedComponentIn P x ⊆ C i)
    (χ : Multiplicative (ι → ℕ) →* R) :
    ∃ δ : MullerSkein o P R q →ₐ[R] MullerSkein o P R q, ∀ d x, IsHomogeneous C d x →
      δ x = χ (.ofAdd d) • x := by
  let f : MarkedTangle I P → MullerSkein o P R q := fun T =>
    χ (.ofAdd (StatedTangle.endDegree C T)) • mk o P R q T
  have hf : ∀ T T' : MarkedTangle I P, T.1.2 = T'.1.2 →
      f T' = χ (.ofAdd (StatedTangle.endDegree C T)) • mk o P R q T' := fun T T' h =>
    congrArg (fun d => χ (.ofAdd d) • mk o P R q T')
      (funext fun i => (StatedTangle.endCount_congr_ends h (C i)).symm)
  obtain ⟨F, hF⟩ := exists_lift o P R q f
    (fun T T' h => by
      simp only [f]
      rw [mk_eq_of_isotopic o P R q h, show StatedTangle.endDegree C T = StatedTangle.endDegree C T'
        from funext fun i => h.endCount_eq (hC i)])
    (fun Tp T0 Ti h => by
      obtain ⟨-, -, -, -, -, -, -, -, hA, hB⟩ := id h
      rw [hf Tp T0 hA, hf Tp Ti hB, smul_comm, smul_comm _ (χ _), ← smul_add, ← mk_skein o P R q h])
    (fun T T' h => by
      obtain ⟨-, -, -, -, he⟩ := id h
      rw [hf T T' he.symm, mk_trivialLoop o P R q h, smul_neg, smul_comm])
    (fun T T' h => by
      simp only [f]
      rw [mk_contractibleArc o P R q h, smul_zero])
  have hhom : ∀ d x, IsHomogeneous C d x → F x = χ (.ofAdd d) • x := fun d x hx => by
    induction hx using Submodule.span_induction with
    | mem y hy =>
      obtain ⟨T, hT, rfl⟩ := hy
      rw [hF, ← show StatedTangle.endDegree C T = d from hT]
    | zero => simp
    | add u w _ _ hu hw => rw [map_add, hu, hw, smul_add]
    | smul c u _ hu => rw [map_smul, hu, smul_comm]
  refine ⟨AlgHom.ofLinearMap F ?_ fun x y => ?_, hhom⟩
  · rw [hhom 0 1 (isHomogeneous_one C), ofAdd_zero, map_one, one_smul]
  · induction x using induction_on with
    | hmk T =>
      induction y using induction_on with
      | hmk U =>
        rw [hhom _ _ ((isHomogeneous_mk C T).mul C (isHomogeneous_mk C U)), hF, hF, ofAdd_add,
          map_mul, smul_mul_smul_comm]
      | hzero => simp
      | hadd y y' hy hy' => rw [mul_add, map_add, hy, hy', map_add, mul_add]
      | hsmul r y hy => rw [mul_smul_comm, map_smul, hy, map_smul, mul_smul_comm]
    | hzero => simp
    | hadd x x' hx hx' => rw [add_mul, map_add, hx, hx', map_add, add_mul]
    | hsmul r x hx => rw [smul_mul_assoc, map_smul, hx, map_smul, smul_mul_assoc]

end Skein.MullerSkein
