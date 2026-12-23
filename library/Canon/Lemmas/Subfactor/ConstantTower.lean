/-
The Jones tower of index one: the constant tower of a factor of type II₁.
-/
import Canon.Lemmas.Subfactor.IndexMultiplicative
import Canon.Lemmas.Subfactor.JonesProjection
import Canon.Lemmas.VonNeumann.TraceUnique
import Canon.Subfactor.TraceExpectation

/-!
# The Jones tower of index one

For a factor `M` of type II₁ the constant tower `M ⊆ M ⊆ M ⊆ ⋯`, with every Jones projection
equal to the unit and a functional that restricts to the trace of `M`, is the Jones tower of the
inclusion `M ⊆ M`, of index one.  Its conditional expectations are the identity, because a
trace-preserving conditional expectation fixes the elements of the smaller algebra.

## Main results

* `Subfactor.IsTraceExpectation.apply_eq_self`: a trace-preserving conditional expectation fixes
  the smaller algebra.
* `Subfactor.exists_isJonesTower_const`: the constant tower of a factor of type II₁ is a Jones
  tower.
-/

namespace Subfactor

section Expectation

variable {B : Type*} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B] {tr : B →ₗ[ℂ] ℂ}
  {S R : StarSubalgebra ℂ B} {E : B → B}

/-- A trace-preserving conditional expectation fixes the elements of the smaller algebra. -/
theorem IsTraceExpectation.apply_eq_self (hE : IsTraceExpectation tr S R E) {x : B}
    (hx : x ∈ S) : E x = x := by
  obtain ⟨hmem, htr⟩ := hE.apply_mem x (hE.le hx)
  have hd : E x - x ∈ S := sub_mem hmem hx
  have h1 : tr (star (E x - x) * (E x - x)) = 0 := by
    rw [mul_sub, map_sub, htr _ (star_mem hd), sub_self]
  by_contra hne
  obtain ⟨r, hr, hre⟩ := hE.tr_star_mul_self_pos _ (hE.le hd) (sub_ne_zero.mpr hne)
  rw [h1] at hre
  exact hr.ne (Complex.ofReal_eq_zero.mp hre.symm).symm

end Expectation

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {M : VonNeumannAlgebra H}

/-- **The Jones tower of index one.** For a factor `M` of type II₁ on `H`, the constant tower
`M ⊆ M ⊆ M ⊆ ⋯` inside the algebra of all bounded operators on `H`, with every Jones projection
equal to `1` and a linear functional on the bounded operators that restricts to the trace of `M`,
is the Jones tower of the inclusion `M ⊆ M`. -/
theorem exists_isJonesTower_const (hM : M.IsIIOneFactor) :
    ∃ tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ,
      IsJonesTower M M (fun _ => M.toStarSubalgebra) (fun k => if k = 0 then 0 else 1) tr := by
  obtain ⟨hfac, hinf, τ, hτ⟩ := hM
  obtain ⟨Ξ, hΞ, hΞ0⟩ := hτ.exists_vecSum
  let tr : (H →L[ℂ] H) →ₗ[ℂ] ℂ :=
    { toFun := VonNeumannAlgebra.vecSum Ξ
      map_add' := VonNeumannAlgebra.vecSum_add Ξ
      map_smul' := fun c a => by
        rw [VonNeumannAlgebra.vecSum_smul, RingHom.id_apply, smul_eq_mul] }
  have htr : ∀ x ∈ M, tr x = τ x := fun x hx => (hΞ x hx).symm
  have h1 : tr 1 = 1 := by rw [htr 1 (one_mem M)]; exact hτ.2.1
  have he : ∀ k : ℕ, (if k + 1 = 0 then (0 : H →L[ℂ] H) else 1) = 1 := fun k =>
    if_neg (Nat.succ_ne_zero k)
  refine ⟨tr, isJonesTower_of_isAlgebraicJonesTower ⟨hfac, hinf, τ, hτ⟩ ⟨hfac, hinf, τ, hτ⟩ le_rfl
    ?_ ?_ ?_⟩
  · rw [jonesIndex_self ⟨τ, hτ⟩]
    exact ENNReal.one_ne_top
  · refine ⟨fun _ => le_rfl, h1, fun _ x hx y hy => ?_, fun _ x hx hx0 => ?_, if_pos rfl,
      fun k => ?_, fun k x hx => ⟨x, hx, fun _ _ => rfl, ?_⟩, fun k => ?_, fun k x hx => ?_⟩
    · rw [htr _ (mul_mem hx hy), htr _ (mul_mem hy hx)]
      exact hτ.2.2.1 x hx y hy
    · refine ⟨‖VonNeumannAlgebra.ampApply Ξ x‖ ^ 2, ?_, VonNeumannAlgebra.vecSum_star_mul_self Ξ x⟩
      exact pow_pos (norm_pos_iff.2 fun h0 => hx0 (hΞ0 x hx h0)) 2
    · simp only [he]
      exact IsStarProjection.one _
    · simp only [he, one_mul, mul_one]
    · simp only [he, mul_one]
      apply le_antisymm
      · rw [Submodule.span_le]
        rintro z ⟨x, hx, y, hy, rfl⟩
        exact M.toStarSubalgebra.mul_mem hx hy
      · intro z hz
        exact Submodule.subset_span ⟨z, hz, 1, one_mem _, (mul_one z).symm⟩
    · simp only [he, mul_one, one_ne_zero, if_false]
      rw [h1, one_mul]
  · refine ⟨StarAlgEquiv.refl ℂ M.toStarSubalgebra, fun x => ⟨fun _ => x.2, fun _ => x.2⟩,
      fun τ' hτ' x => ?_⟩
    show tr (x : H →L[ℂ] H) = τ' x
    rw [htr _ x.2]
    exact (VonNeumannAlgebra.IsTrace.eq_of_isFactor hfac hτ hτ' x.2).symm

end Subfactor
