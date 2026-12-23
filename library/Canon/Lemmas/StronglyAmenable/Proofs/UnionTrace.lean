import Canon.Lemmas.StronglyAmenable.LocallyFinite
import Canon.Subfactor.Witnesses.RelativeCommutantLattice

/-!
# The trace on the union of the higher relative commutants

In a Jones tower `T 0 ⊆ T 1 ⊆ …` of an inclusion of factors of type II₁ of finite index, the
relative commutants `(T 0)' ∩ T j` are finite-dimensional and increase with `j`. The trace of the
tower is a faithful tracial state on their union, so it has a Gelfand–Naimark–Segal triple there.

## Main results

* `ComparisonTheorems.StronglyAmenable.isFaithfulTracialState_of_isJonesTower`: the trace on the union.
* `ComparisonTheorems.StronglyAmenable.exists_finite_of_isJonesTower`: every element of the union lies in
  a finite-dimensional `*`-subalgebra.
* `ComparisonTheorems.StronglyAmenable.exists_isGNSTriple_of_isJonesTower`: the representation.
-/

open scoped ComplexOrder

universe u v w

namespace ComparisonTheorems.StronglyAmenable

open Subfactor

variable {H : Type u} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {N M : VonNeumannAlgebra H} {B : Type v} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ}

/-- An element of the union of the relative commutants lies in one of the levels of the tower. -/
theorem exists_mem_level (hJ : IsJonesTower N M T e tr)
    (x : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)) : ∃ j, (x : B) ∈ T j :=
  ((Tower.mem_iSup_relativeCommutant_iff hJ.isAlgebraic).1 x.2).imp fun _ hj =>
    (Tower.mem_relativeCommutant_iff.1 hj).1

/-- **The trace on the union of the higher relative commutants.** A linear functional that agrees
with the trace of a Jones tower on the union of the algebras `(T 0)' ∩ T j` is a faithful tracial
state of that union. -/
theorem isFaithfulTracialState_of_isJonesTower (hJ : IsJonesTower N M T e tr)
    {φ : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) →ₗ[ℂ] ℂ}
    (hφ : ∀ x, φ x = tr x) : φ.IsFaithfulTracialState := by
  have h := hJ.isAlgebraic
  refine ⟨(hφ 1).trans h.tr_one, fun a b => ?_, fun a => ?_, fun a ha => ?_⟩
  · obtain ⟨i, hi⟩ := exists_mem_level hJ a
    obtain ⟨j, hj⟩ := exists_mem_level hJ b
    rw [hφ, hφ]
    exact h.tr_mul_comm (max i j) _ (h.mono_le (le_max_left i j) hi) _
      (h.mono_le (le_max_right i j) hj)
  · obtain ⟨j, hj⟩ := exists_mem_level hJ a
    rw [hφ, hφ]
    exact h.tr_star hj
  · obtain ⟨j, hj⟩ := exists_mem_level hJ a
    obtain ⟨r, hr, hr'⟩ := h.tr_star_mul_self_pos j a hj fun h0 => ha (Subtype.ext h0)
    rw [hφ]
    exact hr'.symm ▸ Complex.zero_lt_real.2 hr

/-- Every element of the union of the higher relative commutants of a Jones tower lies in a
finite-dimensional `*`-subalgebra of it. -/
theorem exists_finite_of_isJonesTower (hJ : IsJonesTower N M T e tr)
    (x : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B)) :
    ∃ S : StarSubalgebra ℂ (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B),
      Module.Finite ℂ S ∧ x ∈ S := by
  obtain ⟨j, hj⟩ := (Tower.mem_iSup_relativeCommutant_iff hJ.isAlgebraic).1 x.2
  have := hJ.finite_relativeCommutant j
  let ι := StarSubalgebra.inclusion (le_iSup (fun j => relativeCommutant (T 0) (T j)) j)
  exact ⟨ι.range, Module.Finite.range ι.toAlgHom.toLinearMap, ⟨x, hj⟩, rfl⟩

/-- **The representation of the trace on the union of the higher relative commutants.** The trace
of a Jones tower has a Gelfand–Naimark–Segal triple on the union of the algebras `(T 0)' ∩ T j`. -/
theorem exists_isGNSTriple_of_isJonesTower (hJ : IsJonesTower N M T e tr)
    {φ : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) →ₗ[ℂ] ℂ}
    (hφ : ∀ x, φ x = tr x) :
    ∃ (K : Type (max v w)) (_ : NormedAddCommGroup K) (_ : InnerProductSpace ℂ K)
      (_ : CompleteSpace K) (π : (⨆ j, relativeCommutant (T 0) (T j) : StarSubalgebra ℂ B) →⋆ₐ[ℂ]
        (K →L[ℂ] K)) (Ω : K), π.IsGNSTriple φ Ω :=
  exists_isGNSTriple.{w} (isFaithfulTracialState_of_isJonesTower hJ hφ)
    (exists_finite_of_isJonesTower hJ)

end ComparisonTheorems.StronglyAmenable
