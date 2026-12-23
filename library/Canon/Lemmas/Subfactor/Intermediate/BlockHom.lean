/-
Homomorphisms of the Fuss–Catalan algebras that take the generators to an intermediate sequence.
-/
import Canon.Lemmas.Subfactor.Intermediate.FussCatalanHom

/-!
# Properties of the homomorphisms onto the projections

Let `π` take the normalised block generators of every level to the projections of an intermediate
sequence of a tower. Then it lands in the relative commutants and is compatible with the
inclusions at every level, the empty one included.

* `Subfactor.Intermediate.hom_mem_relativeCommutant`, `hom_incl`;
* `Subfactor.Intermediate.blockGen_eq_smul_norm`.
-/

namespace Subfactor

namespace Intermediate

open Tower TemperleyLiebB

universe u

variable {B : Type u} [Ring B] [StarRing B] [Algebra ℂ B] [StarModule ℂ B]
  {T : ℕ → StarSubalgebra ℂ B} {e : ℕ → B} {tr : B →ₗ[ℂ] ℂ} {Q : ℕ → StarSubalgebra ℂ B}
  {f : ℕ → B} {ρ : ℕ → ℂ} {a b : ℝ}
  {π : ∀ n, FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n →ₐ[ℂ] B}

/-- The images lie in the relative commutants. -/
theorem hom_mem_relativeCommutant (hR : BlockRelations a b) (h : IsAlgebraicJonesTower T e tr)
    (hs : IsSequence T e tr Q f ρ)
    (hπ : ∀ n, ∀ j < n - 1, π n (normE a b n j) = e (j + 1) ∧ π n (normF a b n j) = f (j + 1))
    (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    π n x ∈ relativeCommutant (T 0) (T n) := by
  have hx : x ∈ FussCatalanWords.wordAlg ℂ (normE a b n) (normF a b n) (n - 1) := by
    rw [hR.generate n]
    exact Algebra.mem_top
  induction hx using Algebra.adjoin_induction with
  | mem g hg =>
    obtain ⟨j, hj, hg⟩ := hg
    obtain ⟨hE, hF⟩ := e_f_mem_relativeCommutant h hs j.succ_pos
    have hle : ∀ z ∈ relativeCommutant (T 0) (T (j + 1 + 1)),
        z ∈ relativeCommutant (T 0) (T n) := fun z hz => ⟨hz.1, h.mono_le (by omega) hz.2⟩
    rcases hg with rfl | rfl
    · rw [(hπ n j hj).1]
      exact hle _ hE
    · rw [(hπ n j hj).2]
      exact hle _ hF
  | algebraMap r =>
    rw [AlgHom.commutes]
    exact algebraMap_mem _ r
  | add _ _ _ _ hp hq =>
    rw [map_add]
    exact add_mem hp hq
  | mul _ _ _ _ hp hq =>
    rw [map_mul]
    exact mul_mem hp hq

omit [StarRing B] [StarModule ℂ B] in
/-- The homomorphisms agree along the inclusions. -/
theorem hom_incl (hR : BlockRelations a b)
    (hπ : ∀ n, ∀ j < n - 1, π n (normE a b n j) = e (j + 1) ∧ π n (normF a b n j) = f (j + 1))
    (n : ℕ) (x : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n) :
    π (n + 1) (FussCatalan.incl ![(b : ℂ), (a : ℂ)] n x) = π n x := by
  let ι : FussCatalan ℂ ![(b : ℂ), (a : ℂ)] n →ₐ[ℂ] FussCatalan ℂ ![(b : ℂ), (a : ℂ)] (n + 1) :=
    AlgHom.ofLinearMap (FussCatalan.incl _ n) (hR.incl_one n) (hR.incl_mul n)
  refine DFunLike.congr_fun (f := (π (n + 1)).comp ι)
    (AlgHom.ext_of_adjoin_eq_top (hR.generate n) ?_) x
  rintro g ⟨j, hj, hg⟩
  obtain ⟨h1, h2⟩ := hR.incl_gen n j hj
  simp only [AlgHom.comp_apply, ι, AlgHom.ofLinearMap_apply]
  rcases hg with rfl | rfl
  · rw [h1, (hπ (n + 1) j (by omega)).1, (hπ n j hj).1]
  · rw [h2, (hπ (n + 1) j (by omega)).2, (hπ n j hj).2]

/-- The generators are the normalised ones scaled. -/
theorem blockGen_eq_smul_norm (ha : 0 < a) (hb : 0 < b) {n j : ℕ} (hj : j + 1 < n) :
    FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] n (j + 1) 2 j.succ_pos hj le_rfl =
        ((a * b : ℝ) : ℂ) • normE a b n j ∧
      FussCatalan.blockGen ![(b : ℂ), (a : ℂ)] n (j + 1) 1 j.succ_pos hj one_le_two =
        ((if Odd (j + 1) then a else b : ℝ) : ℂ) • normF a b n j := by
  rw [normE, normF, dif_pos hj, dif_pos hj, smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (by positivity)),
    smul_inv_smul₀ (Complex.ofReal_ne_zero.2 (by split_ifs <;> positivity))]
  exact ⟨rfl, rfl⟩

end Intermediate

end Subfactor
