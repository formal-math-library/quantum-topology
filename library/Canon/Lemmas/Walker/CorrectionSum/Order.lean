/-
The number of characters of a closed manifold with a Heegaard splitting of given slopes.
-/
import Canon.Lemmas.Alexander.DoubleCover
import Canon.Lemmas.Walker.CorrectionSum.Characters
import Mathlib.Analysis.Fourier.FiniteAbelian.PontryaginDuality

/-!
# The characters of given slopes

A handlebody is given by the words `u` in its free group that the standard generators of the
punctured boundary surface become.  Its characters that are `1` on the curve of slope `s i` on every
handle `i` are those of the closed manifold whose second handlebody has these slopes.  Their number
is the determinant of the classes of the curves.

## Main definition

* `ComparisonTheorems.Walker.slopeCharacters u s`: the set of these characters.

## Main result

* `ComparisonTheorems.Walker.natCard_slopeCharacters`: their number.
-/

open Casson.IsCassonOrientation Function
open scoped Matrix

noncomputable section

namespace ComparisonTheorems.Walker

variable {g : ℕ}

/-- Every vector of integers is the class of an element of the free group. -/
theorem exponentSum_surjective :
    Surjective (exponentSum (FreeGroupBasis.ofFreeGroup (Fin g))) := fun v => by
  let φ : Additive (FreeGroup (Fin g)) →+ Fin g → ℤ :=
    { toFun := fun γ => exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) γ.toMul
      map_zero' := Casson.exponentSum_one _
      map_add' := fun γ δ => Casson.exponentSum_mul _ _ _ }
  have h : v ∈ φ.range := by
    have h1 : ∀ k, (Pi.single k 1 : Fin g → ℤ) ∈ φ.range := fun k =>
      ⟨.ofMul (FreeGroupBasis.ofFreeGroup (Fin g) k), Casson.exponentSum_basis _ k⟩
    rw [← Finset.univ_sum_single v]
    refine sum_mem fun k _ => ?_
    simpa [← Pi.single_smul] using zsmul_mem (h1 k) (v k)
  obtain ⟨γ, hγ⟩ := h
  exact ⟨γ.toMul, hγ⟩

/-- A homomorphism from a free group to a commutative group in terms of exponent sums. -/
theorem eq_sum_exponentSum {A : Type*} [CommGroup A] (ψ : FreeGroup (Fin g) →* A)
    (γ : FreeGroup (Fin g)) : Additive.ofMul (ψ γ) =
      ∑ k, exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) γ k •
        Additive.ofMul (ψ (FreeGroup.of k)) := by
  let φ : FreeGroup (Fin g) →* A :=
    { toFun := fun γ => (∑ k, exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) γ k •
        Additive.ofMul (ψ (FreeGroup.of k))).toMul
      map_one' := by simp [Casson.exponentSum_one]
      map_mul' := fun γ δ => by
        simp only [Casson.exponentSum_mul, Pi.add_apply, add_smul, Finset.sum_add_distrib]
        rfl }
  have h : ψ = φ := FreeGroup.ext_hom _ _ fun k => by
    have h1 := Casson.exponentSum_basis (FreeGroupBasis.ofFreeGroup (Fin g)) k
    rw [FreeGroupBasis.ofFreeGroup_apply] at h1
    simp [φ, h1, Pi.single_apply]
  exact congrArg Additive.ofMul (DFunLike.congr_fun h γ)

variable (u : Fin (2 * g) → FreeGroup (Fin g)) (s : Fin g → ℤ × ℤ)

/-- The characters of the handlebody that are `1` on the curve of slope `s i` on every handle
`i`. -/
def slopeCharacters : Set (FreeGroup (Fin (2 * g)) →* Circle) :=
  {χ | (∃ ψ : FreeGroup (Fin g) →* Circle, ψ.comp (FreeGroup.lift u) = χ) ∧
    ∀ i, slopeValue i (s i) χ = 1}

/-- The character of the surface group given by a character of the cokernel of a matrix. -/
def cokernelCharacter {F : Type*} [Group F] (h : F →* FreeGroup (Fin g))
    (M : Matrix (Fin g) (Fin g) ℤ)
    (θ : AddChar ((Fin g → ℤ) ⧸ LinearMap.range M.mulVecLin) Circle) : F →* Circle where
  toFun γ := θ ((LinearMap.range M.mulVecLin).mkQ
    (exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (h γ)))
  map_one' := by simp [Casson.exponentSum_one]
  map_mul' γ δ := by simp [Casson.exponentSum_mul, AddChar.map_add_eq_mul]

/-- The classes of the curves of the slopes `s`. -/
theorem slopeMatrix_classMatrix_col (i : Fin g) :
    (slopeMatrix (classMatrix (evenTerms u)) (classMatrix (oddTerms u)) s).col i =
      (s i).2 • exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (evenTerms u i) +
        (s i).1 • exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) (oddTerms u i) := by
  ext k
  simp [slopeMatrix, classMatrix, add_comm]

variable {u s}

/-- The number of characters of given slopes. -/
theorem natCard_slopeCharacters (hu : Surjective (FreeGroup.lift u)) (hdet : slopeDet u s ≠ 0) :
    Nat.card (slopeCharacters u s) = (slopeDet u s).natAbs := by
  rw [slopeDet] at hdet ⊢
  set M := slopeMatrix (classMatrix (evenTerms u)) (classMatrix (oddTerms u)) s with hM
  have hcard := Alexander.natCard_quotient_range_mulVecLin M hdet
  have : Finite ((Fin g → ℤ) ⧸ LinearMap.range M.mulVecLin) :=
    Nat.finite_of_card_ne_zero (by rw [hcard]; exact Int.natAbs_ne_zero.2 hdet)
  have := Fintype.ofFinite ((Fin g → ℤ) ⧸ LinearMap.range M.mulVecLin)
  have hinj : Injective (cokernelCharacter (FreeGroup.lift u) M) := fun θ θ' hθ => by
    ext q
    obtain ⟨v, rfl⟩ := Submodule.mkQ_surjective _ q
    obtain ⟨γ, rfl⟩ := exponentSum_surjective v
    obtain ⟨γ, rfl⟩ := hu γ
    exact congrArg Subtype.val (DFunLike.congr_fun hθ γ)
  have hrange : Set.range (cokernelCharacter (FreeGroup.lift u) M) = slopeCharacters u s := by
    refine Set.Subset.antisymm (Set.range_subset_iff.2 fun θ =>
      ⟨⟨cokernelCharacter (MonoidHom.id _) M θ, rfl⟩, fun i => ?_⟩) ?_
    · have h1 : (LinearMap.range M.mulVecLin).mkQ (M.col i) = 0 :=
        (Submodule.Quotient.mk_eq_zero _).2 ⟨Pi.single i 1, by simp⟩
      rw [hM, slopeMatrix_classMatrix_col, map_add, map_smul, map_smul] at h1
      have h2 := congrArg θ h1
      rw [AddChar.map_add_eq_mul, AddChar.map_zsmul_eq_zpow, AddChar.map_zsmul_eq_zpow,
        AddChar.map_zero_eq_one] at h2
      rw [slopeValue_apply]
      simpa [cokernelCharacter, evenTerms, oddTerms] using h2
    · rintro _ ⟨⟨ψ, rfl⟩, hψ⟩
      let L := Fintype.linearCombination ℤ fun k => Additive.ofMul (ψ (FreeGroup.of k))
      have hL : ∀ γ, L (exponentSum (FreeGroupBasis.ofFreeGroup (Fin g)) γ) =
          Additive.ofMul (ψ γ) := fun γ =>
        (Fintype.linearCombination_apply ℤ _ _).trans (eq_sum_exponentSum ψ γ).symm
      have hLM : LinearMap.range M.mulVecLin ≤ LinearMap.ker L := by
        rw [LinearMap.range_le_ker_iff]
        refine LinearMap.pi_ext' fun i => LinearMap.ext_ring ?_
        show L (M *ᵥ Pi.single i 1) = 0
        rw [Matrix.mulVec_single_one, hM, slopeMatrix_classMatrix_col, map_add, map_smul, map_smul,
          hL, hL]
        have h1 := hψ i
        rw [slopeValue_apply] at h1
        simpa [evenTerms, oddTerms] using congrArg Additive.ofMul h1
      refine ⟨AddChar.toAddMonoidHomEquiv.symm (Submodule.liftQ _ L hLM).toAddMonoidHom, ?_⟩
      exact MonoidHom.ext fun γ => congrArg Additive.toMul (hL (FreeGroup.lift u γ))
  rw [← hrange, Nat.card_range_of_injective hinj, Nat.card_congr AddChar.circleEquivComplex.toEquiv,
    Nat.card_eq_fintype_card, AddChar.card_eq, ← Nat.card_eq_fintype_card, hcard]

end ComparisonTheorems.Walker

end
