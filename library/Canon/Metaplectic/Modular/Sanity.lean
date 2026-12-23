import Canon.Lemmas.TensorCat.VecG.Cyclic
import Canon.Lemmas.TensorCat.VecG.Pointed
import Canon.Metaplectic.Basic.Sanity
import Canon.Metaplectic.Modular

/-!
# Tests for metaplectic modular categories, the parameter not fixed

* The link with the notion that keeps the parameter: the listed dimensions are forced by the
  fusion rules, and a category is metaplectic exactly when it is `N`-metaplectic for `N = 2 r - 7`, where `r` is the number of its simple objects up to
  isomorphism, and for no other `N`.
* What a metaplectic modular category is: a unitary modular category with at least five simple
  objects, of Frobenius–Perron dimension `8 r - 28`, weakly integral and not pointed.
* The simple objects as the source lists them: the labels, their dimensions `1`, `1`, `√N`,
  `√N`, `2`, and the products of the list, the first three as isomorphisms and the others as
  multiplicities.
* An example: the modular category `SU(2)₄ = SO(3)₂`, of Frobenius–Perron dimension `12`.
* What is not metaplectic: a category with fewer than five simple objects, such as the toric
  code; a pointed category, such as the pointed modular category of the cyclic group of order
  `25`, which has as many simple objects as a metaplectic category with parameter `43`.
-/

namespace CategoryTheory.BraidedCategory

universe v u

open MonoidalCategory TensorCat groupCohomology

variable {C : Type u} [Category.{v} C] [Preadditive C] [Linear ℂ C]
  [MonoidalCategory C] [BraidedCategory C] [IsFusion ℂ C] [DaggerCategory C]

/-! ### The parameter -/

/-- A category that is `N`-metaplectic for a given `N` is metaplectic. -/
theorem isMetaplectic_of_isMetaplectic {N : ℕ} (h : Metaplectic.IsMetaplectic N C) :
    IsMetaplectic C := by
  obtain ⟨_, L, hL, h1, hZ, hY, hX, -⟩ := h.exists_labelling
  exact ⟨N, h.odd, h, L, hL, h1, hZ, hX, hY⟩

/-- The dimensions listed with the labels are forced by the fusion rules: a category is
metaplectic exactly when it is `N`-metaplectic for some `N`. -/
theorem isMetaplectic_iff_exists :
    IsMetaplectic C ↔ ∃ N : ℕ, Metaplectic.IsMetaplectic N C :=
  ⟨fun ⟨N, _, hN, _⟩ => ⟨N, hN⟩, fun ⟨_, hN⟩ => isMetaplectic_of_isMetaplectic hN⟩

/-- A metaplectic modular category has at least five simple objects up to isomorphism. -/
theorem IsMetaplectic.five_le_rank (h : IsMetaplectic C) : 5 ≤ rank C := by
  obtain ⟨N, -, hN, -⟩ := h
  have h1 := hN.rank_eq
  have h2 := hN.one_lt
  obtain ⟨r, rfl⟩ := hN.odd
  omega

/-- The parameter of a metaplectic modular category is read off from the number `r` of its
simple objects up to isomorphism: the category is `N`-metaplectic for `N = 2 r - 7`. -/
theorem IsMetaplectic.isMetaplectic_rank (h : IsMetaplectic C) :
    Metaplectic.IsMetaplectic (2 * rank C - 7) C := by
  obtain ⟨N, -, hN, -⟩ := h
  have h1 := hN.rank_eq
  obtain ⟨r, hr⟩ := hN.odd
  have h2 : 2 * rank C - 7 = N := by omega
  rw [h2]
  exact hN

/-- A category with `r` simple objects up to isomorphism is metaplectic exactly when it is
`N`-metaplectic for `N = 2 r - 7`. -/
theorem isMetaplectic_iff_isMetaplectic_rank :
    IsMetaplectic C ↔ Metaplectic.IsMetaplectic (2 * rank C - 7) C :=
  ⟨IsMetaplectic.isMetaplectic_rank, isMetaplectic_of_isMetaplectic⟩

/-- A metaplectic modular category is `N`-metaplectic for exactly one `N`. -/
theorem IsMetaplectic.existsUnique (h : IsMetaplectic C) :
    ∃! N : ℕ, Metaplectic.IsMetaplectic N C := by
  obtain ⟨N, -, hN, -⟩ := h
  exact ⟨N, hN, fun N' hN' => hN'.eq_of_isMetaplectic hN⟩

/-! ### First properties -/

/-- A metaplectic modular category is a unitary modular category. -/
theorem IsMetaplectic.isUnitaryModular (h : IsMetaplectic C) : IsUnitaryModular C := by
  obtain ⟨N, -, hN, -⟩ := h
  exact hN.isUnitaryModular

/-- The Frobenius–Perron dimension of a metaplectic modular category with `r` simple objects
up to isomorphism is `8 r - 28`, that is, `4 N` for its parameter `N = 2 r - 7`. -/
theorem IsMetaplectic.FPdimCat_eq (h : IsMetaplectic C) :
    FPdimCat ℂ C = 8 * (rank C : ℝ) - 28 := by
  obtain ⟨N, -, hN, -⟩ := h
  have h1 := hN.rank_eq
  obtain ⟨r, rfl⟩ := hN.odd
  have h2 : rank C = r + 4 := by omega
  rw [hN.FPdimCat_eq, h2]
  push_cast
  ring

/-- A metaplectic modular category is weakly integral. -/
theorem IsMetaplectic.isWeaklyIntegral (h : IsMetaplectic C) : IsWeaklyIntegral ℂ C := by
  obtain ⟨N, -, hN, -⟩ := h
  exact hN.isWeaklyIntegral

/-- A metaplectic modular category is not pointed. -/
theorem IsMetaplectic.not_isPointed (h : IsMetaplectic C) : ¬ IsPointed C := by
  obtain ⟨N, -, hN, -⟩ := h
  exact hN.not_isPointed

/-! ### The simple objects and their products -/

/-- The simple objects of a metaplectic modular category, as the source lists them: for an odd
`N > 1` they are labelled by `one`, `Z`, `X 0`, `X 1` and the `Y i`, with the rules
`Metaplectic.fusionCoeff N`, in such a way that `one` and `Z` have Frobenius–Perron dimension
`1`, `X 0` and `X 1` dimension `√N`, the `Y i` dimension `2`, and `Z ⊗ Z ≅ 𝟙`,
`Z ⊗ Y i ≅ Y i`, `Z ⊗ X 0 ≅ X 1`. -/
theorem IsMetaplectic.exists_labelling (h : IsMetaplectic C) :
    ∃ N : ℕ, 1 < N ∧ ∃ hodd : Odd N, ∃ L : Metaplectic.Label N hodd → C,
      HasFusionRules ℂ (Metaplectic.fusionCoeff N) L ∧
      FPdim (L .one) = 1 ∧ FPdim (L .Z) = 1 ∧ (∀ x, FPdim (L (.X x)) = Real.sqrt N) ∧
      (∀ i hi, FPdim (L (.Y i hi)) = 2) ∧
      Nonempty (L .Z ⊗ L .Z ≅ 𝟙_ C) ∧
      (∀ i hi, Nonempty (L .Z ⊗ L (.Y i hi) ≅ L (.Y i hi))) ∧
      Nonempty (L .Z ⊗ L (.X 0) ≅ L (.X 1)) := by
  obtain ⟨N, -, hN, -⟩ := h
  obtain ⟨_, L, hL, h1, hZ, hY, hX, hZZ, hZY, hZX⟩ := hN.exists_labelling
  exact ⟨N, hN.one_lt, hN.odd, L, hL, h1, hZ, hX, hY, hZZ, hZY, hZX 0⟩

/-- The other products of the source's list, as multiplicities of simple objects.  In a
metaplectic modular category, labelled as above: the unit occurs once in `X a ⊗ X a` and `Z`
does not; `Z` occurs once in `X 0 ⊗ X 1` and the unit does not; every `Y i` occurs once in all
these products; `X 0` and `X 1` occur once each in `Y i ⊗ X a`; the unit and `Z` occur once
each in `Y i ⊗ Y i`. -/
theorem IsMetaplectic.exists_labelling_fusionCoeff (h : IsMetaplectic C) :
    ∃ (N : ℕ) (hodd : Odd N), ∃ L : Metaplectic.Label N hodd → C, HasFusionRules ℂ (Metaplectic.fusionCoeff N) L ∧
      (∀ a, fusionCoeff ℂ (L (.X a)) (L (.X a)) (L .one) = 1 ∧
        fusionCoeff ℂ (L (.X a)) (L (.X a)) (L .Z) = 0) ∧
      (fusionCoeff ℂ (L (.X 0)) (L (.X 1)) (L .Z) = 1 ∧
        fusionCoeff ℂ (L (.X 0)) (L (.X 1)) (L .one) = 0) ∧
      (∀ a i hi, fusionCoeff ℂ (L (.X a)) (L (.X a)) (L (.Y i hi)) = 1 ∧
        fusionCoeff ℂ (L (.X 0)) (L (.X 1)) (L (.Y i hi)) = 1) ∧
      (∀ i hi a b, fusionCoeff ℂ (L (.Y i hi)) (L (.X a)) (L (.X b)) = 1) ∧
      ∀ i hi, fusionCoeff ℂ (L (.Y i hi)) (L (.Y i hi)) (L .one) = 1 ∧
        fusionCoeff ℂ (L (.Y i hi)) (L (.Y i hi)) (L .Z) = 1 := by
  obtain ⟨N, -, hN, -⟩ := h
  obtain ⟨-, hodd, -, L, hL⟩ := id hN
  refine ⟨N, hodd, L, hL, fun a => ⟨?_, ?_⟩, ⟨?_, ?_⟩, fun a i hi => ⟨?_, ?_⟩, fun i hi a b => ?_,
    fun i hi => ?_⟩
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_X_X_self]
    simp
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_X_X_self]
    simp
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_X_zero_X_one]
    simp
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_X_zero_X_one]
    simp
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_X_X_self]
    simp
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_X_zero_X_one]
    simp
  · rw [hL.fusionCoeff_eq, Metaplectic.fusionCoeff_comm, Metaplectic.fusionCoeff,
      Metaplectic.fusion_X_Y]
    have hb : b = 0 ∨ b = 1 := by omega
    rcases hb with rfl | rfl <;> simp
  · obtain ⟨h', he⟩ := Metaplectic.fusion_Y_Y_self i hi
    rw [hL.fusionCoeff_eq, hL.fusionCoeff_eq, Metaplectic.fusionCoeff, Metaplectic.fusionCoeff,
      he]
    simp

/-! ### An example -/

/-- The modular category `SU(2)₄ = SO(3)₂`, built from the quantum `6j`-symbols of `SU(2)` at
level four on the matrix model with five simple objects, is a metaplectic modular category. -/
theorem isMetaplectic_su2Four : IsMetaplectic FSymbol.SU2Four.Model :=
  isMetaplectic_of_isMetaplectic Metaplectic.isMetaplectic_three_su2Four

/-- The Frobenius–Perron dimension of `SU(2)₄` is `12`. -/
theorem FPdimCat_su2Four : FPdimCat ℂ FSymbol.SU2Four.Model = 12 := by
  rw [isMetaplectic_su2Four.FPdimCat_eq, Metaplectic.isMetaplectic_three_su2Four.rank_eq]
  norm_num

/-! ### Categories that are not metaplectic -/

/-- A category with fewer than five simple objects up to isomorphism is not metaplectic. -/
theorem not_isMetaplectic_of_rank_lt (hr : rank C < 5) : ¬ IsMetaplectic C := fun h =>
  absurd h.five_le_rank (not_le.2 hr)

/-- The toric code, the vector spaces graded by `ℤ/2 × ℤ/2` with the braiding `(-1) ^ (p₁ q₂)`,
is a unitary modular category with four simple objects; it is not metaplectic, although its
fusion rules are given by the formulas of `SO(N)₂` for `N = 1`. -/
theorem not_isMetaplectic_toric :
    ¬ IsMetaplectic (VecG ℂ (mulAbelianCocycles₃.toCocycle (VecG.toricCocycle ℂ))) :=
  fun ⟨N, _, hN, _⟩ => Metaplectic.not_isMetaplectic_toric N hN

/-- No pointed category is metaplectic. -/
theorem not_isMetaplectic_of_isPointed (hp : IsPointed C) : ¬ IsMetaplectic C := fun h =>
  h.not_isPointed hp

/-- The pointed category of the cyclic group of order `25` with the braiding `ζ ^ (a b)` is a
unitary modular category with `25` simple objects up to isomorphism, as many as a metaplectic
modular category with parameter `43`, and it is not metaplectic. -/
theorem not_isMetaplectic_cyclic25 :
    IsUnitaryModular (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclic25Cocycle)) ∧
      rank (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclic25Cocycle)) = (43 + 7) / 2 ∧
      ¬ IsMetaplectic (VecG ℂ (mulAbelianCocycles₃.toCocycle VecG.cyclic25Cocycle)) := by
  refine ⟨VecG.isUnitaryModular_cyclic25, ?_, not_isMetaplectic_of_isPointed (VecG.isPointed ℂ _)⟩
  rw [VecG.rank_eq, Nat.card_eq_fintype_card]
  rfl

end CategoryTheory.BraidedCategory
