/-
Intersection numbers of middle classes in the two orders.
-/
import Canon.Lemmas.Duality.Oriented.MiddlePairing
import Canon.Lemmas.MixedLemmas.HalfSolvable.IntersectionNumber

/-!
# Symmetry of intersection numbers

In a manifold of dimension `2k` the numbers `x · y` and `y · x` differ by the sign `(-1)ᵏ`.

## Main results

* `MixedLemmas.IsIntersectionNumber.symm`
-/

open AlgebraicTopology CategoryTheory Set TopManifold

noncomputable section

namespace MixedLemmas

section Pairing

variable {M : Type} [TopologicalSpace M] [T2Space M] {k : ℕ}
  {O : singularChain M (k + k) → M → Prop}

/-- The cup pairing of two cocycles with compact support, in the two orders. -/
theorem cupPairing_eq_neg_one_pow_mul (hO : IsOrientation O) {φ ψ : singularCochain M ℚ k}
    (hφ : φ ∈ compactSupportCocycles (univ : Set M) k)
    (hψ : ψ ∈ compactSupportCocycles (univ : Set M) k) :
    Oriented.cupPairing O univ φ ψ = (-1) ^ k * Oriented.cupPairing O univ ψ φ := by
  obtain ⟨K, z, hK, -, hφK, hψK, hz, hzK⟩ :=
    Oriented.exists_isOrientedFundamentalChain_of_mem_compactSupportCochains₂ hO isOpen_univ
      hφ.1 hψ.1
  rw [Oriented.cupPairing_eq hO isOpen_univ rfl (by rw [cocyclesOn_univ]; exact hφ.2) hψ.2 hK
      (subset_univ K) hψK hz hzK,
    Oriented.cupPairing_eq hO isOpen_univ rfl (by rw [cocyclesOn_univ]; exact hψ.2) hφ.2 hK
      (subset_univ K) hφK hz hzK]
  have hflip : (LinearMap.mul ℚ ℚ).flip = LinearMap.mul ℚ ℚ :=
    LinearMap.ext fun a => LinearMap.ext fun b => mul_comm b a
  have hc := cochainCupAux_sub_mem_relativeCoboundaries (R := ℚ) (S := Kᶜ) (LinearMap.mul ℚ ℚ)
    (p := k) (q := k) (φ := φ) (ψ := ψ)
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hφK, hφ.2⟩
    ⟨mem_relativeCochains_iff_isVanishingOn.2 hψK, hψ.2⟩
  rw [hflip] at hc
  obtain ⟨θ, hθ, h⟩ := mem_relativeCoboundaries_iff.1 hc
  have hs : ((-1) ^ k : ℚ) = ((-1 : ℤ) ^ (k * k) : ℤ) := by
    rcases k.even_or_odd with he | ho
    · rw [he.neg_one_pow, (he.mul_right k).neg_one_pow, Int.cast_one]
    · rw [ho.neg_one_pow, (ho.mul ho).neg_one_pow, Int.cast_neg, Int.cast_one]
  rw [hs, ← smul_eq_mul, Int.cast_smul_eq_zsmul, ← linearCombination_smul_cochain]
  refine sub_eq_zero.1 ((linearCombination_sub_cochain _ _ _).symm.trans ?_)
  rw [← h, linearCombination_singularCoboundaryTo]
  exact linearCombination_eq_zero_of_mem_relativeCochains hθ hzK.1

omit [T2Space M] in
/-- The value of an integral cocycle on a class, as the value of a rational cocycle. -/
theorem singularCocycleEval_ratCochain (α : singularCocyclesB ℤ M ℤ k)
    (hα : ratCochain α.1 ∈ singularCocyclesB ℤ M ℚ k) (y) :
    singularCocycleEval ℤ k ⟨ratCochain α.1, hα⟩ y = singularCocycleEval ℤ k α y := by
  obtain ⟨c, rfl⟩ := HomologicalComplex.homologyπ_surjective_of_moduleCat
    (singularChainComplexB ℤ M) k y
  exact (singularCocycleEval_homologyπ ℤ (⟨ratCochain α.1, hα⟩ : singularCocyclesB ℤ M ℚ k) c).trans
    (singularCocycleEval_homologyπ_cast α.2 c).symm

end Pairing

variable {X : Type} [TopologicalSpace X] {k : ℕ} {o : Orientation (k + k) X}
  {x y : ((singularHomologyFunctor (ModuleCat.{0} ℤ) k).obj
    (ModuleCat.of ℤ (ULift.{0} ℤ))).obj (TopCat.of X)} {m n : ℤ}

/-- **Symmetry.**  The intersection numbers in the two orders differ by the sign `(-1)ᵏ`. -/
theorem IsIntersectionNumber.symm (hX : IsTopologicalManifold (k + k) X) (hk : 0 < k)
    (h : IsIntersectionNumber o x y m) (h' : IsIntersectionNumber o y x n) :
    n = (-1) ^ k * m := by
  have := hX.2.1
  obtain ⟨O, hO, hOo⟩ := exists_isOrientation_manifoldInterior hX hk o
  obtain ⟨x', α, rfl, hα, hαx, hαm⟩ := h.exists_dual hX hk hO hOo
  obtain ⟨y', β, rfl, hβ, hβy, hβn⟩ := h'.exists_dual hX hk hO hOo
  refine Int.cast_injective (α := ℚ) ?_
  rw [← hαm y' m h, ← hβn x' n h', Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one,
    ← singularCocycleEval_ratCochain α hα.2, ← singularCocycleEval_ratCochain β hβ.2, hαx, hβy]
  exact cupPairing_eq_neg_one_pow_mul hO hβ hα

end MixedLemmas
