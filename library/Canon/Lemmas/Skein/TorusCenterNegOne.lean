/-
The skein algebra of the torus at `A = -1`: it is commutative, and two of its homomorphisms to
`ℂ` differ, so that its centre has more than one maximal ideal.
-/
import Canon.Lemmas.Skein.AlgebraCharacters
import Canon.Lemmas.Skein.TorusEvenCenter

/-!
# The centre of the skein algebra of the torus at `-1`

At `A = -1` the Kauffman bracket skein algebra of the torus is commutative: the threaded
elements commute by the product-to-sum formula, and three of them generate the algebra.  The
augmentation by the number of components, which sends a framed link with `k` components to
`(-2) ^ k`, is a homomorphism of algebras to `ℂ`, and so is its composite with the sign twist of
the second factor of the torus.  The two take opposite non-zero values on the class of the
longitude `{1} × S¹`.  Their kernels are therefore two different maximal ideals of the centre.

## Main results

* `Skein.mem_center_torus_neg_one`: every element of the skein algebra of the torus at `-1` is
  central.
* `Skein.exists_algHom_torus_neg_one`: two homomorphisms of algebras to `ℂ` with opposite
  non-zero values on the class of the longitude.
* `Skein.exists_maximalSpectrum_center_torus_neg_one_ne`: the centre has two different maximal
  ideals.
-/

open scoped Manifold ContDiff

noncomputable section

namespace Skein

/-- At `A = -1` the skein algebra of the torus is commutative: every element is central. -/
theorem mem_center_torus_neg_one (x : SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ)) :
    x ∈ Subalgebra.center ℂ (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ)) := by
  have hle : Algebra.adjoin ℂ ({torusThreaded ℂ (-1 : ℂˣ) (0, 1), torusThreaded ℂ (-1 : ℂˣ) (1, 0),
      torusThreaded ℂ (-1 : ℂˣ) (1, 1)} :
        Set (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ))) ≤
      Subalgebra.center ℂ (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ)) := by
    refine Algebra.adjoin_le ?_
    rintro _ (rfl | rfl | rfl) <;>
    · exact torusThreaded_mem_center ℂ (-1 : ℂˣ) _ fun w => by
        rw [zpow_mul, zpow_ofNat, neg_one_sq, one_zpow]
  exact hle (by rw [adjoin_torusThreaded_eq_top]; exact Algebra.mem_top)

/-- Two homomorphisms of algebras from the skein algebra of the torus at `-1` to `ℂ`, the
augmentation by the number of components and its composite with the sign twist of the second
factor, take opposite non-zero values on the class of the longitude `{1} × S¹`. -/
theorem exists_algHom_torus_neg_one :
    ∃ (χ₁ χ₂ : SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ) →ₐ[ℂ] ℂ) (c : ℂ), c ≠ 0 ∧
      χ₁ (curveClass Surface.torusOrientation ℂ (-1 : ℂˣ) (torusCurve 0 1)) = c ∧
      χ₂ (curveClass Surface.torusOrientation ℂ (-1 : ℂˣ) (torusCurve 0 1)) = -c := by
  have hA : (((-1 : ℂˣ) : ℂ)) ^ 3 = -1 := by norm_num
  refine ⟨SkeinAlgebra.componentAugmentation Surface.torusOrientation ℂ (-1 : ℂˣ) hA,
    (SkeinAlgebra.componentAugmentation Surface.torusOrientation ℂ (-1 : ℂˣ) hA).comp
      (TorusEven.twist ℂ (-1 : ℂˣ) 1),
    (((-1 : ℂˣ) : ℂ) + (((-1 : ℂˣ)⁻¹ : ℂˣ) : ℂ)) ^
      (FramedLink.ofSet (((𝓡 1).prod (𝓡 1)).prod 𝓘(ℝ, ℝ))
        (torusCurve 0 1 ×ˢ Set.Icc (-1 : ℝ) 1)).numComponentsB, ?_, ?_, ?_⟩
  · exact pow_ne_zero _ (by norm_num)
  · rw [curveClass_of_boundaryless, SkeinAlgebra.componentAugmentation_mk]
  · rw [AlgHom.comp_apply,
      (TorusEven.twist_curveClass_torusCurve ℂ (-1 : ℂˣ) 1 isCoprime_one_right).2
        (by simp [TorusEven.entry]), map_neg, curveClass_of_boundaryless,
      SkeinAlgebra.componentAugmentation_mk]

/-- The kernels of two surjective homomorphisms of rings to `ℂ` are different points of the
maximal spectrum when some element lies in one kernel and not in the other. -/
theorem maximalSpectrum_ker_ne {Z : Type*} [CommRing Z] (ψ₁ ψ₂ : Z →+* ℂ)
    (h₁ : Function.Surjective ψ₁) (h₂ : Function.Surjective ψ₂) (z : Z) (hz₁ : ψ₁ z = 0)
    (hz₂ : ψ₂ z ≠ 0) :
    (⟨RingHom.ker ψ₁, RingHom.ker_isMaximal_of_surjective ψ₁ h₁⟩ : MaximalSpectrum Z) ≠
      ⟨RingHom.ker ψ₂, RingHom.ker_isMaximal_of_surjective ψ₂ h₂⟩ := by
  intro h
  have hI : RingHom.ker ψ₁ = RingHom.ker ψ₂ := congrArg MaximalSpectrum.asIdeal h
  exact hz₂ (RingHom.mem_ker.1 (hI ▸ RingHom.mem_ker.2 hz₁))

/-- The centre of the skein algebra of the torus at `-1` has two different maximal ideals: the
kernels of the two homomorphisms of `Skein.exists_algHom_torus_neg_one`, which are told apart by
the class of the longitude minus its value. -/
theorem exists_maximalSpectrum_center_torus_neg_one_ne :
    ∃ y y' : MaximalSpectrum
      (Subalgebra.center ℂ (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ))), y ≠ y' := by
  obtain ⟨χ₁, χ₂, c, hc, h1, h2⟩ := exists_algHom_torus_neg_one
  have hsurj : ∀ χ : SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ) →ₐ[ℂ] ℂ,
      Function.Surjective ((χ.comp (Subalgebra.center ℂ
        (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ))).val :
          Subalgebra.center ℂ (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ)) →ₐ[ℂ] ℂ) :
            Subalgebra.center ℂ (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ)) →+* ℂ) :=
    fun χ a => ⟨algebraMap ℂ _ a, by
      change χ (algebraMap ℂ (SkeinAlgebra Surface.torusOrientation ℂ (-1 : ℂˣ)) a) = a
      rw [AlgHom.commutes, Algebra.algebraMap_self_apply]⟩
  refine ⟨_, _, maximalSpectrum_ker_ne _ _ (hsurj χ₁) (hsurj χ₂)
    ⟨curveClass Surface.torusOrientation ℂ (-1 : ℂˣ) (torusCurve 0 1) - algebraMap ℂ _ c,
      mem_center_torus_neg_one _⟩ ?_ ?_⟩
  · change χ₁ (curveClass Surface.torusOrientation ℂ (-1 : ℂˣ) (torusCurve 0 1) -
      algebraMap ℂ _ c) = 0
    rw [map_sub, h1, AlgHom.commutes, Algebra.algebraMap_self_apply, sub_self]
  · change χ₂ (curveClass Surface.torusOrientation ℂ (-1 : ℂˣ) (torusCurve 0 1) -
      algebraMap ℂ _ c) ≠ 0
    rw [map_sub, h2, AlgHom.commutes, Algebra.algebraMap_self_apply]
    intro hz
    exact hc (by linear_combination (-1 / 2 : ℂ) * hz)

end Skein
