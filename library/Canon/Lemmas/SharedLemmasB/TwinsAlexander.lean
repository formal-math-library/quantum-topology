/-
Alexander polynomials in one variable and in the free abelianisation.
-/
import Canon.Lemmas.Manifold3.FreeFirstHomology

/-!
# Two forms of the Alexander polynomial

For a path-connected space `X` whose first homology `H` is infinite cyclic the library has an
Alexander polynomial in `ℤ[T;T⁻¹]` (`Alexander.IsAlexanderPolynomial`) and, as for every space with
a base point, one in the group ring of first homology modulo torsion
(`Manifold3.IsAlexanderPolynomial`).  They are the same, when `H` is identified with the integers
in one of the two ways.

* `SharedLemmasB.AlexanderClasses.isAlexanderPolynomial_iff`: the comparison.
-/

universe u

open scoped LaurentPolynomial
open AddMonoidAlgebra Manifold3

namespace SharedLemmasB.AlexanderClasses

variable {X : Type u} [TopologicalSpace X] {x₀ : X}

/-- If first homology has no torsion, the loops whose class modulo torsion is zero are the products
of commutators. -/
theorem ker_deckClass (h : IsAddTorsionFree (Additive (Abelianization (FundamentalGroup X x₀)))) :
    (deckClass X x₀).ker = commutator (FundamentalGroup X x₀) := by
  ext g
  rw [MonoidHom.mem_ker, ← Abelianization.ker_of, MonoidHom.mem_ker, ← toAdd_eq_zero,
    deckClass_apply, neg_eq_zero, freeClass, QuotientAddGroup.mk'_apply,
    QuotientAddGroup.eq_zero_iff, AddCommGroup.mem_torsion, isOfFinAddOrder_iff_eq_zero]
  exact Iff.rfl

/-- A space has an Alexander polynomial in one variable exactly when its first homology is infinite
cyclic and it has an Alexander polynomial in the group ring of first homology modulo torsion; the
first is the second, read along one of the two isomorphisms of first homology with the integers. -/
theorem isAlexanderPolynomial_iff [PathConnectedSpace X] (x₀ : X) (p : ℤ[T;T⁻¹]) :
    Alexander.IsAlexanderPolynomial X p ↔
      Nonempty (Additive (Abelianization (FundamentalGroup X x₀)) ≃+ ℤ) ∧
        ∃ (α : FreeFirstHomology X x₀ ≃+ ℤ) (Δ : AddMonoidAlgebra ℤ (FreeFirstHomology X x₀)),
          Manifold3.IsAlexanderPolynomial x₀ Δ ∧ mapDomainRingEquiv ℤ α Δ = p := by
  constructor
  · rintro ⟨-, x, φ, hφ, hker, hp⟩
    let τ := FundamentalGroup.fundamentalGroupMulEquivOfPath (PathConnectedSpace.somePath x₀ x)
    let χ : FundamentalGroup X x₀ →* Multiplicative ℤ := φ.comp τ.toMonoidHom
    have hχ : Function.Surjective χ := hφ.comp τ.surjective
    have hc : ∀ g, χ g = 1 → Abelianization.of g = 1 := fun g hg => by
      have h1 : τ g ∈ commutator (FundamentalGroup X x) := hker ▸ hg
      rw [← Abelianization.ker_of, MonoidHom.mem_ker] at h1
      exact (MulEquiv.map_eq_one_iff τ.abelianizationCongr).1 h1
    refine ⟨⟨AddEquiv.ofBijective (MonoidHom.toAdditiveLeft (Abelianization.lift χ))
      ⟨(injective_iff_map_eq_zero _).2 fun c hc0 => ?_, fun n => ?_⟩⟩, ?_⟩
    · obtain ⟨g, hg⟩ := QuotientGroup.mk_surjective c.toMul
      obtain rfl : Additive.ofMul (Abelianization.of g) = c := congrArg Additive.ofMul hg
      exact congrArg Additive.ofMul (hc g (congrArg Multiplicative.ofAdd hc0))
    · obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd n)
      exact ⟨Additive.ofMul (Abelianization.of g), congrArg Multiplicative.toAdd hg⟩
    · obtain ⟨ψ, hψ⟩ := exists_deckClass_lift χ
      let α : FreeFirstHomology X x₀ ≃+ ℤ := AddEquiv.ofBijective ψ
        ⟨(injective_iff_map_eq_zero _).2 fun y hy => by
          obtain ⟨g, hg⟩ := deckClass_surjective (X := X) (x₀ := x₀) (Multiplicative.ofAdd y)
          have h1 : (deckClass X x₀ g).toAdd = y := congrArg Multiplicative.toAdd hg
          rw [← h1, hψ] at hy
          rw [← h1, deckClass_apply, hc g (congrArg Multiplicative.ofAdd hy), ofMul_one, map_zero,
            neg_zero],
        fun n => by
          obtain ⟨g, hg⟩ := hχ (Multiplicative.ofAdd n)
          exact ⟨(deckClass X x₀ g).toAdd, (hψ g).trans (congrArg Multiplicative.toAdd hg)⟩⟩
      refine ⟨α, (mapDomainRingEquiv ℤ α).symm p,
        (Alexander.isOrder_multiModule_congr (deckClass X x₀) deckClass_surjective φ hφ τ α
          (fun g => (hψ g).symm) _).1 ?_, RingEquiv.apply_symm_apply _ _⟩
      rw [RingEquiv.apply_symm_apply]
      exact hp
  · rintro ⟨⟨e⟩, α, Δ, hΔ, rfl⟩
    have hfree : IsAddTorsionFree (Additive (Abelianization (FundamentalGroup X x₀))) :=
      e.injective.isAddTorsionFree e.toAddMonoidHom
    let φ : FundamentalGroup X x₀ →* Multiplicative ℤ :=
      (AddMonoidHom.toMultiplicative α.toAddMonoidHom).comp (deckClass X x₀)
    have hφ : Function.Surjective φ := fun n => by
      obtain ⟨g, hg⟩ := deckClass_surjective (X := X) (x₀ := x₀)
        (Multiplicative.ofAdd (α.symm n.toAdd))
      refine ⟨g, ?_⟩
      rw [MonoidHom.comp_apply, hg]
      exact congrArg Multiplicative.ofAdd (α.apply_symm_apply _)
    refine ⟨inferInstance, x₀, φ, hφ, ?_, (Alexander.isOrder_multiModule_congr (deckClass X x₀)
      deckClass_surjective φ hφ (MulEquiv.refl _) α (fun g => rfl) Δ).2 hΔ⟩
    rw [← ker_deckClass hfree]
    ext g
    exact MulEquiv.map_eq_one_iff (AddEquiv.toMultiplicative α)

end SharedLemmasB.AlexanderClasses
