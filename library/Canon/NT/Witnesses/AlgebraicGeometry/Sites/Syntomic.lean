import Canon.AlgebraicGeometry.Sites.Syntomic
import Mathlib.RingTheory.KrullDimension.Field
import Mathlib.RingTheory.KrullDimension.Polynomial
import Mathlib.RingTheory.PolynomialAlgebra

universe u

open CategoryTheory AlgebraicGeometry

noncomputable section

namespace NT.Witnesses.AlgebraicGeometry.Sites.Syntomic

/-- A `k`-algebra isomorphic to `k[x₁,…,xₙ]` and of Krull dimension `n` is a local complete
intersection (one chart `D(1)`, no equations). -/
theorem isLocalCompleteIntersection_of_algEquiv {k S : Type*} [Field k] [CommRing S] [Algebra k S]
    (n : ℕ) (e : MvPolynomial (Fin n) k ≃ₐ[k] S) (hdim : ringKrullDim S = n) :
    Algebra.IsLocalCompleteIntersection k S := by
  refine ⟨{1}, by simp, fun g hg ↦ ?_⟩
  rw [Set.mem_singleton_iff] at hg
  subst hg
  let eL : S ≃ₐ[k] Localization.Away (1 : S) :=
    (IsLocalization.atUnits S (Submonoid.powers (1 : S)) (S := Localization.Away (1 : S))
      (by simp [Submonoid.powers_one])).restrictScalars k
  have hspan : Ideal.span (Set.range (Fin.elim0 : Fin 0 → MvPolynomial (Fin n) k)) = ⊥ := by
    simp
  refine ⟨n, 0, Fin.elim0, ⟨?_⟩, Nat.zero_le _, ?_⟩
  · exact ((Ideal.quotientEquivAlgOfEq k hspan).trans (AlgEquiv.quotientBot k _)).trans
      (e.trans eL)
  · rw [← ringKrullDim_eq_of_ringEquiv eL.toRingEquiv, hdim]
    simp

/-- The polynomial ring `R[X]` is syntomic over any commutative ring `R`. -/
theorem isSyntomic_polynomial (R : Type*) [CommRing R] : Algebra.IsSyntomic R (Polynomial R) where
  flat := inferInstance
  finitePresentation := inferInstance
  isLocalCompleteIntersection_fiber p _ := by
    refine isLocalCompleteIntersection_of_algEquiv 1
      ((MvPolynomial.uniqueAlgEquiv (R := p.ResidueField) (Fin 1)).trans
        (polyEquivTensor' R p.ResidueField)) ?_
    rw [← ringKrullDim_eq_of_ringEquiv (polyEquivTensor' R p.ResidueField).toRingEquiv,
      Polynomial.ringKrullDim_of_isNoetherianRing, ringKrullDim_eq_zero_of_field]
    rfl

/-- The affine line `ℤ → ℤ[X]` is syntomic.
Catalogue: nt-def-syntomic-tale-morphism. -/
theorem isSyntomic_int_polynomial : Algebra.IsSyntomic ℤ (Polynomial ℤ) :=
  isSyntomic_polynomial ℤ

/-- An algebra whose structure map is bijective is syntomic: each fibre is the residue field. -/
theorem isSyntomic_of_bijective {R S : Type*} [CommRing R] [CommRing S] [Algebra R S]
    (h : Function.Bijective (algebraMap R S)) : Algebra.IsSyntomic R S := by
  let e : R ≃ₐ[R] S := AlgEquiv.ofBijective (Algebra.ofId R S) h
  refine ⟨Module.Flat.of_linearEquiv e.symm.toLinearEquiv, Algebra.FinitePresentation.equiv e,
    fun p _ ↦ ?_⟩
  let eF : p.ResidueField ≃ₐ[p.ResidueField] p.Fiber S :=
    (Algebra.TensorProduct.rid R p.ResidueField p.ResidueField).symm.trans
      (Algebra.TensorProduct.congr AlgEquiv.refl e)
  refine isLocalCompleteIntersection_of_algEquiv 0
    ((MvPolynomial.isEmptyAlgEquiv p.ResidueField (Fin 0)).trans eF) ?_
  rw [← ringKrullDim_eq_of_ringEquiv eF.toRingEquiv, ringKrullDim_eq_zero_of_field]
  rfl

namespace Scheme

variable {X Y : AlgebraicGeometry.Scheme.{u}}

/-- An open immersion is syntomic: on `U ⊆ X` affine it is the isomorphism
`Γ(Y, f(U)) ≅ Γ(X, U)`. -/
theorem syntomic_of_isOpenImmersion (f : X ⟶ Y) [IsOpenImmersion f] :
    AlgebraicGeometry.Syntomic f := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨U, hU, hxU, -⟩ := TopologicalSpace.Opens.isBasis_iff_nbhd.mp X.isBasis_affineOpens
    (show x ∈ (⊤ : X.Opens) from trivial)
  let U' : X.affineOpens := ⟨U, hU⟩
  let V : Y.affineOpens := ⟨f ''ᵁ U, hU.image_of_isOpenImmersion f⟩
  refine ⟨V, U', hxU, (f.preimage_image_eq U).ge, ?_⟩
  let := (f.appLE V.1 U'.1 (f.preimage_image_eq U).ge).hom.toAlgebra
  refine isSyntomic_of_bijective ?_
  rw [← f.appIso_hom' U]
  exact ConcreteCategory.bijective_of_isIso (f.appIso U).hom

/-- An open immersion is syntomic-étale for every `p`. -/
theorem syntomicEtale_of_isOpenImmersion (p : ℕ) (f : X ⟶ Y) [IsOpenImmersion f] :
    AlgebraicGeometry.SyntomicEtale p f where
  toSyntomic := syntomic_of_isOpenImmersion f
  etale_restrict := inferInstance

/-- The open immersion `Spec ℤ[1/2] ⟶ Spec ℤ` of the locus `D(2)` where `2` is inverted. -/
abbrev invTwo : AlgebraicGeometry.Spec (.of (Localization.Away (2 : ℤ))) ⟶
    AlgebraicGeometry.Spec (.of ℤ) :=
  AlgebraicGeometry.Spec.map (CommRingCat.ofHom (algebraMap ℤ (Localization.Away (2 : ℤ))))

instance : IsOpenImmersion invTwo := IsOpenImmersion.of_isLocalization (2 : ℤ)

/-- `Spec ℤ[1/2] ⟶ Spec ℤ` is syntomic.
Catalogue: nt-def-syntomic-tale-morphism. -/
theorem syntomic_invTwo : AlgebraicGeometry.Syntomic invTwo :=
  syntomic_of_isOpenImmersion invTwo

/-- `Spec ℤ[1/2] ⟶ Spec ℤ` is syntomic-étale for `p = 2`: an object of `(Spec ℤ)_{syn-ét}`.
Catalogue: nt-def-syntomic-tale-morphism. -/
theorem syntomicEtale_two_invTwo : AlgebraicGeometry.SyntomicEtale 2 invTwo :=
  syntomicEtale_of_isOpenImmersion 2 invTwo

end Scheme

end NT.Witnesses.AlgebraicGeometry.Sites.Syntomic
