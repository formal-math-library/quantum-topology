import Canon.Lemmas.MainEquivalence.DeepBundles.BorelAtlases

/-!
# Free atlases for a Borel subgroup at a constant type

The bundles for a Borel subgroup that induce a given bundle for the maximal torus, over an
algebraically closed field, have a free atlas over a polynomial algebra.

## Main results

* `MainEquivalence.exists_isFreeAtlas_borel_constant`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral TensorProduct
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Free atlases for a Borel subgroup** at a bundle for the maximal torus over the ground
field. -/
theorem exists_isFreeAtlas_borel_constant {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {X : Over (Spec (CommRingCat.of k))}
    [IsSmoothProjectiveCurve X.hom] (hH : IsReductive k H) (P : BorelTorus k H Λ)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {V : BunPoint X P.torusGroup} (hV : Function.Bijective (algebraMap k V.algebra)) :
    ∃ (b : BundlesOfType X (groupMap r) V) (n : ℕ) (x : Fin n → b.right.algebra),
      BunUnipotent.IsFreeExtension b.hom.map x ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V) b := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨l, hl⟩ := exists_isContraction_borel hH hr
  obtain ⟨𝒞, -⟩ := exists_twistedCoordinates_borel hH P hr
  have := 𝒞.finite
  let _ := Fintype.ofFinite 𝒞.Level
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let ε : k ≃ₐ[k] V.algebra := AlgEquiv.ofBijective (Algebra.ofId k V.algebra) hV
  obtain ⟨T₀, ⟨h₀⟩⟩ := (restriction C V).family.exists_hom ε.symm.toAlgHom
  obtain ⟨g, hg, h⟩ := exists_forall_isFreeAtlas_of_retraction hl.apply_apply
    (fun p => hl.exists_homAlong_comp_eq_id p) 𝒞 _ h₀
  have hg' : IsUnit g := ε.apply_symm_apply g ▸ (IsUnit.mk0 _ hg).map ε
  obtain ⟨b, x, hx, hb⟩ := h (𝟙 V) hg'
  exact ⟨b, _, x, hx, hb⟩

end MainEquivalence
