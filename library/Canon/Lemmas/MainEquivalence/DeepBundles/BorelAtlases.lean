import Canon.Lemmas.MainEquivalence.DeepBundles.AtlasesNear
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelSections
import Canon.Lemmas.MainEquivalence.DeepBundles.LineCohomology
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Free atlases for a Borel subgroup

Near a bundle for the maximal torus, the bundles for a Borel subgroup have free atlases. The degrees
of the lines of the positive roots bound the number of coordinates.

## Main results

* `MainEquivalence.exists_forall_isFreeAtlas_borel`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral
open SatakeTheory.MainEquivalence TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open SatakeTheory.CoarseFunctor.Presentation (restriction)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule
attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

/-- **Free atlases for a Borel subgroup** exist near every point of a family of bundles for the
maximal torus, with a bound for the number of coordinates. -/
theorem exists_forall_isFreeAtlas_borel {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k]
    [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
    [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ] (hH : IsReductive k H)
    (P : BorelTorus k H Λ) {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel}
    (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
    {V V₁ : BunPoint X P.torusGroup} (hV₁ : Function.Bijective (algebraMap k V₁.algebra))
    (q : V ⟶ V₁) {e : Λ → ℤ}
    (he : ∀ χ, HasFibreDegree (V₁.torsor.associatedBundle (FDComod.character k χ)) (e χ)) :
    ∃ g, q.map g ≠ 0 ∧ ∃ n ≤ ∑ᶠ α ∈ P.positiveRoots, (curveGenus X + (-e α).toNat),
      ∀ {V' : BunPoint X P.torusGroup} (m : V ⟶ V'), IsUnit (m.map g) →
        ∃ (b : BundlesOfType X (groupMap r) V') (x : Fin n → b.right.algebra),
          BunUnipotent.IsFreeExtension b.hom.map x ∧
            IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V') b := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨l, hl⟩ := exists_isContraction_borel hH hr
  obtain ⟨𝒞, α, hα, hα', h𝒞⟩ := exists_twistedCoordinates_borel hH P hr
  have := 𝒞.finite
  let _ := Fintype.ofFinite 𝒞.Level
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let ε : V₁.algebra →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k V₁.algebra) hV₁).symm
  obtain ⟨T₀, ⟨h₁⟩⟩ := (restriction C V₁).family.exists_hom ε
  let h₀ : TwoChartTorsor.Hom _ (restriction C V).family T₀ :=
    h₁.comp ((restriction C V).hom (restriction C V₁) q)
  obtain ⟨g, hg, h⟩ := exists_forall_isFreeAtlas_of_retraction hl.apply_apply
    (fun p => hl.exists_homAlong_comp_eq_id p) 𝒞 _ h₀
  refine ⟨g, fun h0 => hg ((congrArg ε h0).trans (map_zero ε)), _, ?_, fun m hm => h m hm⟩
  have key {n : ℕ} (hn : n = 1) {c : Fin n → Fin n → AddMonoidAlgebra k Λ} {χ : Λ}
      (hc : ∀ a b, c a b = .single (-χ) 1) :
      Module.finrank k (T₀.P.rows c ⧸ LinearMap.range (T₀.cechBase c 0)) ≤
        curveGenus X + (-e χ).toNat := by
    subst hn
    exact finrank_coker_cechBase_le _ h₁ χ (he χ) hc
  rw [← hα', finsum_mem_range hα, finsum_eq_sum_of_fintype]
  exact Finset.sum_le_sum fun d _ => key (h𝒞 d).1 (h𝒞 d).2

end MainEquivalence
