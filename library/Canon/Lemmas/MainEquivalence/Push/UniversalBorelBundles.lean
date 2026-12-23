import Canon.Lemmas.MainEquivalence.DeepBundles.AffineSpace
import Canon.Lemmas.MainEquivalence.DeepBundles.AtlasesNear
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelCoordinates
import Canon.Lemmas.MainEquivalence.DeepBundles.BorelSections
import Canon.Lemmas.MainEquivalence.DeepBundles.LineCohomology
import Canon.Lemmas.MainEquivalence.Push.LineDegree
import Canon.Lemmas.StatementNotions.InducedBundle.AffineGroup

/-!
# Universal bundles for a Borel subgroup

A line of degree `e > 2g - 2` on the curve has no first cohomology.  So a bundle for the maximal
torus whose lines of the positive roots have such degrees comes from one bundle for the Borel
subgroup, up to isomorphism.  This holds in a neighbourhood in each family, too: there is a
universal bundle for the Borel subgroup there.

## Main results

* `MainEquivalence.finrank_coker_cechBase_eq_zero`: lines of large degree.
* `MainEquivalence.exists_forall_universalBundle_borel`
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsSpectral
open SatakeTheory.MainEquivalence TensorProduct
open ClassicalLanglands.BunG (TwoChartTorsor)
open ClassicalLanglands.Picard (TwoChartCover)
open SatakeTheory.CoarseFunctor.Presentation (Restriction restriction)

namespace MainEquivalence

attribute [local instance] AffineTorsor.rowsModule

section Lines

variable {k Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [AddCommGroup Λ]
  [Algebra.FinitePresentation k (AddMonoidAlgebra k Λ)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] {C : TwoChartCover X.hom}
  {T₀ : TwoChartTorsor (AddMonoidAlgebra k Λ) C.toTwoChartCurve k}
  {c : Fin 1 → Fin 1 → AddMonoidAlgebra k Λ}
  {V : BunPoint X ((Spec (.of (AddMonoidAlgebra k Λ))).asOver (Spec (.of k)))}
  (A : Restriction C V) {f₀ : V.algebra →ₐ[k] k} (h₀ : TwoChartTorsor.Hom f₀ A.family T₀)
  (χ : Λ) {e : ℤ} (he : HasFibreDegree (V.torsor.associatedBundle (FDComod.character k χ)) e)
  (hc : ∀ i j, c i j = .single (-χ) 1)

include h₀ he hc in
/-- **A line of large degree has no first cohomology.** -/
theorem finrank_coker_cechBase_eq_zero (h : 2 * (curveGenus X : ℤ) < e + 2) :
    Module.finrank k (T₀.P.rows c ⧸ LinearMap.range (T₀.cechBase c 0)) = 0 := by
  obtain ⟨F, _, _, _, ψ, D, Φ, hψ, rfl, hΦ⟩ := exists_divisorLattice_equiv A h₀ χ he hc
  have := C.isDedekindDomain₀ k
  have := C.isDedekindDomain₁ k
  have hc' : FDComod.IsComatrix (k := k) c :=
    ⟨fun i j ↦ by simp [hc], fun i j ↦ by simp [hc, Subsingleton.elim i j]⟩
  obtain ⟨ε⟩ := T₀.nonempty_coker_cechBase_equiv_H1 hψ hc' 0
  have hg := (hψ.genus_eq _).trans (genus_eq_curveGenus C (FractionRing C.toTwoChartCurve.A))
  have := (CurveField.isLatticeFamily_divisorLattice D).subsingleton_H1 (Module.finrank_self F)
    (by rw [CurveField.chi_divisorLattice, hg]; omega)
  rw [ε.finrank_eq, CurveField.finrank_H1_twist hΦ, zero_smul, add_zero,
    Module.finrank_zero_of_subsingleton]

end Lines

attribute [local instance] StatementNotions.isAffineHom_asOver StatementNotions.flat_asOver
  StatementNotions.locallyOfFinitePresentation_asOver HopfAlgebra.finiteType_addMonoidAlgebra

variable {k H Λ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] [AddCommGroup Λ]
  [Module.Free ℤ Λ] [Module.Finite ℤ Λ] {P : BorelTorus k H Λ}
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Universal bundles for a Borel subgroup** exist near a bundle for the maximal torus whose lines
of the positive roots have degrees greater than `2g - 2`. -/
theorem exists_forall_universalBundle_borel (hH : IsReductive k H)
    {r : AddMonoidAlgebra k Λ →ₐc[k] H ⧸ P.borel} (hr : ∀ f, P.productHom (r f) = f ⊗ₜ[k] 1)
    {V V₁ : BunPoint X P.torusGroup} (hV₁ : Function.Bijective (algebraMap k V₁.algebra))
    (q : V ⟶ V₁) {e : Λ → ℤ}
    (he : ∀ χ, HasFibreDegree (V₁.torsor.associatedBundle (FDComod.character k χ)) (e χ))
    (hpos : ∀ α ∈ P.positiveRoots, 2 * (curveGenus X : ℤ) < e α + 2) :
    ∃ g, q.map g ≠ 0 ∧ ∀ {V' : BunPoint X P.torusGroup} (m : V ⟶ V'), IsUnit (m.map g) →
      ∃ b : BundlesOfType X (groupMap r) V', IsIso b.hom.map ∧
        IsFreeAtlas (BundlesOfType.toAlgebra X (groupMap r) V') b := by
  have : Algebra.FinitePresentation k (H ⧸ P.borel) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  have : Algebra.FinitePresentation k (AddMonoidAlgebra k Λ) :=
    Algebra.FinitePresentation.of_finiteType.1 inferInstance
  obtain ⟨l, hl⟩ := exists_isContraction_borel hH hr
  obtain ⟨𝒞, α, -, hα, h𝒞⟩ := exists_twistedCoordinates_borel hH P hr
  have := 𝒞.finite
  let _ := Fintype.ofFinite 𝒞.Level
  obtain ⟨C⟩ := DetCohomology.nonempty_twoChartCover X.hom
  let ε : V₁.algebra →ₐ[k] k := (AlgEquiv.ofBijective (Algebra.ofId k V₁.algebra) hV₁).symm
  obtain ⟨T₀, ⟨h₁⟩⟩ := (restriction C V₁).family.exists_hom ε
  let h₀ : TwoChartTorsor.Hom _ (restriction C V).family T₀ :=
    h₁.comp ((restriction C V).hom (restriction C V₁) q)
  obtain ⟨g, hg, h⟩ := exists_forall_isFreeAtlas_of_retraction hl.apply_apply
    (fun p => hl.exists_homAlong_comp_eq_id p) 𝒞 _ h₀
  refine ⟨g, fun h0 => hg ((congrArg ε h0).trans (map_zero ε)), fun m hm => ?_⟩
  have key {n : ℕ} (hn : n = 1) {c : Fin n → Fin n → AddMonoidAlgebra k Λ} {χ : Λ}
      (hχ : χ ∈ P.positiveRoots) (hc : ∀ a b, c a b = .single (-χ) 1) :
      Module.finrank k (T₀.P.rows c ⧸ LinearMap.range (T₀.cechBase c 0)) = 0 := by
    subst hn
    exact finrank_coker_cechBase_eq_zero _ h₁ χ (he χ) hc (hpos χ hχ)
  have h0 := Finset.sum_eq_zero fun d (_ : d ∈ Finset.univ) =>
    key (h𝒞 d).1 (hα ▸ Set.mem_range_self d) (h𝒞 d).2
  rw [h0] at h
  obtain ⟨b, x, hx, hb⟩ := h m hm
  exact ⟨b, hx.isIso, hb⟩

end MainEquivalence
