import Canon.Lemmas.MainEquivalence.NilpotentCone.BaseChange
import Canon.Lemmas.MainEquivalence.NilpotentCone.SectionReading
import Canon.Lemmas.MainEquivalence.NilpotentCone.ValuationLifts

/-!
# Closed conditions contain limits in the zero section

Let a closed support condition contain the value of a horizontal section that degenerates to zero
along a family over a valuation ring.  Then it contains a point of the zero section.

## Main results

* `LanglandsSpectral.IsSectionReading.exists_mem_zeroSection`
-/

noncomputable section

universe u

open CategoryTheory Simplicial SSet CommDGAlgCat DerivedGeometry DerivedGeometry.DG
  DerivedGeometry.Prestack AlgebraicGeometry
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra (coadjointComodule)
open SSet (hoObj)

namespace LanglandsSpectral

variable {k : Type u} [Field k] [CharZero k] {Y : Prestack k} {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]

/-- **A closed condition contains the limit of a degenerating section**: a point of the zero
section. -/
theorem IsSectionReading.exists_mem_zeroSection {N₀ : SupportCondition Y}
    {σ : BundlePoint H X → Y.points _⦋0⦌}
    {μ : ∀ {A B : BundlePoint H X}, (A ⟶ B) → (hoObj (σ A) ⟶ hoObj (σ B))}
    {R : ∀ (A : BundlePoint H X) (y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌),
      (hoObj y.1.1.1 ⟶ hoObj (σ A)) → (chartSingularities y →+* A.toBunPoint.algebra) →
        A.horizontalSections (coadjointComodule k H) → Prop}
    (hR : IsSectionReading N₀ σ μ R) {N : SupportCondition Y} (hcl : ∀ y, IsClosed (N y))
    {A₀ A B : BundlePoint H X} (m : A ⟶ B) (m₀ : A₀ ⟶ B) (hB : IsField B.toBunPoint.algebra)
    (hm : Function.Injective m.toBunHom.map.hom) (hm₀ : Function.Injective m₀.toBunHom.map.hom)
    [IsLocalRing A.toBunPoint.algebra] {t : A.toBunPoint.algebra}
    (ht : IsLocalRing.maximalIdeal A.toBunPoint.algebra = Ideal.span {t})
    (hval : ∀ a b, (∃ d, a = m.toBunHom.map.hom d * b) ∨ ∃ d, b = m.toBunHom.map.hom d * a)
    {s₀ : A₀.horizontalSections (coadjointComodule k H)}
    (hL : ∀ (s : A.horizontalSections (coadjointComodule k H)) d,
      (⟨_, pullbackSection_mem_horizontalSections m _ s⟩ :
        B.horizontalSections (coadjointComodule k H)) =
          m.toBunHom.map.hom d • ⟨_, pullbackSection_mem_horizontalSections m₀ _ s₀⟩ →
      ∀ {A' : BundlePoint H X} (m' : A ⟶ A'), m'.toBunHom.map.hom t = 0 →
        (⟨_, pullbackSection_mem_horizontalSections m' _ s⟩ :
          A'.horizontalSections (coadjointComodule k H)) = 0)
    {y₀ : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h₀ : hoObj y₀.1.1.1 ⟶ hoObj (σ A₀)}
    {φ₀ : chartSingularities y₀ →+* A₀.toBunPoint.algebra} (hs₀ : R A₀ y₀ h₀ φ₀ s₀)
    {p₀ : PrimeSpectrum (chartSingularities y₀)} (hp₀ : p₀ ∈ N y₀)
    (hker : p₀.asIdeal = RingHom.ker φ₀)
    {y : (smoothPoints Y : SSet.{u + 1}) _⦋0⦌} {h : hoObj y.1.1.1 ⟶ hoObj (σ A)}
    {θ : chartFunctions y →ₐ[k] A.toBunPoint.algebra} (hθ : dgPoints.IsEvaluationAlong h θ)
    [Module.Finite (chartFunctions y)
      (DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)] :
    (N y ∩ zeroSectionCondition Y y).Nonempty := by
  have := hB.isDomain
  have : IsReduced A.toBunPoint.algebra := isReduced_of_injective m.toBunHom.map.hom hm
  have hD := hR.pullback m₀ hs₀
  obtain ⟨φ, hφ, hs⟩ := hR.exists_map hB (hR.isEvaluationAlong_comp m hθ)
    ⟨_, pullbackSection_mem_horizontalSections m₀ _ s₀⟩
  let p : PrimeSpectrum (chartSingularities y) := ⟨RingHom.ker φ, RingHom.ker_isPrime φ⟩
  have hp : p ∈ N y := by
    refine (hR.mem_iff_mem hB hD hs p₀ p ?_ rfl).1 hp₀
    rw [hker]
    exact (RingHom.ker_comp_of_injective φ₀ (f := m₀.toBunHom.map.hom.toRingHom) hm₀).symm
  have hval' := SymmetricAlgebra.exists_lift_dvd_or_exists_lift_eq_one
    (C := chartFunctions y) (M := DegreeTwoClass (algebraOf ((dgPoints.algebra Y).app _ y.1)).1)
    (D := A.toBunPoint.algebra) (K := B.toBunPoint.algebra) (m := m.toBunHom.map.hom.toRingHom)
    (θ := θ.toRingHom) ht hm hφ hval
  rcases hval' with ⟨φ', h₁, h₂, h₃⟩ | ⟨φ', d, h₁, h₂, ξ, hξ⟩
  · let q : PrimeSpectrum (chartSingularities y) :=
      PrimeSpectrum.comap φ' (IsLocalRing.closedPoint A.toBunPoint.algebra)
    refine ⟨q, ((PrimeSpectrum.le_iff_specializes p q).1 fun x hx => ?_).mem_closed (hcl y) hp, ?_⟩
    · have h₄ : φ' x = 0 := hm ((RingHom.congr_fun h₂ x).trans
        (((RingHom.mem_ker (f := φ)).1 hx).trans (map_zero _).symm))
      exact (congrArg (· ∈ IsLocalRing.maximalIdeal A.toBunPoint.algebra) h₄).mpr (zero_mem _)
    · exact SupportCondition.subset_ofCharts _
        (Set.range_subset_iff.2 fun ξ => ht.ge (Ideal.mem_span_singleton.2 (h₃ ξ)))
  · obtain ⟨s, hs'⟩ := hR.exists_section A hθ φ' h₁
    have h₄ := hR.eq_smul hB hs (hR.pullback m hs')
      (hφ.trans (congrArg m.toBunHom.map.hom.toRingHom.comp h₁).symm) (m.toBunHom.map.hom d) h₂
    obtain ⟨P, C, m', hm'⟩ := LocalSystemPoint.exists_baseChange A
      (CommAlgCat.ofHom (Ideal.Quotient.mkₐ k (Ideal.span {t})))
    have h₅ := hR.pullback m' hs'
    rw [hL s d h₄ m' (by
      rw [hm']
      exact Ideal.Quotient.eq_zero_iff_mem.2 (Ideal.mem_span_singleton_self t))] at h₅
    have hmax : (Ideal.span {t}).IsMaximal := ht ▸ inferInstance
    have h₆ := hR.map_ι_eq_zero ((Ideal.Quotient.maximal_ideal_iff_isField_quotient _).1 hmax) h₅ ξ
    refine ((Ideal.ne_top_iff_one _).1 hmax.ne_top (Ideal.Quotient.eq_zero_iff_mem.1 ?_)).elim
    exact (congrArg (Ideal.Quotient.mk (Ideal.span {t})) hξ).symm.trans
      ((congrArg (fun f => f.hom (φ' (SymmetricAlgebra.ι _ _ ξ))) hm').symm.trans h₆)

end LanglandsSpectral

end
