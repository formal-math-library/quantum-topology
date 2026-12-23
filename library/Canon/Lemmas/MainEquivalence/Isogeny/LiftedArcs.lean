import Canon.Lemmas.LanglandsTheory.CartanPosition.Section
import Canon.Lemmas.LanglandsTheory.Tori.DiscParameters
import Canon.Lemmas.MainEquivalence.Isogeny.KernelScheme
import Canon.Lemmas.MainEquivalence.Isogeny.SplitArcs

/-!
# Arcs lift along isogenies

An isogeny of reductive groups is étale and surjective.  So over a complete algebra with an
algebraically closed field as quotient each point of the second group comes from the first one, and
the same holds for points over the disc at one point over an algebraically closed field.

## Main results

* `MainEquivalence.exists_comp_eq_of_isAdicComplete`: points over complete algebras.
* `MainEquivalence.exists_comp_isogenyHom_eq`: points over discs.
* `MainEquivalence.splitsArcs_of_isIsogeny`: the same as a splitting.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands HopfAlgebra LanglandsStatement
  LanglandsSpectral LanglandsTheory
open LanglandsStatement.PuncturedDiscData (functionsFunctor)
open SatakeTheory.MainEquivalence (isogenyHom etale_isogenyHom)
open scoped MonObj TensorProduct

namespace MainEquivalence

variable {k H₁ H₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁] [HopfAlgebra k H₁]
  [ConnectedSpace (PrimeSpectrum H₁)] [CommRing H₂] [HopfAlgebra k H₂]
  [ConnectedSpace (PrimeSpectrum H₂)] {Λ₁ Λ₂ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {φ : H₂ →ₐc[k] H₁} {f : Λ₂ →+ Λ₁}
  (h : IsIsogeny P₁ P₂ φ f) (h₁ : IsReductive k H₁) (h₂ : IsReductive k H₂)
  {K : Type u} [Field K] [Algebra k K] [IsAlgClosed K]

include h h₁ h₂

omit [Algebra k K] in
/-- **Points lift along isogenies** over complete algebras with algebraically closed quotient. -/
theorem exists_comp_eq_of_isAdicComplete {S : Type u} [CommRing S] [Algebra k S] {p : S →+* K}
    (hp : Function.Surjective p) [IsAdicComplete (RingHom.ker p) S] (x : H₂ →ₐ[k] S) :
    ∃ y : H₁ →ₐ[k] S, y.comp (φ : H₂ →ₐ[k] H₁) = x := by
  obtain ⟨hE, hS⟩ := etale_isogenyHom h₁ h₂ h
  have hE' : (φ : H₂ →ₐ[k] H₁).toRingHom.Etale := (HasRingHomProperty.Spec_iff (P := @Etale)).1 hE
  have hF : (φ : H₂ →ₐ[k] H₁).toRingHom.FaithfullyFlat :=
    (flat_and_surjective_SpecMap_iff (CommRingCat.ofHom (φ : H₂ →ₐ[k] H₁).toRingHom)).1
      ⟨inferInstanceAs (Flat (isogenyHom φ).left), hS⟩
  let _ : Algebra H₂ H₁ := (φ : H₂ →ₐ[k] H₁).toRingHom.toAlgebra
  let _ : Algebra H₂ S := x.toRingHom.toAlgebra
  let _ : Algebra H₂ K := (p.comp x.toRingHom).toAlgebra
  have : Algebra.Etale H₂ H₁ := hE'
  have : Module.FaithfullyFlat H₂ H₁ := hF
  have : Nontrivial (K ⊗[H₂] H₁) := Module.FaithfullyFlat.rTensor_nontrivial H₂ H₁ K
  obtain ⟨z⟩ := exists_algHom_of_finiteType (k := K) (B := K ⊗[H₂] H₁)
  let e := RingHom.quotientKerEquivOfSurjective hp
  let g : H₁ →ₐ[H₂] S ⧸ RingHom.ker p :=
    { e.symm.toRingHom.comp (z.toRingHom.comp
        (Algebra.TensorProduct.includeRight : H₁ →ₐ[H₂] K ⊗[H₂] H₁).toRingHom) with
      commutes' := fun a => (RingEquiv.symm_apply_eq e).2 ((congrArg z
        ((Algebra.TensorProduct.includeRight : H₁ →ₐ[H₂] K ⊗[H₂] H₁).commutes a)).trans
          ((congrArg z (Algebra.TensorProduct.algebraMap_apply a)).trans (z.commutes _))) }
  obtain ⟨y, -⟩ := Algebra.FormallySmooth.exists_mkₐ_comp_eq_of_isAdicComplete g
  refine ⟨{ y with commutes' := fun c => ?_ }, AlgHom.ext y.commutes⟩
  exact (congrArg y ((φ : H₂ →ₐ[k] H₁).commutes c).symm).trans
    ((y.commutes (algebraMap k H₂ c)).trans (x.commutes c))

variable {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **Points over discs lift along isogenies** over algebraically closed fields. -/
theorem exists_comp_isogenyHom_eq {D : PuncturedDiscData X} (hD : D.punctured = ∅)
    (hone : D.points.card = 1) (e : D.algebra ≅ CommAlgCat.of k K)
    (a : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₂) :
    ∃ b : testScheme (functionsFunctor.obj D) ⟶ hopfGroup k H₁, b ≫ isogenyHom φ = a := by
  obtain ⟨π, hπ, -⟩ := exists_retraction_disc (D := D) hD hone
  let q := CommAlgCat.algEquivOfIso e
  let p : (functionsFunctor.obj D : Type u) →+* K := q.toRingEquiv.toRingHom.comp π.toRingHom
  have hp : Function.Surjective p := fun c =>
    ⟨algebraMap D.algebra _ (q.symm c), (congrArg q (π.commutes _)).trans (q.apply_symm_apply c)⟩
  have hk : RingHom.ker p = graphsFunctionsIdeal D :=
    Ideal.ext fun s => (map_eq_zero_iff q q.injective).trans (hπ s)
  have : IsAdicComplete (RingHom.ker p) (functionsFunctor.obj D : Type u) :=
    hk ▸ isAdicComplete_graphsFunctionsIdeal hD
  obtain ⟨y, hy⟩ := exists_comp_eq_of_isAdicComplete h h₁ h₂ hp (algHomEquivSpec.symm a)
  refine ⟨algHomEquivSpec y, (algHomEquivSpec_comp y (φ : H₂ →ₐ[k] H₁)).symm.trans ?_⟩
  rw [hy]
  exact algHomEquivSpec.apply_symm_apply a

/-- **Arcs split along isogenies**: they come from the first group. -/
theorem splitsArcs_of_isIsogeny : SplitsArcs φ X := fun hD hone e a =>
  (exists_comp_isogenyHom_eq h h₁ h₂ hD hone e a).imp fun b hb => ⟨1, (mul_one _).trans hb,
    fun t c => by
      rw [MonObj.comp_one]
      exact Commute.one_left _⟩

end MainEquivalence
