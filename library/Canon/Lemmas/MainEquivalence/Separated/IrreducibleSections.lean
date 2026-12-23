import Canon.Lemmas.LanglandsSpectral.LS.Closed.InvariantValues
import Canon.Lemmas.MainEquivalence.Separated.CosetReduction
import Canon.Lemmas.MainEquivalence.Separated.HorizontalParabolic
import Canon.Lemmas.MainEquivalence.Separated.NilpotentSections

/-!
# Horizontal sections of an irreducible local system

The coadjoint bundle of an irreducible local system of a semisimple group has no horizontal
sections: a nilpotent one gives a reduction to a parabolic subgroup by the theory of nilpotent
orbits, another one by its constant eigenvalues.

## Main results

* `MainEquivalence.exists_reduction_of_not_isNilpotentSection`: the second case.
* `MainEquivalence.eq_zero_of_isIrreducible`: there are no horizontal sections.
-/

noncomputable section

universe u

open CategoryTheory MonoidalCategory CartesianMonoidalCategory Opposite AlgebraicGeometry
  HopfAlgebra TensorProduct WithConv AlgebraicGeometry.SchemeTorsor
open LanglandsSpectral ClassicalLanglands
open LanglandsStatement (exists_coordinateChartCover)
open LanglandsStatement.ProjectiveLine (baseDerivation)

namespace MainEquivalence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

/-- **A horizontal section is nilpotent if it is so at one point.** -/
theorem isNilpotentSection_of_point
    {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}
    (hA : IsField A.toBunPoint.algebra) (s : A.horizontalSections (coadjointComodule k H))
    {B : Type u} [CommRing B] [Nontrivial B] [Algebra k B]
    (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ A.toBunPoint.torsor.tot)
    (h : IsNilpotentCoadjoint ((evalPoint x).toLinearMap.rTensor _ (horizontalVector A s))) :
    A.IsNilpotentSection s := by
  let P := A.toBunPoint.torsor
  let Y := X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)
  let v : equivariantSections Y.hom P.proj.left P.schemeAct P.schemeAct_proj
      (coadjointComodule k H) ⊤ := s.1
  intro n hn p hp hinv
  obtain ⟨r, hr, -⟩ := P.isTorsorAction.existsUnique_toTotal ⊤ _
    (projMap_lift_coadjointValue _ _ _ P.schemeAct_proj ⊤ v (adjointOnPolynomials_eq_self hinv))
  obtain ⟨t, rfl⟩ := (bijective_functions_curve X _).2 r
  let E : A.toBunPoint.algebra →+* totalSections Y.hom P.proj.left ⊤ :=
    (SquareRoot.toTotal Y.hom P.proj.left ⊤).comp
      ((Scheme.ΓSpecIso (CommRingCat.of A.toBunPoint.algebra)).inv ≫
        (CartesianMonoidalCategory.snd X
          ((algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra))).left.appTop).hom
  have hE : E t = SymmetricAlgebra.lift (coadjointValue v.1) p := hr
  have h0 : evalPoint x (E t) = 0 := (congrArg (evalPoint x) hE).trans
    ((lift_coadjointValue_rTensor (evalPoint x) v.1 p).symm.trans (h n hn p hp hinv))
  suffices t = 0 by
    refine hE.symm.trans ?_
    rw [this, map_zero]
  by_contra ht
  obtain ⟨t', ht'⟩ := hA.mul_inv_cancel ht
  have h1 := congrArg (fun z => evalPoint x (E z)) ht'
  simp only [map_mul, map_one, h0, zero_mul] at h1
  exact zero_ne_one h1

variable [ConnectedSpace (PrimeSpectrum H)]

variable (hH : IsReductive k H) [LieAlgebra.IsKilling k (PointDerivation k H)]
  (A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))))
  (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
  (s : A.horizontalSections (coadjointComodule k H))

include hH hA in
/-- **A horizontal section that is not nilpotent has a reduction to a proper parabolic
subgroup.** -/
theorem exists_reduction_of_not_isNilpotentSection (hs : ¬ A.IsNilpotentSection s) :
    ∃ (H' : Type u) (_ : CommRing H') (_ : HopfAlgebra k H') (π : H →ₐc[k] H'),
      IsParabolic π ∧ ¬ Function.Injective π ∧
      ∃ (Q : SchemeTorsor ((Spec (CommRingCat.of H')).asOver (Spec (CommRingCat.of k)))
          (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
        (c' : Q.ConnectionAlongFst) (w : TorsorMapAlong π Q A.toBunPoint.torsor),
        w.IsCompatible c' A.connection := by
  let e := RingEquiv.ofBijective (algebraMap k A.toBunPoint.algebra) hA
  have hf : IsField A.toBunPoint.algebra := e.symm.toMulEquiv.isField (Field.toIsField k)
  let _ := hf.toField
  have : IsAlgClosed A.toBunPoint.algebra := IsAlgClosed.of_ringEquiv k _ e
  have : Algebra.FiniteType k A.toBunPoint.algebra :=
    .of_surjective (Algebra.ofId k A.toBunPoint.algebra) hA.2
  obtain ⟨C, h₀, -, -⟩ := exists_coordinateChartCover (X := X)
  have := C.toTwoChartCurve.finiteType₀
  have := isDedekindDomain_chart₀ A.toBunPoint.algebra C
  obtain ⟨φ, hφ⟩ := h₀.2
  obtain ⟨D, hD⟩ := exists_derivation_ne_zero A.toBunPoint.algebra φ hφ
  obtain ⟨r, δ, hδ, hd⟩ := LocalSystemPoint.exists_chartConnection C.ι₀ D A
  let S := A.toBunPoint.algebra ⊗[k] C.toTwoChartCurve.A₀
  have hD₀ : D ≠ 0 := by
    rintro rfl
    obtain ⟨m, hm⟩ := Ideal.exists_maximal S
    obtain ⟨t, -, ht⟩ := hD m hm
    exact ht ((LinearMap.congr_fun (LinearMap.lTensor_zero _) t : _ = (0 : S)) ▸ m.zero_mem)
  have : Algebra.FiniteType k S := .trans (S := A.toBunPoint.algebra) inferInstance inferInstance
  have := finiteType_torsor r
  have := r.torsor.isTorsor.faithfullyFlat
  have : Nontrivial r.torsor.A := (FaithfulSMul.algebraMap_injective S r.torsor.A).nontrivial
  -- a point over the generic point of the chart
  let Ω := AlgebraicClosure (FractionRing S)
  have hΩ : Function.Injective (algebraMap S Ω) := by
    rw [IsScalarTower.algebraMap_eq _ (FractionRing S) Ω]
    exact (algebraMap (FractionRing S) Ω).injective.comp (IsFractionRing.injective _ _)
  obtain ⟨x₀⟩ := exists_algHom_of_flat (R := r.torsor.A) Ω hΩ
  let y : r.torsor.A →ₐ[k] Ω := x₀.restrictScalars k
  obtain ⟨H', i₁, i₂, π, hπ, hinj, I, x, hI, hx, h⟩ := hH.exists_parabolic_ideal
    (coact_chartValue s r) r.torsor.isTorsor (fun I => eq_top_of_derivation_stable hD)
    hδ.apply_algebraMap (derivation_chartValue s r hδ hd) y
    (s := (evalPoint (algHomEquivSpec y ≫ r.point)).toLinearMap.rTensor _ (horizontalVector A s))
    (fun ξ => (coadjointValue_rTensor _ _ ξ).trans (chartValue_apply s r y ξ))
    fun h => hs (isNilpotentSection_of_point hf s _ h)
  have := h₀.1
  refine ⟨H', i₁, i₂, π, hπ, hinj, exists_reduction_of_coset hf hD₀ hδ hd hπ.1 hI (x := x)
    (fun a b hab => hΩ ?_) h⟩
  exact ((x₀.commutes a).symm.trans ((hx a).symm.trans (hab.trans (hx b)))).trans (x₀.commutes b)

include hH hA in
/-- **An irreducible local system has no horizontal coadjoint sections.** -/
theorem eq_zero_of_isIrreducible (h : A.IsIrreducible) : s = 0 := by
  by_cases hs : A.IsNilpotentSection s
  · exact eq_zero_of_isNilpotentSection hH A hA h s hs
  · obtain ⟨H', _, _, π, hπ, hinj, Q, c', w, hw⟩ :=
      exists_reduction_of_not_isNilpotentSection hH A hA s hs
    exact absurd (h A ((RingEquiv.ofBijective _ hA).symm.toMulEquiv.isField (Field.toIsField k))
      (𝟙 A) H' _ _ π hπ Q c' w hw) hinj

end MainEquivalence

end
