import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionFamilies
import Canon.Lemmas.LanglandsSpectral.LS.Nilp.ReductionTransport
import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorCovectors
import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorReduction
import Canon.Lemmas.MainEquivalence.NilpotentCone.AttractorTraces

/-!
# Reductions of a bundle with connection to an attractor

A nilpotent horizontal section of the coadjoint bundle of a bundle with connection on a curve gives
a reduction of the bundle, with its connection, to the attractor of a cocharacter whose Lie algebra
the section kills.  On the reduction the section has values in the covectors of positive weight.

## Main results

* `SatakeTheory.MainEquivalence.exists_compatible_reduction`
* `SatakeTheory.MainEquivalence.sum_along_mem_weightsGE`
-/

universe u

open CategoryTheory MonoidalCategory Opposite AlgebraicGeometry
open HopfAlgebra ClassicalLanglands DerivedGeometry
open LanglandsSpectral LanglandsStatement MainEquivalence
open SatakeTheory.Parabolic

noncomputable section

namespace SatakeTheory.MainEquivalence

section Existence

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {A : LocalSystemPoint X ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k)))}

/-- **A nilpotent horizontal section over the ground field** has a compatible reduction to an
attractor whose Lie algebra it kills. -/
theorem exists_compatible_reduction (hH : IsReductive k H)
    (hA : Function.Bijective (algebraMap k A.toBunPoint.algebra))
    {s : A.horizontalSections (coadjointComodule k H)} (hs : A.IsNilpotentSection s) :
    ∃ (X₀ : Type u) (_ : AddCommGroup X₀) (_ : Module.Free ℤ X₀)
      (φ : H →ₐc[k] AddMonoidAlgebra k X₀) (l : X₀ →+ ℤ)
      (_ : IsParabolic (Bialgebra.Quotient.mkBialgHom (R := k) (attractorIdeal (innerAction φ) l)))
      (Q : SchemeTorsor ((Spec (.of (ParabolicFunctions φ l))).asOver (Spec (CommRingCat.of k)))
        (X ⊗ (algSpec (CommRingCat.of k)).obj (op A.toBunPoint.algebra)))
      (C : Q.ConnectionAlongFst)
      (w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
        (attractorIdeal (innerAction φ) l)) Q A.toBunPoint.torsor),
      w.IsCompatible C A.connection ∧ ∀ {B : Type u} [CommRing B] [Algebra k B]
        (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ Q.tot),
        ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
          pointValue (horizontalVector A s) (x ≫ w.hom) ξ = 0 := by
  let e := RingEquiv.ofBijective (algebraMap k A.toBunPoint.algebra) hA
  have hf : IsField A.toBunPoint.algebra := e.symm.toMulEquiv.isField (Field.toIsField k)
  let _ := hf.toField
  have : IsAlgClosed A.toBunPoint.algebra := IsAlgClosed.of_ringEquiv k _ e
  obtain ⟨X₀, i₁, i₂, φ, l, hl, Q, C, j, hj, hact, hC, h⟩ := exists_attractor_reduction A hf
    (fun p _ hp => IsAlgClosed.exists_root p hp.degree_pos.ne') s hs hH
  let w : TorsorMapAlong (Bialgebra.Quotient.mkBialgHom (R := k)
    (attractorIdeal (innerAction φ) l)) Q A.toBunPoint.torsor := ⟨j, hj, hact⟩
  exact ⟨X₀, i₁, i₂, φ, l, hl, Q, C, w,
    w.isCompatible_of_affinePointAlong fun _ _ _ a p hp => hC a p hp, h⟩

end Existence

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}
  [IsSeparated X.hom] [SmoothOfRelativeDimension 1 X.hom] {H X₀ : Type u} [CommRing H]
  [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup X₀] [Module.Free ℤ X₀]
  {φ : H →ₐc[k] AddMonoidAlgebra k X₀} {l : X₀ →+ ℤ}

/-- **The columns of the section on the reduction** have values in the positive weights of the
attractor. -/
theorem sum_along_mem_weightsGE
    (a : Reduction (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)) X)
    {s : a.bundle.horizontalSections (coadjointComodule k H)}
    (hs : ∀ {B : Type u} [CommRing B] [Algebra k B]
      (x : (Spec (.of B)).asOver (Spec (.of k)) ⟶ a.torsor.tot),
      ∀ ξ ∈ idealLie k (attractorIdeal (innerAction φ) l),
        pointValue (horizontalVector a.bundle s) (x ≫ a.map.hom) ξ = 0) {n : ℕ}
    (b : Module.Basis (Fin n) k (coadjointComodule k H)) {q : ReductionPoint X}
    {v : Fin n → (pointRestriction a.bundle q).torsor.A}
    (hv : (evalPoint (pointRestriction a.bundle q).point).toLinearMap.rTensor _
      (horizontalVector a.bundle s) = ∑ i, v i ⊗ₜ[k] b i) :
    ∑ i, (a.along q).toAlgHom (v i) ⊗ₜ[k] b i ∈
      LinearMap.range ((weightsGE (parabolicCocharacter φ l) ((coadjointComodule k H).restrict
        (Bialgebra.Quotient.mkBialgHom (attractorIdeal (innerAction φ) l)).toCoalgHom)
          1).subtype.lTensor (pointRestriction a.small q).torsor.A) := by
  refine mem_range_weightsGE_one fun ξ hξ => ?_
  have h₁ : ∑ i, (a.along q).toAlgHom (v i) ⊗ₜ[k] b i =
      (a.along q).toAlgHom.toLinearMap.rTensor _ (∑ i, v i ⊗ₜ[k] b i) := by
    rw [map_sum]
    rfl
  rw [h₁, ← hv]
  refine (coadjointValue_rTensor _ _ ξ).trans ((congrArg _ (coadjointValue_rTensor _ _ ξ)).trans ?_)
  refine (evalPoint_comp _ _ _).symm.trans ?_
  rw [Reduction.spec_along_point]
  exact hs _ ξ hξ

end SatakeTheory.MainEquivalence
