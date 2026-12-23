import Canon.Lemmas.FurtherTheorems.PointedHopf.PresentedForm
import Canon.Lemmas.QuantumGroup.DeConciniKacSpecializationTensor
import Canon.QuantumGroup.DeConciniKacAlgebra
import Canon.QuantumGroup.DeConciniKacFormAlgebra

/-!
# The De Concini–Kac algebra at a root of unity and the De Concini–Kac form

## Main results

* `QuantumGroup.DeConciniKacAlgebra.exists_algEquiv_tensorProduct`: the algebra at a root of unity
  `ζ` is the De Concini–Kac form with `ζ` in the place of the variable.
-/

noncomputable section

open QuantumGroup.Uq

open scoped TensorProduct

namespace QuantumGroup.DeConciniKacAlgebra

variable {I k : Type*} [Field k] [Fintype I] {C : CartanDatum I} {ζ : kˣ}

/-- At a root of unity `ζ` of odd order, prime to the scalars `d_i`, the De Concini–Kac algebra is
the tensor product of the De Concini–Kac form with `k` over the Laurent polynomials, in which the
variable acts on `k` as `ζ`.  The order is not three at a double bond with a further neighbour. -/
theorem exists_algEquiv_tensorProduct (hC : C.IsFiniteType) {l : ℕ} (hl : 1 < l) (hodd : Odd l)
    (hd : ∀ i, l.Coprime (C.d i)) (hζ : IsPrimitiveRoot (ζ : k) l)
    (h3 : l = 3 → ∀ i j, C.cartan i j = -2 →
      ∀ m, m ≠ i → m ≠ j → C.cartan i m = 0 ∧ C.cartan j m = 0)
    [Algebra (laurentSubalgebra k k) k] [IsScalarTower k (laurentSubalgebra k k) k]
    (hev : ∀ v : laurentSubalgebra k k,
      (v : RatFunc k) = RatFunc.X → algebraMap (laurentSubalgebra k k) k v = ζ) :
    ∃ e : DeConciniKacAlgebra C k ζ ≃ₐ[k]
        k ⊗[laurentSubalgebra k k] DeConciniKacFormAlgebra k (RootDatum.rootLattice C),
      ∀ i x,
        (DeConciniKacFormAlgebra.toGeneric k (RootDatum.rootLattice C) x = Uq.E _ _ _ i →
          e (E C k ζ i) = 1 ⊗ₜ x) ∧
        (DeConciniKacFormAlgebra.toGeneric k (RootDatum.rootLattice C) x = Uq.F _ _ _ i →
          e (F C k ζ i) = 1 ⊗ₜ x) ∧
        (DeConciniKacFormAlgebra.toGeneric k (RootDatum.rootLattice C) x =
          Uq.K _ _ _ (Finsupp.single i 1) → e (K C k ζ i) = 1 ⊗ₜ x) := by
  classical
  obtain ⟨e, he⟩ := deConciniKacSpecialization.exists_algEquiv_laurent_tensorProduct k C ζ hev
  let g := isGoodValue_of_isPrimitiveRoot hC hl hodd hd hζ
  refine ⟨(AlgEquiv.ofBijective (specHom g) <|
    FurtherTheorems.PointedHopf.specHom_bijective_of_isPrimitiveRoot hC hl hodd hd hζ h3).trans e,
    fun i x => ⟨fun hx => ?_, fun hx => ?_, fun hx => ?_⟩⟩
  · refine (congrArg e (specHom_E g i)).trans ((he _).trans ?_)
    exact congrArg _ (Subtype.ext hx.symm)
  · refine (congrArg e (specHom_F g i)).trans ((he _).trans ?_)
    exact congrArg _ (Subtype.ext hx.symm)
  · refine (congrArg e (specHom_K g _)).trans ((he _).trans ?_)
    exact congrArg _ (Subtype.ext hx.symm)

end QuantumGroup.DeConciniKacAlgebra

end
