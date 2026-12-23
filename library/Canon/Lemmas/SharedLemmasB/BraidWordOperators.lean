import Canon.Lemmas.Braid.ExponentSum
import Canon.Lemmas.YangBaxter.PureTensor
import Canon.RepresentationTheory.QuantumGroup.AkutsuDeguchiOhtsuki
import Canon.RepresentationTheory.QuantumGroup.TuraevInvariant.Position
import Canon.YangBaxter.Invariant

/-!
# Operators of braids and of braid words

An enhanced Yang–Baxter operator gives operators of braids
(`YangBaxter.EnhancedYangBaxterOperator.braidRep`) and of braid words
(`QuantumGroup.braidWordHom`), and numbers of braids
(`YangBaxter.EnhancedYangBaxterOperator.invariant`) and of braid words
(`EnhancedYangBaxterOperator.turaevInvariant`). They agree.

## Main results

* `SharedLemmasB.isYangBaxterOperator_iff`: the two bracketings of the Yang–Baxter equation.
* `SharedLemmasB.braidRep_mk`: the operators of a braid and of its words.
* `SharedLemmasB.turaevInvariant_eq_invariant`: the numbers of a braid and of its words.
-/

namespace SharedLemmasB

open TensorProduct

section Equation

variable {K V : Type*} [CommRing K] [AddCommGroup V] [Module K V]

/-- An automorphism of the tensor square is a Yang–Baxter operator exactly if it satisfies the
Yang–Baxter equation with the first two factors bracketed. -/
theorem isYangBaxterOperator_iff (R : V ⊗[K] V ≃ₗ[K] V ⊗[K] V) :
    IsYangBaxterOperator R ↔
      R.toLinearMap.rTensor V ∘ₗ YangBaxter.lTensorAssoc K V R.toLinearMap ∘ₗ
          R.toLinearMap.rTensor V =
        YangBaxter.lTensorAssoc K V R.toLinearMap ∘ₗ R.toLinearMap.rTensor V ∘ₗ
          YangBaxter.lTensorAssoc K V R.toLinearMap := by
  have h : R.toLinearMap.lTensor V = (TensorProduct.assoc K V V V).conj
      (YangBaxter.lTensorAssoc K V R.toLinearMap) := by
    ext
    simp [YangBaxter.lTensorAssoc, LinearEquiv.conj_apply]
  simp only [IsYangBaxterOperator, h, Module.End.mul_eq_comp, ← LinearEquiv.conj_comp,
    LinearMap.comp_assoc]
  exact (TensorProduct.assoc K V V V).conj.injective.eq_iff

end Equation

variable {V : Type*} [AddCommGroup V] [Module ℂ V] [FiniteDimensional ℂ V]

/-- The first datum of an enhanced Yang–Baxter operator is a Yang–Baxter operator. -/
theorem isYangBaxterOperator_R (E : YangBaxter.EnhancedYangBaxterOperator V) :
    IsYangBaxterOperator E.R :=
  (isYangBaxterOperator_iff E.R).2 E.yang_baxter

/-- The operator of the braid of a word is the operator of the word. -/
theorem braidRep_mk (E : YangBaxter.EnhancedYangBaxterOperator V) (n : ℕ)
    (w : FreeGroup (Fin (n - 1))) :
    (E.braidRep n (Braid.BraidGroup.mk n w) : Module.End ℂ (⨂[ℂ]^n V)) =
      (QuantumGroup.braidWordHom E.R n w).toLinearMap := by
  have h : (LinearMap.GeneralLinearGroup.generalLinearEquiv ℂ (⨂[ℂ]^n V)).toMonoidHom.comp
      ((E.braidRep n).comp (Braid.BraidGroup.mk n)) = QuantumGroup.braidWordHom E.R n := by
    refine FreeGroup.ext_hom _ _ fun i => LinearEquiv.toLinearMap_injective
      (PiTensorProduct.ext (MultilinearMap.ext fun v => ?_))
    have h1 : E.braidRep n (Braid.BraidGroup.σ i) = Units.map
        (YangBaxter.adjacentSite ℂ V n i).toMonoidHom
        (LinearMap.GeneralLinearGroup.ofLinearEquiv E.R) := Braid.BraidGroup.lift_σ _ _ _ i
    have h2 : QuantumGroup.braidWordHom E.R n (FreeGroup.of i) =
        QuantumGroup.braidGeneratorAction E.R n i := FreeGroup.lift_apply_of
    rw [MonoidHom.comp_apply, MonoidHom.comp_apply, Braid.BraidGroup.mk_of, h1, h2]
    refine Eq.trans (YangBaxter.adjacentSite_tprod n i E.R.toLinearMap v) ?_
    refine Eq.trans ?_ (TuraevBraid.braidGeneratorAction_tprod E.R n i v).symm
    exact DFunLike.congr_fun (YangBaxter.eq_insertTwo _ v _
      (TuraevBraid.insertPair_tmul n i v)).symm _
  exact congrArg LinearEquiv.toLinearMap (DFunLike.congr_fun h w)

/-- The number of the braid of a word is the number of the word. -/
theorem turaevInvariant_eq_invariant (S : EnhancedYangBaxterOperator ℂ V)
    (E : YangBaxter.EnhancedYangBaxterOperator V) (hR : E.R = S.R) (hμ : E.μ = S.μ)
    (ha : E.a = S.a) (hb : E.b = S.b) (n : ℕ) (w : List (Fin (n - 1) × Bool)) :
    S.turaevInvariant n w = E.invariant (Braid.BraidGroup.mk n (FreeGroup.mk w)) := by
  have h : Multiplicative.toAdd (Braid.BraidGroup.exponentSum n
      (Braid.BraidGroup.mk n (FreeGroup.mk w))) = GeometricBraid.wordWrithe w := by
    rw [Braid.BraidGroup.toAdd_exponentSum_mk]
    induction w with
    | nil => rfl
    | cons l w ih =>
      obtain ⟨i, _ | _⟩ := l <;>
        simp_all [GeometricBraid.wordWrithe] <;> omega
  rw [EnhancedYangBaxterOperator.turaevInvariant, YangBaxter.EnhancedYangBaxterOperator.invariant,
    braidRep_mk, h, hR, hμ, ha, hb]
  simp

end SharedLemmasB
