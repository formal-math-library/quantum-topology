/-
Algebras with a matrix fibre over the fields above the point of the fibre.
-/
import Canon.Lemmas.FurtherTheory.QuiverAzumaya.Charts
import Canon.Lemmas.StatementNotions.AzumayaFibre.Localization
import Canon.Lemmas.Unicity.Generic

/-!
# Fields above the point of a matrix fibre

Let `A` be a finite algebra over a commutative ring `B ⊆ A` whose fibre at a point `χ` is the
algebra of `n × n` matrices.  Over a field `L` above `B` whose kernel is contained in the one of
`χ`, it is central simple of dimension `n ^ 2`.

* `StatementNotions.isSimpleRing_tensorProduct_of_fibre`: the base change to such a field.
-/

open FurtherTheory.QuiverAzumaya Module TensorProduct

namespace StatementNotions

/-- **The base change of an algebra with a matrix fibre** to a field above a larger subvariety is
central simple. -/
theorem isSimpleRing_tensorProduct_of_fibre {k B A L : Type*} [Field k] [CommRing B] [Algebra k B]
    [Ring A] [Algebra k A] [Algebra B A] [IsScalarTower k B A] [Module.Finite B A]
    (hBA : Function.Injective (algebraMap B A)) {n : ℕ} (hn : n ≠ 0)
    {θ : A →ₐ[k] Matrix (Fin n) (Fin n) k} (hθ : Function.Surjective θ) {χ : B →ₐ[k] k}
    (hχ : ∀ b, θ (algebraMap B A b) = algebraMap k _ (χ b))
    (hker : ∀ a, θ a = 0 → a ∈ Ideal.map (algebraMap B A) (RingHom.ker χ)) [Field L] [Algebra B L]
    (hL : RingHom.ker (algebraMap B L) ≤ RingHom.ker χ) :
    IsSimpleRing (L ⊗[B] A) ∧ Algebra.IsCentral L (L ⊗[B] A) ∧ finrank L (L ⊗[B] A) = n ^ 2 := by
  have : NeZero n := ⟨hn⟩
  let m := RingHom.ker (χ : B →+* k)
  have : m.IsMaximal := RingHom.ker_isMaximal_of_surjective _ fun a => ⟨algebraMap k B a, by simp⟩
  have hm := isAzumaya_localization_of_fibre hBA hn θ hθ χ hχ hker m le_rfl
  obtain ⟨e⟩ := (m.nonempty_algEquiv_matrix_quotient_iff_residueField A n).1
    (nonempty_algEquiv_matrix_of_fibre θ hθ χ hχ hker)
  -- the field lies over the local ring of the point
  let _ : Algebra (Localization.AtPrime m) L := (IsLocalization.lift (M := m.primeCompl)
    (g := algebraMap B L) fun s => isUnit_iff_ne_zero.2 fun h => s.2 (hL h)).toAlgebra
  have : IsScalarTower B (Localization.AtPrime m) L :=
    .of_algebraMap_eq fun b => (IsLocalization.lift_eq _ b).symm
  let f : L ⊗[Localization.AtPrime m] (Localization.AtPrime m ⊗[B] A) ≃ₐ[L] L ⊗[B] A :=
    .symm <| .ofLinearEquiv (AlgebraTensorModule.cancelBaseChange B (Localization.AtPrime m)
      L L A).symm (by simp [Algebra.TensorProduct.one_def]) <|
        LinearMap.map_mul_of_map_mul_tmul fun _ _ _ _ => by simp
  -- the algebra is free there
  have : Free (Localization.AtPrime m) (Localization.AtPrime m ⊗[B] A) :=
    free_of_flat_of_isLocalRing
  have hr : finrank (Localization.AtPrime m) (Localization.AtPrime m ⊗[B] A) = n ^ 2 := by
    rw [← finrank_baseChange (R := m.ResidueField),
      ((IsAzumaya.residueFieldTensorAtPrimeEquiv m A).trans e).toLinearEquiv.finrank_eq,
      finrank_matrix, Fintype.card_fin, finrank_self, mul_one, sq]
  let b := finBasisOfFinrankEq (Localization.AtPrime m) (Localization.AtPrime m ⊗[B] A) hr
  have := isAzumaya_tensor_of_isUnit b L (((isAzumaya_iff_isUnit_det b).1 hm).map _)
  have := IsAzumaya.of_AlgEquiv L
    (L ⊗[Localization.AtPrime m] (Localization.AtPrime m ⊗[B] A)) (L ⊗[B] A) f
  exact ⟨Unicity.isSimpleRing_of_isAzumaya_field L _, inferInstance,
    f.toLinearEquiv.finrank_eq.symm.trans (finrank_baseChange.trans hr)⟩

end StatementNotions
