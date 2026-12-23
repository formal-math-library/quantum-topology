/-
Special symmetric Frobenius algebras by their pairing, and those of vector spaces.
-/
import Canon.Lemmas.Frobenius.Handle
import Canon.Lemmas.TensorCat.FRS.FGFrobenius
import Canon.Lemmas.TensorCat.FRS.PairingCurry
import Canon.Lemmas.TensorCat.VecRibbon
import Canon.TensorCat.FRS.SpecialFrobenius

/-!
# Special symmetric Frobenius algebras

* `TensorCat.isSpecialSymmetricFrobenius_iff_pairing`: symmetry in terms of the pairing.
* `TensorCat.isSpecialSymmetricFrobenius_of_iff`: those of finite-dimensional vector spaces.
-/

universe w v u

open CategoryTheory MonoidalCategory MonObj ComonObj TensorProduct

namespace TensorCat

/-- **Symmetry by the pairing.** In a ribbon category with twist `θ` a Frobenius algebra is special
symmetric exactly when `ε ∘ η` and `μ ∘ Δ` are non-zero scalars and its pairing `ε ∘ μ` does not
change under the braiding followed by the twist of the first factor. -/
theorem isSpecialSymmetricFrobenius_iff_pairing {C : Type u} [Category.{v} C] [MonoidalCategory C]
    [RightRigidCategory C] (k : Type w) [Field k] [Preadditive C] [Linear k C] [BraidedCategory C]
    {θ : 𝟭 C ≅ 𝟭 C} (hθ : IsRibbon θ) (A : C) [FrobeniusObj A] :
    IsSpecialSymmetricFrobenius k θ A ↔ (∃ b : k, b ≠ 0 ∧ η[A] ≫ ε[A] = b • 𝟙 (𝟙_ C)) ∧
      (∃ b : k, b ≠ 0 ∧ Δ[A] ≫ μ[A] = b • 𝟙 A) ∧
      (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
  have h : IsSymmetricAlgebra A θ ε[A] ↔
      (β_ A A).hom ≫ θ.hom.app A ▷ A ≫ μ[A] ≫ ε[A] = μ[A] ≫ ε[A] := by
    rw [eq_comm, ← (pairingCurry_injective A).eq_iff, pairingCurry_braiding]
    rfl
  exact ⟨fun hA => ⟨hA.one_counit, hA.comul_mul, h.1 hA.symmetric⟩,
    fun ⟨h₁, h₂, h₃⟩ => ⟨h₁, h₂, h.2 h₃, hθ⟩⟩

attribute [local instance] FGModuleCat.frobeniusObj in
/-- **Special symmetric Frobenius algebras of vector spaces.** A finite-dimensional Frobenius
algebra is special symmetric exactly when `ε 1` and `μ (Δ 1)` are non-zero scalars and
`ε (a b) = ε (b a)`. -/
theorem isSpecialSymmetricFrobenius_of_iff (k : Type u) [Field k] (A : Type u) [Ring A]
    [Algebra k A] [Module.Finite k A] [Coalgebra k A] [FrobeniusAlgebra k A] :
    IsSpecialSymmetricFrobenius k (Iso.refl (𝟭 (FGModuleCat.{u} k))) (FGModuleCat.of k A) ↔
      Coalgebra.counit (R := k) (1 : A) ≠ 0 ∧
        (∃ b : k, b ≠ 0 ∧ LinearMap.mul' k A (Coalgebra.comul 1) = algebraMap k A b) ∧
        ∀ a b : A, Coalgebra.counit (R := k) (a * b) = Coalgebra.counit (b * a) := by
  rw [isSpecialSymmetricFrobenius_iff_pairing k isRibbon_refl_of_symmetric]
  simp only [Iso.refl_hom, NatTrans.id_app, id_whiskerRight]
  refine and_congr ⟨fun ⟨b, hb, h⟩ => ?_, fun h => ⟨_, h, ?_⟩⟩ (and_congr (exists_congr fun b =>
    and_congr_right fun _ => ⟨fun h => ?_, fun h => ?_⟩) ⟨fun h a b => ?_, fun h => ?_⟩)
  · have h1 : Coalgebra.counit (R := k) (algebraMap k A 1) = b * 1 :=
      congrArg (fun f => f.hom.hom (1 : k)) h
    rw [map_one, _root_.mul_one] at h1
    exact h1 ▸ hb
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext_ring ?_))
    change Coalgebra.counit (R := k) (algebraMap k A 1) = Coalgebra.counit (R := k) (1 : A) * 1
    rw [map_one, _root_.mul_one]
  · exact (congrArg (fun f => f.hom.hom (1 : A)) h).trans (Algebra.algebraMap_eq_smul_one b).symm
  · refine ObjectProperty.hom_ext _ (ModuleCat.hom_ext (LinearMap.ext fun a => ?_))
    change LinearMap.mul' k A (Coalgebra.comul a) = b • a
    rw [FrobeniusAlgebra.mul'_comul_eq_mul_left, h, Algebra.smul_def, Algebra.commutes]
  · exact congrArg (fun f => f.hom.hom (b ⊗ₜ[k] a)) h
  · exact ObjectProperty.hom_ext _ (ModuleCat.hom_ext (TensorProduct.ext' fun a b => h b a))

end TensorCat
