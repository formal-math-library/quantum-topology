import Canon.Lemmas.StatementNotions.WebsterWilliamson.Coefficients.ScalarExtension

/-!
# The Casimir element of an algebra with a Frobenius form

An algebra that is finite and free as a module, with a Frobenius form, has a Casimir element: the
sum of the tensors of the elements of a basis with those of the dual basis. It makes the linear maps
from the algebra to a module over the algebra into elements of the module.

## Main results

* `StatementNotions.WebsterWilliamson.exists_casimir`: the coefficients of a Casimir element.
* `StatementNotions.WebsterWilliamson.casimirNat`: the natural maps to a module from its extension.
-/

open CategoryTheory ModuleCat StatementNotions.WebsterWilliamson

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable (A O : Type) [CommRing A] [CommRing O] [Algebra A O]

/-- The sum of the tensors of `β i` and `b i` commutes with the elements of the algebra, and the sum
of their products is not zero. -/
theorem exists_casimir [HasFrobeniusForm A O] [Module.Free A O] [Module.Finite A O] [CharZero A]
    [Nontrivial O] :
    let b := Module.Free.chooseBasis A O
    ∃ (β : Module.Free.ChooseBasisIndex A O → O), ∑ i, β i * b i ≠ 0 ∧
      ∀ (M : Type) [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower A O M]
        (φ : O →ₗ[A] M) (c : O), ∑ i, β i • φ (b i * c) = c • ∑ i, β i • φ (b i) := by
  intro b
  obtain ⟨t, ht⟩ := HasFrobeniusForm.exists_bijective (A := A) (O := O)
  choose β hβ using fun i ↦ ht.2 (b.coord i)
  have hβ (i) (y : O) : t (β i * y) = b.coord i y := congr($(hβ i) y)
  have h₁ (z : O) : ∑ i, t (z * b i) • β i = z := by
    refine ht.1 (LinearMap.ext fun y ↦ ?_)
    change t ((∑ i, t (z * b i) • β i) * y) = t (z * y)
    conv_rhs => rw [← b.sum_repr y]
    simp only [Finset.sum_mul, Finset.mul_sum, map_sum, smul_mul_assoc, mul_smul_comm, map_smul, hβ]
    exact Finset.sum_congr rfl fun i _ ↦ by simp [mul_comm]
  refine ⟨β, fun h ↦ ?_, fun M _ _ _ _ φ c ↦ ?_⟩
  · have : (Fintype.card (Module.Free.ChooseBasisIndex A O) : A) = 0 := by
      rw [← map_zero t, ← h, map_sum]
      simp [hβ]
    rw [Nat.cast_eq_zero, Fintype.card_eq_zero_iff] at this
    exact this.elim b.index_nonempty.some
  · have h₂ (i) : φ (b i * c) = ∑ j, t (β j * (b i * c)) • φ (b j) := by
      conv_lhs => rw [← b.sum_repr (b i * c), map_sum]
      simp only [map_smul, hβ, b.coord_apply]
    simp only [h₂, Finset.smul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    have h₃ := congr($(h₁ (c * β j)) • φ (b j))
    rw [Finset.sum_smul] at h₃
    rw [← mul_smul, ← h₃]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_comm, smul_assoc, show c * β j * b i = β j * (b i * c) by ring]

variable {A O}

/-- A linear form on an algebra gives maps from modules to the linear maps from the algebra. -/
def coextendNat (t : O →ₗ[A] A) : 𝟭 (ModuleCat.{0} A) ⟶
    coextendScalars.{0, 0, 0} (algebraMap A O) ⋙ restrictScalars.{0} (algebraMap A O) where
  app M := coextendMap t M
  naturality M N f := by
    ext m
    exact LinearMap.ext fun (s : O) ↦ (f.hom.map_smul (t s) m).symm

variable (A) in
/-- The sums of the values at `b i`, multiplied with `β i`. -/
def casimirNat {ι : Type} [Fintype ι] (β b : ι → O)
    (h : ∀ (M : Type) [AddCommGroup M] [Module A M] [Module O M] [IsScalarTower A O M]
      (φ : O →ₗ[A] M) (c : O), ∑ i, β i • φ (b i * c) = c • ∑ i, β i • φ (b i)) :
    restrictScalars.{0} (algebraMap A O) ⋙ coextendScalars.{0, 0, 0} (algebraMap A O) ⟶
      𝟭 (ModuleCat.{0} O) where
  app M := ModuleCat.ofHom
    (X := (coextendScalars (algebraMap A O)).obj ((restrictScalars (algebraMap A O)).obj M))
    { toFun φ := ∑ i, β i • (CoextendScalars.equiv _ _ φ (b i) : M)
      map_add' φ ψ := (Finset.sum_congr rfl fun i _ ↦ smul_add (β i) _ _).trans
        Finset.sum_add_distrib
      map_smul' c φ := by
        let i := Module.compHom M (algebraMap A O)
        have h' : @IsScalarTower A O M _ _ i.toSMul := @IsScalarTower.mk _ _ _ _ _ i.toSMul
          fun a x m ↦ by
            rw [Algebra.smul_def, mul_smul]
            rfl
        exact @h M _ i _ h'
          ((CoextendScalars.equiv _ _ φ) ∘ₗ (scalarModuleEquiv A O).symm.toLinearMap) c }
  naturality M N f := by
    ext φ
    exact (Finset.sum_congr rfl fun i _ ↦ (f.hom.map_smul (β i) _).symm).trans
      (map_sum f.hom _ _).symm

end StatementNotions.WebsterWilliamson
