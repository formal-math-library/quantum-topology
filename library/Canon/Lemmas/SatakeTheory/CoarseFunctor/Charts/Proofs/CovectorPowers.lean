import Canon.Lemmas.DerivedGeometry.SmoothCrystals.CharacteristicImages
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Charts.Proofs.CovectorSummand

/-!
# Covectors of a summand of a power of a crystal

Let an algebra `B` act on a crystal and a smaller algebra `A` on a summand of a power.  Then the
covectors of the summand at geometric points are covectors of the crystal.

## Main results

* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.of_power`
* `SatakeTheory.CoarseFunctor.Joint.IsCharacteristic.exists_of_sum`
-/

noncomputable section

universe u

open CategoryTheory Limits DerivedGeometry DerivedGeometry.ClassicalPrestack TensorProduct
open DerivedGeometry.Prestack (isStableCategory_qcoh)

namespace CategoryTheory.Limits.biproduct

variable {k B C : Type*} [Field k] [CommRing B] [Algebra k B] [Category* C] [Preadditive C]
  [Linear k C] [HasFiniteBiproducts C] {X : C} (β : B →ₐ[k] End X) (J : Type) [Finite J]

/-- An algebra that acts on an object acts on its powers. -/
def diagonalAction : B →ₐ[k] End (⨁ fun _ : J => X) where
  toFun b := biproduct.map fun _ => β b
  map_one' := biproduct.hom_ext _ _ fun j => by
    rw [map_one]
    simp [End.one_def]
  map_mul' a b := biproduct.hom_ext _ _ fun j => by
    rw [map_mul]
    simp [End.mul_def]
  map_zero' := biproduct.hom_ext _ _ fun j => by
    rw [map_zero]
    simp
  map_add' a b := biproduct.hom_ext _ _ fun j => by
    rw [map_add, Preadditive.add_comp, biproduct.map_π, biproduct.map_π, biproduct.map_π]
    exact Preadditive.comp_add _ _ _ _ _ _
  commutes' r := biproduct.hom_ext _ _ fun j => by
    rw [AlgHom.commutes, Algebra.algebraMap_eq_smul_one, Algebra.algebraMap_eq_smul_one,
      biproduct.map_π]
    refine (Linear.comp_smul _ _ _ _ _ _).trans (Eq.trans ?_ (Linear.smul_comp _ _ _ _ _ _).symm)
    simp [End.one_def]

end CategoryTheory.Limits.biproduct

namespace SatakeTheory.CoarseFunctor.Joint

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {X : ClassicalPrestack k} {F G : StableHomotopy (isStableCategory_qcoh X.deRham)}
  {A B : Type u} [CommRing A] [Algebra k A] [CommRing B] [Algebra k B] {α : A →ₐ[k] End F}
  {β : B →ₐ[k] End G} {x : X.obj} [IsDomain (X.p.obj x)] {χ : A →ₐ[k] X.p.obj x}
  {J : Type} [Fintype J]

/-- Covectors of a power of a crystal are covectors of the crystal. -/
theorem IsCharacteristic.of_power [IsNoetherianRing B] {χ : B →ₐ[k] X.p.obj x} {ξ : Covector x}
    (hξ : IsCharacteristic (biproduct.diagonalAction β J) χ ξ) : IsCharacteristic β χ ξ := by
  obtain ⟨w, hw, n, c, g, _, i, hc⟩ := hξ
  let T := chartCohomology w i
  have hT : ∑ j, T.map (biproduct.π (fun _ : J => G) j) ≫
      T.map (biproduct.ι (fun _ : J => G) j) = 𝟙 _ := by
    simp_rw [← T.map_comp]
    rw [← T.map_sum, biproduct.total, T.map_id]
  obtain ⟨j, hj⟩ := c.exists_isCharacteristic_of_iSup_range_eq_top
    (N := fun _ : J => T.obj G) (β := fun _ => chartAction β c i)
    (f := fun j => T.map (biproduct.ι (fun _ : J => G) j)) (eq_top_iff.2 fun x _ => by
      have h := LinearMap.congr_fun (congrArg ModuleCat.Hom.hom hT) x
      rw [ModuleCat.hom_sum, LinearMap.sum_apply] at h
      exact (congrArg (· ∈ _) h).mp
        (Submodule.sum_mem _ fun j _ => Submodule.mem_iSup_of_mem j ⟨_, rfl⟩)) (fun j b => by
      refine (T.map_comp _ _).symm.trans ((congrArg T.map ?_).trans (T.map_comp _ _))
      simp [biproduct.diagonalAction]) hc
  exact ⟨w, hw, n, c, g, ‹_›, i, hj⟩

/-- **The covectors of a summand of a power with fewer endomorphisms.** -/
theorem IsCharacteristic.exists_of_sum [Algebra A B] [IsScalarTower k A B] [Algebra.FiniteType A B]
    [IsNoetherianRing B] (ι : J → (F ⟶ G)) (π : J → (G ⟶ F))
    (hι : ∀ j a, α a ≫ ι j = ι j ≫ β (algebraMap A B a))
    (hπ : ∀ j a, β (algebraMap A B a) ≫ π j = π j ≫ α a)
    (ρ : B →ₗ[A] A) (hρ : ρ 1 = 1) (h : ∀ b, ∑ j, ι j ≫ β b ≫ π j = α (ρ b))
    (hx : IsField (X.p.obj x)) (hx' : letI := hx.toField; IsAlgClosed (X.p.obj x)) {ξ : Covector x}
    (hξ : IsCharacteristic α χ ξ) : ∃ χ' : B →ₐ[k] X.p.obj x,
      χ'.comp (IsScalarTower.toAlgHom k A B) = χ ∧ IsCharacteristic β χ' ξ := by
  have h' := hξ.exists_of_retract (β := biproduct.diagonalAction β J)
    (biproduct.lift ι) (biproduct.desc π)
    (fun a => biproduct.hom_ext _ _ fun j => by simpa [biproduct.diagonalAction] using hι j a)
    (fun a => biproduct.hom_ext' _ _ fun j => by simpa [biproduct.diagonalAction] using hπ j a) ρ hρ
    (fun b => by simpa [biproduct.diagonalAction, biproduct.lift_desc] using h b) hx hx'
  obtain ⟨χ', h₁, h₂⟩ := h'
  exact ⟨χ', h₁, h₂.of_power⟩

end SatakeTheory.CoarseFunctor.Joint

end
