import Canon.Lemmas.MainEquivalence.Groups.ProductRoots
import Canon.Lemmas.MainEquivalence.LeviWeights.Proofs.TwistClasses

/-!
# Classes of sheaves that do not see a central subgroup

Let `C` be a group with a central homomorphism to a group `B`, and take a class of sheaves on the
local systems of `C × B`.  If it is the inverse image of a class `A` for `B` along the projection,
and also that of some class along the multiplication, then the inverse images of `A` along
projection and multiplication are the same.

## Main results

* `MainEquivalence.pullbackClass_eq_of_isInduced`: inverse images along maps of local systems depend
  on the homomorphism of groups alone.
* `MainEquivalence.pullbackClass_eq_of_mulCentral`: the theorem.
-/

universe u

open CategoryTheory AlgebraicGeometry DerivedGeometry DerivedGeometry.Prestack LanglandsStatement
  LanglandsTheory HopfAlgebra FDComod SatakeTheory.MainEquivalence TensorProduct
open SatakeTheory.Tori (areNaturallyEquivalentOver_of_induced isInducedClassifyingMap_comp)

namespace MainEquivalence

section Factors

variable {k C C' B : Type u} [Field k] [CommRing C] [HopfAlgebra k C] [CommRing C']
  [HopfAlgebra k C'] [CommRing B] [HopfAlgebra k B] {i : B →ₐc[k] C}
  (hc : ∀ (R : CommAlgCat k) (z : Points k C R) (g : Points k B R),
    Commute (pointsPrecomp i R z) g)

/-- The second factor of a product, projected to it. -/
theorem rightFactor_comp_includeRight :
    (rightFactor k C B).comp (includeRightBialgHom k C B) = .id k B :=
  BialgHom.ext fun b => (rightFactor_tmul 1 b).trans (by rw [Bialgebra.counit_one, one_smul]; rfl)

/-- The second factor of a product, multiplied with the trivial element. -/
theorem rightFactor_comp_mulCentral : (rightFactor k C B).comp (mulCentral hc) = .id k B := by
  have h (y : B ⊗[k] B) : rightFactor k C B ((i : B →ₗ[k] C).rTensor B y) =
      TensorProduct.lid k B ((Coalgebra.counit (R := k) (A := B)).rTensor B y) := by
    induction y with
    | zero => simp only [map_zero]
    | add x y hx hy => simp only [map_add, hx, hy]
    | tmul x y =>
      exact (rightFactor_tmul _ _).trans (congrArg (· • y) (CoalgHomClass.counit_comp_apply i x))
  refine BialgHom.ext fun b => ?_
  change rightFactor k C B (mulCentral hc b) = b
  rw [mulCentral_apply, h, Coalgebra.rTensor_counit_comul, TensorProduct.lid_tmul, one_smul]

/-- Products with a central subgroup, after a homomorphism to it. -/
theorem map_comp_mulCentral {i' : B →ₐc[k] C'} {e : C →ₐc[k] C'} (he : e.comp i = i')
    (hc' : ∀ (R : CommAlgCat k) (z : Points k C' R) (g : Points k B R),
      Commute (pointsPrecomp i' R z) g) :
    (Bialgebra.TensorProduct.map e (.id k B)).comp (mulCentral hc) = mulCentral hc' := by
  subst he
  refine BialgHom.ext fun t => ?_
  change Bialgebra.TensorProduct.map e (BialgHom.id k B) (mulCentral hc t) = mulCentral hc' t
  rw [mulCentral_apply, mulCentral_apply]
  induction CoalgebraStruct.comul (R := k) t with
  | zero => simp only [map_zero]
  | add x y hx hy => simp only [map_add, hx, hy]
  | tmul x y => rfl

end Factors

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

/-- Inverse images of classes along composites of maps of local systems. -/
theorem pullbackClass_localSystemsMap_comp {Z Z' Z'' : Prestack k} (x : Z ⟶ Z') (y : Z' ⟶ Z'')
    (b : SheafClasses (localSystems X Z'')) : pullbackClass (localSystemsMap X (x ≫ y)) b =
      pullbackClass (localSystemsMap X x) (pullbackClass (localSystemsMap X y) b) :=
  (congrArg (pullbackClass · b) (localSystemsMap_comp X x y)).trans
    (pullbackClass_pullbackClass _ _ b).symm

/-- **Inverse images of classes along maps of local systems** depend on the homomorphism of groups
alone. -/
theorem pullbackClass_eq_of_isInduced {H H₁ : Type u} [CommRing H] [HopfAlgebra k H] [CommRing H₁]
    [HopfAlgebra k H₁] {Z Z₁ : Prestack k} {η : classifyingPoints k H ⟶ Z.obj}
    {η₁ : classifyingPoints k H₁ ⟶ Z₁.obj} {π : H₁ →ₐc[k] H} (hη : IsClassifyingStack k H η)
    (h₁ : IsClassifyingStack k H₁ η₁) {f f' : Z ⟶ Z₁} (hf : IsInducedClassifyingMap π η η₁ f)
    (hf' : IsInducedClassifyingMap π η η₁ f') :
    pullbackClass (localSystemsMap X f) = pullbackClass (localSystemsMap X f') :=
  pullbackClass_eq_of_areNaturallyEquivalentOver (areNaturallyEquivalentOver_localSystemsMap X
    (areNaturallyEquivalentOver_of_induced hη h₁ hf hf'))

/-- **Classes that do not see a central subgroup.**  Let a class for the product of a group `B` with
a group over its centre be the inverse image of a class `A` along the projection, and also that of a
class along the multiplication.  Then the inverse images of `A` along both are the same. -/
theorem pullbackClass_eq_of_mulCentral {C B : Type u} [CommRing C] [HopfAlgebra k C] [CommRing B]
    [HopfAlgebra k B] {i : B →ₐc[k] C}
    (hc : ∀ (R : CommAlgCat k) (z : Points k C R) (g : Points k B R),
      Commute (pointsPrecomp i R z) g) {Z Z₀ Z₁ Z₂ : Prestack k}
    {η : classifyingPoints k (C ⊗[k] B) ⟶ Z.obj} {η₀ : classifyingPoints k (C ⊗[k] B) ⟶ Z₀.obj}
    {η₁ : classifyingPoints k B ⟶ Z₁.obj} {η₂ : classifyingPoints k B ⟶ Z₂.obj}
    (hη : IsClassifyingStack k _ η) (h₀ : IsClassifyingStack k _ η₀)
    (h₁ : IsClassifyingStack k B η₁) (h₂ : IsClassifyingStack k B η₂) {q₁ : Z₀ ⟶ Z₁} {q₂ : Z₀ ⟶ Z₂}
    (hq₁ : IsInducedClassifyingMap (includeRightBialgHom k C B) η₀ η₁ q₁)
    (hq₂ : IsInducedClassifyingMap (mulCentral hc) η₀ η₂ q₂) {A : SheafClasses (localSystems X Z₁)}
    {A' : SheafClasses (localSystems X Z₂)}
    (h : pullbackClass (localSystemsMap X q₁) A = pullbackClass (localSystemsMap X q₂) A')
    {f g : Z ⟶ Z₁} (hf : IsInducedClassifyingMap (mulCentral hc) η η₁ f)
    (hg : IsInducedClassifyingMap (includeRightBialgHom k C B) η η₁ g) :
    pullbackClass (localSystemsMap X f) A = pullbackClass (localSystemsMap X g) A := by
  obtain ⟨s, hs⟩ := exists_inducedMap h₁ h₀ (rightFactor k C B)
  obtain ⟨w, hw⟩ := exists_inducedMap hη h₀ (BialgHom.id k _)
  have e₁ := isInducedClassifyingMap_comp (isInducedClassifyingMap_comp hf hs) hq₁
  have e₂ := isInducedClassifyingMap_comp (isInducedClassifyingMap_comp hf hs) hq₂
  have e₃ := isInducedClassifyingMap_comp hw hq₁
  have e₄ := isInducedClassifyingMap_comp hw hq₂
  rw [BialgHom.comp_assoc, rightFactor_comp_includeRight, BialgHom.comp_id] at e₁
  rw [BialgHom.comp_assoc, rightFactor_comp_mulCentral, BialgHom.comp_id] at e₂
  rw [BialgHom.id_comp] at e₃ e₄
  rw [pullbackClass_eq_of_isInduced hη h₁ hf e₁, pullbackClass_eq_of_isInduced hη h₁ hg e₃,
    pullbackClass_localSystemsMap_comp, pullbackClass_localSystemsMap_comp w, h,
    ← pullbackClass_localSystemsMap_comp, ← pullbackClass_localSystemsMap_comp w,
    pullbackClass_eq_of_isInduced hη h₂ e₂ e₄]

end MainEquivalence
