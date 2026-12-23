import Canon.Lemmas.MainEquivalence.CentralCharacters.Proofs.KilledPoints
import Canon.Lemmas.MainEquivalence.Doubled.Proofs.KernelValues
import Canon.Lemmas.MainEquivalence.FieldPoints.Proofs.PointSheafImages

/-!
# Characters of the centre of a product

The central points of a product of two groups are pairs of central points of the groups.

## Main results

* `SatakeTheory.MainEquivalence.exists_centrePoints_product`: central points of a product.
* `SatakeTheory.MainEquivalence.LanglandsDatum.exists_comp_ne_zero`: a character that lives at a local
  system does so at the sheaf of its point.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry SSet DerivedGeometry ClassicalLanglands LanglandsStatement
  LanglandsSpectral MonoidalCategory HopfAlgebra TensorProduct CategoryTheory.Triangulated
open _root_.MainEquivalence (IsProduct)
open scoped MonObj

namespace SatakeTheory.MainEquivalence

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

section Centre

variable {k H₁ H₂ Λ₁ Λ₂ : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H₁]
  [HopfAlgebra k H₁] [CommRing H₂] [HopfAlgebra k H₂] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₁ : Pinning k H₁ Λ₁} {P₂ : Pinning k H₂ Λ₂} {Q : Pinning k (H₁ ⊗[k] H₂) (Λ₁ × Λ₂)}
  (hQ : IsProduct P₁ P₂ Q (AddMonoidHom.inl _ _) (AddMonoidHom.inr _ _))

include hQ

/-- **The central points of a product** are pairs of central points, and its characters are products
of characters. -/
theorem exists_centrePoints_product [Algebra.FiniteType k H₁] [Algebra.FiniteType k H₂]
    (z : CentrePoints Q) :
    ∃ (z₁ : CentrePoints P₁) (z₂ : CentrePoints P₂),
      z₁ ≫ centreMap P₁ = z ≫ centreMap Q ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂) ∧
      z₂ ≫ centreMap P₂ = z ≫ centreMap Q ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂) ∧
      ∀ x, centreCharacter Q x z = centreCharacter P₁ x.1 z₁ * centreCharacter P₂ x.2 z₂ := by
  let g₁ : Λ₁ ⧸ AddSubgroup.closure P₁.simpleRoots →+
      (Λ₁ × Λ₂) ⧸ AddSubgroup.closure Q.simpleRoots :=
    QuotientAddGroup.map _ _ (AddMonoidHom.inl _ _) ((AddSubgroup.closure_le _).2 fun α hα =>
      AddSubgroup.subset_closure (hQ.simpleRoots_eq.ge (.inl ⟨α, hα, rfl⟩)))
  let g₂ : Λ₂ ⧸ AddSubgroup.closure P₂.simpleRoots →+
      (Λ₁ × Λ₂) ⧸ AddSubgroup.closure Q.simpleRoots :=
    QuotientAddGroup.map _ _ (AddMonoidHom.inr _ _) ((AddSubgroup.closure_le _).2 fun α hα =>
      AddSubgroup.subset_closure (hQ.simpleRoots_eq.ge (.inr ⟨α, hα, rfl⟩)))
  refine ⟨z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g₁),
    z ≫ isogenyHom (AddMonoidAlgebra.mapDomainBialgHom k g₂), ?_, ?_, fun x => ?_⟩
  · rw [Category.assoc]
    refine congrArg (z ≫ ·) ?_
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    refine congrArg _ (AlgHom.ext fun a => ?_)
    change AddMonoidAlgebra.mapDomainBialgHom k g₁ (AddMonoidAlgebra.mapDomainBialgHom k _
      (P₁.torus a)) = AddMonoidAlgebra.mapDomainBialgHom k _ (Q.torus (a ⊗ₜ 1))
    rw [hQ.torus_tmul, map_one, map_one, mul_one]
    simp only [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    rfl
  · rw [Category.assoc]
    refine congrArg (z ≫ ·) ?_
    rw [← algHomEquivSpec_comp, ← algHomEquivSpec_comp]
    refine congrArg _ (AlgHom.ext fun a => ?_)
    change AddMonoidAlgebra.mapDomainBialgHom k g₂ (AddMonoidAlgebra.mapDomainBialgHom k _
      (P₂.torus a)) = AddMonoidAlgebra.mapDomainBialgHom k _ (Q.torus (1 ⊗ₜ a))
    rw [hQ.torus_tmul, map_one, map_one, one_mul]
    simp only [AddMonoidAlgebra.mapDomainBialgHom_mapDomainBialgHom]
    rfl
  · rw [pointCharacter_comp, pointCharacter_comp, ← MonoidHom.mul_apply, ← pointCharacter_add]
    refine congrArg (pointCharacter · z) ((QuotientAddGroup.mk_add _ _ _).symm.trans ?_).symm
    simp

end Centre

section Values

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] {H Λ Hd : Type u}
  [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [CommRing Hd] [HopfAlgebra k Hd] {P : Pinning k H Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} (D : LanglandsDatum X P Pd)

/-- **An idempotent that does not kill the values at a local system** does not kill those at the
sheaf of its point. -/
theorem LanglandsDatum.exists_comp_ne_zero [Algebra.FiniteType k Hd]
    [ConnectedSpace (PrimeSpectrum Hd)] (hGd : IsReductive k Hd) {p : D.vacuum ⟶ D.vacuum}
    (hp : p ≫ p = p)
    {f : Over.mk (nerveMap (localSystemAlgebras X Hd) ≫ animatedAlgebras.ofAlgebraFunctor k) ⟶
      D.LS.obj} {A : LocalSystemPoint X ((Spec (.of Hd)).asOver (Spec (.of k)))}
    (h : ¬ D.IsKilledAt f p A) {N : D.Sheaves}
    (hN : IsPointSheaf D.LS (localSystemPoint f A).pt N) :
    ∃ (i : ℤ) (a : D.Value N i), p ≫ a ≠ 0 := by
  by_contra! hc
  have : Algebra.Smooth k Hd := hGd.1
  obtain ⟨G, adj, ⟨i⟩⟩ := hN
  have := D.isLocalizing_killed hGd hp
  exact h (pointImages_le_of_structureSheaf
    (isPerfectArtinStack_localSystems (X := X) hGd D.isClassifyingStack) adj
    (P := (killedBy p).inverseImage D.e) (((killedBy p).inverseImage D.e).prop_of_iso i hc))

end Values

end SatakeTheory.MainEquivalence

end
