import Canon.Lemmas.MainEquivalence.Comparison.Proofs.EquivariantFactors
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorCentre
import Canon.Lemmas.MainEquivalence.Torus.DualPinning
import Canon.Lemmas.MainEquivalence.Torus.Proofs.TrivialCentre

/-!
# Exterior products with the vacuum object of a torus

Let a group be the product of a group `G` and a torus.  The exterior product with the vacuum object
of the torus takes the values of the left adjoint for `G` to those for the product.  Central points
of finite order act trivially on the vacuum object of the torus, so they act on the vacuum object of
the product through `G`.

## Main results

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.app_vacuum_eq_id`: the second factor.
* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.exists_exteriorIso`: tori.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry LanglandsStatement LanglandsTheory HopfAlgebra
  SatakeTheory.CoarseFunctor MonoidalCategory TensorProduct
open FDComod (includeLeftBialgHom includeRightBialgHom)
open _root_.MainEquivalence (isDual_of_injective)
open scoped MonObj

namespace SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]

section Vacuum

variable {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
  [HopfAlgebra k Hd] {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {H₁ Hd₁ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁]
  [CommRing Hd₁] [HopfAlgebra k Hd₁] {Λ₁ : Type u} [AddCommGroup Λ₁] [Module.Free ℤ Λ₁]
  [Module.Finite ℤ Λ₁] {P₁ : Pinning k H₁ Λ₁} {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)}
  {H₂ Hd₂ : Type u} [CommRing H₂] [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [CommRing Hd₂]
  [HopfAlgebra k Hd₂] {Λ₂ : Type u} [AddCommGroup Λ₂] [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂]
  {P₂ : Pinning k H₂ Λ₂} {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}

/-- What acts trivially on the vacuum object of the first factor acts trivially on that of the
product. -/
theorem app_vacuum_eq_id (E : FactorFunctors π₁ π₂ D D₁ D₂) {t : CatCenter D.Crystals}
    {t₁ : CatCenter D₁.Crystals} (h : ∀ M, E.κ₁.map (t.app M) = t₁.app (E.κ₁.obj M))
    (h₁ : t₁.app D₁.vacuum = 𝟙 _) : t.app D.vacuum = 𝟙 _ := by
  obtain ⟨φ⟩ := E.nonempty_comp_iso
  let i : E.l.obj D₁.vacuum ≅ D.vacuum :=
    φ.app D₁.unit ≪≫ eqToIso (congrArg D.e.obj (hoPull_obj_unitObject _))
  rw [← cancel_epi i.hom, CatCenter.naturality, ← E.map_app h, h₁, E.l.map_id, Category.id_comp,
    Category.comp_id]

end Vacuum

variable {H Hd Λ Z : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H]
  [CommRing Hd] [HopfAlgebra k Hd] [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  [AddCommGroup Z] [Module.Free ℤ Z] [Module.Finite ℤ Z]
  [Algebra.FiniteType k (AddMonoidAlgebra k Z)]
  [Algebra.FiniteType k (H ⊗[k] AddMonoidAlgebra k Z)]
  {P : Pinning k H Λ} {Pd : Pinning k Hd (Module.Dual ℤ Λ)}
  {T : Pinning k (AddMonoidAlgebra k Z) Z}
  {Td : Pinning k (AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ Z)}
  {Q : Pinning k (H ⊗[k] AddMonoidAlgebra k Z) (Λ × Z)}
  {Qd : Pinning k (Hd ⊗[k] AddMonoidAlgebra k (Module.Dual ℤ Z)) (Module.Dual ℤ (Λ × Z))}
  {D : LanglandsDatum X Q Qd} {D₁ : LanglandsDatum X P Pd} {D₂ : LanglandsDatum X T Td}
  {E : FactorFunctors (includeLeftBialgHom k Hd _) (includeRightBialgHom k Hd _) D D₁ D₂}
  {E' : FactorFunctors (includeRightBialgHom k Hd _) (includeLeftBialgHom k Hd _) D D₂ D₁}

/-- **Exterior products with the vacuum object of a torus**, on which central points of finite order
act through the first factor. -/
theorem exists_exteriorIso (hE : E.IsEquivariant (includeLeftBialgHom k H _)
      (includeRightBialgHom k H _))
    (hE' : E'.IsEquivariant (includeRightBialgHom k H _) (includeLeftBialgHom k H _))
    (h₁ : E'.κ₂ = E.κ₁) (h₂ : E'.κ₁ = E.κ₂) (hT : Function.Injective T.torus)
    (hTd : Function.Injective Td.torus) :
    ∃ i : hoPull (localSystemsMap X E.q₁) ⋙ D.e ≅ D₁.e ⋙ E.l,
      ∀ {F : Over (Spec (CommRingCat.of k))} [GrpObj F]
        [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)]
        {j : F ⟶ hopfGroup k (H ⊗[k] AddMonoidAlgebra k Z)} [IsMonHom j]
        (hj : SchemeTorsor.IsCentralPoint j) (hZ : SchemeTorsor.IsCentralPoint (centreMap P))
        {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F} {z₁ : CentrePoints P},
        z₁ ≫ centreMap P = z ≫ j ≫ isogenyHom (includeLeftBialgHom k H _) →
          (D.pointAction hj z).app _ ≫ i.hom.app D₁.unit =
            i.hom.app D₁.unit ≫ E.l.map ((D₁.centreAction hZ z₁).app D₁.vacuum) := by
  obtain ⟨φ⟩ := E.nonempty_comp_iso
  refine ⟨φ.symm, fun {F} _ _ {j} _ hj hZ {z z₁} h => ?_⟩
  obtain ⟨_, _⟩ := StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k Z
  obtain ⟨_, _⟩ := StatementNotions.finiteType_connectedSpace_addMonoidAlgebra k (Module.Dual ℤ Z)
  have hj₁ := isCentralPoint_comp_keepLeft hj
  have hj₂ := isCentralPoint_comp_keepRight hj
  -- the component in the torus acts trivially
  have hb : (D.pointAction hj₂ z).app D.vacuum = 𝟙 _ :=
    E'.app_vacuum_eq_id (t₁ := D₂.pointAction (isCentralPoint_comp_includeRight hj₂) z)
      (fun M => by
        rw [h₂]
        exact hE.map_pointAction hj₂ (isCentralPoint_comp_includeRight hj₂) z M
          (by rw [Category.assoc, keepRight_comp_left, MonObj.comp_one, MonObj.comp_one]))
      (D₂.pointAction_app_vacuum (isReductive_addMonoidAlgebra k Z)
        (isReductive_addMonoidAlgebra k _) (isDual_of_injective hT hTd) hT _ z)
  -- the component in the first factor
  have ha (M) : E.κ₁.map ((D.pointAction hj₁ z).app M) =
      (D₁.centreAction hZ z₁).app (E.κ₁.obj M) := by
    rw [← h₁]
    refine (hE'.map_pointAction hj₁ (isCentralPoint_comp_includeLeft hj₁) z M
      (by rw [Category.assoc, keepLeft_comp_right, MonObj.comp_one, MonObj.comp_one])).trans
        (congrArg (fun t => CatCenter.app t _) (congrArg (crystalCentre D₁.L)
          (Subtype.ext (bunCentre_eq_of_comp_eq _ hZ ?_))))
    rw [Category.assoc, keepLeft_comp_left, h]
  have hz : D.pointAction hj z = D.pointAction hj₁ z * D.pointAction hj₂ z :=
    (congrArg (crystalCentre D.L) (Subtype.ext (bunCentre_eq_mul hj hj₁ hj₂ (z₁ := z) (z₂ := z) (by
      rw [← Category.assoc, ← Category.assoc, comp_keepLeft_mul_comp_keepRight])))).trans
        (map_mul _ _ _)
  have hb' : (D.pointAction hj₂ z).app
      (D.e.obj ((hoPull (localSystemsMap X E.q₁)).obj D₁.unit)) = 𝟙 _ := by
    rw [hoPull_obj_unitObject]
    exact hb
  rw [hz, E.map_app ha]
  exact (congrArg (· ≫ φ.inv.app D₁.unit) ((CatCenter.mul_app _ _ _).trans
    ((congrArg (_ ≫ ·) hb').trans (Category.comp_id _)))).trans
      (CatCenter.naturality (D.pointAction hj₁ z) (φ.inv.app D₁.unit)).symm

end SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors

end
