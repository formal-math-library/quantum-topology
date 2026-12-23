import Canon.Lemmas.MainEquivalence.Comparison.Proofs.CentralFactors
import Canon.Lemmas.MainEquivalence.Comparison.Proofs.FactorScalars

/-!
# Central points of a product on values

The coefficient in the first factor of a product of groups commutes with the central points of the
second factor.  So central points of the product that act by scalars on the values at the components
of a local system act on its values by the product of the scalars.

## Main definitions and results

* `SatakeTheory.MainEquivalence.LanglandsDatum.FactorFunctors.IsEquivariant`: the coefficient in the
  first factor respects the second factor.
* `SatakeTheory.MainEquivalence.LanglandsDatum.pointAction_comp_eq_mul_smul`: the action of a central
  point on values is the product of its actions on the values of the factors.
-/

universe u

open CategoryTheory AlgebraicGeometry Simplicial InfinityCat DerivedGeometry MonoidalCategory
  DerivedGeometry.Prestack LanglandsStatement HopfAlgebra
open scoped TensorProduct MonObj

noncomputable section

attribute [local instance] BorelTorus.isMonHom_algHomEquivSpec

namespace SatakeTheory.MainEquivalence

namespace LanglandsDatum

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H Hd : Type u} [CommRing H] [HopfAlgebra k H] [Algebra.FiniteType k H] [CommRing Hd]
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

/-- **The coefficient in the first factor respects the second factor.**  It is linear and has a left
adjoint, it commutes with the central points of the second factor, and its compositions with
compactly corepresented coefficients have Langlands functors. -/
structure FactorFunctors.IsEquivariant (E : FactorFunctors π₁ π₂ D D₁ D₂) (p₁ : H₁ →ₐc[k] H)
    (p₂ : H₂ →ₐc[k] H) : Prop where
  linear : E.κ₂.Linear k
  isRightAdjoint : E.κ₂.IsRightAdjoint
  exists_compactFunctor (C₂ : D₂.CompactFunctor) : ∃ C : D.CompactFunctor,
    Nonempty (E.κ₂ ⋙ C₂.functor ≅ C.functor ⋙ E.R₂)
  map_pointAction {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H}
    [IsMonHom j] (hj : SchemeTorsor.IsCentralPoint j)
    (h₂ : SchemeTorsor.IsCentralPoint (j ≫ isogenyHom p₂)) (z) (M : D.Crystals) :
    z ≫ j ≫ isogenyHom p₁ = 1 → E.κ₂.map ((D.pointAction hj z).app M) =
      (D₂.pointAction h₂ z).app (E.κ₂.obj M)

namespace FactorFunctors.IsEquivariant

variable [ConnectedSpace (PrimeSpectrum H)] [ConnectedSpace (PrimeSpectrum Hd)]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {E : FactorFunctors π₁ π₂ D D₁ D₂} {p₁ : H₁ →ₐc[k] H} {p₂ : H₂ →ₐc[k] H}
  (hE : E.IsEquivariant p₁ p₂)
  (hG : IsReductive k H) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
  (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
  (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k Hd R =>
    (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))
  {y : D.LS.points _⦋0⦌} (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves}
  (hN : IsPointSheaf D.LS y N) {N₁ : D₁.Sheaves}
  (hN₁ : IsPointSheaf D₁.LS ((Hom.points (localSystemsMap X E.q₁)).app _ y) N₁) {N₂ : D₂.Sheaves}
  (hN₂ : IsPointSheaf D₂.LS ((Hom.points (localSystemsMap X E.q₂)).app _ y) N₂)
  {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k H} [IsMonHom j]
  (hj : SchemeTorsor.IsCentralPoint j) (h₂ : SchemeTorsor.IsCentralPoint (j ≫ isogenyHom p₂))
  [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)] {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F}
  (hz : z ≫ j ≫ isogenyHom p₁ = 1) {c : k}
  (hc : ∀ i (a : D₂.Value N₂ i), (D₂.pointAction h₂ z).app D₂.vacuum ≫ a = c • a)

include hE hG hGd hG₁ hGd₁ hG₂ hGd₂ hπ hy hN hN₁ hN₂ hz hc

/-- **Central points of the second factor** that act by a scalar on the values at a component of a
local system act so on its values. -/
theorem pointAction_comp_eq_smul {m : ℤ} (a : D.Value N m) :
    (D.pointAction hj z).app D.vacuum ≫ a = c • a := by
  have := hE.linear
  have := hE.isRightAdjoint
  have : E.κ₂.Additive := Functor.additive_of_preserves_binary_products E.κ₂
  refine E.app_comp_eq_smul_of_isPointSheaf hG hGd hG₁ hGd₁ hG₂ hGd₂ hE.exists_compactFunctor
    (Adjunction.ofIsRightAdjoint E.κ₂) (fun M => hE.map_pointAction hj h₂ z M hz)
    (Nat.card_pos (α := 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)).ne' ?_ hc hπ hy hN hN₁ hN₂ a
  have h := congrArg (D₂.pointAction h₂) (pow_card_eq_one' (x := z))
  rw [map_pow, map_one] at h
  exact (map_pow (((CategoryTheory.evaluation _ _).obj D₂.vacuum).mapEnd (𝟭 D₂.Crystals))
    _ _).symm.trans (congrArg _ h)

end FactorFunctors.IsEquivariant

section Product

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom]
  {H₁ H₂ : Type u} [CommRing H₁] [HopfAlgebra k H₁] [Algebra.FiniteType k H₁] [CommRing H₂]
  [HopfAlgebra k H₂] [Algebra.FiniteType k H₂] [Algebra.FiniteType k (H₁ ⊗[k] H₂)]
  {Hd Hd₁ Hd₂ : Type u} [CommRing Hd] [HopfAlgebra k Hd] [CommRing Hd₁] [HopfAlgebra k Hd₁]
  [CommRing Hd₂] [HopfAlgebra k Hd₂] {Λ Λ₁ Λ₂ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] [AddCommGroup Λ₁] [Module.Free ℤ Λ₁] [Module.Finite ℤ Λ₁] [AddCommGroup Λ₂]
  [Module.Free ℤ Λ₂] [Module.Finite ℤ Λ₂] {P : Pinning k (H₁ ⊗[k] H₂) Λ}
  {Pd : Pinning k Hd (Module.Dual ℤ Λ)} {P₁ : Pinning k H₁ Λ₁}
  {Pd₁ : Pinning k Hd₁ (Module.Dual ℤ Λ₁)} {P₂ : Pinning k H₂ Λ₂}
  {Pd₂ : Pinning k Hd₂ (Module.Dual ℤ Λ₂)}
  [ConnectedSpace (PrimeSpectrum (H₁ ⊗[k] H₂))] [ConnectedSpace (PrimeSpectrum Hd)]
  [ConnectedSpace (PrimeSpectrum H₁)] [ConnectedSpace (PrimeSpectrum Hd₁)]
  [ConnectedSpace (PrimeSpectrum H₂)] [ConnectedSpace (PrimeSpectrum Hd₂)]
  {π₁ : Hd₁ →ₐc[k] Hd} {π₂ : Hd₂ →ₐc[k] Hd} {D : LanglandsDatum X P Pd}
  {D₁ : LanglandsDatum X P₁ Pd₁} {D₂ : LanglandsDatum X P₂ Pd₂}
  {E : FactorFunctors π₁ π₂ D D₁ D₂} {E' : FactorFunctors π₂ π₁ D D₂ D₁}
  (hE : E.IsEquivariant (FDComod.includeLeftBialgHom k H₁ H₂)
    (FDComod.includeRightBialgHom k H₁ H₂))
  (hE' : E'.IsEquivariant (FDComod.includeRightBialgHom k H₁ H₂)
    (FDComod.includeLeftBialgHom k H₁ H₂)) (hq₁ : E'.q₂ = E.q₁) (hq₂ : E'.q₁ = E.q₂)
  (hG : IsReductive k (H₁ ⊗[k] H₂)) (hGd : IsReductive k Hd) (hG₁ : IsReductive k H₁)
  (hGd₁ : IsReductive k Hd₁) (hG₂ : IsReductive k H₂) (hGd₂ : IsReductive k Hd₂)
  (hπ : ∀ R : CommAlgCat.{u} k, Function.Bijective fun p : HopfAlgebra.Points k Hd R =>
    (pointsPrecomp π₁ R p, pointsPrecomp π₂ R p))
  {y : D.LS.points _⦋0⦌} (hy : IsStronglyInitial (D.LS.proj.app _ y)) {N : D.Sheaves}
  (hN : IsPointSheaf D.LS y N) {N₁ : D₁.Sheaves}
  (hN₁ : IsPointSheaf D₁.LS ((Hom.points (localSystemsMap X E.q₁)).app _ y) N₁) {N₂ : D₂.Sheaves}
  (hN₂ : IsPointSheaf D₂.LS ((Hom.points (localSystemsMap X E.q₂)).app _ y) N₂)
  {F : Over (Spec (CommRingCat.of k))} [GrpObj F] {j : F ⟶ hopfGroup k (H₁ ⊗[k] H₂)} [IsMonHom j]
  (hj : SchemeTorsor.IsCentralPoint j)
  (h₁ : SchemeTorsor.IsCentralPoint (j ≫ isogenyHom (FDComod.includeLeftBialgHom k H₁ H₂)))
  (h₂ : SchemeTorsor.IsCentralPoint (j ≫ isogenyHom (FDComod.includeRightBialgHom k H₁ H₂)))
  [Finite (𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F)] {z : 𝟙_ (Over (Spec (CommRingCat.of k))) ⟶ F}
  {c₁ c₂ : k} (hc₁ : ∀ i (a : D₁.Value N₁ i), (D₁.pointAction h₁ z).app D₁.vacuum ≫ a = c₁ • a)
  (hc₂ : ∀ i (a : D₂.Value N₂ i), (D₂.pointAction h₂ z).app D₂.vacuum ≫ a = c₂ • a)

include hE hE' hq₁ hq₂ hG hGd hG₁ hGd₁ hG₂ hGd₂ hπ hy hN hN₁ hN₂ hc₁ hc₂

/-- **Central points of a product** that act by scalars on the values at the components of a local
system act on its values by the product. -/
theorem pointAction_comp_eq_mul_smul {m : ℤ} (a : D.Value N m) :
    (D.pointAction hj z).app D.vacuum ≫ a = (c₁ * c₂) • a := by
  have hj₁ := isCentralPoint_comp_keepLeft hj
  have hj₂ := isCentralPoint_comp_keepRight hj
  have h : D.pointAction hj z = D.pointAction hj₁ z * D.pointAction hj₂ z :=
    (congrArg (crystalCentre D.L) (Subtype.ext (bunCentre_eq_mul hj hj₁ hj₂ (z₁ := z) (z₂ := z) (by
      rw [← Category.assoc, ← Category.assoc, comp_keepLeft_mul_comp_keepRight])))).trans
        (map_mul _ _ _)
  have t₁ : D₁.pointAction (isCentralPoint_comp_includeLeft hj₁) z = D₁.pointAction h₁ z :=
    congrArg (crystalCentre D₁.L) (Subtype.ext (bunCentre_eq_of_comp_eq _ h₁
      (by rw [Category.assoc, keepLeft_comp_left])))
  have t₂ : D₂.pointAction (isCentralPoint_comp_includeRight hj₂) z = D₂.pointAction h₂ z :=
    congrArg (crystalCentre D₂.L) (Subtype.ext (bunCentre_eq_of_comp_eq _ h₂
      (by rw [Category.assoc, keepRight_comp_right])))
  have e₁ := hE'.pointAction_comp_eq_smul hG hGd hG₂ hGd₂ hG₁ hGd₁
    (fun R => Prod.swap_bijective.comp (hπ R)) hy hN (hq₂ ▸ hN₂) (hq₁ ▸ hN₁) hj₁
    (isCentralPoint_comp_includeLeft hj₁) (z := z)
    (by rw [Category.assoc, keepLeft_comp_right, MonObj.comp_one, MonObj.comp_one]) (t₁ ▸ hc₁) a
  have e₂ := hE.pointAction_comp_eq_smul hG hGd hG₁ hGd₁ hG₂ hGd₂ hπ hy hN hN₁ hN₂ hj₂
    (isCentralPoint_comp_includeRight hj₂) (z := z)
    (by rw [Category.assoc, keepRight_comp_left, MonObj.comp_one, MonObj.comp_one]) (t₂ ▸ hc₂) a
  rw [h, CatCenter.mul_app, Category.assoc, e₂, Linear.comp_smul, e₁, smul_smul, mul_comm]

end Product

end LanglandsDatum

end SatakeTheory.MainEquivalence

end
