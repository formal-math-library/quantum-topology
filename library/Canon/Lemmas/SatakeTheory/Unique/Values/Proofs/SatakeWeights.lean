import Canon.ClassicalLanglands.Representation.HighestWeight.Proofs
import Canon.Lemmas.LanglandsTheory.Grassmannian.UnitWeight
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.LocalFactors
import Canon.Lemmas.SatakeTheory.Unique.Values.Proofs.WeightsIn
import Canon.Lemmas.SatakeTheory.Existence.Values.Joins.Proofs.GrassmannianClasses

/-!
# Values of the right weights over an open of the curve

Let two functors take the irreducible representations to the simple crystals of their highest
weights at every rational point.  If over an open of the curve a value of the first one is a product
of a value of the second one with a class of the open, the two representations are isomorphic.  An
irreducible representation whose value is a retract of such a product with the value at the unit is
trivial.

## Main results

* `SatakeTheory.LocalHecke.nonempty_iso_of_classIn`
* `SatakeTheory.LocalHecke.nonempty_iso_unit_of_retract`
-/

universe u

open CategoryTheory AlgebraicGeometry Opposite Simplicial MonoidalCategory DerivedGeometry
  DerivedGeometry.Prestack InfinityCat ClassicalLanglands LanglandsStatement SSet LanglandsSpectral
  LanglandsTheory
open LanglandsTheory.UnitAssociative (steps)
open SSet.Truncated (HomotopyCategory)
open scoped TensorProduct

noncomputable section

namespace SatakeTheory

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] [ConnectedSpace (PrimeSpectrum H)] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom] (hL : leftFibrations (nerveMap (RootedChainPoint.toBase k H X)))
  (hH : HopfAlgebra.IsReductive k H) [InnerFibration (automorphicFamily.proj k H X)]
  {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ] [Module.Finite ℤ Λ]
  (P : HopfAlgebra.BorelTorus k H Λ)

omit [CharZero k] in
/-- The trivial representation has highest weight zero. -/
theorem eq_zero_of_isHighestWeight_unit {A Y : Type u} [CommRing A] [HopfAlgebra k A]
    [AddCommGroup Y] [Module.Free ℤ Y] [Module.Finite ℤ Y]
    {Q : HopfAlgebra.BorelTorus k A Y} {μ : Y}
    (h : Q.IsHighestWeight (𝟙_ (FDComod k A)) μ) : μ = 0 := by
  obtain ⟨L, hL, hμ⟩ := h
  have : Nontrivial L := Module.nontrivial_of_finrank_pos (R := k) (hL.1 ▸ one_pos)
  obtain ⟨⟨v, hv⟩, hv₀⟩ := exists_ne (0 : L)
  have h : v ⊗ₜ[k] Q.torus 1 = v ⊗ₜ[k] AddMonoidAlgebra.single μ 1 :=
    FDComod.mem_weightSpace.1 (hμ hv)
  have h' : AddMonoidAlgebra.single (0 : Y) (v : k) = AddMonoidAlgebra.single μ (v : k) := by
    have h' := congrArg (TensorProduct.lid k (AddMonoidAlgebra k Y)) h
    simpa [AddMonoidAlgebra.one_def] using h'
  exact (AddMonoidAlgebra.single_left_injective (fun h => hv₀ (Subtype.ext h)) h').symm

variable {A : Type u} [CommRing A] [HopfAlgebra k A] [ConnectedSpace (PrimeSpectrum A)]
  (Pd : HopfAlgebra.BorelTorus k A (Module.Dual ℤ Λ))

/-- The values at irreducible representations are the simple crystals of their highest weights at
every rational point. -/
def OneLabelFunctor.HasWeights
    (F : OneLabelFunctor (FDComod.{u, u} k A) (LocalHecke.twistedIndex k H X)) : Prop :=
  ∀ ⦃V : FDComod.{u, u} k A⦄ ⦃μ : Module.Dual ℤ Λ⦄
    ⦃M : (automorphicFamily k H X : SSet.{u + 1}) _⦋0⦌⦄, Simple V → Pd.IsHighestWeight V μ →
      F.toFunctor.obj V = HomotopyCategory.mk M → ∀ hM x,
        IsSimpleOfWeightAt P M.1 hM x μ.toAddMonoidHom

namespace LocalHecke

variable {P Pd} {F G : OneLabelFunctor (FDComod.{u, u} k A) (twistedIndex k H X)}
  (hF : F.HasWeights P Pd) (hG : G.HasWeights P Pd) (hA : HopfAlgebra.IsReductive k A)
  {U : X.left.Opens} {x : testScheme (CommAlgCat.of k k) ⟶ X} (hx : Set.range x.left ⊆ U)
  {V W : FDComod.{u, u} k A} [Simple V]

include hH hF hG hA hx

/-- **Weights of values over an open.** -/
theorem nonempty_iso_of_classIn [Simple W]
    {c : SheafClasses (CrystalPoint.schemePrestack (openOver U)).deRham}
    (h : classIn hL U (F.toFiber.obj V) =
      pullbackClass (curveIn hL U) c * classIn hL U (G.toFiber.obj W)) : Nonempty (V ≅ W) := by
  obtain ⟨-, hμ, hiso, -⟩ := representationsOfReductiveGroups_proved k A _ hA Pd
  obtain ⟨l, hl, -⟩ := (hμ V inferInstance).2.1
  obtain ⟨m, hm, -⟩ := (hμ W inferInstance).2.1
  have hl' := hF inferInstance hl rfl (nerveEquiv.injective (F.obj_eq V)) x
  have hm' := hG inferInstance hm rfl (nerveEquiv.injective (G.obj_eq W)) x
  refine (hiso V W inferInstance inferInstance l m hl hm).2 (LinearMap.toAddMonoidHom_injective ?_)
  let _ := P.dominanceOrder hH
  exact le_antisymm (dominanceLE_of_retract hL hH hx hl' hm' h (Category.id_comp (𝟙 _)))
    (dominanceLE_of_class hL hH hx hl' hm' h)

/-- **Retracts of the unit over an open** are trivial. -/
theorem nonempty_iso_unit_of_retract
    {c : SheafClasses (CrystalPoint.schemePrestack (openOver U)).deRham}
    {K : HoCrystals (chainsIn hL U)} (hK : sheafClass K.as.as =
      pullbackClass (curveIn hL U) c * classIn hL U (G.toFiber.obj (𝟙_ _)))
    {i : (crystalsIn hL U).obj (F.toFiber.obj V) ⟶ K}
    {r : K ⟶ (crystalsIn hL U).obj (F.toFiber.obj V)} (h : i ≫ r = 𝟙 _) :
    Nonempty (V ≅ 𝟙_ _) := by
  obtain ⟨-, hμ, hiso, -⟩ := representationsOfReductiveGroups_proved k A _ hA Pd
  obtain ⟨l, hl, -⟩ := (hμ V inferInstance).2.1
  obtain ⟨m, hm, -⟩ := (hμ (𝟙_ _) inferInstance).2.1
  obtain rfl := eq_zero_of_isHighestWeight_unit hm
  have hl' := hF inferInstance hl rfl (nerveEquiv.injective (F.obj_eq V)) x
  have hm' := hG inferInstance hm rfl (nerveEquiv.injective (G.obj_eq (𝟙_ _))) x
  exact (hiso V _ inferInstance inferInstance l 0 hl hm).2 (LinearMap.toAddMonoidHom_injective
    (Grassmannian.eq_zero_of_dominanceLE_zero P hH hl'.1
      (dominanceLE_of_retract hL hH hx hl' hm' hK h)))

end LocalHecke

end SatakeTheory

end
