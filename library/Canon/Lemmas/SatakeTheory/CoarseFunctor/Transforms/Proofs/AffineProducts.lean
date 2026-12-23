import Canon.Lemmas.Algebra.Homology.DerivedCategory.EquivalentDevissage
import Canon.Lemmas.DerivedGeometry.SmoothCrystals.FiniteModules
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.PointCrystals
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedCohomology
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.OperatorProducts

/-!
# Products with crystals whose cohomology is finite over the functions

On a smooth affine scheme with coordinates let the cohomology modules of a crystal be finite over
the functions, as for invertible crystals.  Then the characteristic covectors of its products with a
second crystal are covectors of the second one.

## Main results

* `SatakeTheory.Transforms.Crystals.finite_affineCohomology`: invertible crystals.
* `SatakeTheory.Transforms.Crystals.IsAffineCharacteristic.of_tensor`: the covectors.
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry Limits MonoidalCategory SatakeTheory.CoarseFunctor.Joint
  TensorProduct
open CategoryTheory.Triangulated.CompactThick (factorsFiniteSums)
open DerivedCategory (singleFunctor)
open SmoothCrystals (functionsModule)

namespace SatakeTheory.Transforms.Crystals

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {B : CommAlgCat.{u} k} [Algebra.Smooth k B]

instance (i : ℤ) : (affineCohomology B i).IsHomological := by
  let H := DerivedCategory.homologyFunctor (ModuleCat.{u} (differentialOperators k B)) 0
  have := DerivedCategory.isHomological_comp_homologyFunctor (affineComplex B ⋙ shiftFunctor _ i)
  let e : (affineComplex B ⋙ shiftFunctor _ i) ⋙ H ≅ affineCohomology B i :=
    Functor.isoWhiskerLeft (affineComplex B) (H.shiftIso i 0 i (add_zero i))
  exact Functor.IsHomological.of_iso e

variable {n : ℕ} (c : CoordinateSystem k B (Fin n))

include c in
/-- **The cohomology of invertible crystals** on a smooth affine scheme is finite over the
functions. -/
theorem finite_affineCohomology {K K' : Crystals (affinePoints B)} (e : K ⊗ K' ≅ 𝟙_ _) :
    (∀ i, Module.Finite B ((affineCohomology B i).obj K)) ∧
      ∃ N : ℤ, ∀ i, N < |i| → IsZero ((affineCohomology B i).obj K) := by
  let G := affineComplex B
  let P := ModuleCat.of (differentialOperators k B) (differentialOperators k B)
  have := isEquivalence_tensorRight_of_iso e
  let Ψ := G.inv ⋙ tensorRight K ⋙ G
  have : Ψ.asEquivalence.inverse.Additive := Functor.additive_of_preserves_binary_products _
  have hΨ : factorsFiniteSums.{u} _ (Ψ.obj ((singleFunctor _ 0).obj P)) :=
    Triangulated.factorsFiniteSums_obj Ψ.asEquivalence.toAdjunction
      DerivedCategory.factorsFiniteSums_free
  have := c.isNoetherianRing_differentialOperators.1
  obtain ⟨h₁, N, h₂⟩ := DerivedCategory.noetherianHomology_of_factorsFiniteSums hΨ
  have key (i : ℤ) := exists_affineProducts c (K := G.inv.obj ((singleFunctor _ 0).obj P)) (N := P)
    (SmoothCrystals.projective_free k B) (G.asEquivalence.counitIso.app _) (add_zero i)
  refine ⟨fun i => ?_, N, fun i hi => ?_⟩
  · obtain ⟨τ, -, hτ⟩ := key i
    have : IsNoetherian (differentialOperators k B) ((affineCohomology B i).obj (_ ⊗ K)) := h₁ i
    exact (hτ K).finite c
  · obtain ⟨τ, -, hτ⟩ := key i
    have : Subsingleton ((affineCohomology B i).obj (_ ⊗ K)) :=
      ModuleCat.subsingleton_of_isZero (h₂ i hi)
    have := (hτ K).subsingleton
    exact ModuleCat.isZero_of_subsingleton _

variable {A : Type u} [CommRing A] [Algebra k A] [IsNoetherianRing A]
  {F : Crystals (affinePoints B)} {α : A →ₐ[k] End F} {K' : Type u} [CommRing K'] [IsDomain K']
  {q : A ⊗[k] B →+* K'} {ζ : Fin n → K'} {c}

/-- **Covectors of products** with crystals whose cohomology is finite over the functions. -/
theorem IsAffineCharacteristic.of_tensor {K : Crystals (affinePoints B)} {a b : ℤ}
    (ha : ∀ i < a, IsZero ((affineCohomology B i).obj K))
    (hb : ∀ i > b, IsZero ((affineCohomology B i).obj K))
    (hK : ∀ i, Module.Finite B ((affineCohomology B i).obj K))
    (h : IsAffineCharacteristic c (tensorAction K α) q ζ) : IsAffineCharacteristic c α q ζ := by
  revert h
  let P : ObjectProperty (Crystals (affinePoints B)) := fun K =>
    IsAffineCharacteristic c (tensorAction K α) q ζ → IsAffineCharacteristic c α q ζ
  let S : ObjectProperty (ModuleCat.{u} (differentialOperators k B)) := fun N => Module.Finite B N
  have : S.IsClosedUnderIsomorphisms := ⟨fun e (_ : Module.Finite B _) =>
    Module.Finite.of_surjective (SmoothCrystals.functionsMap e.hom) e.toLinearEquiv.surjective⟩
  refine DerivedCategory.prop_of_homology_comp (P := P) (S := S)
    (fun X m => nonempty_affineComplex_shift X m) (fun X hX => ?_) (fun T hT h₁ h₃ => ?_)
    (fun X N d hN e => ?_) ha hb hK
  · rintro ⟨i, hi⟩
    refine (not_nontrivial_iff_subsingleton.2 (ModuleCat.subsingleton_of_isZero ?_)
      (c.nontrivial_of_isCharacteristic hi)).elim
    exact (affineCohomology B i).map_isZero ((tensorRight F).map_isZero hX)
  · rintro ⟨i, hi⟩
    let H := affineCohomology B i
    have hT' := H.map_distinguished_exact _ ((tensorRight F).map_distinguished T hT)
    refine (c.isCharacteristic_of_exact hT' (α₁ := affineAction c (tensorAction T.obj₁ α) i)
      (α₂ := affineAction c (tensorAction T.obj₂ α) i)
      (α₃ := affineAction c (tensorAction T.obj₃ α) i) (fun a => ?_) (fun a => ?_) hi).elim
        (fun h => h₁ ⟨i, h⟩) fun h => h₃ ⟨i, h⟩
    · exact (H.map_comp _ _).symm.trans ((congrArg H.map (whisker_exchange _ (α a))).trans
        (H.map_comp _ _))
    · exact (H.map_comp _ _).symm.trans ((congrArg H.map (whisker_exchange _ (α a))).trans
        (H.map_comp _ _))
  · rintro ⟨i, hi⟩
    have : Module.Finite B N := hN
    obtain ⟨τ, hτ, hτ'⟩ := exists_affineProducts c (SmoothCrystals.projective_of_finite N) e
      (sub_add_cancel i d)
    exact ⟨i - d, (hτ' F).isCharacteristic c (fun a x y => (hτ (α a) x y).symm) hi⟩

end SatakeTheory.Transforms.Crystals

end
