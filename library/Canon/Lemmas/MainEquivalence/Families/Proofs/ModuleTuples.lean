import Canon.Lemmas.MainEquivalence.Families.Proofs.ModuleSlots
import Canon.Lemmas.MainEquivalence.Families.Proofs.PointActions
import Canon.Lemmas.LanglandsTheory.Tori.DeRhamProducts

/-!
# The module of an object on which permutations act

Permutations of `m` labels act on an operator of Hecke actions and permute the labels of its module.
An object over this operator with an action is read at the module as a tuple of crystals on bundles
with `m` points, with an action over the permutations of these points.

## Main definitions and results

* `SatakeTheory.MainEquivalence.ModuleSlots.Permuted`: operators with permuted labels.
* `SatakeTheory.MainEquivalence.ModuleSlots.tuple`: the tuples of crystals.
* `SatakeTheory.MainEquivalence.ModuleSlots.isEquivariant_tuple`: the maps of these tuples.
-/

noncomputable section

universe u

open CategoryTheory Limits AlgebraicGeometry Opposite MonoidalCategory CartesianMonoidalCategory
  SSet InfinityCat ClassicalLanglands LanglandsStatement LanglandsSpectral DerivedGeometry
  LanglandsTheory
open SatakeTheory.CoarseFunctor SatakeTheory.ModuleFibre
open LanglandsStatement.HeckeActionOperad (positionsMap)
open ModuleOperation (modulePosition)

namespace SatakeTheory.MainEquivalence.ModuleSlots

variable {m : ℕ}

variable (m) in
/-- Operators with an action of the permutations of the labels. -/
@[reducible]
def Permuted := ActedObject (fun σ : Equiv.Perm (Fin m) => relabel.{u} σ) fun _ _ => rfl

/-- The action of the permutations on an operator by its maps. -/
@[simps obj]
def permuted (o : HeckeActionOperad.{u + 1}) (e : Fin o.size → Fin m)
    (ρ : Equiv.Perm (Fin m) → (o ⟶ o)) (h₁ : ρ 1 = 𝟙 o) (hρ : ∀ σ τ, ρ (σ * τ) = ρ σ ≫ ρ τ)
    (hi : ∀ σ p, positionsMap (ρ σ) p = some (modulePosition o) → p = modulePosition o)
    (he : ∀ (σ : Equiv.Perm (Fin m)) i, σ (e ((ρ σ).label i)) = e i) : Permuted.{u} m where
  obj := ⟨o, e⟩
  move σ :=
    { hom := ⟨ρ σ, hi σ, he σ⟩
      inv := ⟨ρ σ⁻¹, hi σ⁻¹, fun i => σ.symm_apply_eq.1 (he σ⁻¹ i)⟩
      hom_inv_id := Subtype.ext ((hρ σ σ⁻¹).symm.trans ((congrArg ρ (mul_inv_cancel σ)).trans h₁))
      inv_hom_id := Subtype.ext ((hρ σ⁻¹ σ).symm.trans ((congrArg ρ (inv_mul_cancel σ)).trans h₁)) }
  move_mul σ τ := Subtype.ext ((hρ σ τ).trans (congrArg (ρ σ ≫ ·) (Category.comp_id _).symm))

section Points

variable {k H : Type u} [Field k] [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} (L : StackLine (bunStack X (hopfGroup k H)))

variable (m) in
/-- The permutations of the points. -/
@[reducible] def permutePoints (σ : Equiv.Perm (Fin m)) :
    (rootedTuples L m).deRham ⟶ (rootedTuples L m).deRham :=
  ClassicalPrestack.deRhamMap
    (ModuleFibre.relabel L fun i : ULift.{u} (Fin m) => ULift.up (σ i.down))

theorem permutePoints_comp (σ τ : Equiv.Perm (Fin m)) :
    permutePoints m L σ ≫ permutePoints m L τ = permutePoints m L (σ * τ) :=
  LanglandsTheory.deRhamMap_comp_eq _ _

end Points

variable {k H : Type u} [Field k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FiniteType k H] {X : Over (Spec (CommRingCat.of k))} [IsProper X.hom]
  {L : StackLine (bunStack X (hopfGroup k H))} {χ : RatioFamily.{u, u + 1} L} {hχ : IsDetRatio χ}
  {𝒳 : SSet.{u + 1}} {α : 𝒳 ⟶ nerve HeckeActionOperad.{u + 1}}
  {j : 𝒳 ⟶ correspondenceFamily (globalOperations χ hχ) (globalAlgebras χ hχ) (moduleFamilyProj k)}
  (hj : j ≫ correspondenceFamily.proj _ _ (moduleFamilyProj k) = α)
  (hα : IsCoCartesianFibration α)

/-- **The module of an object with an action.** -/
def tuple (d : Permuted.{u} m) (X : Deck.ActedOver (indexFunctor α) fun σ => (d.move σ).hom.1) :
    ActedTuple (permutePoints_comp (m := m) L) :=
  (d.lift (indexFunctor α) (κ := forget (Fin m)) (fun _ => rfl) X.obj_eq X.move X.isHomLift_move
    X.move_mul).map (read m hj hα) fun σ => relabel_read hj hα σ

variable {d d' : Permuted.{u} m} {X : Deck.ActedOver (indexFunctor α) fun σ => (d.move σ).hom.1}
  {X' : Deck.ActedOver (indexFunctor α) fun σ => (d'.move σ).hom.1} {g : d.obj ⟶ d'.obj}
  {φ : X.obj ⟶ X'.obj}

/-- A map of objects at their modules. -/
@[reducible] def tupleMap (hφ : (indexFunctor α).IsHomLift g.1 φ) :
    (tuple hj hα d X).obj ⟶ (tuple hj hα d' X').obj :=
  (read m hj hα).map (⟨g, φ, hφ⟩ : (⟨d.obj, X.obj, X.obj_eq⟩ :
    (forget.{u} (Fin m)).BaseChange (indexFunctor α)) ⟶ ⟨d'.obj, X'.obj, X'.obj_eq⟩)

/-- **Maps that respect the actions** are read as such. -/
theorem isEquivariant_tuple (hg : d.IsEquivariant d' g)
    (hφ : (indexFunctor α).IsHomLift g.1 φ)
    (h : ∀ σ, (X.move σ).hom ≫ φ = φ ≫ (X'.move σ).hom) :
    (tuple hj hα d X).IsEquivariant (tuple hj hα d' X') (tupleMap hj hα hφ) := by
  have h₁ : (d.lift (indexFunctor α) (κ := forget (Fin m)) (fun _ => rfl) X.obj_eq X.move
      X.isHomLift_move X.move_mul).IsEquivariant (d'.lift (indexFunctor α) (κ := forget (Fin m))
        (fun _ => rfl) X'.obj_eq X'.move X'.isHomLift_move X'.move_mul) ⟨g, φ, hφ⟩ :=
    fun σ => Functor.BaseChange.Hom.ext (hg σ) (h σ)
  exact h₁.map (read m hj hα) fun σ => relabel_read hj hα σ

end SatakeTheory.MainEquivalence.ModuleSlots

end
