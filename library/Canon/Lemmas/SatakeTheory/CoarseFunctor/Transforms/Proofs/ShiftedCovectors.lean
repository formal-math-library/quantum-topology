import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.ActionIsomorphisms
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.FramedOnProducts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.SchemeCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.TensorCovectors

/-!
# Characteristic covectors of shifts of crystals

On a smooth affine scheme the product of a crystal with a shift of the unit has the characteristic
covectors of the crystal: tensoring with the inverse image of a crystal on the point gives no new
ones, and the opposite shift takes the product back.

## Main results

* `SatakeTheory.Transforms.Crystals.IsCharacteristic.tensor_shift`
-/

noncomputable section

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.ClassicalPrestack MonoidalCategory

namespace SatakeTheory.Transforms

variable {k : Type u} [Field k] [CharZero k] {A : Type u} [CommRing A] [Algebra k A]

/-- Products with a shift of the unit and with the opposite shift. -/
theorem actionIso_tensor_shift {X : ClassicalPrestack k} {M : Crystals X} (α : A →ₐ[k] End M)
    (d : ℤ) : ActionIso α (tensorAction ((𝟙_ (Crystals X))⟦-d⟧)
      (tensorAction ((𝟙_ (Crystals X))⟦d⟧) α)) := by
  obtain ⟨i⟩ := Crystals.nonempty_tensorRight_shift_iso X d
  let u : 𝟙_ (Crystals X) ≅ (𝟙_ (Crystals X))⟦-d⟧ ⊗ (𝟙_ (Crystals X))⟦d⟧ :=
    (i.app ((𝟙_ (Crystals X))⟦-d⟧) ≪≫
      (shiftFunctorCompIsoId (Crystals X) (-d) d (neg_add_cancel d)).app _).symm
  have h : ActionIso (tensorAction (𝟙_ (Crystals X)) α) α :=
    ⟨λ_ M, fun a => leftUnitor_naturality (α a)⟩
  exact h.symm.trans (((ActionIso.refl α).tensor u).trans (actionIso_tensor_tensor _ _ α).symm)

variable [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]

/-- **Products with shifts of the unit** have the covectors of the crystal. -/
theorem Crystals.IsCharacteristic.tensor_shift [IsNoetherianRing A] {R : CommAlgCat.{u} k}
    [Algebra.Smooth k R] {M : Crystals (affinePoints R)} {α : A →ₐ[k] End M}
    {u : (affinePoints R).obj} [IsDomain ((affinePoints R).p.obj u)]
    {χ : A →ₐ[k] (affinePoints R).p.obj u} {ζ : Covector u} (h : Crystals.IsCharacteristic α χ ζ)
    (hu : IsField ((affinePoints R).p.obj u)) (d : ℤ) :
    Crystals.IsCharacteristic (tensorAction ((𝟙_ (Crystals (affinePoints R)))⟦d⟧) α) χ ζ := by
  let X := affinePoints R
  let t : X.toBasedCategory ⥤ᵇ (affinePoints (.of k k)).toBasedCategory :=
    affineMap (CommAlgCat.ofHom (Algebra.ofId k R))
  let q := BasedFunctor.id X.toBasedCategory
  obtain ⟨v, i, g, n, c, -, hi, hv⟩ := exists_coordinates_near (X := X) hu (universalHom u)
  have hv := hv (hasInfinitesimalLifting_universalPoint R)
  have : Algebra.Smooth k (X.p.obj v) := smooth_of_smooth_map hi
  have hX : X.HasFibreProducts := hasFibreProducts_schemePoints _
  let K : Crystals (affinePoints (.of k k)) := (𝟙_ _)⟦-d⟧
  let β := tensorAction ((𝟙_ (Crystals X))⟦d⟧) α
  have ht (s : k) : (affineImage t v).hom s = algebraMap k (X.p.obj v) s :=
    (affineImage t v).hom.commutes s
  obtain ⟨e⟩ := Crystals.nonempty_pull_id_iso X
  let κ : (𝟙_ (Crystals X))⟦-d⟧ ≅ (Crystals.pull t).obj K :=
    (shiftFunctor (Crystals X) (-d)).mapIso (Functor.Monoidal.εIso (Crystals.pull t)) ≪≫
      (((Crystals.pull t).commShiftIso (-d)).app _).symm
  obtain ⟨l, hl⟩ := (actionIso_tensor_shift α d).trans
    (ActionIso.tensor κ (actionIso_of_iso β e).symm)
  have : IsDomain (X.p.obj (q.obj u)) := ‹IsDomain (X.p.obj u)›
  have ht' : (affineImage t v).hom.toRingHom.Smooth := by
    rw [show (affineImage t v).hom.toRingHom = algebraMap k (X.p.obj v) from RingHom.ext ht]
    exact RingHom.smooth_algebraMap.2 inferInstance
  let j : v ⟶ q.obj v := 𝟙 v
  have hq (a : X.p.obj v) : (imageMap q j).hom a = a := by
    have h1 : imageMap q j = 𝟙 _ := by
      refine (congrArg (· ≫ _) (X.p.map_id v)).trans (Category.id_comp _)
    rw [h1]
    rfl
  have hq' : (imageMap q j).hom.toRingHom.Smooth := by
    rw [show (imageMap q j).hom.toRingHom = RingHom.id _ from RingHom.ext hq]
    exact .of_bijective Function.bijective_id
  obtain ⟨η, hη, h2⟩ := exists_isCharacteristic_of_tensor t q ht' c j hq' c g hX hX hu
    hv hv (D := c.deriv) (fun l s => by rw [ht, Derivation.map_algebraMap])
    (fun l l' => by rw [hq, c.deriv_coord]) (ν := β) ((Crystals.isCharacteristic_congr l hl).1 h)
  have h3 : ζ = η := by
    refine Covector.eq_of_toFun_eq hv (fun b => (hX v b).imp fun _ h => h.imp fun _ h =>
      h.imp fun _ h _ f g => h.1 f g) (g := g) (LinearMap.ext fun E => (h2 E fun s => ?_).trans ?_)
    · have h4 : E.1 1 = 0 := by simpa using E.2 1 1
      rw [ht, Algebra.algebraMap_eq_smul_one, map_smul, h4, smul_zero]
    · exact Covector.toFun_congr η rfl rfl
  rw [h3]
  exact hη

end SatakeTheory.Transforms

end
