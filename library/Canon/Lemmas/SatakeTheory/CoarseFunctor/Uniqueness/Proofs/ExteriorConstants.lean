import Canon.Lemmas.CategoryTheory.TensorInverse
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Coefficient.Proofs.PointSquare
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Uniqueness.ConstantArrows

/-!
# Exterior products have constants

Sheaves `N` on a prestack `T` act on sheaves `y` on a prestack `W` with values the exterior products
on `W × T`.  If the complex of arrows from `A` to `y` is a sheaf on the point, then the arrows from
the exterior products of `A` to those of `y` with a shifted constant sheaf come from one couniversal
arrow out of the exterior product with a constant sheaf, for every universally left adjointable `T`.

## Main results

* `SatakeTheory.CoarseFunctor.hasConstants_prod_tensor`: the statement for monoidal categories.
* `SatakeTheory.CoarseFunctor.exists_hasConstants`: exterior products have constants.
* `SatakeTheory.CoarseFunctor.nonempty_value_shift_iso`: the shifts cancel in an exterior product.
-/

universe u

open CategoryTheory DerivedGeometry DerivedGeometry.Prestack Functor.LaxMonoidal
  Functor.OplaxMonoidal InfinityCat InfinityCat.Operators LanglandsSpectral
  LanglandsSpectral.RankOne MonoidalCategory
open scoped CategoryTheory.Prod

noncomputable section

namespace SatakeTheory.CoarseFunctor

section Monoidal

variable {V T C D : Type*} [Category* V] [Category* T] [Category* C] [Category* D]
  [MonoidalCategory V] [MonoidalCategory C] [MonoidalCategory D] {v : V ⥤ C} [v.Monoidal]
  {S S' : V} (s : S ⊗ S' ≅ 𝟙_ V) (s' : S' ⊗ S ≅ 𝟙_ V) {A y : C}

include s s'

/-- The images of an invertible object are invertible. -/
theorem isEquivalence_tensorLeft_obj : (tensorLeft (v.obj S)).IsEquivalence :=
  isEquivalence_tensorLeft_of_tensorIso
    (Functor.Monoidal.μIso v _ _ ≪≫ v.mapIso s ≪≫ (Functor.Monoidal.εIso v).symm)
    (Functor.Monoidal.μIso v _ _ ≪≫ v.mapIso s' ≪≫ (Functor.Monoidal.εIso v).symm)

/-- Couniversal arrows stay so after tensoring with an invertible object. -/
theorem bijective_tensor_of_couniversal {c : V} {θ : v.obj c ⊗ A ⟶ y}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ c => v.map φ ▷ A ≫ θ) (U : V) :
    Function.Bijective fun φ : U ⟶ S ⊗ c =>
      v.map φ ▷ A ≫ δ v S c ▷ A ≫ (α_ _ _ _).hom ≫ v.obj S ◁ θ := by
  have := isEquivalence_tensorLeft_of_tensorIso s s'
  have := isEquivalence_tensorLeft_obj (v := v) s s'
  let u : S ⊗ (tensorLeft S).objPreimage U ≅ U := (tensorLeft S).objObjPreimageIso U
  let k : v.obj S ⊗ v.obj ((tensorLeft S).objPreimage U) ⊗ A ≅ v.obj U ⊗ A :=
    (α_ _ _ _).symm ≪≫ whiskerRightIso (Functor.Monoidal.μIso v _ _ ≪≫ v.mapIso u) A
  refine (Function.Bijective.of_comp_iff _ (u.homFromEquiv.bijective.comp
    (Functor.FullyFaithful.ofFullyFaithful (tensorLeft S)).homEquiv.bijective)).1 ?_
  refine (congrArg Function.Bijective (funext fun φ => ?_)).mp (k.homFromEquiv.bijective.comp
    ((Functor.FullyFaithful.ofFullyFaithful (tensorLeft (v.obj S))).homEquiv.bijective.comp
      (hθ ((tensorLeft S).objPreimage U))))
  have hn := congrArg (· ▷ A) (δ_natural_right v S φ)
  simp only [comp_whiskerRight] at hn
  simp [k, Functor.FullyFaithful.homEquiv, ← reassoc_of% hn]

/-- **Tensor products have constants**, if the functor `w` carries couniversal arrows to couniversal
ones. -/
theorem hasConstants_prod_tensor {t : V ⥤ T} {p : T ⥤ D} {w : C ⥤ D} [w.Monoidal]
    (e : t ⋙ p ≅ v ⋙ w)
    (he : ∀ {c : V} {F : C} {θ : v.obj c ⊗ A ⟶ F},
      (∀ U, Function.Bijective fun φ : U ⟶ c => v.map φ ▷ A ≫ θ) →
        ∀ N, Function.Bijective fun φ : N ⟶ t.obj c =>
          p.map φ ▷ w.obj A ≫ e.hom.app c ▷ w.obj A ≫ μ w (v.obj c) A ≫ w.map θ)
    {c : V} {θ : v.obj c ⊗ A ⟶ y}
    (hθ : ∀ U, Function.Bijective fun φ : U ⟶ c => v.map φ ▷ A ≫ θ) :
    HasConstants t (p.prod w ⋙ tensor D) A S y := by
  have hb := bijective_tensor_of_couniversal s s' hθ
  have := isEquivalence_tensorLeft_obj (v := v) s s'
  let i : (A ⟶ y) ≃ (S ⟶ S ⊗ c) :=
    (Functor.FullyFaithful.ofFullyFaithful (tensorLeft (v.obj S))).homEquiv.trans
      (Equiv.ofBijective _ (hb S)).symm
  have hi (h) : v.map (i h) ▷ A ≫ δ v S c ▷ A ≫ (α_ _ _ _).hom ≫ v.obj S ◁ θ = v.obj S ◁ h :=
    (Equiv.ofBijective _ (hb S)).apply_symm_apply _
  let j : w.obj (v.obj S ⊗ y) ≅ p.obj (t.obj S) ⊗ w.obj y :=
    (Functor.Monoidal.μIso w _ _).symm ≪≫ whiskerRightIso (e.symm.app S) _
  refine ⟨S ⊗ c, e.hom.app (S ⊗ c) ▷ w.obj A ≫ μ w _ A ≫
    w.map (δ v S c ▷ A ≫ (α_ _ _ _).hom ≫ v.obj S ◁ θ) ≫ j.hom, i, fun N => ?_, fun h => ?_⟩
  · refine (congrArg Function.Bijective (funext fun φ => ?_)).mp
      (j.homToEquiv.bijective.comp (he hb N))
    simp
  · have hn := e.hom.naturality (i h)
    dsimp at hn ⊢
    have h1 := μ_natural_left w (v.map (i h)) A
    have h2 : μ w (v.obj S) y ≫ j.hom = e.inv.app S ▷ w.obj y := by simp [j]
    rw [w.map_id, p.map_id, tensorHom_id, id_tensorHom, ← comp_whiskerRight_assoc, hn,
      comp_whiskerRight_assoc, reassoc_of% h1, ← w.map_comp_assoc, hi, ← μ_natural_right_assoc,
      h2, whisker_exchange, ← comp_whiskerRight_assoc, e.hom_inv_id_app]
    exact id_whiskerRight_assoc _ _ _

end Monoidal

attribute [local instance] hasShiftColours commShiftRightColours commShiftPullback

variable {k : Type u} [Field k] [CharZero k] [SSet.Quasicategory (DGAlgebra k)]
  {hm : IsCoCartesianFamily (moduleFamilyProj k)} {W T Z : Prestack k} {w : Z ⟶ W} {p : Z ⟶ T}

/-- Opposite shifts cancel in a tensor product with the unit. -/
theorem nonempty_unitShift_tensor_iso (y : ColoursQCoh hm W) {i j : ℤ} (hij : j + i = 0) :
    Nonempty ((𝟙_ (ColoursQCoh hm W))⟦i⟧ ⊗ y⟦j⟧ ≅ y) :=
  ⟨((tensorRight _).commShiftIso i).app _ ≪≫ (shiftFunctor _ i).mapIso (λ_ _) ≪≫
    (shiftFunctorCompIsoId _ j i hij).app _⟩

/-- **Exterior products have constants.** -/
theorem exists_hasConstants (hT : IsUniversallyLeftAdjointable (toPoint T))
    (hZ : IsIso (prod.lift w p)) {A y : ColoursQCoh hm W}
    (hA : ∃ (c : ColoursQCoh hm (point k)) (θ : (pullbackColourMap hm (toPoint W)).obj c ⊗ A ⟶ y),
      ∀ U, Function.Bijective fun φ : U ⟶ c => (pullbackColourMap hm (toPoint W)).map φ ▷ A ≫ θ)
    (i : ℤ) :
    HasConstants (pullbackColourMap hm (toPoint T))
      ((pullbackColourMap hm p).prod (pullbackColourMap hm w) ⋙ tensor _) A
      ((𝟙_ (ColoursQCoh hm (point k)))⟦i⟧) y := by
  obtain ⟨s⟩ := nonempty_unitShift_tensor_iso (𝟙_ (ColoursQCoh hm (point k))) (neg_add_cancel i)
  obtain ⟨s'⟩ := nonempty_unitShift_tensor_iso (𝟙_ (ColoursQCoh hm (point k))) (add_neg_cancel i)
  obtain ⟨c, θ, hθ⟩ := hA
  obtain ⟨e, he⟩ := exists_exchange_point (hm := hm) hT hZ
  exact hasConstants_prod_tensor s s' e he hθ

/-- The exterior product with a shifted constant sheaf is a shifted pullback. -/
theorem nonempty_value_shift_iso (y : ColoursQCoh hm W) (i : ℤ) :
    Nonempty (((pullbackColourMap hm p).prod (pullbackColourMap hm w) ⋙ tensor _).obj
      ((pullbackColourMap hm (toPoint T)).obj ((𝟙_ (ColoursQCoh hm (point k)))⟦i⟧), y⟦-i⟧) ≅
        (pullbackColourMap hm w).obj y) := by
  let P := pullbackColourMap hm (toPoint T)
  let Q := pullbackColourMap hm p
  obtain ⟨s⟩ := nonempty_unitShift_tensor_iso ((pullbackColourMap hm w).obj y) (neg_add_cancel i)
  exact ⟨tensorIso (Q.mapIso ((P.commShiftIso i).app _ ≪≫
    (shiftFunctor _ i).mapIso (Functor.Monoidal.εIso P).symm) ≪≫ (Q.commShiftIso i).app _ ≪≫
      (shiftFunctor _ i).mapIso (Functor.Monoidal.εIso Q).symm)
        (((pullbackColourMap hm w).commShiftIso (-i)).app y) ≪≫ s⟩

end SatakeTheory.CoarseFunctor
