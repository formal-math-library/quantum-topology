import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.AffineCharts
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Line.Proofs.ShiftedUnit
import Canon.Lemmas.SatakeTheory.CoarseFunctor.Transforms.Proofs.UnitCrystal

/-!
# Cohomology modules of shifts of crystals

On a smooth affine scheme with coordinates a shift of a crystal is its tensor product with a shift
of the unit, which is the module of functions in one degree.  So its cohomology modules are the
products of those of the crystal with the functions.

## Main results

* `SatakeTheory.IsOperatorProduct.exists_iso`: products with the functions.
* `SatakeTheory.Transforms.Crystals.exists_affineProducts`: products with modules.
* `SatakeTheory.Transforms.Crystals.nonempty_shift_affineCohomology`: cohomology modules of shifts.
-/

universe u

open CategoryTheory DerivedGeometry MonoidalCategory SatakeTheory.CoarseFunctor.Joint
open DerivedCategory (singleFunctor)

namespace SatakeTheory

section Product

open SmoothCrystals (functionsModule)
open Transforms (functionsOf)

attribute [local instance] functionsModule

variable {k : Type u} [Field k] [CharZero k] {R : Type u} [CommRing R] [Algebra k R] {n : ℕ}
  (c : CoordinateSystem k R (Fin n)) {M T : ModuleCat.{u} (differentialOperators k R)}
  {τ : M →+ functionsOf (k := k) R →+ T}

include c in
/-- **A product with the functions** is the module itself. -/
theorem IsOperatorProduct.exists_iso (h : IsOperatorProduct τ) :
    ∃ e : M ≅ T, ∀ x, e.hom x = τ x (1 : R) := by
  let f : M →+ T := τ.flip (1 : R)
  have hf : ∀ (P : differentialOperators k R) x, f (P • x) = P • f x := by
    refine c.differentialFrame.map_smul_of_generators f (fun r x => h.map_smul_left r x _) ?_
    intro i x
    have h₀ : c.differentialFrame.op i • (1 : functionsOf (k := k) R) = 0 :=
      (c.deriv i).map_one_eq_zero
    refine ((h.leibniz (P := c.differentialFrame.op i) (fun a b => (c.deriv i).leibniz a b) x
      (1 : R)).trans ?_).symm
    exact (congrArg (_ + τ x ·) h₀).trans ((congrArg (_ + ·) (map_zero (τ x))).trans (add_zero _))
  have hb : Function.Bijective f := by
    obtain ⟨e, he⟩ := h.exists_equiv
    let l : R ≃ₗ[R] functionsOf (k := k) R := { AddEquiv.refl R with map_smul' := fun _ _ => rfl }
    have hl : ⇑f = e ∘ (TensorProduct.congr (.refl R M) l) ∘ (TensorProduct.rid R M).symm :=
      funext fun x => ((congrArg e (TensorProduct.congr_tmul _ _ _ _)).trans (he x (1 : R))).symm
    exact hl ▸ e.bijective.comp ((LinearEquiv.bijective _).comp (LinearEquiv.bijective _))
  let e : M ≃ₗ[differentialOperators k R] T :=
    LinearEquiv.ofBijective { f with map_smul' := hf } hb
  exact ⟨e.toModuleIso, fun _ => rfl⟩

end Product

namespace Transforms.Crystals

variable {k : Type u} [Field k] [CharZero k]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {B : CommAlgCat.{u} k} [Algebra.Smooth k B] {n : ℕ}

/-- The complexes of the shifts of a crystal. -/
theorem nonempty_affineComplex_shift (M : Crystals (affinePoints B)) (m : ℤ) :
    Nonempty ((affineComplex B).obj (M⟦m⟧) ≅ ((affineComplex B).obj M)⟦m⟧) := by
  let E : DerivedCategory (ModuleCat.{u} (differentialOperators k B)) ⥤
    StableHomotopy (Prestack.isStableCategory_qcoh (affinePoints B).deRham) := crystal k B
  have : E.IsEquivalence := isEquivalence_crystal k B
  let T := Crystals.toStable (affinePoints B)
  obtain ⟨j⟩ := nonempty_crystal_shift_iso k B ((affineComplex B).obj M) m
  exact ⟨E.inv.mapIso ((T.commShiftIso m).app M ≪≫ (shiftFunctor _ m).mapIso
    (E.asEquivalence.counitIso.app (T.obj M)).symm ≪≫ j.symm) ≪≫
      E.asEquivalence.unitIso.symm.app _⟩

/-- The complexes of the shifts of the unit. -/
theorem nonempty_affineComplex_unit (c : CoordinateSystem k B (Fin n)) (m : ℤ) :
    Nonempty ((affineComplex B).obj ((𝟙_ (Crystals (affinePoints B)))⟦m⟧) ≅
      (singleFunctor _ (-m)).obj (functionsOf (k := k) B)) := by
  obtain ⟨i⟩ := nonempty_moduleCrystal_functions_iso B c
  obtain ⟨j⟩ := nonempty_affineComplex_shift (𝟙_ (Crystals (affinePoints B))) m
  obtain ⟨a⟩ := nonempty_chartComplex_moduleCrystal B
  obtain ⟨b⟩ := nonempty_chartComplex_universalPoint B
  let s := ((DerivedCategory.singleFunctors _).shiftIso m (-m) 0 (add_neg_cancel m)).app
    (functionsOf (k := k) B)
  exact ⟨j ≪≫ (shiftFunctor _ m).mapIso ((affineComplex B).mapIso i.symm ≪≫ b.symm.app _ ≪≫
    a.app (functionsOf (k := k) B)) ≪≫ s⟩

section Products

attribute [local instance] SmoothCrystals.functionsModule

/-- **Cohomology of products with a crystal that is a projective module** in one degree, on a smooth
affine scheme. -/
theorem exists_affineProducts (c : CoordinateSystem k B (Fin n)) {K : Crystals (affinePoints B)}
    {N : ModuleCat.{u} (differentialOperators k B)} (hN : Module.Projective B N) {d : ℤ}
    (β : (affineComplex B).obj K ≅ (singleFunctor _ d).obj N) {i i' : ℤ} (hi : i' + d = i) :
    ∃ τ : ∀ F : Crystals (affinePoints B), (affineCohomology B i').obj F →+ N →+
        (affineCohomology B i).obj (K ⊗ F),
      (∀ {F F' : Crystals (affinePoints B)} (g : F ⟶ F') x (y : N),
        (affineCohomology B i).map (K ◁ g) (τ F x y) =
          τ F' ((affineCohomology B i').map g x) y) ∧
      ∀ F, IsOperatorProduct (τ F) := by
  let X := affinePoints B
  let w := universalPoint B
  obtain ⟨θ⟩ := nonempty_chartComplex_universalPoint B
  let M : Discrete PUnit.{1} ⥤ Crystals X := Functor.fromPUnit K
  let κ : Discrete PUnit.{1} ⥤ ModuleCat.{u} (differentialOperators k (X.p.obj w)) :=
    Functor.fromPUnit N
  let β' : M ⋙ toStable X ⋙ chartComplex w ≅
      κ ⋙ singleFunctor (ModuleCat.{u} (differentialOperators k (X.p.obj w))) d :=
    Discrete.natIso fun _ => θ.app K ≪≫ β
  obtain ⟨τ, hτ, hτ'⟩ := exists_tensorProducts (X := X) (w := w) c (M := M) (κ := κ)
    (fun _ => hN) β' hi
  let t (l : ℤ) : pointCohomology w l ≅ affineCohomology B l :=
    Functor.isoWhiskerRight θ (DerivedCategory.homologyFunctor _ l)
  refine ⟨fun F => (AddMonoidHom.compHom ((t i).hom.app (K ⊗ F)).hom.toAddMonoidHom).comp
    ((τ ⟨⟨⟩⟩ F).comp ((t i').inv.app F).hom.toAddMonoidHom), fun {F F'} g x y => ?_, fun F =>
      (hτ' ⟨⟨⟩⟩ F).congr ((t i').symm.app F) (Iso.refl N) ((t i).app (K ⊗ F)) fun _ _ => rfl⟩
  have h' : K ◁ g = M.map (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1})) ⊗ₘ g := (id_tensorHom K g).symm
  have h₁ := ConcreteCategory.congr_hom ((t i).hom.naturality (K ◁ g))
    (τ ⟨⟨⟩⟩ F ((t i').inv.app F x) y)
  have h₂ := ConcreteCategory.congr_hom ((t i').inv.naturality g) x
  have h₃ := hτ (𝟙 (⟨⟨⟩⟩ : Discrete PUnit.{1})) g ((t i').inv.app F x) y
  refine h₁.symm.trans (congrArg ((t i).hom.app (K ⊗ F')) ?_)
  exact (congrArg (fun φ => (pointCohomology w i).map φ (τ ⟨⟨⟩⟩ F ((t i').inv.app F x) y))
    h').trans (h₃.trans (congrArg (fun z => τ ⟨⟨⟩⟩ F' z y) h₂.symm))

end Products

/-- **The cohomology modules of shifts** of crystals on a smooth affine scheme with coordinates. -/
theorem nonempty_shift_affineCohomology (c : CoordinateSystem k B (Fin n)) {m i j : ℤ}
    (h : i + m = j) : Nonempty (shiftFunctor (Crystals (affinePoints B)) m ⋙ affineCohomology B i ≅
      affineCohomology B j) := by
  let K : Crystals (affinePoints B) := (𝟙_ (Crystals (affinePoints B)))⟦m⟧
  obtain ⟨a⟩ := nonempty_affineComplex_unit c m
  obtain ⟨τ, hτ, hτ'⟩ := exists_affineProducts c (projective_functionsOf B) a (i := i) (i' := j)
    (by lia)
  choose e he using fun F => (hτ' F).exists_iso c
  let η : affineCohomology B j ≅ tensorLeft K ⋙ affineCohomology B i :=
    NatIso.ofComponents e fun {F F'} g => by
      ext x
      exact (he F' _).trans ((hτ g x (1 : B)).symm.trans
        (congrArg ((affineCohomology B i).map (K ◁ g)) (he F x).symm))
  obtain ⟨s⟩ := nonempty_tensorRight_shift_iso (affinePoints B) m
  exact ⟨Functor.isoWhiskerRight (s.symm ≪≫ (BraidedCategory.tensorLeftIsoTensorRight _).symm)
    (affineCohomology B i) ≪≫ η.symm⟩

end Transforms.Crystals

end SatakeTheory
