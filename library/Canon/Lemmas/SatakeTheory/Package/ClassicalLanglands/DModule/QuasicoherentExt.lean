import Canon.ClassicalLanglands.DModule.Linear
import Canon.Lemmas.LanglandsStatement.Semipurity.FreeOnOpen
import Mathlib.AlgebraicGeometry.Morphisms.Smooth

/-!
# Extensions of quasi-coherent D-modules among all D-modules

On a smooth separated scheme of finite type over a field of characteristic zero, the extensions
of quasi-coherent D-modules in the category of quasi-coherent ones are those in the category of
all sheaves of D-modules. On an affine scheme a quasi-coherent module is a quotient of a free one,
which has no higher extensions by quasi-coherent modules; the direct image from an affine open
carries this to the scheme, and every injective quasi-coherent module is a summand of a sum of
such direct images.
-/

universe u

noncomputable section

open AlgebraicGeometry CategoryTheory Limits TopologicalSpace Opposite DerivedGeometry

open CategoryTheory.Abelian

namespace SatakePackage.ClassicalLanglands

set_option backward.isDefEq.respectTransparency false

set_option backward.isDefEq.respectTransparency.types false

/-- Sheaves of D-modules have enough injectives. -/
theorem enoughInjectives_differentialOperatorSheaf {k : Type u} [CommRing k]
    (X : Over (Spec (CommRingCat.of k))) :
    EnoughInjectives (SheafOfModules.{u} (differentialOperatorSheaf X)) :=
  have := SheafOfModules.isGrothendieckAbelian (differentialOperatorSheaf X)
  inferInstance

attribute [local instance] enoughInjectives_differentialOperatorSheaf

variable {k : Type u} [Field k] [CharZero k] {X : Over (Spec (CommRingCat.of k))}

section Unit

variable {T : TopCat.{u}} {R : Sheaf (Opens.grothendieckTopology T) RingCat.{u}}

/-- Maps out of the free module on one generator are the global sections. -/
theorem bijective_unit_hom_app_top (M : SheafOfModules.{u} R) :
    Function.Bijective fun f : SheafOfModules.unit R ⟶ M =>
      f.val.app (op (⊤ : Opens T)) (1 : R.obj.obj (op ⊤)) := by
  have key : (fun f : SheafOfModules.unit R ⟶ M =>
      f.val.app (op (⊤ : Opens T)) (1 : R.obj.obj (op ⊤))) =
      (fun s : M.sections => s.val (op ⊤)) ∘ M.unitHomEquiv := rfl
  rw [key]
  refine Function.Bijective.comp ⟨fun s t h => ?_, fun m => ?_⟩ M.unitHomEquiv.bijective
  · refine Subtype.ext (funext fun V => ?_)
    rw [← s.2 (homOfLE (le_top : V.unop ≤ ⊤)).op, ← t.2 (homOfLE (le_top : V.unop ≤ ⊤)).op]
    exact congrArg _ h
  · refine ⟨⟨fun V => M.val.map (homOfLE (le_top : V.unop ≤ ⊤)).op m, fun {V W} i => ?_⟩, ?_⟩
    · exact (congr((ConcreteCategory.hom $((M.val.presheaf.map_comp
        (homOfLE (le_top : V.unop ≤ ⊤)).op i))) m)).symm
    · exact congr((ConcreteCategory.hom $(M.val.presheaf.map_id (op ⊤))) m)

/-- The free module on the whole space is the free module on one generator. -/
def freeOnTopIso : SheafOfModules.freeOn R (⊤ : Opens T) ≅ SheafOfModules.unit R :=
  let e (M : SheafOfModules.{u} R) := (SheafOfModules.freeOnEquiv (R := R) ⊤ M).toEquiv.trans
    (Equiv.ofBijective _ (bijective_unit_hom_app_top M)).symm
  let e' (M : SheafOfModules.{u} R) := (e M).symm
  have he {M N : SheafOfModules.{u} R} (f : SheafOfModules.freeOn R ⊤ ⟶ M) (g : M ⟶ N) :
      e N (f ≫ g) = e M f ≫ g := by
    refine (bijective_unit_hom_app_top N).1 ?_
    refine (Equiv.apply_symm_apply (Equiv.ofBijective _ (bijective_unit_hom_app_top N)) _).trans ?_
    refine (SheafOfModules.freeOnEquiv_comp f g).trans ?_
    exact congrArg (g.val.app (op ⊤))
      (Equiv.apply_symm_apply (Equiv.ofBijective _ (bijective_unit_hom_app_top M)) _).symm
  Coyoneda.ext _ _ (fun {M} => e M) (fun {M} => e' M) (fun _ => (e _).symm_apply_apply _)
    (fun _ => (e _).apply_symm_apply _) fun {M N} f g => (e N).injective <| by
      rw [he, (e N).apply_symm_apply, (e M).apply_symm_apply]

end Unit

section Global

variable [Smooth X.hom] [IsSeparated X.hom] [QuasiCompact X.hom]

omit [CharZero k] in
/-- A scheme smooth and quasi-compact over a field is Noetherian. -/
theorem isNoetherian_left_of_smooth : IsNoetherian X.left :=
  have : LocallyOfFiniteType X.hom := inferInstance
  have : IsLocallyNoetherian X.left := LocallyOfFiniteType.isLocallyNoetherian X.hom
  have : CompactSpace X.left := QuasiCompact.compactSpace_of_compactSpace X.hom
  {}

end Global

end SatakePackage.ClassicalLanglands

end
