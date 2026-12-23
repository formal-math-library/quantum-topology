import Canon.Lemmas.ClassicalLanglands.Connection.GlobalGenerator
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Weil.Sheaf.LineGenerators
import Canon.Lemmas.StatementNotions.AmpleGenerator.Sections

/-!
# The restriction of sections of a line bundle on a stack

A map of the stack restricts the sections of a module on the base of its target to the base of its
source. Restrictions of generators of a line bundle are generators.

## Main definitions

* `StatementNotions.restrictSection`: the restriction of sections along a map of the stack.

## Main results

* `StatementNotions.restrictSection_comp`: restrictions along a composite.
* `StatementNotions.isGenerator_restrictSection`: restrictions of generators.
-/

noncomputable section

universe u v w

open CategoryTheory Limits AlgebraicGeometry StackModule

namespace StatementNotions

open Scheme.Modules hiding pullback

section Scheme

variable {S T : Scheme.{u}} {M N : T.Modules} {e : Γ(M, ⊤)}

/-- An isomorphism takes generators to generators. -/
theorem isGenerator_app (φ : M ⟶ N) [IsIso φ] (he : IsGenerator M e) :
    IsGenerator N (φ.app ⊤ e) := fun V hV => by
  have : IsIso (φ.app V) := Scheme.Modules.Hom.isIso_iff_isIso_app.1 inferInstance V
  convert (ConcreteCategory.bijective_of_isIso (φ.app V)).comp (he V hV) using 1
  funext r
  exact (congrArg (r • ·) (res_app φ hV e)).trans (φ.app_smul r _).symm

/-- Inverse images of sections along a composite. -/
theorem pullbackComp_inv_pullbackSection {X : Scheme.{u}} {f : S ⟶ T} {g : T ⟶ X} {h : S ⟶ X}
    (e : h = f ≫ g) (M : X.Modules) {U : X.Opens} {V : T.Opens} {W : S.Opens} (hV : V ≤ g ⁻¹ᵁ U)
    (hW : W ≤ f ⁻¹ᵁ V) (hU : W ≤ h ⁻¹ᵁ U) (x : Γ(M, U)) :
    ((pullbackComp f g).inv.app M).app W
      (((pullbackCongr e).hom.app M).app W (pullbackSectionHom h M hU x)) =
        pullbackSectionHom f _ hW (pullbackSectionHom g M hV x) := by
  rw [pullbackCongr_hom_pullbackSection]
  refine (congrArg (((pullbackComp f g).inv.app M).app W)
    (pullbackComp_hom_pullbackSection f g M hV hW x).symm).trans ?_
  exact congr(($((pullbackComp f g).hom_inv_id_app M)).app W $(rfl))

/-- The constant function one, as a section of the structure sheaf. -/
def oneSection (X : Scheme.{u}) : Γ(structureModule X, ⊤) :=
  (1 : Γ(X, ⊤))

theorem isGenerator_oneSection (X : Scheme.{u}) : IsGenerator (structureModule X) (oneSection X) :=
  isGenerator_one ⊤

variable {X Z : Scheme.{u}} (φ : X ⟶ S)

/-- The map of global sections given by a map from an inverse image. -/
def sectionMap {M : S.Modules} {N : X.Modules}
    (m : (Scheme.Modules.pullback φ).obj M ⟶ N) (x : Γ(M, ⊤)) : Γ(N, ⊤) :=
  m.app ⊤ (pullbackSectionHom φ M (V := ⊤) le_rfl x)

/-- The comparison of inverse images takes a section pulled back in two steps to the one pulled back
at once. -/
theorem sectionMap_comp {q : S ⟶ Z} {q' : X ⟶ Z} (w : φ ≫ q = q') (M : Z.Modules) (x : Γ(M, ⊤)) :
    sectionMap φ ((pullbackComp φ q).hom.app M ≫ (pullbackCongr w).hom.app M)
      (pullbackSectionHom q M (V := ⊤) le_rfl x) = pullbackSectionHom q' M (V := ⊤) le_rfl x := by
  subst w
  exact pullbackComp_hom_pullbackSection φ q M (W := ⊤) (U := ⊤) (V := ⊤) le_rfl le_rfl x

end Scheme

variable {B : Scheme.{u}} {Y : Type w} [Category.{v} Y] {π : Y ⥤ Over B} {L L' : StackModule π}
  {a b c : Y} (f : a ⟶ b)

variable (L) in
/-- The restriction of the sections on the base of an object along a map. -/
def restrictSection (x : Γ(L.obj b, ⊤)) : Γ(L.obj a, ⊤) :=
  sectionMap (π.map f).left (L.map f) x

/-- The restriction along an identity. -/
theorem restrictSection_id (hL : L.IsLineBundle) (x : Γ(L.obj a, ⊤)) :
    restrictSection L (𝟙 a) x = x :=
  map_id_app hL rfl le_rfl x

/-- The restriction along a composite. -/
theorem restrictSection_comp (hL : L.IsLineBundle) (g : b ⟶ c) (x : Γ(L.obj c, ⊤)) :
    restrictSection L (f ≫ g) x = restrictSection L f (restrictSection L g x) :=
  map_comp_app hL f g rfl le_rfl le_rfl le_rfl x

/-- The restriction of a multiple. -/
theorem restrictSection_smul (r : Γ((π.obj b).left, ⊤)) (x : Γ(L.obj b, ⊤)) :
    restrictSection L f (r • x) = (π.map f).left.appTop r • restrictSection L f x := by
  rw [Scheme.Hom.appTop, Scheme.Hom.app_eq_appLE]
  exact (congrArg ((L.map f).app ⊤) (pullbackSection_smul _ _ r x)).trans (Hom.app_smul _ _ _)

/-- The restriction of a product. -/
theorem restrictSection_tmul (x : Γ(L.obj b, ⊤)) (y : Γ(L'.obj b, ⊤)) :
    restrictSection (L.tensor L') f (tmul x y) =
      tmul (restrictSection L f x) (restrictSection L' f y) := by
  have h : ∀ (N : StackModule π) (z : Γ(N.obj b, ⊤)), restrictSection N f z =
      (N.map f).app ⊤ (pullbackSec (π.map f).left _ ⊤ z) := fun N _ =>
    congrArg ((N.map f).app ⊤) (res_self _)
  exact (h _ _).trans ((tensor_map_pullbackSec L L' f (U := ⊤) x y).trans
    (congrArg₂ tmul (h L x).symm (h L' y).symm))

/-- The restriction of a section of a constant module. -/
theorem restrictSection_const (M : B.Modules) [M.IsQuasicoherent] (x : Γ(M, ⊤)) :
    restrictSection (const π M) f (pullbackSectionHom (π.obj b).hom M (V := ⊤) le_rfl x) =
      pullbackSectionHom (π.obj a).hom M (V := ⊤) le_rfl x :=
  sectionMap_comp _ _ M x

/-- Morphisms commute with restriction. -/
theorem restrictSection_naturality (α : L ⟶ L') (x : Γ(L.obj b, ⊤)) :
    restrictSection L' f ((α.app b).app ⊤ x) = (α.app a).app ⊤ (restrictSection L f x) :=
  (congrArg ((L'.map f).app ⊤) (pullbackSection_naturality (α.app b) le_rfl x).symm).trans
    congr(($(α.naturality f)).app ⊤ (pullbackSectionHom (π.map f).left _ (V := ⊤) le_rfl x))

/-- Inverse images of generators are generators. -/
theorem isGenerator_restrictSection (_ : L.IsLineBundle) {a b : Y} (f : a ⟶ b)
    {e : Γ(L.obj b, ⊤)} (he : IsGenerator (L.obj b) e) :
    IsGenerator (L.obj a) (restrictSection L f e) :=
  isGenerator_app _ (he.pullback_top _)

end StatementNotions

end
