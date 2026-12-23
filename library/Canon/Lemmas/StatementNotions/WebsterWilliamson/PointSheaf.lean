import Canon.Lemmas.MicrolocalSheaf.Derived.SheafFunctors
import Mathlib.Algebra.Category.ModuleCat.Projective
import Mathlib.CategoryTheory.Adjunction.Additive
import Mathlib.CategoryTheory.Adjunction.FullyFaithful
import Mathlib.CategoryTheory.Preadditive.Projective.Basic
import Mathlib.CategoryTheory.Sites.ConstantSheaf
import Mathlib.Topology.Sheaves.Sheafify

/-!
# Sheaves on the point

On the point a sheaf is determined by its stalk.  So constant sheaves are fully faithful in their
value, and the constant sheaf with value the ring is projective.
-/

universe u

open CategoryTheory Limits TopologicalSpace TopCat.Sheaf.Microlocal Opposite

noncomputable section

namespace StatementNotions.WebsterWilliamson

variable {k : Type u} [CommRing k]

/-- On the point the germ of a section over the whole space determines the section. -/
theorem isIso_germ_point (F : TopCat.Presheaf (ModuleCat.{u} k) (TopCat.of PUnit.{u + 1})) :
    IsIso (F.germ ⊤ PUnit.unit trivial) := by
  let V : OpenNhds (X := TopCat.of PUnit.{u + 1}) PUnit.unit := ⟨⊤, trivial⟩
  have h (U : OpenNhds (X := TopCat.of PUnit.{u + 1}) PUnit.unit) : V = U :=
    Subtype.ext (Opens.ext (Set.eq_univ_of_forall fun _ ↦ U.2).symm)
  have hV : IsInitial V := IsInitial.ofUniqueHom (fun U ↦ eqToHom (h U)) fun _ _ ↦
    Subsingleton.elim _ _
  exact @isIso_ι_of_isTerminal _ _ _ _ _ (terminalOpOfInitial hV)
    ((OpenNhds.inclusion (X := TopCat.of PUnit.{u + 1}) PUnit.unit).op ⋙ F) _

/-- On the point a presheaf and its sheafification have the same sections. -/
theorem isIso_toSheafify_point (P : TopCat.Presheaf (ModuleCat.{u} k) (TopCat.of PUnit.{u + 1})) :
    IsIso ((toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1})) P).app (op ⊤)) := by
  have h := TopCat.Presheaf.stalkFunctor_map_germ (X := TopCat.of PUnit.{u + 1}) ⊤
    PUnit.unit trivial (toSheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1})) P)
  have h₁ := @IsIso.comp_isIso _ _ _ _ _ _ _ (isIso_germ_point P)
    (TopCat.Presheaf.stalkFunctor_map_unit_toSheafify_isIso PUnit.unit (ModuleCat.{u} k) P)
  have h₂ := isIso_germ_point
    (sheafify (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1})) P)
  exact @IsIso.of_isIso_comp_right _ _ _ _ _ _ _ h₂ (h ▸ h₁)

variable (k) in
/-- The constant sheaves on the point. -/
abbrev pointSheaf : ModuleCat.{u} k ⥤ TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of PUnit.{u + 1}) :=
  constantSheaf (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1})) (ModuleCat.{u} k)

variable (k) in
/-- The sections of sheaves on the point. -/
abbrev pointSections :
    TopCat.Sheaf (ModuleCat.{u} k) (TopCat.of PUnit.{u + 1}) ⥤ ModuleCat.{u} k :=
  (sheafSections (Opens.grothendieckTopology (TopCat.of PUnit.{u + 1}))
    (ModuleCat.{u} k)).obj (op ⊤)

/-- The sections of a sheaf on the point are its stalk. -/
def pointSectionsIso :
    pointSections k ≅ moduleStalk k (X := TopCat.of PUnit.{u + 1}) PUnit.unit :=
  NatIso.ofComponents (fun F ↦ @asIso _ _ _ _ _ (isIso_germ_point F.presheaf))
    (fun f ↦ (TopCat.Presheaf.stalkFunctor_map_germ (X := TopCat.of PUnit.{u + 1}) ⊤
      PUnit.unit trivial f.hom).symm)

instance : (pointSections k).PreservesEpimorphisms :=
  Functor.PreservesEpimorphisms.of_iso pointSectionsIso.symm

variable (k) in
/-- Constant sheaves on the point are left adjoint to sections. -/
def pointAdjunction : pointSheaf k ⊣ pointSections k :=
  constantSheafAdj _ _ isTerminalTop

instance : IsIso (pointAdjunction k).unit := by
  have (M : ModuleCat.{u} k) : IsIso ((pointAdjunction k).unit.app M) := by
    have := isIso_toSheafify_point ((Functor.const _).obj M)
    rw [pointAdjunction, constantSheafAdj, Adjunction.comp_unit_app]
    exact @IsIso.comp_isIso _ _ _ _ _ _ _ (by dsimp; infer_instance) this
  exact NatIso.isIso_of_isIso_app _

instance : (pointSheaf k).Full := (pointAdjunction k).full_L_of_isSplitEpi_unit_app

instance : (pointSheaf k).Faithful := (pointAdjunction k).faithful_L_of_mono_unit_app

instance : Projective ((pointSheaf k).obj (ModuleCat.of k k)) :=
  (pointAdjunction k).map_projective _ ((IsProjective.iff_projective k).1 inferInstance)

instance : (pointSections k).Additive where
  map_add := rfl

instance : (pointSheaf k).Additive := (pointAdjunction k).left_adjoint_additive

end StatementNotions.WebsterWilliamson
