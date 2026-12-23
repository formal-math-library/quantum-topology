/-
Sections of inverse images of sheaves.
-/
import Canon.Lemmas.MicrolocalSheaf.Derived.StalkGerm

/-!
# Pulled back sections

The inverse image of a sheaf receives its sections; the germ of a pulled back section is the
pulled back germ, and sections with one germ at a point agree near it.

## Main results

* `FarTopology.SkeinFloer.pullSectionOn`, `FarTopology.SkeinFloer.germ_pullSectionOn`: pulled back
  sections and their germs.
* `FarTopology.SkeinFloer.exists_open_germ_eq`: equal germs spread out.
-/

universe u

open CategoryTheory TopologicalSpace Opposite TopCat TopCat.Sheaf.Microlocal

noncomputable section

namespace FarTopology.SkeinFloer

variable {R : Type u} [Ring R] {X Y : TopCat.{u}} (g : X ⟶ Y)

/-- The inverse image of a sheaf. -/
abbrev pulledSheaf (F : TopCat.Sheaf (ModuleCat.{u} R) Y) : TopCat.Sheaf (ModuleCat.{u} R) X :=
  (Sheaf.pullback (ModuleCat.{u} R) g).obj F

/-- A section pulled back to the inverse image sheaf. -/
def pullSectionOn (F : TopCat.Sheaf (ModuleCat.{u} R) Y) (U : Opens Y) :
    F.presheaf.obj (op U) ⟶
      (pulledSheaf g F).presheaf.obj (op ((Opens.map g).obj U)) :=
  ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) g).unit.app F).hom.app (op U)

/-- The germ of a pulled back section is the pulled back germ. -/
theorem germ_pullSectionOn (F : TopCat.Sheaf (ModuleCat.{u} R) Y) (U : Opens Y)
    (s : F.presheaf.obj (op U)) (z : X) (hz : g z ∈ U) :
    (pulledSheaf g F).presheaf.germ ((Opens.map g).obj U) z hz
        (pullSectionOn g F U s) =
      pullbackStalkHom g F z (F.presheaf.germ U (g z) hz s) :=
  (ConcreteCategory.congr_hom (germ_stalkTranspose
    ((Sheaf.pullbackPushforwardAdjunction (ModuleCat.{u} R) g).unit.app F).hom z U hz) s).symm

/-- Sections with equal germs at a point have equal germs at the nearby points. -/
theorem exists_open_germ_eq {G : TopCat.Sheaf (ModuleCat.{u} R) X} {U V : Opens X} {z : X}
    (hU : z ∈ U) (hV : z ∈ V) {s : G.presheaf.obj (op U)} {t : G.presheaf.obj (op V)}
    (h : G.presheaf.germ U z hU s = G.presheaf.germ V z hV t) :
    ∃ W : Opens X, z ∈ W ∧ ∃ (h₁ : W ≤ U) (h₂ : W ≤ V), ∀ z' (hz' : z' ∈ W),
      G.presheaf.germ U z' (h₁ hz') s = G.presheaf.germ V z' (h₂ hz') t := by
  obtain ⟨W, hW, i₁, i₂, heq⟩ := G.presheaf.germ_eq z hU hV s t h
  refine ⟨W, hW, i₁.le, i₂.le, fun z' hz' => ?_⟩
  rw [← G.presheaf.germ_res_apply i₁ z' hz', ← G.presheaf.germ_res_apply i₂ z' hz', heq]

end FarTopology.SkeinFloer
