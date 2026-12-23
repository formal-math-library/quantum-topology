import Canon.Lemmas.ClassicalLanglands.DModule.StructureEndomorphisms
import Canon.Lemmas.FurtherTheory.ProjectiveLine.Points
import Canon.Lemmas.SatakeTheory.IndProper.DeRhamSymmetry

/-!
# Top cohomology

On a smooth proper scheme of pure dimension `d` whose global functions are the constants the de Rham
cohomology in degree `2 d` is a line, for instance the second cohomology of the projective line.

## Main results

* `SatakeTheory.finrank_ext_top`: the general case.
* `SatakeTheory.finrank_ext_projectiveLine`: the projective line.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry ClassicalLanglands

namespace SatakeTheory

attribute [local instance] SheafOfModules.hasExt sectionsAlgebra

variable {k : Type u} [Field k] [CharZero k]

/-- **The top cohomology is a line** when the global functions are the constants. -/
theorem finrank_ext_top (X : Over (Spec (CommRingCat.of k))) (d : ℕ)
    [SmoothOfRelativeDimension d X.hom] [IsProper X.hom] [Nontrivial Γ(X.left, ⊤)]
    (hX : Function.Surjective (algebraMap k Γ(X.left, ⊤))) :
    Module.finrank k (Ext (structureModule X) (structureModule X) (2 * d)) = 1 := by
  let e : k ≃ₗ[k] (structureModule X ⟶ structureModule X) :=
    LinearEquiv.ofBijective (LinearMap.toSpanSingleton k _ (𝟙 _))
      (bijective_smul_id_structureModule hX)
  rw [← finrank_ext_symm X d (zero_add _)]
  exact ((Ext.linearEquiv₀ (R := k)).trans e.symm).finrank_eq.trans (Module.finrank_self k)

variable (k) in
/-- **The second cohomology of the projective line is a line.** -/
theorem finrank_ext_projectiveLine :
    Module.finrank k (Ext (structureModule (projectiveLine k))
      (structureModule (projectiveLine k)) 2) = 1 := by
  have h := projectiveLine.bijective_appTop k
  have : Nontrivial Γ(Spec (CommRingCat.of k), ⊤) :=
    (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.toEquiv.nontrivial
  have : Nontrivial Γ((projectiveLine k).left, ⊤) := h.1.nontrivial
  refine finrank_ext_top (projectiveLine k) 1 ?_
  have h' := h.2.comp (Scheme.ΓSpecIso (CommRingCat.of k)).commRingCatIsoToRingEquiv.symm.surjective
  refine (congrArg Function.Surjective (funext fun a => ?_)).mpr h'
  exact ConcreteCategory.congr_hom (Scheme.Hom.app_eq_appLE (U := ⊤) (projectiveLine k).hom).symm
    ((Scheme.ΓSpecIso (CommRingCat.of k)).inv a)

end SatakeTheory

end
