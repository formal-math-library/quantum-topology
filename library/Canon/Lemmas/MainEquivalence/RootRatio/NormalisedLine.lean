import Canon.Lemmas.ClassicalLanglands.BasicLineBundle.TensorPowClass
import Canon.Lemmas.ClassicalLanglands.DetCohomology.Sheaf.Generators
import Canon.Lemmas.ClassicalLanglands.SquareRoot.BunNormalised
import Canon.Lemmas.MainEquivalence.LeviTwist.SectionsLine
import Canon.Lemmas.MainEquivalence.RootRatio.DetValues

/-!
# Normalised determinant lines of representations

The normalised determinant bundle of a representation is that of the determinants of cohomology
`D(V_P ⊗ N)` times a fixed line, a vector space of dimension one over the ground field.  So the
lines of their sections are isomorphic.

## Main results

* `MainEquivalence.RootRatio.nonempty_iso_structureModule`: lines on a point are trivial.
* `MainEquivalence.nonempty_iso_repDetLine`: the two lines on the stack of bundles.
-/

noncomputable section

universe u

open CategoryTheory AlgebraicGeometry ClassicalLanglands LanglandsStatement
open AlgebraicGeometry.StackModule
open ClassicalLanglands.CurveBridge (exists_frame_fin)

namespace MainEquivalence

/-- On a scheme with one point every line bundle is trivial. -/
theorem RootRatio.nonempty_iso_structureModule {Y : Scheme.{u}} [Subsingleton Y] [Nonempty Y]
    {M : Y.Modules} (hM : Scheme.Modules.IsLocallyFreeOfRank 1 M) :
    Nonempty (M ≅ Scheme.Modules.structureModule Y) := by
  obtain ⟨U, hx, e, he⟩ := exists_frame_fin hM (Classical.arbitrary Y)
  obtain rfl : U = ⊤ := top_unique fun y _ => Subsingleton.elim (Classical.arbitrary Y) y ▸ hx
  have he' : Scheme.Modules.IsGenerator M (e 0) := by
    refine Scheme.Modules.isGenerator_iff_isFrame.2 ?_
    rwa [show (fun _ : Fin 1 => e 0) = e from funext fun i => congrArg e (Subsingleton.elim _ _)]
  obtain ⟨i, -⟩ := Scheme.Modules.existsUnique_iso_of_generators
    (V := fun _ : Unit => (⊤ : Y.Opens)) (e := fun _ => e 0) iSup_const (fun _ => he')
    (fun _ => Scheme.Modules.isGenerator_iff_isFrame.2 (Scheme.Modules.isFrame_structureModule ⊤))
    fun _ _ x hx => ⟨_, le_rfl, 1, hx, (one_smul _ _).symm, (one_smul _ _).symm⟩
  exact ⟨i⟩

variable {k : Type u} [Field k] [IsAlgClosed k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSmoothProjectiveCurve X.hom] (V : FDComod.{u, u} k H)

/-- **The normalised determinant line** of a representation is isomorphic to that of the
determinants of cohomology. -/
theorem nonempty_iso_repDetLine {N : X.left.Modules} (hN : N.IsVectorBundle) :
    Nonempty (StackLine.Iso (sectionsLine (Bun.isLineBundle_normalisedDet (C := X) V hN))
      (RootRatio.repDetLine V hN)) := by
  have hD := (Bun.repFamily V hN).isLineBundle_detModule (DetCohomology.detBaseChangeData X.hom)
  have h : (Bun.isLineBundle_normalisedDet (C := X) V hN).class = hD.class := by
    have : Subsingleton (Spec (CommRingCat.of k)) :=
      inferInstanceAs (Subsingleton (PrimeSpectrum k))
    have : Nonempty (Spec (CommRingCat.of k)) := inferInstanceAs (Nonempty (PrimeSpectrum k))
    obtain ⟨i⟩ := RootRatio.nonempty_iso_structureModule (Bun.isLocallyFreeOfRank_trivialDet V hN)
    rw [Bun.class_normalisedDet, constClass_congr _ (isLocallyFreeOfRank_one_structureModule _) i,
      constClass_structureModule, inv_one, mul_one]
    exact (rfl : Bun.repClass X hN V = _)
  obtain ⟨i⟩ := (IsLineBundle.class_eq_iff _ hD).1 h
  exact ⟨LeviTwist.sectionsIso _ hD i⟩

end MainEquivalence
