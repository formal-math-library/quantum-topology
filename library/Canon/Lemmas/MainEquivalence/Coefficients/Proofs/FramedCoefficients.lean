import Canon.Lemmas.MainEquivalence.Coefficients.Proofs.RegluedCoefficients
import Canon.Lemmas.MainEquivalence.Torsors.FibreProductBundles
import Canon.MainEquivalence.LinePush
import Canon.MainEquivalence.MovedCovector

/-!
# Coefficients at a bundle with a frame that a loop makes of another one

Let a loop change a bundle with a section on the disc into a bundle with a frame, over an affine
space. The coefficient at the changed bundle, integrated over the base, is the coefficient over the
ground field at every square root over the bundle with the frame.

## Main results

* `SatakeTheory.MainEquivalence.RegluedRoot.nonempty_coefficient_iso_of_frame`
* `SatakeTheory.MainEquivalence.RegluedRoot.nonempty_coefficient_iso_ofRoots`: the bundles of a
  constant type.
-/

noncomputable section

universe u

open CategoryTheory hiding inducedFunctor
open MonoidalCategory AlgebraicGeometry DerivedGeometry ClassicalLanglands LanglandsStatement
open LanglandsTheory.BunPicard MainEquivalence SatakeTheory.CoarseFunctor

namespace SatakeTheory.MainEquivalence.RegluedRoot

variable {k H : Type u} [Field k] [IsAlgClosed k] [CharZero k] [CommRing H] [HopfAlgebra k H]
  [Algebra.FinitePresentation k H] {X : Over (Spec (CommRingCat.of k))}
  [IsSmoothProjectiveCurve X.hom]
  [∀ (R : Type u) [CommRing R] [Algebra k R],
    HasDerivedCategory.{u} (ModuleCat.{u} (differentialOperators k R))]
  {x : Over.mk (𝟙 (Spec (CommRingCat.of k))) ⟶ X} {t : X.left.presheaf.stalk (ratPointImage x)}
  {ht : IsUniformizerAt x t} {L : StackLine (bunStack X (hopfGroup k H))}
  {E : OffPoint (hopfGroup k H) (pointCover ht)} [Algebra.Smooth k E.algebra]
  {g : (pointCover ht).meet.obj (.op E.algebra) ⟶ hopfGroup k H}
  (c : RegluedRoot L E (𝟙 E.algebra) g) [Algebra.Smooth k ((squareRootGerbe L).p.obj c.point)]

/-- **Coefficients at a changed bundle** on an affine space, integrated over the base, are
coefficients over the ground field at any square root over a bundle with a frame that is this
bundle. -/
theorem nonempty_coefficient_iso_of_frame {B : BunPoint X (hopfGroup k H)} {d : DiscFrame ht B}
    (m : d.offPoint ⟶ E.move g) (hm : IsIso m.map) {z : (squareRootGerbe L).obj}
    [Algebra.Smooth k ((squareRootGerbe L).p.obj z)] (i : B ⟶ (squareRootGerbeProj L).obj z)
    (hi : IsIso i.map) {n : ℕ}
    (σ : (squareRootGerbe L).p.obj z ≅ CommAlgCat.of k (MvPolynomial (Fin n) k)) (ψ : B.algebra) :
    Nonempty (ofHalfTwisted L ⋙ Joint.coefficient z (Algebra.ofId k _) (i.map ψ) ≅
      c.coefficient (m.map ψ) ⋙ Joint.exponentialTwist 0 ⋙
        Joint.directImage (Algebra.ofId k E.algebra)) := by
  let p := OffPoint.moveHom (E.toPush (𝟙 E.algebra)) (g := g) (h := g)
    ((congrArg (· ≫ g) ((pointCover ht).meet.map_id _)).trans (Category.id_comp g))
  let N := (Glueing.ofFrame (C := pointCover ht) B d.hom d.hom_proj).hom c.glueing (m ≫ p)
  have hN : N.map = m.map := Category.comp_id _
  have : IsIso N := isIso_of_map N (hN ▸ hm)
  let v : c.glueing.toBun ⟶ (squareRootGerbeProj L).obj z := inv N ≫ i
  have hv : N.map ≫ v.map = i.map := congrArg BunPoint.Hom.map (IsIso.hom_inv_id_assoc N i)
  have : IsIso N.map := hN ▸ hm
  have : IsIso (N.map ≫ v.map) := hv.symm ▸ hi
  have e : v.map (m.map ψ + 𝟙 E.algebra (0 : E.algebra)) = i.map ψ :=
    (congrArg v.map (add_zero (m.map ψ))).trans ((congrArg (fun φ => v.map (φ ψ)) hN.symm).trans
      (congrArg (fun φ => φ ψ) hv))
  exact e ▸ c.nonempty_coefficient_iso_directImage z σ v (IsIso.of_isIso_comp_left N.map v.map)
    (m.map ψ) 0

/-- **Coefficients of a constant type** at a bundle with a frame, on an affine space. -/
theorem nonempty_coefficient_iso_ofRoots {P M : Over (Spec (CommRingCat.of k))} [GrpObj P]
    [GrpObj M] {π : P ⟶ M} [IsMonHom π] [IsAffineHom M.hom] [Flat M.hom]
    [LocallyOfFinitePresentation M.hom] {j : P ⟶ hopfGroup k H} [IsMonHom j]
    {rt : BunPoint X P ⥤ (squareRootGerbe L).obj}
    (i : rt ⋙ (squareRootGerbeProj L).toFunctor ≅ inducedFunctor X j)
    {T : SchemeTorsor M (X ⊗ (algSpec (.of k)).obj (.op (.of k k)))}
    {ψ : ∀ E : BundlesOfType X π ⟨.of k k, T⟩, E.right.algebra}
    (hψ : ∀ {E E' : BundlesOfType X π ⟨.of k k, T⟩} (m : E ⟶ E'), m.right.map (ψ E) = ψ E')
    {b : BundlesOfType X π ⟨.of k k, T⟩} [Algebra.Smooth k
      ((squareRootGerbe L).p.obj ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).point.obj b))]
    {n : ℕ} (σ : b.right.algebra ≅ CommAlgCat.of k (MvPolynomial (Fin n) k))
    {d : DiscFrame ht ((inducedFunctor X j).obj b.right)} (m : d.offPoint ⟶ E.move g)
    (hm : IsIso m.map) {φ : E.algebra} (hφ : m.map (ψ b) = φ) :
    Nonempty ((CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).coefficient b ≅
      c.coefficient φ ⋙ Joint.exponentialTwist 0 ⋙
        Joint.directImage (Algebra.ofId k E.algebra)) := by
  subst hφ
  let e := (bunStack X (hopfGroup k H)).p.mapIso (i.app b.right)
  have h := c.nonempty_coefficient_iso_of_frame m hm
    (z := (CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).point.obj b) (i.inv.app b.right)
    (inferInstanceAs (IsIso e.inv)) (e ≪≫ σ) (ψ b)
  rwa [Subsingleton.elim (Algebra.ofId k _)
    (b.hom.map ≫ (CoefficientDatum.ofRoots i ⟨.of k k, T⟩ ψ hψ).toPoint b).hom] at h

end SatakeTheory.MainEquivalence.RegluedRoot

end
