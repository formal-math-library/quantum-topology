import Canon.Lemmas.LanglandsTheory.DetRatio.SquareRatioExists
import Canon.Lemmas.MainEquivalence.RootRatio.ClassLine
import Canon.Lemmas.MainEquivalence.RootRatio.DetValues
import Canon.Lemmas.MainEquivalence.RootRatio.TwistedMaps

/-!
# Scalars of maps of determinant lines on opens of the base

Two bundles that agree off a disc contain a common lattice.  Bases of the classes of the two modulo
the lattice identify the determinant lines of both with that of the lattice, so a map between the
values of the determinant line at the two bundles is a function on the base.

## Main definitions

* `MainEquivalence.RootRatio.frameLine`: the determinant line of a side and that of the lattice.
* `MainEquivalence.RootRatio.IsScalarAt`: the function on an open of the base.

## Main results

* `MainEquivalence.RootRatio.existsUnique_isScalarAt`: where there are resolutions, there is one.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory AlgebraicGeometry Opposite TopologicalSpace Module
open AlgebraicGeometry.DetCohomology AlgebraicGeometry.SchemeTorsor
open ClassicalLanglands hiding associatedBundle
open HopfAlgebra LanglandsStatement LanglandsSpectral LanglandsTheory

set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace MainEquivalence.RootRatio

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {V : FDComod.{u, u} k H} {R : CommAlgCat.{u} k} {c : DiscSquare H (X ⊗ testScheme R)}
  {U₀ U₁ : X.left.affineOpens} {g : Γ(X.left, U₀.1 ⊓ U₁.1)} {E F G : c.Side} {M M₁ M₂ p q : ℕ}
  {W : (testScheme R).left.affineOpens} (T : DiscTwist c g) (hcov : U₀.1 ⊔ U₁.1 = ⊤)
  (hF : E.IsLattice F V M M₁) (hG : E.IsLattice G V M M₂)

/-- **A basis of the classes identifies** the determinant line of a side with that of the
lattice. -/
abbrev frameLine (β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W)) :
    RepLine V g (sidePoint F) W →ₗ[Γ((testScheme R).left, W.1)]
      _root_.DetCohomology.detLine (twistedLatticeDiff E V M W g) :=
  classLine (twistedClasses T hcov hF) β

variable {L : StackLine (bunStack X (hopfGroup k H))} (ev : TwistedEval V g L)
  (β : Basis (Fin p) Γ((testScheme R).left, W.1) (ClassModule c E F V M W))
  (β' : Basis (Fin q) Γ((testScheme R).left, W.1) (ClassModule c E G V M W))
  (a : L.module (sideObj F) →ₗ[R] L.module (sideObj G))

/-- A function on an open of the base is the scalar of a map of values in two bases of classes. -/
def IsScalarAt (s : Γ((testScheme R).left, W.1)) : Prop :=
  ∀ x, frameLine T hcov hG β' (ev.eval (sidePoint G) W (a x)) =
    s • frameLine T hcov hF β (ev.eval (sidePoint F) W x)

/-- The value at a resolution of the lattice, additively. -/
abbrev frameValue (r : _root_.DetCohomology.Res (twistedLatticeDiff E V M W g)) :
    L.module (sideObj F) →+ Γ((testScheme R).left, W.1) :=
  ((_root_.DetCohomology.detLineEquiv r).toLinearMap ∘ₗ
    frameLine T hcov hF β).toAddMonoidHom.comp (ev.eval (sidePoint F) W)

/-- The values are semilinear. -/
theorem frameValue_smul (r : _root_.DetCohomology.Res (twistedLatticeDiff E V M W g)) (t : R)
    (x : L.module (sideObj F)) :
    frameValue T hcov hF ev β r (t • x) = openParam R W t * frameValue T hcov hF ev β r x :=
  (congrArg ((_root_.DetCohomology.detLineEquiv r).toLinearMap ∘ₗ frameLine T hcov hF β)
    ((ev.isSpanning (sidePoint F) W).1 t x)).trans (map_smul _ _ _)

/-- The values have no common zero. -/
theorem span_range_frameValue (r : _root_.DetCohomology.Res (twistedLatticeDiff E V M W g)) :
    Ideal.span (Set.range (frameValue T hcov hF ev β r)) = ⊤ :=
  span_range_comp (L := (_root_.DetCohomology.detLineEquiv r).toLinearMap ∘ₗ
      frameLine T hcov hF β) ((_root_.DetCohomology.detLineEquiv r).surjective.comp
    (bijective_classLine (twistedClasses T hcov hF) β).2) (ev.isSpanning (sidePoint F) W).2

/-- **Where there are resolutions there is exactly one scalar.** -/
theorem existsUnique_isScalarAt (b : _root_.DetCohomology.Res (repDiff V g (sidePoint F) W)) :
    ∃! s, IsScalarAt T hcov hF hG ev β β' a s := by
  obtain ⟨r⟩ := exists_res_of_classes (twistedClasses T hcov hF) b β
  have := invertible_sideModule F L
  obtain ⟨s, hs, hu⟩ := existsUnique_smul_eq (σ := openParam R W) (frameValue T hcov hF ev β r)
    ((frameValue T hcov hG ev β' r).comp a.toAddMonoidHom) (frameValue_smul T hcov hF ev β r)
    (fun t x => (congrArg (frameValue T hcov hG ev β' r) (a.map_smul t x)).trans
      (frameValue_smul T hcov hG ev β' r t (a x)))
    (span_range_frameValue T hcov hF ev β r) (1 : Γ((testScheme R).left, W.1))
  refine ⟨s, fun x => detLine_ext r ?_, fun s' hs' => hu s' fun x => ?_⟩
  · exact ((mul_one _).symm.trans (hs x).symm).trans (mul_comm _ _)
  · exact (mul_comm _ _).trans ((congrArg (fun z => z.1 r) (hs' x)).symm.trans (mul_one _).symm)

end MainEquivalence.RootRatio

end
