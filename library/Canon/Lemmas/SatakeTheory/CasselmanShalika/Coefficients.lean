import Canon.Lemmas.ClassicalLanglands.ExponentialTwist.Cohomology
import Canon.Lemmas.LanglandsSatake.AmbientVariety
import Canon.Lemmas.SatakeTheory.ArcOrbits.ArcLoops
import Canon.Lemmas.SatakeTheory.Existence.OneLabel.JetWindows

/-!
# Twisted cohomology along families of loops

Let a family of loops of a level over a smooth algebra `R` be given and a function on `Spec R`.  The
inverse image along the family of a complex on the lattices of this level, twisted by the
exponential of the function, has a de Rham cohomology.  The families of interest are those of the
loops `t^(-l - κ) n t^l` for the arcs `n` in the unipotent radical modulo the deep ones.

## Main definitions

* `SatakeTheory.algebraVariety`, `SatakeTheory.algebraFunction`: the spectrum of a smooth algebra.
* `SatakeTheory.coefficient`: the twisted cohomology along a family of loops.
* `HopfAlgebra.BorelTorus.movedArc`: the loops `t^(-l - κ) n t^l`.
* `HopfAlgebra.BorelTorus.IsFar`: these loops give all points of an orbit in the closure of another.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory DerivedGeometry ClassicalLanglands HopfAlgebra
  ClassicalLanglands.ProperComparison LanglandsSatake LanglandsStatement Opposite
open SatakeTheory.OneLabel (HasLevel loopPointOver)

namespace SatakeTheory

variable {k : Type u} [Field k]

/-- The spectrum of a smooth algebra, as a variety. -/
abbrev algebraVariety (R : CommAlgCat.{u} k) [Algebra.Smooth k R] : SmoothVariety k :=
  ⟨(algSpec (.of k)).obj (op R), by
    refine ⟨?_, ?_, ?_⟩
    · change Smooth (Spec.map (CommRingCat.ofHom (algebraMap k R)))
      rw [HasRingHomProperty.Spec_iff (P := @Smooth.{u})]
      exact RingHom.smooth_algebraMap.2 inferInstance
    · exact inferInstanceAs (IsSeparated (Spec.map (CommRingCat.ofHom (algebraMap k R))))
    · exact inferInstanceAs (QuasiCompact (Spec.map (CommRingCat.ofHom (algebraMap k R))))⟩

/-- The functions on an affine space. -/
abbrev affineAlgebra (k : Type u) [Field k] (n : ℕ) : CommAlgCat.{u} k :=
  .of k (MvPolynomial (Fin n) k)

instance (n : ℕ) : Algebra.Smooth k (affineAlgebra k n) where
  formallySmooth := inferInstanceAs (Algebra.FormallySmooth k (MvPolynomial (Fin n) k))
  finitePresentation := inferInstanceAs (Algebra.FinitePresentation k (MvPolynomial (Fin n) k))

variable {R S : CommAlgCat.{u} k} [Algebra.Smooth k R] [Algebra.Smooth k S]

/-- The map of spectra of a map of smooth algebras. -/
abbrev algebraVarietyMap (f : R ⟶ S) : algebraVariety S ⟶ algebraVariety R :=
  ObjectProperty.homMk ((algSpec (.of k)).map f.op)

/-- An element of an algebra, as a function on its spectrum. -/
def algebraFunction (F : R) : Γ((algebraVariety R).obj.left, ⊤) :=
  (Scheme.ΓSpecIso (CommRingCat.of R)).inv.hom F

theorem pullFunction_algebraFunction (f : R ⟶ S) (F : R) :
    pullFunction (algebraVarietyMap f) (algebraFunction F) = algebraFunction (f F) :=
  congrArg (fun g => g.hom F)
    (Scheme.ΓSpecIso_inv_naturality (CommRingCat.ofHom f.hom.toRingHom)).symm

variable [CharZero k]
  [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {Q : HolonomicPreservation.{w} k} (E : ExponentialTwists Q) {H : Type u} [CommRing H]
  [HopfAlgebra k H] {ρ : MatrixRealisation k H} {N : ℕ}

/-- **The twisted cohomology of complexes along a family of loops.** -/
def coefficient (F : R) {x : LoopGroup k H R} (hx : HasLevel ρ N x) :
    Hol.{w} (ambientVariety ρ N) ⥤ Hol.{w} (point (k := k)) :=
  Q.holPull (X := algebraVariety R) (ObjectProperty.homMk (loopPointOver hx)) ⋙
    E.twist (algebraVariety R) (algebraFunction F) ⋙ Q.holPush (toPoint (algebraVariety R))

end SatakeTheory

namespace HopfAlgebra.BorelTorus

open PositiveGradedBialgebra

variable {k H X : Type u} [Field k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X] (P : BorelTorus k H X)
  [P.radical.IsHopfIdeal k] {R : CommAlgCat.{u} k}

/-- The loop `t^(-l - κ) n t^l` of an arc `n` in the unipotent radical. -/
def movedArc (l κ : X →+ ℤ) (n : Points k (H ⧸ P.radical) (PowerSeries R)) : LoopGroup k H R :=
  (pointsMap k H (LaurentSeries.mapCoeffAlgHom (Algebra.ofId k R)) (P.loopPoint (l + κ)))⁻¹ *
    P.arcLoop l n

attribute [local instance] zariskiTopologyPoints in
/-- The points of the orbit of `t^(-κ)` in the closure of the orbit of `t^ν` come from arcs. -/
def IsFar (l κ ν : X →+ ℤ) : Prop :=
  ∀ z ∈ P.semiInfiniteOrbit (-κ) ∩ closure (P.arcOrbit ν), ∃ n,
    loopQuotientPoint k H (.of k k) (P.movedArc (R := .of k k) l κ n) = z

end HopfAlgebra.BorelTorus

end
