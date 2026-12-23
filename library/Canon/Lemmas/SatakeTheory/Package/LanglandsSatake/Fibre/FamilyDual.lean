import Canon.Lemmas.ClassicalLanglands.SixOperations.DualityShift
import Canon.Lemmas.ClassicalLanglands.SixOperations.OpenExtensionHolonomic
import Canon.Lemmas.ClassicalLanglands.SixOperations.Proper.HolonomicFamily
import Canon.Lemmas.ClassicalLanglands.SixOperations.ShriekPullbackTriangulated
import Canon.Lemmas.ClassicalLanglands.SixOperations.SmoothRelativeShift
import Canon.Lemmas.LanglandsSatake.Exact.DualityDegree
import Canon.Lemmas.SatakeTheory.Package.ClassicalLanglands.SixOperations.DualityProjection
import Mathlib.AlgebraicGeometry.ProjectiveSpectrum.Scheme

/-!
# The dual of a family on a fibre

Let `M` be, over an open `W` of `T`, the direct image along a closed immersion of `q^! K` with `q`
smooth of relative dimension `d` and `K` in degrees `≤ n`.  If the fibre `Z` of a family meets this
chart in a variety smooth of relative dimension `e` over the base of `q`, then over `W` the
extraordinary inverse image of the dual of `M` to `Z` is in degrees `≥ 2d - e - n`.  For a family
of modules over a line, where `n = d` and `e = d - 1`, this is the bound `1`, so that the family
has no quotient supported on the fibre.

## Main results

* `LanglandsSatake.isGE_duality_of_isLE`: duality turns upper bounds into lower bounds.
* `LanglandsSatake.nonempty_holDual_holPull_smooth_iso`: `D q^! ≅ q^! D [-2d]`.
-/

noncomputable section

universe w u

open AlgebraicGeometry CategoryTheory Limits Pretriangulated DerivedGeometry Opposite
  DerivedCategory ClassicalLanglands SatakePackage.ClassicalLanglands
  ClassicalLanglands.ProperComparison

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

variable {k : Type u} [Field k] [CharZero k]

/-- **Duality turns upper bounds into lower bounds.** The dual of a bounded complex with holonomic
cohomology in degrees `≤ b` is in degrees `≥ -b`. -/
theorem isGE_duality_of_isLE (X : Over (Spec (CommRingCat.of k))) [Smooth X.hom]
    [HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
    (A : DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X)))
    (hA : holonomicComplexes X A) (b : ℤ) [hb : A.IsLE b] :
    ((duality X).obj (op A)).IsGE (-b) := by
  let P : ObjectProperty (DerivedCategory (SheafOfModules.{u} (differentialOperatorSheaf X))) :=
    fun K => ((duality X).obj (op K)).IsGE (-b)
  have : P.IsClosedUnderIsomorphisms :=
    ⟨fun e (h : TStructure.t.IsGE _ _) => TStructure.t.isGE_of_iso
      ((duality X).mapIso e.symm.op) _⟩
  obtain ⟨⟨⟨a, ha⟩, -⟩, hH⟩ := hA
  refine prop_of_homology_mem_interval P (fun K hK => TStructure.t.isGE_of_isZero
      ((duality X).map_isZero hK.op) _) (fun T hT h₁ h₃ => ?_) IsHolonomicDModule
    (a := a) (b := b) (fun n _ hn M hM => ?_) A (hXb := hb) fun i _ _ => hH i
  · obtain ⟨_, hh⟩ := exists_distinguished_duality_map X hT
    exact TStructure.t.isGE₂ _ hh _ h₃ h₁
  · let M₀ := (DerivedCategory.singleFunctor
      (SheafOfModules.{u} (differentialOperatorSheaf X)) 0).obj M
    have h₀ : ((duality X).obj (op M₀)).IsGE 0 :=
      (DerivedCategory.isGE_iff _ 0).2 fun i hi => isZero_homology_duality_single hM hi.ne
    obtain ⟨e⟩ := nonempty_iso_obj_shift (duality X) (exists_distinguished_duality_map X) M₀ (-n)
    let c := ((DerivedCategory.singleFunctors
      (SheafOfModules.{u} (differentialOperatorSheaf X))).shiftIso (-n) n 0 (by omega)).app M
    have := TStructure.t.isGE_shift ((duality X).obj (op M₀)) 0 (- -n) (-n) (by omega)
    have := TStructure.t.isGE_of_iso (e.symm ≪≫ (duality X).mapIso c.op.symm) (-n)
    exact TStructure.t.isGE_of_ge _ (-b) (-n) (by omega)

variable [∀ X : Over (Spec (CommRingCat.of k)),
    HasDerivedCategory.{w} (SheafOfModules.{u} (differentialOperatorSheaf X))]
  {P : HolonomicPreservation.{w} k}

/-- **Duality and smooth inverse image.** Along a map smooth of relative dimension `d` the dual of
`q^! K` is `q^!` of the dual of `K`, shifted by `-2d`. -/
theorem nonempty_holDual_holPull_smooth_iso [IsAlgClosed k] {X Y : SmoothVariety k} (q : X ⟶ Y)
    (d : ℕ) [SmoothOfRelativeDimension d q.hom.left] (K : Hol.{w} Y) :
    Nonempty ((P.holDual X).obj (op ((P.holPull q).obj K)) ≅
      ((P.holPull q).obj ((P.holDual Y).obj (op K)))⟦-(2 * (d : ℤ))⟧) := by
  have := X.property.1
  have := X.property.2.1
  have := X.property.2.2
  have := Y.property.1
  have := Y.property.2.1
  have := Y.property.2.2
  obtain ⟨c⟩ := nonempty_duality_derivedInverseImage_iso_of_smoothOfRelativeDimension q.hom d
  let s := shriekPullbackSmoothIso q.hom d
  exact ⟨(holonomicComplexes X.obj).fullyFaithfulι.preimageIso
    ((duality X.obj).mapIso (s.app K.obj).symm.op ≪≫
      (dualityShiftIso X.obj (d : ℤ)).app (op _) ≪≫
      (shiftFunctor _ (-(d : ℤ))).mapIso (c.app (op K)).symm ≪≫
      (shiftFunctorAdd' _ (d : ℤ) (-(2 * (d : ℤ))) (-(d : ℤ)) (by ring)).app _ ≪≫
      (shiftFunctor _ (-(2 * (d : ℤ)))).mapIso (s.app _).symm ≪≫
      (((holonomicComplexes X.obj).ι.commShiftIso (-(2 * (d : ℤ)))).app
        ((P.holPull q).obj ((P.holDual Y).obj (op K)))).symm)⟩

end SatakePackage.LanglandsSatake

end
