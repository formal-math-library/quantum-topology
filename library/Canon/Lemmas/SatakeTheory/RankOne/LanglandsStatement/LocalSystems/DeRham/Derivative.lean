import Canon.Lemmas.LanglandsStatement.LocalSystems.DeRham.OneFormsFrame
import Canon.Lemmas.SatakeTheory.RankOne.ClassicalLanglands.CurveBridge.DifferentialFibre

/-!
# The covariant derivative as a map of modules over the constants

The one-forms with values in the associated bundle of a connection are the sections on the first
neighbourhood that vanish on the diagonal, a module on the base.  The covariant derivative sends
a section to the difference of its transported and its plain inverse image and satisfies the
Leibniz rule.

## Main definitions

* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.formsModule`: the one-forms as a module.
* `AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst.derivative`: the derivative into it.
-/

noncomputable section

universe u

open CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory TopologicalSpace Opposite
  AlgebraicGeometry AlgebraicGeometry.Scheme.diagonalNeighbourhood
open ClassicalLanglands hiding associatedBundle
open ClassicalLanglands.CurveBridge (IsFrame frameMap)

namespace SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

open SatakeTheory.RankOne _root_.AlgebraicGeometry.SchemeTorsor
  _root_.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

variable {k : Type u} [Field k] {H : Type u} [CommRing H] [HopfAlgebra k H]
  {X S : Over (Spec (CommRingCat.of k))} [IsSeparated X.hom]
  {P : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) (X ⊗ S)}
  (c : P.ConnectionAlongFst) {A : CommRingCat.{u}} (sA : S.left ⟶ Spec A)
  (V : FDComod.{u, u} k H)

variable (P) in
/-- The one-forms with values in the bundle, as a module. -/
@[reducible] def formsModule : (X ⊗ S).left.Modules :=
  Scheme.Modules.sectionKernel (bundleComparison (onDiagonal P) V) (firstFst X ▷ S).left

variable (P) in
/-- The module of one-forms over the constants. -/
def formsIso : (scalars sA).obj (formsModule P V) ≅ oneForms P sA V :=
  PreservesKernel.iso (scalars sA) _

/-- The covariant derivative into the module of one-forms. -/
def derivative : (scalars sA).obj (P.associatedBundle V) ⟶ (scalars sA).obj (formsModule P V) :=
  c.covariantDerivative sA V ≫ (formsIso P sA V).inv

/-- The derivative, seen on the neighbourhood, is the difference. -/
theorem derivative_comp_ι :
    c.derivative sA V ≫ (scalars sA).map (kernel.ι ((Scheme.Modules.pushforward
      (firstFst X ▷ S).left).map (bundleComparison (onDiagonal P) V))) = c.difference sA V := by
  rw [derivative, Category.assoc, formsIso]
  exact (congrArg (c.covariantDerivative sA V ≫ ·) (PreservesKernel.iso_inv_ι (scalars sA) _)).trans
    (kernel.lift_ι _ _ _)

/-- The transported inverse image of a section. -/
def transportSection {U : (X ⊗ S).left.Opens} (s : Γ(P.associatedBundle V, U)) :
    Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ U) :=
  ((P.pullback (firstFst X ▷ S)).associatedBundle V).presheaf.map
    (homOfLE (preimage_firstSnd_whisker U)).op (pullSection c.transport V s)

/-- The derivative of a section, on the neighbourhood. -/
def formValue {U : (X ⊗ S).left.Opens} : Γ(formsModule P V, U) →+
    Γ((P.pullback (firstFst X ▷ S)).associatedBundle V, (firstFst X ▷ S).left ⁻¹ᵁ U) :=
  ((kernel.ι ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
    (bundleComparison (onDiagonal P) V))).app U).hom

/-- The derivative on sections. -/
def derivativeApp (U : (X ⊗ S).left.Opens) :
    Γ(P.associatedBundle V, U) →+ Γ(formsModule P V, U) where
  toFun s := ((c.derivative sA V).hom.app (op U)).hom s
  map_zero' := map_zero ((c.derivative sA V).hom.app (op U)).hom
  map_add' a b := map_add ((c.derivative sA V).hom.app (op U)).hom a b

/-- The derivative is the transported inverse image less the plain one. -/
theorem formValue_derivativeApp {U : (X ⊗ S).left.Opens} (s : Γ(P.associatedBundle V, U)) :
    formValue V (c.derivativeApp sA V U s) = c.transportSection V s -
      pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V s :=
  LinearMap.congr_fun (congrArg (fun φ : (scalars sA).obj (P.associatedBundle V) ⟶
    neighbourhoodSheaf P sA V => (φ.hom.app (op U)).hom) (c.derivative_comp_ι sA V)) s

/-- The transport is semilinear along the second projection. -/
theorem transportSection_smul {U : (X ⊗ S).left.Opens} (a : Γ((X ⊗ S).left, U))
    (s : Γ(P.associatedBundle V, U)) :
    c.transportSection V (a • s) =
      (firstSnd X ▷ S).left.appLE U _ (preimage_firstSnd_whisker U) a •
        c.transportSection V s := by
  refine (congrArg _ (Scheme.Modules.Hom.app_smul (bundleComparison c.transport V) a s)).trans ?_
  exact ((P.pullback (firstFst X ▷ S)).associatedBundle V).map_smul
    (homOfLE (preimage_firstSnd_whisker U)) ((firstSnd X ▷ S).left.app U a) _

omit [IsSeparated X.hom] in
/-- The plain inverse image is semilinear along the first projection. -/
theorem pullSection_ofPullback_smul {U : (X ⊗ S).left.Opens} (a : Γ((X ⊗ S).left, U))
    (s : Γ(P.associatedBundle V, U)) :
    pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V (a • s) =
      (firstFst X ▷ S).left.appLE U _ le_rfl a •
        pullSection (MapOver.ofPullback P (firstFst X ▷ S)) V s := by
  refine (Scheme.Modules.Hom.app_smul
    (bundleComparison (MapOver.ofPullback P (firstFst X ▷ S)) V) a s).trans ?_
  rw [← Scheme.Hom.app_eq_appLE]
  rfl

/-- The one-forms are semilinear along the first projection. -/
theorem formValue_smul {U : (X ⊗ S).left.Opens} (a : Γ((X ⊗ S).left, U))
    (x : Γ(formsModule P V, U)) :
    formValue V (a • x) = (firstFst X ▷ S).left.appLE U _ le_rfl a • formValue V x := by
  refine (Scheme.Modules.Hom.app_smul (kernel.ι ((Scheme.Modules.pushforward
    (firstFst X ▷ S).left).map (bundleComparison (onDiagonal P) V))) a x).trans ?_
  rw [← Scheme.Hom.app_eq_appLE]
  rfl

/-- The one-forms on the neighbourhood commute with restriction. -/
theorem formValue_map {U W : (X ⊗ S).left.Opens} (hW : W ≤ U) (x : Γ(formsModule P V, U)) :
    formValue V ((formsModule P V).presheaf.map (homOfLE hW).op x) =
      ((P.pullback (firstFst X ▷ S)).associatedBundle V).presheaf.map
        (homOfLE (show (firstFst X ▷ S).left ⁻¹ᵁ W ≤ (firstFst X ▷ S).left ⁻¹ᵁ U from
          fun _ hx => hW hx)).op (formValue V x) :=
  ConcreteCategory.congr_hom ((kernel.ι ((Scheme.Modules.pushforward
    (firstFst X ▷ S).left).map (bundleComparison (onDiagonal P) V))).mapPresheaf.naturality
      (homOfLE hW).op) x

/-- The one-forms are determined on the neighbourhood. -/
theorem formValue_injective (U : (X ⊗ S).left.Opens) :
    Function.Injective (formValue (P := P) V (U := U)) :=
  have : Mono (kernel.ι ((Scheme.Modules.pushforward (firstFst X ▷ S).left).map
    (bundleComparison (onDiagonal P) V))) := inferInstance
  Scheme.Modules.app_injective_of_mono _ U

omit [IsSeparated X.hom] in
/-- The plain inverse image commutes with restriction. -/
theorem pullSection_map {Y N : Over (Spec (CommRingCat.of k))}
    {R : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) Y}
    {Q : SchemeTorsor ((Spec (CommRingCat.of H)).asOver (Spec (CommRingCat.of k))) N} {p : N ⟶ Y}
    (m : MapOver p Q R) {U W : Y.left.Opens} (hW : W ≤ U) (s : Γ(R.associatedBundle V, U)) :
    pullSection m V ((R.associatedBundle V).presheaf.map (homOfLE hW).op s) =
      (Q.associatedBundle V).presheaf.map
        (homOfLE (show p.left ⁻¹ᵁ W ≤ p.left ⁻¹ᵁ U from fun _ hx => hW hx)).op
          (pullSection m V s) :=
  ConcreteCategory.congr_hom ((bundleComparison m V).mapPresheaf.naturality (homOfLE hW).op) s

end SatakeTheory.RankOne.AlgebraicGeometry.SchemeTorsor.ConnectionAlongFst

end
