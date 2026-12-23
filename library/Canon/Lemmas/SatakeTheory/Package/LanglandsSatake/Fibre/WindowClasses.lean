import Canon.Lemmas.LanglandsSatake.Fibre.PairingWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomBijective
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.BottomInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.ConvolutionWindows
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SmoothSystemInstances
import Mathlib.RingTheory.LocalRing.Defs

/-!
# Cohomology gives classes on the bottom windows

The windows map smoothly to a base `T`, and the classes of a module on a window are taken out of the
inverse image of the functions of `T`. The cohomology of an object of the Satake category maps to
the classes of its members on the bottom windows, and these maps are natural.

## Main definitions

* `LanglandsSatake.windowKappa`, `LanglandsSatake.windowBottom`: the maps from cohomology to
  classes.

## Main results

* `LanglandsSatake.exists_windowBottom_natural`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [Module.Free ℤ X] [Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {T : SmoothSpace k}
  (t : ∀ b, windowSpace ρ 0 b ⟶ T)

/-! ### The bottom classes in any spelling of the window -/

section OnWindow

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {b : ℕ}
  (hY : Y = graphAmbient ρ 0 b) {A : ρ.SatakeCategory P}
  {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))} (hZ : HEq Z Z₀)
  (hM : HEq M ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)))
  (κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

/-- The bottom classes in a given spelling of the window. -/
def bottomClassesOn : (ρ.cohomology P γ).obj A →ₗ[k] ∀ n, Ext Z M n := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  exact bottomClasses ρ (bottomTheta ρ) κ γ hγ A

/-- They are bijective when the bottom classes are. -/
theorem bijective_bottomClassesOn
    (h : Function.Bijective (bottomClasses ρ (bottomTheta ρ) κ γ hγ A)) :
    Function.Bijective (bottomClassesOn ρ γ hγ hY hZ hM κ) := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  exact h

/-- An equation of bottom classes is one in the given spelling. -/
theorem gradedPost_bottomClassesOn {B : ρ.SatakeCategory P}
    {N : SheafOfModules.{u} (differentialOperatorSheaf Y)}
    (hN : HEq N ((graphLift ρ 0 b).obj (StableSystem.obj B.obj b)))
    {f : StableSystem.obj A.obj b ⟶ StableSystem.obj B.obj b} {g : M ⟶ N}
    (hg : HEq g ((graphLift ρ 0 b).map f)) {x : (ρ.cohomology P γ).obj A}
    {y : (ρ.cohomology P γ).obj B}
    (h : gradedPost (bottomClasses ρ (bottomTheta ρ) κ γ hγ A x) ((graphLift ρ 0 b).map f) =
      bottomClasses ρ (bottomTheta ρ) κ γ hγ B y) :
    gradedPost (bottomClassesOn ρ γ hγ hY hZ hM κ x) g =
      bottomClassesOn ρ γ hγ hY hZ hN κ y := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hN
  obtain rfl := eq_of_heq hg
  exact h

end OnWindow

/-- The functions of the base on a bottom window as those of the ambient variety. -/
def windowKappa (b : ℕ) :
    ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver) ≅
      (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)) :=
  bottomKappa ρ b (t b).map

/-- **The classes of cohomology on the bottom windows**, out of the functions of the base. -/
def windowBottom (A : ρ.SatakeCategory P) (b : ℕ) :
    (ρ.cohomology P γ).obj A →ₗ[k] ∀ n,
      Ext (((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
        (windowObj ρ P A 0 b) n :=
  bottomClassesOn ρ γ hγ (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom

/-- The bottom classes are natural for the chosen representatives of maps, from some level on. -/
theorem exists_windowBottom_natural {A B : ρ.SatakeCategory P} (f : A ⟶ B) :
    ∃ n, ∀ b, n ≤ b → ∀ x,
      gradedPostLinear (C := (windowSpace ρ 0 b).Modules) k _ (windowHom ρ P f 0 b)
          (windowBottom ρ γ hγ t A b x) =
        windowBottom ρ γ hγ t B b (((ρ.cohomology P γ).map f).hom x) := by
  obtain ⟨n, hn⟩ := exists_bottomClasses_natural ρ (bottomTheta ρ) γ hγ f (representative ρ P f)
    (mk_representative ρ P f)
  exact ⟨n, fun b hb x => gradedPost_bottomClassesOn ρ γ hγ (A := A) (B := B)
    (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom
    (N := windowObj ρ P B 0 b) HEq.rfl HEq.rfl (hn b hb (windowKappa ρ t b).hom x)⟩

end SatakePackage.LanglandsSatake

end
