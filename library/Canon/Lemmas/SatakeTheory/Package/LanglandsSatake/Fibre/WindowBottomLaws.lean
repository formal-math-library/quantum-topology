import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowBottom
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowDeterminant

/-!
# Degrees and cups of the classes on the bottom windows

The classes of cohomology on the bottom windows keep the degree and carry the cups with the
determinant classes to composition with the classes of the windows.

## Main results

* `LanglandsSatake.exists_windowBottom_cupMap`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation

namespace SatakePackage.LanglandsSatake

open _root_.LanglandsSatake

open SatakePackage

attribute [local instance] SheafOfModules.hasExt smooth_latticeAmbient isProper_latticeAmbient
  smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) {T : SmoothSpace k}
  (t : ∀ b, windowSpace ρ 0 b ⟶ T)

section OnWindow

variable {Y : Over (Spec (CommRingCat.of k))} [Smooth Y.hom] {b : ℕ}
  (hY : Y = graphAmbient ρ 0 b) {A : ρ.SatakeCategory P}
  {Z M : SheafOfModules.{u} (differentialOperatorSheaf Y)}
  {Z₀ : SheafOfModules.{u} (differentialOperatorSheaf (graphAmbient ρ 0 b))} (hZ : HEq Z Z₀)
  (hM : HEq M ((graphLift ρ 0 b).obj (StableSystem.obj A.obj b)))
  (κ : Z₀ ⟶ (modulePullback (graphLattice ρ 0 b)).obj (structureModule (ρ.latticeAmbient b k)))

/-- A composition with the bottom classes is one in the given spelling. -/
theorem bottomClassesOn_eq_gradedComp {x y : (ρ.cohomology P γ).obj A} {D : ∀ n, Ext Z Z n}
    {D₀ : ∀ n, Ext Z₀ Z₀ n} (hD : HEq D D₀)
    (h : bottomClasses ρ (bottomTheta ρ) κ γ hγ A y =
      gradedComp D₀ (bottomClasses ρ (bottomTheta ρ) κ γ hγ A x)) :
    bottomClassesOn ρ γ hγ hY hZ hM κ y = gradedComp D (bottomClassesOn ρ γ hγ hY hZ hM κ x) := by
  subst hY
  obtain rfl := eq_of_heq hZ
  obtain rfl := eq_of_heq hM
  obtain rfl := eq_of_heq hD
  exact h

include hY in
omit [IsAlgClosed k] [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The determinant class in the given spelling. -/
theorem heq_pointDeterminantClass (j : Fin ρ.count) {B : Over (Spec (CommRingCat.of k))}
    [Smooth B.hom] {s : Y ⟶ B} {s₀ : graphAmbient ρ 0 b ⟶ B} (hs : HEq s s₀) {N : ℕ}
    {φ : Y ⟶ ρ.latticeAmbient N k} {φ₀ : graphAmbient ρ 0 b ⟶ ρ.latticeAmbient N k}
    (hφ : HEq φ φ₀) : HEq (pointDeterminantClass j s φ) (pointDeterminantClass j s₀ φ₀) := by
  subst hY
  obtain rfl := eq_of_heq hs
  obtain rfl := eq_of_heq hφ
  exact HEq.rfl

end OnWindow

/-- **Cup product with a determinant class is composition with the class of the bottom window**,
from some level on. -/
theorem exists_windowBottom_cupMap (j : Fin ρ.count) (A : ρ.SatakeCategory P) :
    ∃ n, ∀ b, n ≤ b → ∀ x, windowBottom ρ γ hγ t A b
        (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass j γ)).app A).hom x) =
      gradedComp (pointDeterminantClass j (t b).map (graphLattice ρ 0 b))
        (windowBottom ρ γ hγ t A b x) := by
  obtain ⟨n, hn⟩ := exists_bottomClasses_cupMap (Z := T.toOver) j (bottomTheta ρ) γ hγ A
  exact ⟨n, fun b hb x => bottomClassesOn_eq_gradedComp ρ γ hγ (Y := (windowSpace ρ 0 b).toOver) rfl
    (Z := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t b)).obj (structureModule T.toOver))
    (M := windowObj ρ P A 0 b) HEq.rfl HEq.rfl (windowKappa ρ t b).hom
    (heq_pointDeterminantClass ρ (Y := (windowSpace ρ 0 b).toOver) rfl j HEq.rfl HEq.rfl)
    (hn b hb _ x)⟩

end SatakePackage.LanglandsSatake

end
