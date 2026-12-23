import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.SystemPoints
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Convolution.BottomLift
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.BottomStep
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.Fibre.RealisationStep

/-!
# The bottom classes on the graphs are raised

On the windows of the graphs, the bottom classes of an object at a level come from one family of
classes out of the structure module of the ambient variety, and those one level up from the family
raised by the fundamental class.

## Main results

* `SatakeTheory.isRaisedBottom_windowBottom`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake LanglandsSatake.PairingWindows

open CategoryTheory.Abelian (Ext)

namespace SatakePackage.SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient smooth_graphAmbient_prod

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] {H : Type u} [CommRing H]
  [HopfAlgebra k H] {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] (P : HopfAlgebra.BorelTorus k H X) (ρ : MatrixRealisation k H)
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Abelian.Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  [∀ b, PreservesFiniteLimits (modulePullback (graphLattice ρ 0 b))]
  [∀ b, PreservesFiniteColimits (modulePullback (graphLattice ρ 0 b))]

set_option maxHeartbeats 1600000 in
-- the classes are read in the spelling of the system
/-- **The bottom classes on the graphs are raised** by the fundamental classes. -/
theorem isRaisedBottom_windowBottom :
    IsRaisedBottom (smoothAssociatorSystem k) (systemPoints k) (graphSpace ρ)
      (moduleWindowLift ρ P) (fun c => pushforwardDModule (ρ.ambientInclusion c k))
      (fun c => modulePullback (graphLattice ρ 0 c)) (fun c => (windowModules ρ P 0 c).ι)
      (bottomLift P ρ) γ (windowKappa ρ fun b => SmoothSpace.toPoint (windowSpace ρ 0 b))
      (L' := fun {_ _} h => memberFunctor ρ P h)
      (fun c A => (StableSystem.iso A.obj.obj c (start_le_of_satakeLevel_le A.property)).hom)
      (space := windowSpace ρ) (obj := windowObj ρ P)
      fun A b x => windowBottom ρ γ hγ (fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)) A b
          x := by
  intro A
  refine ⟨0, fun c _ hA x => ?_⟩
  have hA' : satakeLevel ρ P A ≤ c + 1 - 0 :=
    Nat.le_trans hA (Nat.sub_le_sub_right (Nat.le_succ c) 0)
  let t : ∀ b, windowSpace ρ 0 b ⟶ SmoothSpace.point k :=
    fun b => SmoothSpace.toPoint (windowSpace ρ 0 b)
  let B := (memberFunctor ρ P c.zero_le).obj ⟨A, hA⟩
  let B₁ := (memberFunctor ρ P (c + 1).zero_le).obj ⟨A, hA'⟩
  exact exists_bottomClassesOn_heq_and_succ ρ γ hγ (Y := (windowSpace ρ 0 c).toOver)
    (Y₁ := (windowSpace ρ 0 (c + 1)).toOver) rfl rfl
    (Z := ((smoothPullbackSystem k).pull (t c)).obj (structureModule (SmoothSpace.point k).toOver))
    (Z₀ := ((smoothPullbackSystem k).pull (t c)).obj (structureModule (SmoothSpace.point k).toOver))
    (M := windowObj ρ P A 0 c) HEq.rfl HEq.rfl (windowKappa ρ t c).hom
    (Z₁ := ((smoothPullbackSystem k).pull (t (c + 1))).obj
      (structureModule (SmoothSpace.point k).toOver))
    (Z₁₀ := ((smoothPullbackSystem k).pull (t (c + 1))).obj
      (structureModule (SmoothSpace.point k).toOver))
    (M₁ := windowObj ρ P A 0 (c + 1)) HEq.rfl HEq.rfl (windowKappa ρ t (c + 1)).hom
    (Y' := (graphSpace ρ 0 c).toOver) (Y₁' := (graphSpace ρ 0 (c + 1)).toOver) rfl rfl
    (p := modulePullback (graphLattice ρ 0 c)) HEq.rfl
    (p₁ := modulePullback (graphLattice ρ 0 (c + 1))) HEq.rfl
    (Z' := ((smoothPullbackSystem k).pull (t c)).obj (structureModule (SmoothSpace.point k).toOver))
    (κ' := (windowKappa ρ t c).hom) HEq.rfl HEq.rfl
    (M' := (moduleWindowLift ρ P 0 c).obj B) (l := (bottomLift P ρ c).inv.app B) HEq.rfl
    (windowModules_le_supportedModules P ρ c _ B.property) HEq.rfl
    (Z₁' := ((smoothPullbackSystem k).pull (t (c + 1))).obj
      (structureModule (SmoothSpace.point k).toOver))
    (κ₁' := (windowKappa ρ t (c + 1)).hom) HEq.rfl HEq.rfl
    (M₁' := (moduleWindowLift ρ P 0 (c + 1)).obj B₁) (l₁ := (bottomLift P ρ (c + 1)).inv.app B₁)
    HEq.rfl (windowModules_le_supportedModules P ρ (c + 1) _ B₁.property) HEq.rfl
    (start_le_of_satakeLevel_le hA) x

end SatakePackage.SatakeTheory

end
