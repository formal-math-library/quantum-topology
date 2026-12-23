import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.PointProductsInstance
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowBottomLaws
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowCupInputs
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.ClassCentral
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.Respects

/-!
# The classes of the determinant lines are central on products of windows

The classes that make the cups derivations at the windows of graphs are central: before classes
into a module they are classes of degree two of the module after them.

## Main results

* `SatakeTheory.isCentralClass_pointCup`
* `SatakeTheory.exists_centralDerivationData`
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian AlgebraicGeometry DerivedGeometry
  ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  SatakePackage.LanglandsStatement.MatrixRealisation LanglandsSatake SatakePackage.LanglandsSatake
  LanglandsSatake.SmoothSpace SatakePackage.LanglandsSatake.SmoothSpace

namespace SatakePackage.SatakeTheory

open SatakePackage

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H) {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X]
  [_root_.Module.Finite ℤ X] {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n))
  (N : AssociatorSystem (smoothExternalSystem k))
  (hN : N.CarriesPairing (fstV := fun _ _ => prod.fst) (sndV := fun _ _ => prod.snd)
    fun P Q A B => externalPairing P.toOver Q.toOver A B)

omit [IsAlgClosed k] [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The classes of determinant lines out of the point are central. -/
theorem isCentralClass_pointCup (i : Fin ρ.count) (Q : SmoothSpace k) {m : ℕ}
    (φ : Q.toOver ⟶ ρ.latticeAmbient m k) : IsCentralClass (pointCup ρ i Q φ) :=
  fun K => exists_gradedComp_pointDeterminantClass_eq i (toPoint Q).map φ K

omit [IsAlgClosed k] [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The class of the upper of two windows on their product is central. -/
theorem isCentralClass_windowCupFst (i : Fin ρ.count) (a b c : ℕ) :
    IsCentralClass (windowCupFst ρ i a b c) :=
  isCentralClass_pointCup ρ i
    (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b)) _

omit [IsAlgClosed k] [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The class of the lower of two windows on their product is central. -/
theorem isCentralClass_windowCupSnd (i : Fin ρ.count) (a b c : ℕ) :
    IsCentralClass (windowCupSnd ρ i a b c) :=
  isCentralClass_pointCup ρ i
    (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj (windowSpace ρ a b)) _

section Spelling

variable {pt : SmoothSpace k} {O : pt.Modules} {t : ∀ Q : SmoothSpace k, Q ⟶ pt}
  {a b c : ℕ} {μ : ((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
    (windowSpace ρ a b) ⟶ windowSpace ρ a c}
  {x : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull (t (windowSpace ρ a c))).obj O)
    (((smoothPullbackSystem k).pull (t (windowSpace ρ a c))).obj O) n}
  {x₁ x₂ : ∀ n, Ext.{u} (((smoothPullbackSystem k).pull (t (((smoothExternalSystem k).tensor.obj
    (windowSpace ρ b c)).obj (windowSpace ρ a b)))).obj O)
    (((smoothPullbackSystem k).pull (t (((smoothExternalSystem k).tensor.obj
      (windowSpace ρ b c)).obj (windowSpace ρ a b)))).obj O) n}

omit [IsAlgClosed k] [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] in
/-- The classes of the determinant lines add, in any spelling of the point and its functions. -/
private theorem gradedPre_gradedMap_of_eq (i : Fin ρ.count) (hpt : pt = point k)
    (hO : O ≍ pointModule k) (ht : t ≍ (toPoint : ∀ Q : SmoothSpace k, Q ⟶ point k))
    (hμ : μ = windowMult ρ a b c) (hx : x ≍ windowCup ρ i a c) (hx₁ : x₁ ≍ windowCupFst ρ i a b c)
    (hx₂ : x₂ ≍ windowCupSnd ρ i a b c) (e : μ ≫ t _ = t _) :
    gradedPre (((smoothPullbackSystem k).compMap μ _ _ e).app O)
        (gradedMap ((smoothPullbackSystem k).pull μ) x) =
      gradedPost (x₁ + x₂) (((smoothPullbackSystem k).compMap μ _ _ e).app O) := by
  subst hpt
  cases hO
  cases ht
  cases hx
  cases hx₁
  cases hx₂
  exact gradedPre_gradedMap_windowCup ρ i a b c hμ e

end Spelling

set_option linter.unusedSectionVars false in
-- this linter takes a minute on the statement
/-- **The classes of the determinant lines**, as the derivation of cohomology asks for them, and
central on products of windows. -/
theorem exists_centralDerivationData
    (mult : PairingWindows.MultFamily (smoothExternalSystem k) (windowSpace ρ))
    (hmul : ∀ a b c, mult a b c = windowMult ρ a b c) :
    ∃ (c : Fin ρ.count → ∀ a b n, Ext.{u}
          (((smoothPullbackSystem k).pull
            ((smoothPointProducts N hN).terminal.from (windowSpace ρ a b))).obj
              (smoothPointProducts N hN).O)
          (((smoothPullbackSystem k).pull
            ((smoothPointProducts N hN).terminal.from (windowSpace ρ a b))).obj
              (smoothPointProducts N hN).O) n)
      (c₁ c₂ : Fin ρ.count → ∀ a b c' n, Ext.{u}
          (((smoothPullbackSystem k).pull ((smoothPointProducts N hN).terminal.from
            (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c')).obj
              (windowSpace ρ a b)))).obj (smoothPointProducts N hN).O)
          (((smoothPullbackSystem k).pull ((smoothPointProducts N hN).terminal.from
            (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c')).obj
              (windowSpace ρ a b)))).obj (smoothPointProducts N hN).O) n),
      (∀ i a b, IsEven (c i a b)) ∧
      (∀ i b c',
        gradedPre (((smoothPullbackSystem k).compMap (mult 0 b c') _ _
            ((smoothPointProducts N hN).terminal.hom_ext _ _)).app (smoothPointProducts N hN).O)
            (gradedMap ((smoothPullbackSystem k).pull (mult 0 b c')) (c i 0 c')) =
          gradedPost (c₁ i 0 b c' + c₂ i 0 b c')
            (((smoothPullbackSystem k).compMap (mult 0 b c') _ _
              ((smoothPointProducts N hN).terminal.hom_ext _ _)).app
                (smoothPointProducts N hN).O)) ∧
      (∀ i a b c', gradedPre ((smoothPointProducts N hN).iota (windowSpace ρ b c')
            (windowSpace ρ a b))
          ((smoothExternalSystem k).extClasses (c i b c') (gradedOf (𝟙 _))) =
        gradedPost (c₁ i a b c')
          ((smoothPointProducts N hN).iota (windowSpace ρ b c') (windowSpace ρ a b))) ∧
      (∀ i a b c', gradedPre ((smoothPointProducts N hN).iota (windowSpace ρ b c')
            (windowSpace ρ a b))
          ((smoothExternalSystem k).extClasses (gradedOf (𝟙 _)) (c i a b)) =
        gradedPost (c₂ i a b c')
          ((smoothPointProducts N hN).iota (windowSpace ρ b c') (windowSpace ρ a b))) ∧
      (∀ i (A : ρ.SatakeCategory P), ∃ n, ∀ b, n ≤ b → ∀ x,
        windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) A b
            (((ρ.cohomologyCupMap P (ρ.commutesWithCup_determinantClass i γ)).app A).hom x) =
          gradedComp (c i 0 b)
            (windowBottom ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) A b x)) ∧
      (∀ i b c', IsCentralClass (c₁ i 0 b c')) ∧
      ∀ i b c', IsCentralClass (c₂ i 0 b c') := by
  refine ⟨windowCup ρ, windowCupFst ρ, windowCupSnd ρ,
    fun i => isEven_windowCup ρ i,
    fun i b c' => gradedPre_gradedMap_of_eq ρ (pt := (smoothPointProducts N hN).pt)
      (O := (smoothPointProducts N hN).O) (t := (smoothPointProducts N hN).terminal.from) i rfl
      HEq.rfl HEq.rfl (hmul 0 b c') HEq.rfl HEq.rfl HEq.rfl _,
    fun i a b c' => gradedPre_extClasses_pointDeterminantClass_fst ρ i _,
    fun i a b c' => gradedPre_extClasses_pointDeterminantClass_snd ρ i _,
    fun i A => exists_windowBottom_cupMap ρ γ hγ _ i A,
    fun i b c' => isCentralClass_windowCupFst ρ i 0 b c',
    fun i b c' => isCentralClass_windowCupSnd ρ i 0 b c'⟩

end SatakePackage.SatakeTheory

end
