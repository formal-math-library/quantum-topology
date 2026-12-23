import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Convolution.LiftExact
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Exact.ConvolutionSatake
import Canon.Lemmas.SatakeTheory.Package.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Package.SatakeTheory.PinningPart2.Commute.Respects

/-!
# The action of a class in the system of smooth spaces

The composition of two windows of graphs carries the product of two objects to the part of the upper
level.  So the action of a class on the affine Grassmannian respects the relations by central
classes between the classes that a pair has from the value of cohomology at a product.

## Main results

* `SatakeTheory.isZeroOn_windowProduct`: the support of a product on two windows.
* `SatakeTheory.exists_gradedComp_systemBottom_eq`: the action at the windows of graphs.
-/

noncomputable section

universe u

open CategoryTheory CategoryTheory.Limits CategoryTheory.Abelian MonoidalCategory AlgebraicGeometry
  DerivedGeometry ClassicalLanglands LanglandsStatement LanglandsStatement.MatrixRealisation
  LanglandsSatake SatakePackage.LanglandsSatake LanglandsSatake.SmoothSpace
  SatakePackage.LanglandsSatake.SmoothSpace

namespace SatakePackage.SatakeTheory

open _root_.SatakeTheory

open SatakePackage

section Product

variable {k : Type u} [Field k] [CharZero k] {S T : SmoothSpace k} {M : S.Modules} {N : T.Modules}

/-- The external product of two holonomic modules in the system is holonomic. -/
theorem isHolonomicDModule_ext (hM : IsHolonomicDModule M) (hN : IsHolonomicDModule N) :
    IsHolonomicDModule (X := (((smoothExternalSystem k).tensor.obj S).obj T).toOver)
      ((((smoothExternalSystem k).ext S T).obj M).obj N) :=
  isHolonomicDModule_externalProduct (S.prod T).smooth hM hN

/-- The external product in the system vanishes off the product of closed supports. -/
theorem isZeroOn_ext {Z : Set S.toOver.left} {W : Set T.toOver.left} (hZ : IsClosed Z)
    (hW : IsClosed W)
    (hM : ∀ U : S.toOver.left.Opens, Disjoint (U : Set S.toOver.left) Z → IsZeroOn M U)
    (hN : ∀ U : T.toOver.left.Opens, Disjoint (U : Set T.toOver.left) W → IsZeroOn N U)
    (V : (S.toOver ⨯ T.toOver).left.Opens)
    (hV : Disjoint (V : Set (S.toOver ⨯ T.toOver).left)
      ((prod.fst : S.toOver ⨯ T.toOver ⟶ _).left ⁻¹' Z ∩
        (prod.snd : S.toOver ⨯ T.toOver ⟶ _).left ⁻¹' W)) :
    IsZeroOn (X := (((smoothExternalSystem k).tensor.obj S).obj T).toOver)
      ((((smoothExternalSystem k).ext S T).obj M).obj N) V :=
  isZeroOn_externalProduct hZ hW hM hN V hV

end Product

attribute [local instance] zariskiTopologyPoints SheafOfModules.hasExt smooth_latticeAmbient
  isProper_latticeAmbient smooth_graphAmbient

variable {k H : Type u} [Field k] [CharZero k] [IsAlgClosed k] [CommRing H] [HopfAlgebra k H]
  (ρ : MatrixRealisation k H)

/-- The product of two lifts on windows is zero over the complement of the part of the upper
level. -/
theorem isZeroOn_windowProduct {b c : ℕ} (hbc : b ≤ c)
    (A : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient c k)))
    (B : SheafOfModules.{u} (differentialOperatorSheaf (ρ.latticeAmbient b k))) :
    IsZeroOn (X := (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
        (windowSpace ρ 0 b)).toOver)
      ((((smoothExternalSystem k).ext (windowSpace ρ b c) (windowSpace ρ 0 b)).obj
        ((graphLift ρ b c).obj A)).obj ((graphLift ρ 0 b).obj B))
      (((systemMult ρ 0 b c).map ≫ graphLattice ρ 0 c).left ⁻¹ᵁ
        ⟨(grassmannianPart ρ c)ᶜ, (isClosed_grassmannianPart ρ c).isOpen_compl⟩) := by
  have hvan : ∀ (p q : ℕ) (M : SheafOfModules.{u} (differentialOperatorSheaf
      (ρ.latticeAmbient q k))) (V : (graphAmbient ρ p q).left.Opens),
      Disjoint (V : Set (graphAmbient ρ p q).left) (graphLocus ρ p q : Set _) →
        IsZeroOn ((graphLift ρ p q).obj M) V := fun p q M V hV O hO =>
    isZeroOn_of_isZero_restrictModules (isZero_restrictModules_graphLift ρ p q M) O
      fun x hx => Set.disjoint_left.1 hV (hO hx)
  refine isZeroOn_ext (graphLocus ρ b c).isClosed (graphLocus ρ 0 b).isClosed
    (hvan b c A) (hvan 0 b B) _ (Set.disjoint_left.2 fun p hp hp' => hp ?_)
  exact graphLattice_mem_grassmannianPart ρ (c := c) (Nat.zero_add c).symm
    (graphComp_mem_graphLocus ρ (Nat.zero_le b) hbc hp'.1 hp'.2)

variable {X : Type u} [AddCommGroup X] [_root_.Module.Free ℤ X] [_root_.Module.Finite ℤ X]
  {P : HopfAlgebra.BorelTorus k H X}
  [∀ n, PreservesFiniteLimits (pushforwardDModule (ρ.ambientInclusion n k))]
  [∀ n, PreservesFiniteColimits (pushforwardDModule (ρ.ambientInclusion n k))] {d : ℕ → ℕ}
  (γ : ∀ n, Ext (structureModule (ρ.latticeAmbient (n + 1) k))
    ((pushforwardDModule (ρ.ambientInclusion n k)).obj (structureModule (ρ.latticeAmbient n k)))
    (d n))
  (hγ : ∀ n, IsFundamentalClass (γ n)) [MonoidalCategory (ρ.SatakeCategory P)]
  {psi : PairingWindows.PsiFamily (systemMult ρ) (windowObj ρ P)}

include hγ in
/-- **The action of a class on the affine Grassmannian respects central classes on the windows of
graphs.** -/
theorem exists_gradedComp_systemBottom_eq {a : ℕ} {x : Paired.LevelClasses ρ a}
    {η : ρ.cohomology P γ ⟶ ρ.cohomology P γ} (hη : Paired.IsActionOf ρ γ P x η)
    (A B : ρ.SatakeCategory P) :
    ∃ n, ∀ b c, n ≤ b → b + n ≤ c →
      ∀ u : ∀ m, Ext.{u}
        (((smoothPullbackSystem k).pull ((systemPoints k).terminal.from
          (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
            (windowSpace ρ 0 b)))).obj (systemPoints k).O)
        (((smoothPullbackSystem k).pull ((systemPoints k).terminal.from
          (((smoothExternalSystem k).tensor.obj (windowSpace ρ b c)).obj
            (windowSpace ρ 0 b)))).obj (systemPoints k).O) m,
      IsCentralClass u → ∀ z z',
      let p := fun z => (smoothPullbackSystem k).actClasses (systemPoints k).O (systemMult ρ 0 b c)
        ((systemPoints k).terminal.from _) _ ((systemPoints k).terminal.hom_ext _ _)
        (psi A B 0 b c) (systemBottom P ρ γ hγ (A ⊗ B) c z)
      gradedComp u (p z) = p z' →
        gradedComp u (p ((η.app (A ⊗ B)).hom z)) = p ((η.app (A ⊗ B)).hom z') := by
  -- `obtain` would check the goal again, which is slow
  refine Exists.elim (show ∃ m, ∀ n, m ≤ n → ρ.IsSatakeModule P n (StableSystem.obj (A ⊗ B).obj n)
    from (A ⊗ B).property) fun m hm => ?_
  refine Exists.elim (show ∃ m, ∀ n, m ≤ n → ρ.IsSatakeModule P n (StableSystem.obj A.obj n)
    from A.property) fun mA hmA => ?_
  refine Exists.elim (show ∃ m, ∀ n, m ≤ n → ρ.IsSatakeModule P n (StableSystem.obj B.obj n)
    from B.property) fun mB hmB => ?_
  refine ⟨m + mA + mB + StableSystem.start (A ⊗ B).obj, fun b c hb hc u hu z z' => ?_⟩
  exact gradedComp_windowBottom_eq ρ γ hγ (fun b => toPoint (windowSpace ρ 0 b)) hη (A ⊗ B)
    (by omega) (hm c (by omega))
    (smoothSeparated_prod (smoothSeparated_graphAmbient ρ b c) (smoothSeparated_graphAmbient ρ 0 b))
    (systemMult ρ 0 b c) _
    (K := (((smoothExternalSystem k).ext (windowSpace ρ b c) (windowSpace ρ 0 b)).obj
      (windowObj ρ P A b c)).obj (windowObj ρ P B 0 b))
    (isHolonomicDModule_ext (isHolonomicDModule_graphLift ρ (hmA c (by omega)).1)
      (isHolonomicDModule_graphLift ρ (hmB b (by omega)).1))
    (isZeroOn_windowProduct ρ (by omega) _ _) (psi A B 0 b c) hu z z'

end SatakePackage.SatakeTheory

end
