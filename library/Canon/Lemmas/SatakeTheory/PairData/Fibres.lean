/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.ClassicalLanglands.DModule.StructureHolonomic
import Canon.Lemmas.LanglandsSatake.Convolution.GraphProductLinear
import Canon.Lemmas.LanglandsSatake.Fibre.WindowSystem
import Canon.Lemmas.SatakeTheory.Budget.WindowPairFibre

/-!
# The fibres of the family of pairs over the point of the system

For objects of the Satake category of levels `N` and `a` the products of the family of the first one
with the modules of the window of level zero have, at the origin and at a point of the line where
the roots are apart, fibres whose classes are cuts followed by isomorphisms, in the system of
smooth spaces with the products out of its point.

## Main results

* `SatakeTheory.hasCutFibre_origin`, `SatakeTheory.hasCutFibre_apart`
-/

noncomputable section

universe u

open AlgebraicGeometry CategoryTheory Limits Abelian DerivedGeometry ClassicalLanglands
  ClassicalLanglands.ProperComparison LanglandsStatement HopfAlgebra LanglandsSatake
open scoped Polynomial
open Polynomial (X C)
open AlgebraicGeometry (JetAlgebra)

open SmoothSpace (toPoint)

namespace SatakeTheory

attribute [local instance] zariskiTopologyPoints SheafOfModules.isGrothendieckAbelian
  smooth_graphAmbient smooth_graphAmbient_baseOver MatrixRealisation.smooth_latticeAmbient
  smooth_line smooth_latticeAmbient_jets

variable {k : Type u} [Field k] [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]]
  {H : Type u} [CommRing H] [HopfAlgebra k H] [ConnectedSpace (PrimeSpectrum H)]
  (hG : HopfAlgebra.IsReductive k H) {Λ : Type u} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {P : BorelTorus k H Λ} (ρ : MatrixRealisation k H) {N a : ℕ}

set_option maxHeartbeats 400000 in
-- the point of the system is found by unfolding its products
/-- The functions of a smooth space as those of the point of the system. -/
def pointUnitIso (S : SmoothSpace k) :
    structureModule S.toOver ≅
      ((smoothPullbackSystem k).pull ((systemPoints k).terminal.from S)).obj (systemPoints k).O :=
  (transferPullbackEvalIso (toPoint S).map).symm

omit [IsAlgClosed k] [Algebra.Smooth k k[X]] in
/-- Following by the cuts of a product of varieties, read on smooth spaces equal to the factors
as in the system of smooth spaces. -/
theorem bijective_comp_cut_systemExt {X Y : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    [Smooth Y.hom] [Smooth (X ⨯ Y).hom] {S T : SmoothSpace k} (hS : X = S.toOver)
    (hT : Y = T.toOver) {O K : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {Q L : SheafOfModules.{u} (differentialOperatorSheaf Y)} {f : Γ(X.left, ⊤)}
    {O' K' : S.Modules} {Q' L' : T.Modules} {f' : Γ(S.toOver.left, ⊤)} (hO : HEq O O')
    (hK : HEq K K') (hQ : HEq Q Q') (hL : HEq L L') (hf : HEq f f') {m : ℕ}
    (h : Function.Bijective fun x : Ext.{u} (((externalProduct X Y).obj O).obj Q)
      (((externalProduct X Y).obj K).obj L) m =>
        x.comp (cut ((prod.fst : X ⨯ Y ⟶ X).left.appTop f) _) rfl) :
    Function.Bijective fun x : Ext.{u} ((((smoothExternalSystem k).ext S T).obj O').obj Q')
      ((((smoothExternalSystem k).ext S T).obj K').obj L') m =>
        x.comp (cut (systemPairFunction f' T) _) rfl := by
  have hext {A : SheafOfModules.{u} (differentialOperatorSheaf X)} {A' : S.Modules}
      {B : SheafOfModules.{u} (differentialOperatorSheaf Y)} {B' : T.Modules} (hA : HEq A A')
      (hB : HEq B B') : HEq (((externalProduct X Y).obj A).obj B)
        ((((smoothExternalSystem k).ext S T).obj A').obj B') := by
    subst hS hT; cases hA; cases hB; exact HEq.rfl
  have hfst : HEq ((prod.fst : X ⨯ Y ⟶ X).left.appTop f) (systemPairFunction f' T) := by
    subst hS hT; cases hf; exact HEq.rfl
  exact bijective_comp_cut_transport (X := X ⨯ Y) (P := ((smoothExternalSystem k).tensor.obj S).obj T)
    (A := ((externalProduct X Y).obj O).obj Q) (B := ((externalProduct X Y).obj K).obj L)
    (g := (prod.fst : X ⨯ Y ⟶ X).left.appTop f) (by subst hS hT; rfl) (hext hO hQ) (hext hK hL)
    hfst h

omit [IsAlgClosed k] [CharZero k] [Algebra.Smooth k k[X]] in
/-- A holonomic module on a variety, read on a smooth space equal to it. -/
theorem isHolonomicDModule_transport {X : Over (Spec (CommRingCat.of k))} [Smooth X.hom]
    {P : SmoothSpace k} (e : X = P.toOver) {M : SheafOfModules.{u} (differentialOperatorSheaf X)}
    {M' : P.Modules} (hM : HEq M M') (h : IsHolonomicDModule M) : IsHolonomicDModule M' := by
  subst e; cases hM
  exact h

omit [IsAlgClosed k] [Algebra.Smooth k k[X]] in
/-- The products of holonomic modules in the system of smooth spaces are holonomic. -/
theorem isHolonomicDModule_systemExt {S T : SmoothSpace k} {O : S.Modules} {Q : T.Modules}
    (hO : IsHolonomicDModule O) (hQ : IsHolonomicDModule Q) :
    IsHolonomicDModule ((((smoothExternalSystem k).ext S T).obj O).obj Q) := by
  have := S.smooth
  have := T.smooth
  have : Smooth (S.toOver ⨯ T.toOver).hom := (S.prod T).smooth
  exact isHolonomicDModule_transport (X := S.toOver ⨯ T.toOver)
    (P := ((smoothExternalSystem k).tensor.obj S).obj T)
    (M := ((externalProduct S.toOver T.toOver).obj O).obj Q) rfl HEq.rfl
    (isHolonomicDModule_externalProduct (S.prod T).smooth hO hQ)

variable {A B : ρ.SatakeCategory P} (hA : HasSatakeLevel ρ P A N)
  (hB : HasSatakeLevel ρ P B a)

/-- The family of an object on the window times the line. -/
abbrev objectFamily (A : ρ.SatakeCategory P) (N a : ℕ) :
    (familyLine (k := k) ρ a (N + a)).Modules :=
  (familyLift ρ (X ^ N : (k[X])[X]) (rootPolynomial (X : k[X]) a) (Polynomial.monic_X_pow N)
    (Polynomial.natDegree_X_pow N) (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) rfl
      (familyTorsor ρ a (N + a) N (X : k[X]))).obj (StableSystem.obj A.obj N)

section Origin

variable [(sliceImage (windowRetraction ρ a (N + a) 0)
    (windowParameter ρ a (N + a) (X : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (windowRetraction ρ a (N + a) 0)
    (windowParameter ρ a (N + a) (X : k[X])))]
  [PreservesFiniteColimits (sliceImage (windowRetraction ρ a (N + a) 0)
    (windowParameter ρ a (N + a) (X : k[X])))]
  [(sliceImage (windowRetraction ρ a (N + a) 0) (windowParameter ρ a (N + a) (X : k[X]))).Linear k]

set_option maxHeartbeats 800000 in
-- the cuts are compared with those of varieties by unfolding the system of smooth spaces
include hG hA hB in
/-- **The fibre of the family of pairs at the origin.** -/
theorem hasCutFibre_origin
    (θ : (cutTarget (windowParameter ρ a (N + a) (X : k[X]))).obj (objectFamily ρ A N a) ≅
      (sliceImage (windowRetraction ρ a (N + a) 0) (windowParameter ρ a (N + a) (X : k[X]))).obj
        (windowObj ρ P A a (N + a)))
    (hγ : ∀ m, Function.Bijective (gysinClass
      (sliceImage (windowRetraction ρ a (N + a) 0) (windowParameter ρ a (N + a) (X : k[X])))
      (sliceClass (windowRetraction ρ a (N + a) 0) (windowParameter ρ a (N + a) (X : k[X])))
      (N := windowObj ρ P A a (N + a)) (m := m) rfl)) :
    PairingWindows.HasCutFibre (E := smoothExternalSystem k)
      ((sliceFactorFibre (windowRetraction ρ a (N + a) 0)
        (windowParameter ρ a (N + a) X) θ hγ).ofUnitIso
        (pointUnitIso (windowSpace ρ a (N + a))))
      (Y := windowSpace ρ 0 a)
      (Q := ((smoothPullbackSystem k).pull ((systemPoints k).terminal.from (windowSpace ρ 0 a))).obj
        (systemPoints k).O)
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) 0) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) X) (windowSpace ρ 0 a))
        R) := by
  obtain ⟨h₁, h₂, -, h₄, h₅, h₆, h₇⟩ :=
    exact_systemPairSlice ρ a (N + a) (X : k[X]) (X : k[X]) (Polynomial.aeval (0 : k))
  have : Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    ((familyLine ρ a (N + a)).prod (windowSpace ρ 0 a)).smooth
  have hM : IsHolonomicDModule (windowObj ρ P B 0 a) :=
    isHolonomicDModule_graphLift ρ (hB.2 a le_rfl).1.1
  have hO : IsHolonomicDModule (structureModule (graphAmbient ρ a (N + a))) :=
    isHolonomicDModule_structureModule (X := graphAmbient ρ a (N + a))
  exact hasCutFibre_window ρ a (N + a) (0 : k) (X : k[X]) θ hγ (pointUnitIso _) (by simp)
    (isHolonomicDModule_systemExt (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hO
      ((IsHolonomicDModule (X := graphAmbient ρ 0 a)).prop_of_iso (pointUnitIso (windowSpace ρ 0 a))
        (isHolonomicDModule_structureModule (X := graphAmbient ρ 0 a))))
    (isHolonomicDModule_systemExt (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a)
      (isHolonomicDModule_graphLift ρ (hA.2 (N + a) (Nat.le_add_right N a)).1.1) hM)
    (pointUnitIso _).symm
    fun m => bijective_comp_cut_systemExt (X := graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
      (Y := graphAmbient ρ 0 a) (S := familyLine ρ a (N + a)) (T := windowSpace ρ 0 a)
      (f := parameterFunction (graphAmbient ρ a (N + a)) (X : k[X])) rfl rfl HEq.rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl (bijective_comp_cut_familyLift_origin ρ hG P (monic_rootPolynomial _ _)
        (natDegree_rootPolynomial _ _) hM (pointUnitIso _).symm A hA m)

end Origin

section Apart

variable [SmoothOfRelativeDimension (jetsDimension k H (2 * a)) (affineJetScheme k H (2 * a)).hom]
  {R' : Type u} [CommRing R'] [Algebra k R'] {s' : R'} {r q : R'[X]} (hs : IsUnit s')
  (hq : IsRootMultiplier N a s' r q) (ψ : R' →ₐ[k] k) (t : k)
  [(sliceImage (windowRetraction ρ a (N + a) t)
    (windowParameter ρ a (N + a) (X - C t : k[X]))).Additive]
  [PreservesFiniteLimits (sliceImage (windowRetraction ρ a (N + a) t)
    (windowParameter ρ a (N + a) (X - C t : k[X])))]
  [PreservesFiniteColimits (sliceImage (windowRetraction ρ a (N + a) t)
    (windowParameter ρ a (N + a) (X - C t : k[X])))]
  [(sliceImage (windowRetraction ρ a (N + a) t)
    (windowParameter ρ a (N + a) (X - C t : k[X]))).Linear k]

set_option maxHeartbeats 800000 in
-- the cuts are compared with those of varieties by unfolding the system of smooth spaces
include hG hA hB hs hq in
/-- **The fibre of the family of pairs at a point where the roots are apart.** -/
theorem hasCutFibre_apart (hψ : ψ s' = t) {M : (windowSpace ρ a (N + a)).Modules}
    (hM : IsHolonomicDModule M)
    (θ : (cutTarget (windowParameter ρ a (N + a) (X - C t : k[X]))).obj (objectFamily ρ A N a) ≅
      (sliceImage (windowRetraction ρ a (N + a) t)
        (windowParameter ρ a (N + a) (X - C t : k[X]))).obj M)
    (hγ : ∀ m, Function.Bijective (gysinClass
      (sliceImage (windowRetraction ρ a (N + a) t) (windowParameter ρ a (N + a) (X - C t : k[X])))
      (sliceClass (windowRetraction ρ a (N + a) t) (windowParameter ρ a (N + a) (X - C t : k[X])))
      (N := M) (m := m) rfl)) :
    PairingWindows.HasCutFibre (E := smoothExternalSystem k)
      ((sliceFactorFibre (windowRetraction ρ a (N + a) t)
        (windowParameter ρ a (N + a) (X - C t : k[X])) θ hγ).ofUnitIso (Iso.refl _))
      (Y := windowSpace ρ 0 a)
      (Q := ((smoothPullbackSystem k).pull ((systemPoints k).terminal.from (windowSpace ρ 0 a))).obj
        (systemPoints k).O)
      (Q' := windowObj ρ P B 0 a)
      (G := modulePullback (systemPairMap (windowRetraction ρ a (N + a) t) (windowSpace ρ 0 a)))
      (G' := cutTarget (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)))
      (fun R => cut (systemPairFunction (windowParameter ρ a (N + a) (X - C t : k[X]))
        (windowSpace ρ 0 a)) R) := by
  obtain ⟨h₁, h₂, -, h₄, h₅, h₆, h₇⟩ :=
    exact_systemPairSlice ρ a (N + a) (X : k[X]) (X - C t : k[X]) (Polynomial.aeval t)
  have : Smooth ((graphAmbient ρ a (N + a) ⨯ baseOver k k[X]) ⨯ graphAmbient ρ 0 a).hom :=
    ((familyLine ρ a (N + a)).prod (windowSpace ρ 0 a)).smooth
  have hMB : IsHolonomicDModule (windowObj ρ P B 0 a) :=
    isHolonomicDModule_graphLift ρ (hB.2 a le_rfl).1.1
  have hO : IsHolonomicDModule (structureModule (graphAmbient ρ a (N + a))) :=
    isHolonomicDModule_structureModule (X := graphAmbient ρ a (N + a))
  exact hasCutFibre_window ρ a (N + a) t (X - C t : k[X]) θ hγ (Iso.refl _) rfl
    (isHolonomicDModule_systemExt (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hO
      ((IsHolonomicDModule (X := graphAmbient ρ 0 a)).prop_of_iso (pointUnitIso (windowSpace ρ 0 a))
        (isHolonomicDModule_structureModule (X := graphAmbient ρ 0 a))))
    (isHolonomicDModule_systemExt (S := windowSpace ρ a (N + a)) (T := windowSpace ρ 0 a) hM hMB)
    (pointUnitIso _).symm
    fun m => bijective_comp_cut_systemExt (X := graphAmbient ρ a (N + a) ⨯ baseOver k k[X])
      (Y := graphAmbient ρ 0 a) (S := familyLine ρ a (N + a)) (T := windowSpace ρ 0 a)
      (f := parameterFunction (graphAmbient ρ a (N + a)) (X - C t : k[X])) rfl rfl HEq.rfl HEq.rfl
      HEq.rfl HEq.rfl HEq.rfl (bijective_comp_cut_familyLift_apart ρ hG P
        (monic_rootPolynomial _ _) (natDegree_rootPolynomial _ _) hMB (pointUnitIso _).symm hs hq ψ t
        hψ (hA.2 N le_rfl).1.1 (isZeroOn_loopFreeOpen ρ (hA.2 N le_rfl).1) m)

end Apart

end SatakeTheory

end
