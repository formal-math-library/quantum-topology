/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.FrameTowers
import Canon.Lemmas.OblomkovRozansky.HyperDifferential
import Canon.Lemmas.OblomkovRozansky.RationalLie
import Canon.Lemmas.OblomkovRozansky.RootCoefficients

/-!
# One line of coefficients over the triples with further copies

Over the triples, on which the copies after the first act trivially, a line of coefficients gives
the functions with the action of the first copy twisted by a character.  The root operators of the
other copies vanish and those of the first are the infinitesimal action on the functions.

## Main definitions

* `OblomkovRozansky.functionsComplex`: the functions as a complex with no differential.
* `OblomkovRozansky.lineCoordinate`: the coordinate of the free module on a line.
* `OblomkovRozansky.lineWeight`: the character on a line.
-/

noncomputable section

open MatrixFactorization MatrixFactorization.BorelSpace TensorProduct

namespace OblomkovRozansky

open FreeTriple

variable {n l : ℕ}

/-- The functions of the triples as a complex with no differential. -/
def functionsComplex (n : ℕ) : PeriodicComplex n where
  carrier := functions n
  rep := functionRep n
  rational := isRationalRep_functionRep
  rep_smul h f m := functionRep_mul h f m
  sign := LinearMap.id
  sign_sign _ := rfl
  sign_rep _ _ := rfl
  differential := 0
  differential_differential _ := rfl
  sign_differential _ := by simp
  differential_rep _ _ := by simp

/-- The torus of all copies at the place of the first. -/
def firstTorus (n l : ℕ) : ScaledTorus n (l + 1) →* StrongGroup Unit n 1 where
  toFun s := ((), fun _ => s.1 0, s.2)
  map_one' := rfl
  map_mul' _ _ := rfl

theorem ringRep_bottom (s : ScaledTorus n (l + 1)) (f : functions n) :
    (frameTower n l []).ringRep (torusIncl Unit n (l + 1) s) f =
      functionRep n (strongIncl Unit n 1 (firstTorus n l s)) f := by
  refine Subtype.ext (funext fun p => ?_)
  show (f : FreeTriple n → ℂ) (restrictHom Unit n (innerCopy 0)
    (torusIncl Unit n (l + 1) s)⁻¹ • p) = _
  rw [map_inv]
  rfl

theorem rootDerivation_bottom_inner (a : Root n 1) (f : functions n) :
    (frameTower n l []).rootDerivation (Root.inner 0 a) f =
      rootLie (isRationalRep_functionRep (n := n)) a f := by
  rw [rootLie_eq]
  show curveDeriv (fun t => (frameTower n l []).ringRep (rootSubgroup (Root.inner 0 a) t) f) = _
  refine congrArg curveDeriv (funext fun t => Subtype.ext (funext fun p => ?_))
  show (f : FreeTriple n → ℂ) (restrictHom Unit n (innerCopy 0)
    (rootSubgroup (Root.mapCopy (innerCopy 0) a) t)⁻¹ • p) = _
  rw [map_inv, restrictHom_rootSubgroup_map]
  rfl

theorem rootDerivation_bottom_outer (a : Root n l) (f : functions n) :
    (frameTower n l []).rootDerivation (Root.outer 0 a) f = 0 := by
  show curveDeriv (fun t => (frameTower n l []).ringRep (rootSubgroup (Root.outer 0 a) t) f) = 0
  have h : (fun t => (frameTower n l []).ringRep (rootSubgroup (Root.outer 0 a) t) f) =
      fun _ => f := funext fun t => Subtype.ext (funext fun p => by
    show (f : FreeTriple n → ℂ) (restrictHom Unit n (innerCopy 0)
      (rootSubgroup (Root.outer 0 a) t)⁻¹ • p) = (f : FreeTriple n → ℂ) p
    rw [map_inv, restrictHom_rootSubgroup_of_notMem _
      (fun ⟨_, e⟩ => Fin.succAbove_ne 0 a.copy e.symm), inv_one, one_smul])
  exact (congrArg curveDeriv h).trans (curveDeriv_const f)

variable {C : RootCoefficients n (l + 1)} (ι : C.carrier ≃ₗ[ℂ] ℂ)

/-- The coordinate of the free module on a line. -/
def lineCoordinate : (C.baseChange (frameTower n l [])).carrier ≃ₗ[ℂ] functions n :=
  ((LinearEquiv.baseChange ℂ (frameTower n l []).ring C.carrier ℂ ι).trans
    (AlgebraTensorModule.rid ℂ (frameTower n l []).ring
      (frameTower n l []).ring)).restrictScalars ℂ

theorem lineCoordinate_tmul (g : (frameTower n l []).ring) (w : C.carrier) :
    lineCoordinate ι (g ⊗ₜ w) = ι w • (g : functions n) := by
  show (AlgebraTensorModule.rid ℂ (frameTower n l []).ring (frameTower n l []).ring)
    (LinearEquiv.baseChange ℂ (frameTower n l []).ring C.carrier ℂ ι (g ⊗ₜ w)) = _
  rw [LinearEquiv.baseChange_tmul, AlgebraTensorModule.rid_tmul]

theorem lineCoordinate_smul (f : (frameTower n l []).ring)
    (m : (C.baseChange (frameTower n l [])).carrier) :
    lineCoordinate ι (f • m) = (⟨f.1, f.2⟩ : functions n) * lineCoordinate ι m :=
  map_smul ((LinearEquiv.baseChange ℂ (frameTower n l []).ring C.carrier ℂ ι).trans
    (AlgebraTensorModule.rid ℂ (frameTower n l []).ring (frameTower n l []).ring)) f m

/-- The character by which the torus and the parity act on a line. -/
def lineWeight : ScaledTorus n (l + 1) × ℤˣ →* ℂˣ :=
  MonoidHom.toHomUnits
    { toFun := fun x => ι (C.action x (ι.symm 1))
      map_one' := by simp
      map_mul' := fun x y => by
        have h : C.action y (ι.symm 1) = ι (C.action y (ι.symm 1)) • ι.symm 1 :=
          ι.injective (by simp)
        rw [map_mul, Module.End.mul_apply, h, map_smul, map_smul, smul_eq_mul, ← h, mul_comm] }

theorem action_eq_lineWeight_smul (x : ScaledTorus n (l + 1) × ℤˣ) (w : C.carrier) :
    C.action x w = (lineWeight ι x : ℂ) • w := by
  have hw : w = ι w • ι.symm 1 := ι.injective (by simp)
  conv_lhs => rw [hw, map_smul]
  refine ι.injective ?_
  simp [lineWeight, mul_comm]

theorem lineCoordinate_action (x : ScaledTorus n (l + 1) × ℤˣ)
    (m : (C.baseChange (frameTower n l [])).carrier) :
    lineCoordinate ι ((C.baseChange (frameTower n l [])).action x m) =
      (lineWeight ι x : ℂ) •
        functionRep n (strongIncl Unit n 1 (firstTorus n l x.1)) (lineCoordinate ι m) := by
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := (lineCoordinate ι).toLinearMap ∘ₗ C.freeAction (frameTower n l []) x)
    (h := (lineWeight ι x : ℂ) • functionRep n (strongIncl Unit n 1 (firstTorus n l x.1)) ∘ₗ
      (lineCoordinate ι).toLinearMap) fun g w => ?_) m
  show lineCoordinate ι (C.freeAction _ x (g ⊗ₜ w)) = (lineWeight ι x : ℂ) •
    functionRep n (strongIncl Unit n 1 (firstTorus n l x.1)) (lineCoordinate ι (g ⊗ₜ w))
  rw [C.freeAction_tmul, action_eq_lineWeight_smul ι, lineCoordinate_tmul, lineCoordinate_tmul,
    map_smul, smul_eq_mul, mul_smul]
  exact congrArg _ ((congrArg (ι w • ·) (ringRep_bottom x.1 g)).trans (map_smul _ _ _).symm)

theorem lineCoordinate_operator (h0 : ∀ a, C.operator a = 0) (a : Root n (l + 1))
    (m : (C.baseChange (frameTower n l [])).carrier) :
    lineCoordinate ι ((C.baseChange (frameTower n l [])).operator a m) =
      (frameTower n l []).rootDerivation a (lineCoordinate ι m) := by
  refine LinearMap.congr_fun (TensorProduct.ext'
    (g := (lineCoordinate ι).toLinearMap ∘ₗ C.freeOperator (frameTower n l []) a)
    (h := (frameTower n l []).rootDerivation a ∘ₗ (lineCoordinate ι).toLinearMap)
    fun g w => ?_) m
  show lineCoordinate ι (C.freeOperator _ a (g ⊗ₜ w)) =
    (frameTower n l []).rootDerivation a (lineCoordinate ι (g ⊗ₜ w))
  rw [C.freeOperator_tmul, h0, LinearMap.zero_apply, tmul_zero, add_zero, lineCoordinate_tmul,
    lineCoordinate_tmul]
  exact (map_smul ((frameTower n l []).rootDerivation a) (ι w) g).symm

include ι in
theorem operator_outer_eq_zero (h0 : ∀ a, C.operator a = 0) (a : Root n l) :
    (C.baseChange (frameTower n l [])).operator (Root.outer 0 a) = 0 :=
  LinearMap.ext fun m => (lineCoordinate ι).injective (by
    rw [lineCoordinate_operator ι h0]
    exact (rootDerivation_bottom_outer a _).trans (map_zero (lineCoordinate ι)).symm)

end OblomkovRozansky
