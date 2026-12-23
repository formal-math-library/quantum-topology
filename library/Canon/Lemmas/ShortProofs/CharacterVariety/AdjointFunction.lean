/-
A function on a power of the group moved by conjugation at every element of the quantum group.
-/
import Canon.ChainFactorization.CharacterVariety
import Canon.Lemmas.ChainFactorization.CharacterVariety.FunctionMatrix
import Canon.Lemmas.ChainFactorization.CharacterVarietyFrobenius.TraceInvariants

/-!
# Functions moved by the conjugation action

A function on `G ^ (2 g)` moved by conjugation at the image of an element of the quantum group
under the quantum Frobenius, as a function of that element.

* `ShortProofs.CharacterVariety.adjointFunction`: a function moved by every element.
* `ShortProofs.CharacterVariety.evalAt_map_adjointFunction`: the matrix of a moved point.
-/

open CategoryTheory TensorProduct QuantumGroup Coalgebra AffineGroup WithConv
open ChainFactorization ChainFactorization.ClassicalCharacterVariety
open ChainFactorization.ClassicalPoint

noncomputable section

set_option backward.isDefEq.respectTransparency false

namespace ShortProofs.CharacterVariety

section Functions

variable {C H A B : Type*} [Ring H] [HopfAlgebra ℂ H] [Ring A] [Algebra ℂ A] [Ring B]
  [Algebra ℂ B] [CommRing C] [Algebra ℂ C]

/-- An algebra map applied to the values of a function on `H`. -/
def postcompose (f : A →ₐ[ℂ] B) : WithConv (H →ₗ[ℂ] A) →ₐ[ℂ] WithConv (H →ₗ[ℂ] B) where
  toFun u := toConv (f.toLinearMap ∘ₗ u.ofConv)
  map_one' := by
    ext h
    simp [LinearMap.convOne_apply]
  map_mul' u v := by
    ext h
    simp [(ℛ ℂ h).convMul_apply]
  map_zero' := by
    ext h
    simp
  map_add' u v := by
    ext h
    simp
  commutes' c := by
    ext h
    simp [LinearMap.convAlgebraMap_apply]

theorem postcompose_apply (f : A →ₐ[ℂ] B) (u : WithConv (H →ₗ[ℂ] A)) (h : H) :
    (postcompose f u).ofConv h = f (u.ofConv h) :=
  rfl

/-- The action on the values of an algebra map, as a function on `H`. -/
def actValues (act : Bialgebra.ModuleAlgebra ℂ H A) (f : C →ₐ[ℂ] A) :
    C →ₐ[ℂ] WithConv (H →ₗ[ℂ] A) :=
  AlgHom.ofLinearMap
    ((WithConv.linearEquiv ℂ (H →ₗ[ℂ] A)).symm.toLinearMap ∘ₗ
      act.act.toLinearMap.flip ∘ₗ f.toLinearMap)
    (by
      ext h
      simp [act.act_one, LinearMap.convOne_apply, Algebra.algebraMap_eq_smul_one])
    (fun a b => by
      ext h
      rw [(ℛ ℂ h).convMul_apply]
      change act.act h (f (a * b)) = _
      rw [map_mul, act.act_mul, ← (ℛ ℂ h).eq]
      simp [TensorProduct.sum_tmul])

theorem actValues_apply (act : Bialgebra.ModuleAlgebra ℂ H A) (f : C →ₐ[ℂ] A) (c : C) (h : H) :
    (actValues act f c).ofConv h = act.act h (f c) :=
  rfl

/-- A constant times a scalar function. -/
theorem constFunction_mul_scalar (x : C) (u : WithConv (H →ₗ[ℂ] ℂ)) (h : H) :
    (constFunction x * postcompose (Algebra.ofId ℂ C) u).ofConv h = u.ofConv h • x := by
  rw [(ℛ ℂ h).convMul_apply]
  simp only [constFunction, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.smulRight_apply, postcompose_apply, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, mul_smul_comm, mul_one, smul_smul,
    ← Finset.sum_smul]
  congr 1
  have h₁ := congrArg u.ofConv (Coalgebra.sum_counit_smul (ℛ ℂ h))
  simpa only [map_sum, map_smul, smul_eq_mul, mul_comm] using h₁

/-- Constants commute with scalar functions. -/
theorem commute_constFunction_scalar (x : C) (u : WithConv (H →ₗ[ℂ] ℂ)) :
    Commute (constFunction x) (postcompose (Algebra.ofId ℂ C) u) := by
  refine WithConv.ext (LinearMap.ext fun h => ?_)
  rw [constFunction_mul_scalar, (ℛ ℂ h).convMul_apply]
  simp only [constFunction, AlgHom.coe_mk, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    LinearMap.smulRight_apply, postcompose_apply, Algebra.ofId_apply,
    Algebra.algebraMap_eq_smul_one, smul_mul_assoc, mul_smul_comm, one_mul, smul_smul,
    ← Finset.sum_smul]
  congr 1
  have h₁ := congrArg (fun t => u.ofConv (TensorProduct.rid ℂ H t))
    (Coalgebra.sum_tmul_counit_eq (R := ℂ) (ℛ ℂ h))
  simpa [map_sum, mul_comm, -Coalgebra.sum_tmul_counit_eq] using h₁.symm

end Functions

variable {I : Type*} [Fintype I] {Λ : Type*} [AddCommGroup Λ] [Module.Free ℤ Λ]
  [Module.Finite ℤ Λ] {G : ReductiveDatum I Λ} {q : ℂˣ} {D : RibbonDatum G ℂ q} {g : ℕ}

variable (G q) in
/-- The value of a function on `G` at `S (Fr h)`, as a functional in `h`: the pairing of a
function with the inverse of an element of the quantum group. -/
def inversePairing : ClassicalFunctions G →ₗ[ℂ] (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] ℂ) :=
  LinearMap.lcomp ℂ ℂ
      (G.quantumFrobenius q : RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] G.envelopingAlgebra ℂ) ∘ₗ
    Hopf.DualSubalgebra.val (Hopf.FDRep.coeffSubalgebra (isGroupRep G)) ∘ₗ
      (HopfAlgebra.antipode ℂ : ClassicalFunctions G →ₗ[ℂ] ClassicalFunctions G)

theorem inversePairing_apply (y : ClassicalFunctions G) (h : RestrictedUq G.latticeDatum ℂ q) :
    inversePairing G q y h =
      Hopf.DualSubalgebra.val (Hopf.FDRep.coeffSubalgebra (isGroupRep G)) y
        (HopfAlgebra.antipode ℂ (G.quantumFrobenius q h)) :=
  Hopf.DualSubalgebra.val_antipode
    (Hopf.FDRep.isClosed_coeffSubalgebra (isGroupRep_dual G)) y _

variable (G q) in
/-- The pairing is multiplicative for the convolution product. -/
def inversePairingHom :
    ClassicalFunctions G →ₐ[ℂ] WithConv (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] ℂ) :=
  AlgHom.ofLinearMap
    ((WithConv.linearEquiv ℂ (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] ℂ)).symm.toLinearMap ∘ₗ
      inversePairing G q)
    (by
      refine WithConv.ext (LinearMap.ext fun h => ?_)
      change inversePairing G q 1 h = algebraMap ℂ ℂ (Coalgebra.counit (R := ℂ) h)
      change Hopf.DualSubalgebra.val _ (HopfAlgebra.antipodeAlgHom ℂ (ClassicalFunctions G) 1)
        (G.quantumFrobenius q h) = _
      rw [map_one]
      refine (Hopf.DualSubalgebra.val_one _).trans ?_
      exact CoalgHomClass.counit_comp_apply (G.quantumFrobenius q) h)
    (fun y z => by
      refine WithConv.ext (LinearMap.ext fun h => ?_)
      change inversePairing G q (y * z) h = _
      rw [(ℛ ℂ h).convMul_apply]
      change Hopf.DualSubalgebra.val _ (HopfAlgebra.antipodeAlgHom ℂ (ClassicalFunctions G) (y * z))
        (G.quantumFrobenius q h) = _
      rw [map_mul]
      refine (Hopf.DualSubalgebra.val_mul _ _ _).trans ?_
      rw [← CoalgHomClass.map_comp_comul_apply (G.quantumFrobenius q) h, ← (ℛ ℂ h).eq]
      simp only [map_sum, TensorProduct.map_tmul, LinearMap.mul'_apply]
      rfl)

variable (G q g) in
/-- A pair of a function on `G ^ (2 g)` and one on `G` as a function of an element of the quantum
group, with values in the functions on `G ^ (2 g)`. -/
def evaluateConjugator : FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G →ₐ[ℂ]
    WithConv (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] FramedRing (ClassicalFunctions G) g) :=
  Algebra.TensorProduct.lift constFunction
    ((postcompose (Algebra.ofId ℂ (FramedRing (ClassicalFunctions G) g))).comp
      (inversePairingHom G q))
    fun x y => commute_constFunction_scalar x (inversePairingHom G q y)

theorem evaluateConjugator_tmul (x : FramedRing (ClassicalFunctions G) g) (y : ClassicalFunctions G)
    (h : RestrictedUq G.latticeDatum ℂ q) :
    (evaluateConjugator G q g (x ⊗ₜ[ℂ] y)).ofConv h = inversePairing G q y h • x := by
  rw [evaluateConjugator, Algebra.TensorProduct.lift_tmul, AlgHom.comp_apply,
    constFunction_mul_scalar]
  rfl

variable (G g) in
/-- The conjugation of a tuple of points by the tautological point, on functions. -/
def framedConjugation :
    FramedRing (ClassicalFunctions G) g →ₐ[ℂ]
      FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G :=
  framedLift fun i => MulAut.conj (Points.of Algebra.TensorProduct.includeRight)
    (Points.map Algebra.TensorProduct.includeLeft (universalPoint (ClassicalFunctions G) g i))

variable (G q g) in
/-- A function on `G ^ (2 g)` moved by the conjugation at every element of the quantum group. -/
def adjointFunction : FramedRing (ClassicalFunctions G) g →ₐ[ℂ]
    WithConv (RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] FramedRing (ClassicalFunctions G) g) :=
  (evaluateConjugator G q g).comp (framedConjugation G g)

variable (V : ClassicalRep G ℂ) [Module.Finite ℂ V.V]

/-- The representation of the quantum group on the pull-back of `V`. -/
abbrev pullRep : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] Module.End ℂ V.V :=
  V.ρ.comp (G.quantumFrobenius q : RestrictedUq G.latticeDatum ℂ q →ₐ[ℂ] G.envelopingAlgebra ℂ)

/-- The matrix of a moved point is `∑ S(h₁) X h₂`. -/
theorem evalAt_map_adjointFunction (i : Loops g) (h : RestrictedUq G.latticeDatum ℂ q) :
    evalAt h (Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V))
        (adjointFunction G q g) (pointMatrix V (universalPoint (ClassicalFunctions G) g i))) =
      (conjMap (pullRep V) h).rTensor (FramedRing (ClassicalFunctions G) g)
        (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) := by
  let c : Points ℂ (ClassicalFunctions G)
      (FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G) :=
    Points.of Algebra.TensorProduct.includeRight
  let x : Points ℂ (ClassicalFunctions G)
      (FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G) :=
    Points.map Algebra.TensorProduct.includeLeft (universalPoint (ClassicalFunctions G) g i)
  have hmap : ∀ (P : Points ℂ (ClassicalFunctions G) (FramedRing (ClassicalFunctions G) g))
      {C : Type _} [CommRing C] [Algebra ℂ C]
      (f : FramedRing (ClassicalFunctions G) g →ₐ[ℂ] C),
      Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V)) f (pointMatrix V P) =
        pointMatrix V (Points.map f P) := fun P C _ _ f => by
    rw [pointMatrix, pointMatrix, ← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp]
    rfl
  let R := Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V)) (evaluateConjugator G q g)
  have hR : Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V))
      (adjointFunction G q g) (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) =
      R (pointMatrix V (c * x * c⁻¹)) := by
    rw [adjointFunction, ← (AlgHom.id ℂ (Module.End ℂ V.V)).comp_id,
      Algebra.TensorProduct.map_comp, AlgHom.comp_apply, hmap, framedConjugation,
      map_framedLift_universalPoint]
    rfl
  have hentry : ∀ (P : Points ℂ (ClassicalFunctions G)
      (FramedRing (ClassicalFunctions G) g ⊗[ℂ] ClassicalFunctions G))
      (ρ : RestrictedUq G.latticeDatum ℂ q →ₗ[ℂ] Module.End ℂ V.V),
      (∀ v φ a, (evaluateConjugator G q g (P.hom (ClassicalFunctions.coeff V v φ))).ofConv a =
        algebraMap ℂ (FramedRing (ClassicalFunctions G) g) (φ (ρ a v))) →
      R (pointMatrix V P) = repMatrix (FramedRing (ClassicalFunctions G) g) ρ := fun P ρ hP => by
    refine eq_of_coef (Module.finBasis ℂ V.V) fun j k => ?_
    refine WithConv.ext (LinearMap.ext fun a => ?_)
    rw [coef, entriesOf_map, ← coef, coef_pointMatrix, hP, coef, repMatrix, entriesOf_ofEntries]
    rfl
  have hleft : R (pointMatrix V x) =
      constMatrix (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) := by
    rw [show pointMatrix V x = Algebra.TensorProduct.map (AlgHom.id ℂ (Module.End ℂ V.V))
      Algebra.TensorProduct.includeLeft
        (pointMatrix V (universalPoint (ClassicalFunctions G) g i)) from
        (hmap _ _).symm, constMatrix]
    rw [← AlgHom.comp_apply, ← Algebra.TensorProduct.map_comp, evaluateConjugator,
      Algebra.TensorProduct.lift_comp_includeLeft]
    rfl
  have hc : R (pointMatrix V c) =
      repMatrix (FramedRing (ClassicalFunctions G) g)
        ((pullRep V).toLinearMap ∘ₗ HopfAlgebra.antipode ℂ) :=
    hentry c _ fun v φ a => by
      change (evaluateConjugator G q g (1 ⊗ₜ[ℂ] ClassicalFunctions.coeff V v φ)).ofConv a = _
      rw [evaluateConjugator_tmul, inversePairing_apply, ← Hopf.bialgHom_antipode,
        ← Algebra.algebraMap_eq_smul_one]
      rfl
  have hc' : R (pointMatrix V c⁻¹) =
      repMatrix (FramedRing (ClassicalFunctions G) g) (pullRep V).toLinearMap := by
    refine left_inv_eq_right_inv (a := R (pointMatrix V c)) ?_ ?_
    · rw [← map_mul, ← pointMatrix_mul, inv_mul_cancel, pointMatrix_one, map_one]
    · rw [hc]
      exact (isUnit_repMatrix (B := (FramedRing (ClassicalFunctions G) g)) (pullRep (q := q) V)).2
  rw [hR, pointMatrix_mul, pointMatrix_mul, map_mul R, map_mul R, hc, hc', hleft]
  exact evalAt_moved (pullRep V) _ h

end ShortProofs.CharacterVariety

end
