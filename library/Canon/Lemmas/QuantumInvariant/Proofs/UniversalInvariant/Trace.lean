/-
Functionals at the universal invariant of a bottom tangle, modulo the powers of the parameter.
-/
import Canon.Bridge.Proofs.Hopf.UniversalInvariant
import Canon.Lemmas.Links2.Proofs.QuantumGroup.FormalUniversalInvariant
import Canon.Lemmas.Links3.Proofs.QuantumGroup.FormalTensorPower
import Canon.Lemmas.QuantumInvariant.Proofs.UniversalInvariant.HighestWeight

/-!
# Quantum traces at the universal invariant of a bottom tangle

Let `T` be a sliced word of a bottom tangle and `J_T` its universal invariant in the completed
tensor power of `U_h(𝔤)`.  Modulo `h ^ N` the value of a product of functionals at `J_T` is the
value of the induced functionals of the quotient `U_h(𝔤) / h ^ N` at the invariant of the bead
calculus in this ribbon Hopf algebra.  For the quantum traces of modules with given highest weights
the functionals are the traces in lattices of the simple modules over the Laurent series.

## Main results

* `mk_completedPowerForm_universalInvariant`: any functionals.
* `mk_quantumTraces_universalInvariant`: the quantum traces.
-/

noncomputable section

open PowerSeries Canon.FormalQuantumGroup Canon.BeadCalculus QuantumGroup
open QuantumGroup.UhB (halfParameter)
open Published2.Links.FormalUh
open Diagram.Sliced (bottomBeads IsBottomTangle)

namespace QuantumInvariant.UniversalInvariant

variable {I : Type*} {k : Type*} [Field k] [CharZero k] [Algebra ℚ k]
  {C : CartanDatum I} {d : I → kˣ} {N n : ℕ} {T : List (List Diagram.Elementary)}

omit [CharZero k] in
/-- A product of functionals at a tensor of polynomials, modulo `h ^ N`. -/
theorem lift_truncFunctional_mapPower (hd : ∀ i, (d i : k) = C.d i)
    (f : Fin n → (UhB k C (halfParameter k) →ₗ[k⟦X⟧] k⟦X⟧))
    (z : PiTensorProduct k fun _ : Fin n => Polynomial (Free I k)) :
    PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar k N) (Fin n)
          (TruncScalar k N)).compLinearMap fun i =>
        truncFunctional (N := N) (f i ∘ₗ (equiv (C := C) hd).toLinearMap))
        (mapPower (TruncScalar k N) (truncPoly C.toOther.a d N).toLinearMap n z) =
      Ideal.Quotient.mk _ (Hadic.completedPowerForm k f
        (Hadic.toCompletion k _ (mapPower k⟦X⟧ (polyClass hd).toLinearMap n z))) := by
  induction z using PiTensorProduct.induction_on with
  | add y z hy hz => simp only [map_add, hy, hz]
  | smul_tprod r g =>
    rw [map_smul (mapPower (TruncScalar k N) _ n), map_smul (mapPower k⟦X⟧ _ n),
      LinearMap.map_smul_of_tower, ← algebraMap_smul k⟦X⟧ r (mapPower k⟦X⟧ _ n _), map_smul,
      map_smul, algebraMap_smul, ← Ideal.Quotient.mkₐ_eq_mk k, map_smul]
    refine congrArg _ ?_
    rw [mapPower_tprod, mapPower_tprod, PiTensorProduct.lift.tprod, Hadic.completedPowerForm,
      Hadic.completionLinearLift_toCompletion, PiTensorProduct.lift.tprod]
    simp [truncPoly, polyClass_apply, seriesClass, polySeries]

variable [Fintype I] [DecidableEq I] {w : List I}

/-- The invariant of the bead calculus in the truncated quantum group is the product of the
truncated beads. -/
theorem universalInvariant_eq_mapPower [IsSymmetrisedCartan C.toOther.a d]
    (h : IsStandardData C.toOther d w) (hT : IsBottomTangle T n) :
    Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) hT.toDiagram =
      mapPower (TruncScalar k N) (truncPoly C.toOther.a d N).toLinearMap n
        (truncatedProduct n h N (bottomBeads T n)) := by
  set hv := isRibbonElement_truncRibbon (N := N) h
  set φ := truncPoly C.toOther.a d N
  have hS (z : Polynomial (Free I k)) :
      φ (antipodeTrunc d N z) = HopfAlgebra.antipode (TruncScalar k N) (φ z) :=
    (truncMk_eq_of_coeff_eq fun m hm => coeff_antipodeTrunc d z hm).trans
      (antipode_truncMk _ _ _ _).symm
  let R (o : Bool) := mapSquare (TruncScalar k N) φ.toLinearMap (crossingTrunc C.toOther d w h N o)
  have hR : crossingElement hv = fun o => if o then R true else R false :=
    funext fun o => by cases o <;> exact crossingElement_truncation h hv _
  rw [truncatedProduct, Hopf.mapPower_beadValue φ hS, ← Hopf.tangleBeads_eq_bottomBeads hT]
  refine Eq.trans ?_ ((hT.readFrom_decorate_eq_lift_beadMul
    (Diagram.Sliced.BeadData.ofRibbon hv) (R true) (R false)).trans ?_)
  · rw [← hR]; rfl
  · simp only [Diagram.Sliced.BeadData.ofRibbon, balancedElement_truncRibbon,
      antipode_truncBalanced, φ, truncPoly_trunc]
    rfl

/-- The value of a product of functionals at the universal invariant, modulo `h ^ N`. -/
theorem mk_completedPowerForm_universalInvariant [IsSymmetrisedCartan C.toOther.a d]
    (hd : ∀ i, (d i : k) = C.d i) (h : IsStandardData C.toOther d w) (hC : C.IsFiniteType)
    (hw : C.IsLongestWord w) (hT : Diagram.Sliced.IsBottomTangle T n)
    (f : Fin n → (UhB k C (halfParameter k) →ₗ[k⟦X⟧] k⟦X⟧)) :
    Ideal.Quotient.mk _ (Hadic.completedPowerForm k f
        (UhB.universalInvariant k C hC ⟨w, hw⟩ T n)) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar k N) (Fin n)
          (TruncScalar k N)).compLinearMap fun i =>
        truncFunctional (N := N) (f i ∘ₗ (equiv (C := C) hd).toLinearMap))
        (Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) hT.toDiagram) := by
  rw [universalInvariant_eq_mapPower, lift_truncFunctional_mapPower hd, Ideal.Quotient.eq,
    ← map_sub]
  have h1 := mk_beadProduct_bottomBeads hd h
    (antipode_seriesClass hd h.symmetric fun _ _ hij => C.toOther.a_nonpos hij)
    (square_universalRMatrix hd h hC hw) (rootK_neg_twoRho hd hw) N T (n := n)
  rw [← Hadic.bottomTangleInvariant_eq_beadProduct k _ _ _ hT, ← sub_eq_zero, ← map_sub,
    Hadic.Truncation.mk_eq_zero_iff] at h1
  obtain ⟨y, hy⟩ := h1
  rw [Ideal.mem_span_singleton]
  refine ⟨Hadic.completedPowerForm k f y, ?_⟩
  rw [← smul_eq_mul, ← map_smul, hy]
  rfl

omit [CharZero k] [Fintype I] [DecidableEq I] in
/-- The two isomorphisms of the quantum group of the proofs with the official one are equal. -/
theorem equiv_eq (hd : ∀ i, (d i : k) = C.d i) (x : Canon.FormalQuantumGroup C.toOther.a d) :
    equiv hd x = Published3.Links.FormalQuantumGroup.equiv C d hd x := by
  obtain ⟨u, rfl⟩ := Canon.FormalQuantumGroup.mk_surjective x
  refine congrArg (UhB.mk k C (halfParameter k)) (PowerSeries.ext fun m => ?_)
  refine AlgHom.congr_fun (φ₁ := (symbols I k).toAlgHom)
    (φ₂ := (Published3.Links.FormalQuantumGroup.symbols I k).toAlgHom)
    (FreeAlgebra.hom_ext (funext fun i => ?_)) (coeff m u)
  rcases i with i | i | i
  exacts [(symbols_freeH i).trans (Published3.Links.FormalQuantumGroup.symbols_freeH i).symm,
    (symbols_freeE i).trans (Published3.Links.FormalQuantumGroup.symbols_freeE i).symm,
    (symbols_freeF i).trans (Published3.Links.FormalQuantumGroup.symbols_freeF i).symm]

/-- The quantum trace in a highest weight module is the trace in a lattice of the simple module of
the same weight. -/
theorem quantumCharacter_comp_equiv {I : Type} [Fintype I] [DecidableEq I] {C : CartanDatum I}
    {d : I → kˣ} (hd : ∀ i, (d i : k) = C.d i) (hC : C.IsFiniteType) {w : List I}
    (hw : C.IsLongestWord w) {V : Type*} [AddCommGroup V] [Module k⟦X⟧ V] [Module.Free k⟦X⟧ V]
    [Module.Finite k⟦X⟧ V] {ρ : UhB k C (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ V}
    {x : I → ℤ} {v : V} (hV : Published3.DrinfeldJimbo.IsHighestWeightModule ρ x v) {m : ℕ}
    {Λ : LatticeRep C.toOther (1 : k) d m} {top : Fin m} (hΛ : IsSimpleLattice Λ x top) :
    Hopf.quantumCharacter ρ (UhB.rootK k C (halfParameter k) (-C.twoRho)) ∘ₗ
      (equiv (C := C) hd).toLinearMap = Λ.toMatrixRep.balancedTrace w := by
  refine LinearMap.ext fun x => ?_
  rw [quantumCharacter_eq_of_isHighestWeightModule hC hV
    ((Published3.Links.SimpleLattice.isSimpleLattice_iff hd (C.isFiniteType_toOther hC)).1 hΛ),
    Published3.Links.FormalQuantumCharacter.balancedTrace_eq_quantumCharacter hd _ hw,
    LinearMap.comp_apply, ← equiv_eq hd x]
  rfl

/-- **The quantum traces at the universal invariant**, modulo `h ^ N`: for modules `V i` of the
highest weights `wt i` and lattices `Λ i` in the simple modules of these weights. -/
theorem mk_quantumTraces_universalInvariant {I : Type} [Fintype I] [DecidableEq I]
    {C : CartanDatum I} {d : I → kˣ} [IsSymmetrisedCartan C.toOther.a d] (hC : C.IsFiniteType)
    (w₀ : {w : List I // C.IsLongestWord w}) (h : IsStandardData C.toOther d w₀.1)
    (hT : IsBottomTangle T n) (wt : Fin n → I → ℤ) {V : Fin n → Type*} [∀ i, AddCommGroup (V i)]
    [∀ i, Module k⟦X⟧ (V i)] [∀ i, Module.Free k⟦X⟧ (V i)] [∀ i, Module.Finite k⟦X⟧ (V i)]
    (ρ : ∀ i, UhB k C (halfParameter k) →ₐ[k⟦X⟧] Module.End k⟦X⟧ (V i)) (v : ∀ i, V i)
    (hV : ∀ i, Published3.DrinfeldJimbo.IsHighestWeightModule (ρ i) (wt i) (v i))
    {size : Fin n → ℕ} (Λ : ∀ i, LatticeRep C.toOther (1 : k) d (size i)) {top : ∀ i, Fin (size i)}
    (hΛ : ∀ i, IsSimpleLattice (Λ i) (wt i) (top i)) :
    Ideal.Quotient.mk _ (Hadic.completedPowerForm k
        (fun i => Hopf.quantumCharacter (ρ i) (UhB.rootK k C (halfParameter k) (-C.twoRho)))
        (UhB.universalInvariant k C hC w₀ T n)) =
      PiTensorProduct.lift ((MultilinearMap.mkPiAlgebra (TruncScalar k N) (Fin n)
          (TruncScalar k N)).compLinearMap fun i =>
        truncFunctional (N := N) ((Λ i).toMatrixRep.balancedTrace w₀.1))
        (Canon.universalInvariant (isRibbonElement_truncRibbon (N := N) h) hT.toDiagram) := by
  have hd : ∀ i, (d i : k) = C.d i := h.coe_scaling
  rw [mk_completedPowerForm_universalInvariant hd h hC w₀.2 hT]
  simp only [quantumCharacter_comp_equiv hd hC w₀.2 (hV _) (hΛ _)]

end QuantumInvariant.UniversalInvariant
