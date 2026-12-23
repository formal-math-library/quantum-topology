import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.Classical
import Canon.Other.Proofs.Lemmas.FiniteType.DrinfeldKohno.WeightFunctor
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.DeformationCriterion
import Canon.Other.Proofs.Lemmas.QuantumGroup.Family.Parameter
import Canon.Other.Proofs.QuantumGroup.FormalParameter
import Mathlib.RingTheory.Flat.Basic

/-!
# The formal deformation of a module

A finite-dimensional module `V` of a semisimple complex Lie algebra, extended to `ℂ⟦ℏ⟧` and
carried through a trivialisation of `U_ℏ`, is a weight representation at `exp (ℏ/2)` on
`ℂ⟦ℏ⟧ ⊗ V` with the weight spaces of `V`. As these determine a weight representation at such a
parameter, it is a quantum deformation of `V`.

## Main definitions

* `Canon.WeightRepresentation.formalDeformation`: the deformation.

## Main results

* `Canon.WeightRepresentation.envelopingAction_baseChangeOne`
* `Canon.WeightRepresentation.isQuantumDeformation_formalDeformation`
* `Canon.WeightRepresentation.exists_isQuantumDeformation_formal`
-/

noncomputable section

open scoped TensorProduct

namespace Canon

attribute [local instance 100] LieRing.ofAssociativeRing

namespace WeightRepresentation

open FormalQuantumGroup QuantumGroup

attribute [local instance] endAlgebra endAlgebra_isScalarTower

variable {I : Type} [DecidableEq I] {D : CartanDatum I} {V : Type} [AddCommGroup V] [Module ℂ V]
  [LieRingModule (D.lieAlgebra ℂ) V] [LieModule ℂ (D.lieAlgebra ℂ) V]
  [FiniteDimensional ℂ V]

omit [FiniteDimensional ℂ V] in
/-- After extension to formal power series an element of the enveloping algebra acts by the
extension of its action. -/
theorem envelopingAction_baseChangeOne (W : WeightRepresentation D.weightLattice (1 : ℂˣ))
    (x : UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ))
    (f : PowerSeries ℂ) (v : W.space) :
    (W.baseChangeOne (PowerSeries ℂ)).envelopingAction x (f ⊗ₜ[ℂ] v) =
      f ⊗ₜ[ℂ] UniversalEnvelopingAlgebra.lift ℂ (serreAction W) x v := by
  let ρ := (W.baseChangeOne (PowerSeries ℂ)).envelopingAction
  let π := UniversalEnvelopingAlgebra.lift ℂ (serreAction W)
  let S : Subalgebra ℂ (UniversalEnvelopingAlgebra ℂ (D.lieAlgebra ℂ)) :=
    { carrier := {x | ∀ (f : PowerSeries ℂ) (v : W.space), ρ x (f ⊗ₜ[ℂ] v) = f ⊗ₜ[ℂ] π x v}
      mul_mem' := fun {x y} hx hy f v => by
        rw [map_mul, map_mul]
        exact (congrArg (ρ x) (hy f v)).trans (hx f _)
      add_mem' := fun {x y} hx hy f v => by
        rw [map_add, map_add]
        exact (congrArg₂ (· + ·) (hx f v) (hy f v)).trans (TensorProduct.tmul_add _ _ _).symm
      algebraMap_mem' := fun c f v => by
        rw [AlgHom.commutes, AlgHom.commutes]
        change ((PowerSeries.C c) * f) ⊗ₜ[ℂ] v = f ⊗ₜ[ℂ] (c • v)
        rw [← PowerSeries.smul_eq_C_mul, TensorProduct.smul_tmul] }
  refine (show x ∈ S from ?_) f v
  rw [Classical.enveloping_eq_top S (fun i f v => ?_) (fun i f v => ?_)]
  · exact Algebra.mem_top
  · simp only [π, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact (LinearMap.congr_fun ((W.baseChangeOne (PowerSeries ℂ)).envelopingAction_gen i).2.1
      (f ⊗ₜ[ℂ] v)).trans (congrArg (f ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (serreAction_gen W i).2.1
          v).symm)
  · simp only [π, UniversalEnvelopingAlgebra.lift_ι_apply]
    exact (LinearMap.congr_fun ((W.baseChangeOne (PowerSeries ℂ)).envelopingAction_gen i).2.2
      (f ⊗ₜ[ℂ] v)).trans (congrArg (f ⊗ₜ[ℂ] ·) (LinearMap.congr_fun (serreAction_gen W i).2.2
          v).symm)

variable (V) in
/-- The module extended to formal power series and carried through a trivialisation. -/
def formalDeformation {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d) (hD : D.IsFiniteType)
    {q : (PowerSeries ℂ)ˣ} (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i) :
    WeightRepresentation D.weightLattice q :=
  τ.deform ((ofLieModule V hD).baseChangeOne (PowerSeries ℂ)) hD hq

/-- It is a quantum deformation of the module. -/
theorem isQuantumDeformation_formalDeformation {d : I → ℂˣ} (τ : EnvelopingTrivialisation D d)
    (hD : D.IsFiniteType) {q : (PowerSeries ℂ)ˣ} (hq : ∀ i, q ^ D.d i = FormalQuantumGroup.q d i)
    (hne : ∀ n : ℕ, n ≠ 0 → q ^ n ≠ 1)
    (hq1 : PowerSeries.constantCoeff (q : PowerSeries ℂ) = 1) :
    IsQuantumDeformation V (formalDeformation V τ hD hq) :=
  isQuantumDeformation_of_finrank_series hD (fun n hn => hne n hn.ne') hq1 fun μ =>
    finrank_baseChangeOne_weightSpace (ofLieModule V hD) μ

variable (V) in
/-- Every finite-dimensional module has a formal deformation at `exp (ℏ/2)`. -/
theorem exists_isQuantumDeformation_formal (hD : D.IsFiniteType) :
    ∃ W : WeightRepresentation D.weightLattice (formalExp (1 / 2 : ℂ)),
      IsQuantumDeformation V W := by
  let d : I → ℂˣ := fun i => Units.mk0 (D.d i : ℂ) (Nat.cast_ne_zero.2 (D.d_pos i).ne')
  obtain ⟨τ⟩ := nonempty_envelopingTrivialisation (k := ℂ) (d := d) hD fun i j => by
    simpa [d] using congrArg (Int.cast : ℤ → ℂ) (D.symmetrizable i j)
  have hq : ∀ i, formalExp (1 / 2 : ℂ) ^ D.d i = FormalQuantumGroup.q d i := fun i => by
    rw [← formalExp_pow_eq_q (D := D) (c := 1) (d := d) (fun i => by simp [d]) i]
    simp
  exact ⟨_, isQuantumDeformation_formalDeformation τ hD hq (fun n hn =>
    formalExp_pow_ne_one (by norm_num) n (Nat.pos_of_ne_zero hn)) (constantCoeff_formalExp _)⟩

end WeightRepresentation

end Canon

end
