/-
The inverse zigzag and the balanced element have the same traces on closed braids.
-/
import Canon.Lemmas.StrandChord.CoilIdentity
import Canon.Lemmas.StrandChord.LieWeight.ClosedBraid

/-!
# Exchanging the series of the inverse zigzag

A series `v` with constant term and counit `1` whose traces along the coils are, on irreducible
modules, powers of a scalar times its trace may replace the series of the inverse zigzag in the
trace of every closed braid (`StrandChord.mapCoeffs_trace_eq_of_coil`).
-/

open scoped TensorProduct
open UniversalEnvelopingAlgebra Braid Braid.BraidGroup

noncomputable section

namespace StrandChord

universe u v

attribute [local instance 100] LieRing.ofAssociativeRing

variable {k : Type u} [Field k] [CharZero k] [IsAlgClosed k] {g : Type v} [LieRing g]
  [LieAlgebra k g] {N : ℕ} {b : Module.Basis (Fin N) k g}
  (hx : Raw.IsInvariantFamily k fun a => UniversalEnvelopingAlgebra.ι k (b a))
  {Φ : CompletedChordAlgebra k (Fin 3)}

/-- **The same traces on closed braids.**  See the module docstring; the traces may be taken
against an operator `Q` that commutes with the operators of the tensor power. -/
theorem mapCoeffs_trace_mul_eq_of_coil (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0)
    (hperf : Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) = ⊤)
    (h : IsAssociator k Φ)
    (hΦ : ∀ i, PowerSeries.coeff i (CompletedChordAlgebra.lieWeightSeries k hx Φ) ∈
      invariants k g 3)
    (v : PowerSeries (UniversalEnvelopingAlgebra k g)) (hv0 : PowerSeries.coeff 0 v = 1)
    (hεv : ∀ i, lift k (0 : g →ₗ⁅k⁆ k) (PowerSeries.coeff (i + 1) v) = 0)
    (hv : ∀ (d : ℕ) (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k (Fin d → k)),
      (∀ S : Submodule k (Fin d → k), (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) →
      ∃ θ : PowerSeries k, ∀ m i, LinearMap.trace k _ (tensorEnd η (PowerSeries.coeff i
          (PowerSeries.map (lift k (legSumOn k g (Fin (m + 1)) Finset.univ)).toRingHom v *
            CompletedChordAlgebra.lieWeightSeries k hx
              (braidRep h (m + 1) (BraidRep.coil m)).left.val)) *
            permEnd (finRotate (m + 1))) =
        PowerSeries.coeff i (θ ^ m * PowerSeries.mk fun j =>
          LinearMap.trace k _ (η (PowerSeries.coeff j v))))
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V) {n : ℕ} (β : BraidGroup n)
    (Q : Module.End k (⨂[k] (_ : Fin n), V)) (hQ : ∀ y, Commute (tensorEnd η y) Q) :
    PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.C Q * (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (lift k (legSumOn k g (Fin n) Finset.univ)).toRingHom
              (zigzagSeries hx Φ)) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β))) =
      PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
          (PowerSeries.C Q * (PowerSeries.map (tensorEnd η).toRingHom
              (PowerSeries.map (lift k (legSumOn k g (Fin n) Finset.univ)).toRingHom
                v) *
            CompletedChordAlgebra.weightOperator hx η (braidRep h n β))) := by
  have hinv : ∀ {j : ℕ} (γ : BraidGroup j) (q : ℕ) (x : g),
      Commute (legSumOn k g (Fin j) Finset.univ x) (PowerSeries.coeff q
        (CompletedChordAlgebra.lieWeightSeries k hx (braidRep h j γ).left.val)) :=
    fun γ q x => (Subalgebra.mem_centralizer_iff k).mp
      (coeff_lieWeightSeries_left_braidRep_mem_invariantsOn hx h hΦ ht γ q) _ ⟨x, rfl⟩
  have : FiniteDimensional k (⨂[k] (_ : Fin n), V) :=
    Module.Finite.of_basis (Basis.piTensorProduct fun _ => Module.finBasis k V)
  ext i
  simp only [PowerSeries.mapCoeffs, AddMonoidHom.coe_mk, ZeroHom.coe_mk, PowerSeries.coeff_mk]
  rw [PowerSeries.coeff_C_mul, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
    PowerSeries.coeff_mul, Finset.mul_sum, Finset.mul_sum, map_sum, map_sum]
  refine Finset.sum_congr rfl fun p _ => ?_
  simp only [CompletedChordAlgebra.weightOperator_apply, PowerSeries.coeff_mul,
    PowerSeries.coeff_map, PowerSeries.coeff_C]
  rw [LinearMap.trace_mul_comm k Q, LinearMap.trace_mul_comm k Q, mul_assoc, mul_assoc]
  refine UniversalEnvelopingAlgebra.trace_coeff_eq_of_cycle hperf (zigzagSeries hx Φ) v
    (coeff_zero_zigzagSeries hx h) hv0 (counit_coeff_succ_zigzagSeries hx) hεv
    (fun m => CompletedChordAlgebra.lieWeightSeries k hx
      (braidRep h (m + 1) (BraidRep.coil m)).left.val) (fun m => ?_) (fun m => hinv _)
    (fun d η' hη' => exists_coil_trace hx η' B hB hb ht h hη') hv p.1
    ((tensorEnd η).comp (lift k (legSumOn k g (Fin n) Finset.univ))) _ ?_
  · rw [CompletedChordAlgebra.coeff_lieWeightSeries,
      BraidRep.component_zero_val_left_braidRep h, map_one]
  · refine UniversalEnvelopingAlgebra.commute_algHom_of_forall _ fun x => ?_
    refine Commute.mul_right ?_ (hQ _)
    refine Commute.sum_right _ _ _ fun q _ => ?_
    rw [AlgHom.comp_apply, UniversalEnvelopingAlgebra.lift_ι_apply]
    refine Commute.mul_right ((hinv β q.1 x).map (tensorEnd η)) ?_
    split_ifs
    · exact UniversalEnvelopingAlgebra.commute_permEnd_legSumOn η _ x
    · exact Commute.zero_right _

/-- **The same traces on closed braids.**  See the module docstring. -/
theorem mapCoeffs_trace_eq_of_coil (B : LinearMap.BilinForm k g) (hB : B.lieInvariant g)
    (hb : ∀ i j, B (b i) (b j) = if i = j then 1 else 0)
    (ht : ∀ z : g, ⁅z, ∑ a, b a ⊗ₜ[k] b a⁆ = 0)
    (hperf : Submodule.span k (Set.range fun p : g × g => ⁅p.1, p.2⁆) = ⊤)
    (h : IsAssociator k Φ)
    (hΦ : ∀ i, PowerSeries.coeff i (CompletedChordAlgebra.lieWeightSeries k hx Φ) ∈
      invariants k g 3)
    (v : PowerSeries (UniversalEnvelopingAlgebra k g)) (hv0 : PowerSeries.coeff 0 v = 1)
    (hεv : ∀ i, lift k (0 : g →ₗ⁅k⁆ k) (PowerSeries.coeff (i + 1) v) = 0)
    (hv : ∀ (d : ℕ) (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k (Fin d → k)),
      (∀ S : Submodule k (Fin d → k), (∀ a, ∀ w ∈ S, η a w ∈ S) → S = ⊥ ∨ S = ⊤) →
      ∃ θ : PowerSeries k, ∀ m i, LinearMap.trace k _ (tensorEnd η (PowerSeries.coeff i
          (PowerSeries.map (lift k (legSumOn k g (Fin (m + 1)) Finset.univ)).toRingHom v *
            CompletedChordAlgebra.lieWeightSeries k hx
              (braidRep h (m + 1) (BraidRep.coil m)).left.val)) *
            permEnd (finRotate (m + 1))) =
        PowerSeries.coeff i (θ ^ m * PowerSeries.mk fun j =>
          LinearMap.trace k _ (η (PowerSeries.coeff j v))))
    {V : Type*} [AddCommGroup V] [Module k V] [FiniteDimensional k V]
    (η : UniversalEnvelopingAlgebra k g →ₐ[k] Module.End k V) {n : ℕ} (β : BraidGroup n) :
    PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (lift k (legSumOn k g (Fin n) Finset.univ)).toRingHom
              (zigzagSeries hx Φ)) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β)) =
      PowerSeries.mapCoeffs (LinearMap.trace k (⨂[k] (_ : Fin n), V))
        (PowerSeries.map (tensorEnd η).toRingHom
            (PowerSeries.map (lift k (legSumOn k g (Fin n) Finset.univ)).toRingHom v) *
          CompletedChordAlgebra.weightOperator hx η (braidRep h n β)) := by
  simpa using mapCoeffs_trace_mul_eq_of_coil hx B hB hb ht hperf h hΦ v hv0 hεv hv η β 1
    fun _ => Commute.one_right _

end StrandChord

end
