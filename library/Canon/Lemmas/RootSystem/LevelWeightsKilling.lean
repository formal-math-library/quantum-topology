/-
The weights of a given level of a simple Lie algebra, in terms of its Killing form.
-/
import Canon.Lemmas.Lie.HighestWeightCharacter.WeylFormula
import Canon.Lemmas.RootSystem.Highest
import Canon.Lemmas.RootSystem.LevelWeights
import Canon.Lemmas.RootSystem.Normalization
import Mathlib.Algebra.Lie.Weights.IsSimple
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.LinearAlgebra.RootSystem.CartanMatrix

/-!
# The weights of level `K` of a simple Lie algebra

Let `C` be the Cartan datum of a simple complex Lie algebra with highest root `θ`.  The set
`QuantumGroup.CartanDatum.levelWeights` of `C` consists of the dominant integral weights `μ` with
`0 ≤ (θ, μ) ≤ K`, in the multiple of the Killing form with `(θ, θ) = 2`.

## Main results

* `LieAlgebra.IsKilling.mem_levelWeights_iff`: the weights of level `K`.
-/

noncomputable section

open LieModule Module QuantumGroup
open scoped ComplexOrder

namespace QuantumGroup.CartanDatum

variable {I : Type*} [Fintype I] {C C' : CartanDatum I}

/-- Two indecomposable Cartan data with the same Cartan matrix have a common multiple. -/
theorem IsIndecomposable.exists_isMultiple (hI : C.IsIndecomposable) (h : C'.cartan = C.cartan) :
    ∃ (D : CartanDatum I) (m m' : ℕ), IsMultiple D C m ∧ IsMultiple D C' m' := by
  classical
  obtain ⟨⟨i₀⟩, hI⟩ := hI
  have key : ∀ i, C'.d i₀ * C.d i = C.d i₀ * C'.d i := by
    have h1 := hI {i | C'.d i₀ * C.d i = C.d i₀ * C'.d i} ⟨i₀, by simp [mul_comm]⟩
      fun i hi j hj => by
        by_contra h0
        refine hj (Finset.mem_filter.2 ⟨Finset.mem_univ _, ?_⟩)
        have h1 : (C'.d i₀ * C.d i : ℤ) = C.d i₀ * C'.d i := by
          exact_mod_cast (Finset.mem_filter.1 hi).2
        have h2 : (C.d j : ℤ) * C.cartan j i = C.d i * C.cartan i j := C.symm j i
        have h3 : (C'.d j : ℤ) * C.cartan j i = C'.d i * C.cartan i j := h ▸ C'.symm j i
        have h4 : C.cartan j i ≠ 0 := fun h5 => h0 <| by
          rw [h5, mul_zero] at h2
          exact (mul_eq_zero.1 h2.symm).resolve_left (by exact_mod_cast (C.d_pos i).ne')
        have h5 : (C'.d i₀ * C.d j : ℤ) = C.d i₀ * C'.d j := mul_right_cancel₀ h4 <| by
          linear_combination (C'.d i₀ : ℤ) * h2 + C.cartan i j * h1 - (C.d i₀ : ℤ) * h3
        exact_mod_cast h5
    exact fun i => by simpa using h1.ge (Finset.mem_univ i)
  refine ⟨{ C with
      d := fun i => C'.d i₀ * C.d i
      d_pos := fun i => Nat.mul_pos (C'.d_pos _) (C.d_pos _)
      symm := fun i j => ?_ }, C'.d i₀, C.d i₀, ⟨rfl, fun _ => rfl, C'.d_pos _⟩,
    ⟨h, key, C.d_pos _⟩⟩
  have := C.symm i j
  push_cast
  rw [mul_assoc, this, mul_assoc]

end QuantumGroup.CartanDatum

namespace LieAlgebra.IsKilling

variable {L : Type*} [LieRing L] [LieAlgebra ℂ L] [FiniteDimensional ℂ L] [IsKilling ℂ L]
  [IsSimple ℂ L] {H : LieSubalgebra ℂ L} [H.IsCartanSubalgebra] {b : (rootSystem H).Base}
  {I : Type*} [Fintype I] {e : I ≃ b.support} {C : CartanDatum I}

/-- The Cartan datum of a simple Lie algebra is indecomposable. -/
theorem isIndecomposable_of_isSimple
    (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ)) :
    C.IsIndecomposable := by
  classical
  have : Nontrivial (Dual ℂ H) := (inferInstance : (rootSystem H).IsIrreducible).nontrivial
  have : Nonempty H.root := by
    by_contra h0
    rw [not_nonempty_iff] at h0
    have h1 := RootPairing.IsRootSystem.span_root_eq_top (P := rootSystem H)
    rw [Set.range_eq_empty, Submodule.span_empty] at h1
    exact bot_ne_top h1
  refine ⟨b.support_nonempty.to_subtype.map e.symm, fun S ⟨i, hi⟩ hS =>
    Finset.eq_univ_iff_forall.2 fun j => ?_⟩
  have h := b.induction_on_cartanMatrix (fun k => e.symm k ∈ S) (i := e i) (j := e j) (by simpa)
    fun k l hk hkl => by
      by_contra hl
      refine hkl (Int.cast_injective (α := ℂ) ?_)
      have h1 := hC (e.symm k) (e.symm l)
      rw [hS _ hk _ hl, Equiv.apply_symm_apply, Equiv.apply_symm_apply] at h1
      rw [← h1]
      exact b.algebraMap_cartanMatrixIn_apply ℤ l k
  simpa using h

/-- `QuantumGroup.CartanDatum.levelWeights` is the set of the weights of level `K` of a simple
complex Lie algebra with the Cartan matrix of the datum: the dominant integral weights `μ` with
`0 ≤ (θ, μ) ≤ K`, where `θ` is the highest root and the form is the multiple of the Killing form
with `(θ, θ) = 2`. -/
theorem mem_levelWeights_iff
    (hC : ∀ i j, (rootSystem H).pairing (e j : H.root) (e i : H.root) = (C.cartan i j : ℂ))
    {θ : H.root} (hθ : ∀ α, (rootSystem H).root θ - (rootSystem H).root α ∈
      AddSubmonoid.closure ((rootSystem H).root '' b.support))
    {B : LinearMap.BilinForm ℂ (Dual ℂ H)} {c : ℂ}
    (hB : ∀ μ ν, B μ ν =
      c * killingForm ℂ L ((cartanEquivDual H).symm μ) ((cartanEquivDual H).symm ν))
    (hθθ : B ((rootSystem H).root θ) ((rootSystem H).root θ) = 2) {x : I → ℤ} {μ : Dual ℂ H}
    (hμ : ∀ i, μ ((rootSystem H).coroot (e i : H.root)) = x i) (K : ℕ) :
    x ∈ C.levelWeights K ↔
      (∀ i, 0 ≤ x i) ∧ 0 ≤ B ((rootSystem H).root θ) μ ∧ B ((rootSystem H).root θ) μ ≤ K := by
  classical
  obtain ⟨ω, hω⟩ := exists_weightHom H e
  have hI := isIndecomposable_of_isSimple hC
  obtain ⟨C', N, hc, hfin, hN, hform⟩ := exists_cartanDatum_killingForm hω hC
  obtain ⟨D, m, m', hm, hm'⟩ := hI.exists_isMultiple hc
  have hfinC : C.IsFiniteType := hm.isFiniteType_iff.2 (hm'.isFiniteType_iff.1 hfin)
  obtain rfl : ω x = μ := dual_ext_simpleCoroots e fun i => by rw [hω, hμ]
  -- the highest root
  obtain ⟨β, hβ, -⟩ := exists_toWeight_eq_root hω hC θ
  have hβC : β ∈ C.roots := mem_roots_of_weightHom_eq hω hC hβ
  have hcl : ∀ v ∈ AddSubmonoid.closure ((rootSystem H).root '' b.support),
      ∃ δ : I → ℤ, 0 ≤ δ ∧ ω (C.toWeight δ) = v := fun v hv => by
    induction hv using AddSubmonoid.closure_induction with
    | mem v hv =>
      obtain ⟨α, hα, rfl⟩ := hv
      exact ⟨Pi.single (e.symm ⟨α, hα⟩) 1, Pi.single_nonneg.2 zero_le_one, by
        rw [CartanDatum.toWeight_single, weightHom_simpleRoot hω hC, Equiv.apply_symm_apply]⟩
    | zero => exact ⟨0, le_rfl, by rw [C.toWeight_zero, map_zero]⟩
    | add v w _ _ hv hw =>
      obtain ⟨δ, hδ, rfl⟩ := hv
      obtain ⟨δ', hδ', rfl⟩ := hw
      exact ⟨δ + δ', add_nonneg hδ hδ', by rw [C.toWeight_add, map_add]⟩
  obtain rfl : C.highestRoot = β := C.highestRoot_eq_of_isGreatest ⟨hβC, fun γ hγ => by
    obtain ⟨α, hα⟩ := exists_root_eq_weightHom hω hC hγ
    obtain ⟨δ, hδ, h⟩ := hcl _ (hθ α)
    rw [← hβ, ← hα, ← map_sub, ← CartanDatum.toWeight_sub] at h
    exact sub_nonneg.1 (weightHom_toWeight_injective hω hC h ▸ hδ)⟩
  -- the form
  have hB' (y : I → ℤ) : N * B ((rootSystem H).root θ) (ω y) =
      c * (2 * C'.form C.highestRoot y) := by
    have h1 := hform y C.highestRoot
    rw [hm'.toWeight_eq.trans hm.toWeight_eq.symm, hβ] at h1
    have h2 : killingForm ℂ L ((cartanEquivDual H).symm (ω y))
        ((cartanEquivDual H).symm ((rootSystem H).root θ)) =
          ω y ((cartanEquivDual H).symm ((rootSystem H).root θ)) := by
      conv_rhs => rw [← (cartanEquivDual H).apply_symm_apply (ω y)]
      exact (cartanEquivDual_apply_apply ..).symm
    rw [hB, ← h1, ← h2, LieModule.traceForm_comm]
    ring
  have hform' (y : I → ℤ) : (m * C.form C.highestRoot y : ℂ) = m' * C'.form C.highestRoot y := by
    exact_mod_cast (hm.form_eq C.highestRoot y).symm.trans (hm'.form_eq C.highestRoot y)
  have hval : B ((rootSystem H).root θ) (ω x) = (C.corootPairing C.highestRoot x : ℤ) := by
    have h0 : (C.rootNorm C.highestRoot : ℂ) ≠ 0 :=
      Int.cast_ne_zero.2 (C.rootNorm_pos_of_mem_roots hβC).ne'
    have hN0 : (N : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hN.ne'
    have hm0 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.2 hm.pos.ne'
    have h1 : (C.corootPairing C.highestRoot x * C.rootNorm C.highestRoot : ℂ) =
        2 * C.form C.highestRoot x := by
      exact_mod_cast C.corootPairing_mul_rootNorm hβC x
    have h2 := hB' (C.toWeight C.highestRoot)
    rw [hβ, hθθ] at h2
    have h3 : (m * C.rootNorm C.highestRoot : ℂ) =
      m' * C'.form C.highestRoot (C.toWeight C.highestRoot) := hform' _
    refine mul_right_cancel₀ h0 (h1.symm ▸ mul_left_cancel₀ (mul_ne_zero hN0 hm0) ?_)
    linear_combination (N : ℂ) * B ((rootSystem H).root θ) (ω x) * h3 +
      m' * C'.form C.highestRoot (C.toWeight C.highestRoot) * hB' x - 2 * N * hform' x -
      m' * C'.form C.highestRoot x * h2
  rw [hval, CartanDatum.mem_levelWeights_iff]
  refine ⟨fun h => ⟨h.2.2.1, ?_, ?_⟩, fun h => ⟨hfinC, hI, h.1, ?_⟩⟩
  · exact_mod_cast C.corootPairing_highestRoot_nonneg h.2.2.1
  · exact_mod_cast h.2.2.2
  · exact_mod_cast h.2.2

end LieAlgebra.IsKilling
