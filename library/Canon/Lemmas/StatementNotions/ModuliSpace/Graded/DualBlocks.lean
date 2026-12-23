/-
Polystable bundles with values in a representation and its dual.
-/
import Canon.Lemmas.FurtherProofs.SemistableCriterion.AdjointRows
import Canon.Lemmas.FurtherProofs.SemistableCriterion.BlockSemistable
import Canon.Lemmas.SatakeTheory.CoarseFunctor.CompactGeneration.Bundles.InfinityGram
import Canon.Lemmas.StatementNotions.ModuliSpace.Graded.Polystable

/-!
# Polystable bundles in two dual blocks

Let a representation in two blocks be paired with itself such that the blocks are dual to each
other.  The vector bundle that it associates with a torsor is polystable if this is so for one
block.

## Main definitions

* `ClassicalLanglands.BunG.TwoChartTorsor.fibrePairing`: the pairing at the generic point.

## Main results

* `ClassicalLanglands.BunG.TwoChartTorsor.isPolystableFamily_of_block`
-/

noncomputable section

open AlgebraicSet CurveField Module TensorProduct
open ClassicalLanglands.Picard (TwoChartCurve)
open HopfAlgebra (AffineTorsor IsSelfPairing)
open LinearMap (BilinForm)

universe u

namespace CurveField

/-- A bilinear form that is regular on generators of a lattice is regular on it. -/
theorem apply_mem_regular {k K V ι : Type*} [Field k] [Field K] [Algebra k K] [AddCommGroup V]
    [Module k V] [Module K V] [IsScalarTower k K V] {B : BilinForm K V} {w : ι → V} {x : Place k K}
    (h : ∀ i j, B (w i) (w j) ∈ x.ring) {v v' : V} (hv : v ∈ generatedLattice w x)
    (hv' : v' ∈ generatedLattice w x) : B v v' ∈ regular x := by
  induction hv, hv' using Submodule.span_induction₂ with
  | mem_mem v v' hv hv' =>
    obtain ⟨f, hf, i, rfl⟩ := hv
    obtain ⟨g, hg, j, rfl⟩ := hv'
    simp only [map_smul, LinearMap.smul_apply, smul_eq_mul]
    exact (mul_mem hg (mul_mem hf (h i j)) : _ ∈ x.ring)
  | zero_left => rw [map_zero]; exact zero_mem _
  | zero_right => rw [map_zero]; exact zero_mem _
  | add_left v v' u _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | add_right v v' u _ _ _ h h' => rw [map_add]; exact add_mem h h'
  | smul_left r v u _ _ h =>
    rw [← algebraMap_smul K r v, map_smul, LinearMap.smul_apply, algebraMap_smul]
    exact Submodule.smul_mem _ r h
  | smul_right r v u _ _ h =>
    rw [← algebraMap_smul K r u, map_smul, algebraMap_smul]
    exact Submodule.smul_mem _ r h

end CurveField

namespace ClassicalLanglands.BunG.TwoChartTorsor

variable {k H F : Type u} [Field k] [CommRing H] [HopfAlgebra k H] [Field F] [Algebra k F]
  {C : TwoChartCurve k} (T : TwoChartTorsor H C k) (ψ : k ⊗[k] C.A →ₐ[k] F) {n : ℕ}
  {c : Fin n → Fin n → H} {σ : Equiv.Perm (Fin n)} (hσ : IsSelfPairing c σ)

/-- The pairing of a self-paired bundle at the generic point. -/
def fibrePairing : BilinForm F (T.Fibre ψ c) :=
  LinearMap.mk₂ F ((T.generic ψ).rowPairing hσ) ((T.generic ψ).rowPairing_add_left hσ)
    ((T.generic ψ).rowPairing_smul_left hσ) ((T.generic ψ).rowPairing_add_right hσ)
    ((T.generic ψ).rowPairing_smul_right hσ)

/-- The values of the pairing. -/
theorem algebraMap_fibrePairing (v w : T.Fibre ψ c) :
    algebraMap F (T.generic ψ) (T.fibrePairing ψ hσ v w) = ∑ l, v.1 l * w.1 (σ l) :=
  (T.generic ψ).algebraMap_rowPairing hσ v w

/-- The pairing is symmetric if its permutation is an involution. -/
theorem fibrePairing_comm (h : ∀ i, σ (σ i) = i) (v w : T.Fibre ψ c) :
    T.fibrePairing ψ hσ v w = T.fibrePairing ψ hσ w v := by
  refine (T.generic ψ).injective_algebraMap ?_
  rw [algebraMap_fibrePairing, algebraMap_fibrePairing, ← Equiv.sum_comp σ]
  exact Finset.sum_congr rfl fun l _ ↦ by rw [h, mul_comm]

/-- The pairing is nondegenerate. -/
theorem eq_zero_of_fibrePairing (hc : FDComod.IsComatrix (k := k) c) {v : T.Fibre ψ c}
    (h : ∀ w, T.fibrePairing ψ hσ v w = 0) : v = 0 := by
  have h1 (w : Fin n → T.generic ψ) : ∑ l, v.1 l * w (σ l) = 0 := by
    have hw : w ∈ Submodule.span (T.generic ψ).A ((T.generic ψ).rows c : Set (Fin n → _)) :=
      (T.generic ψ).span_rows hc ▸ Submodule.mem_top
    induction hw using Submodule.span_induction with
    | mem w hw =>
      exact (T.algebraMap_fibrePairing ψ hσ v ⟨w, hw⟩).symm.trans
        ((congrArg _ (h ⟨w, hw⟩)).trans (map_zero _))
    | zero => simp
    | add x y _ _ hx hy => simp [mul_add, Finset.sum_add_distrib, hx, hy]
    | smul r x _ hx =>
      simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ r]
      rw [← Finset.mul_sum, hx, mul_zero]
  have h2 (l) : v.1 l = 0 := by simpa [Pi.single_apply] using h1 (Pi.single (σ l) 1)
  exact Subtype.ext (funext h2)

variable {T ψ} [IsAlgClosed k] [IsDedekindDomain (k ⊗[k] C.A₀)] [IsDedekindDomain (k ⊗[k] C.A₁)]

/-- The pairing is regular on the lattices. -/
theorem fibrePairing_mem_ring (hψ : TwoChartCurve.IsFunctionField ψ)
    (hc : FDComod.IsComatrix (k := k) c) {x : Place k F} {v w : T.Fibre ψ c}
    (hv : v ∈ T.lattice ψ c x) (hw : w ∈ T.lattice ψ c x) :
    T.fibrePairing ψ hσ v w ∈ x.ring := by
  rcases x.ring.mem_or_inv_mem (ψ (C.coord k)) with hx | hx
  · rw [T.lattice_eq₀ hx] at hv hw
    refine apply_mem_regular (fun v w ↦ ?_) hv hw
    have h : T.fibrePairing ψ hσ (T.toFibre₀ ψ c v) (T.toFibre₀ ψ c w) = ψ (C.res₀ k _) :=
      (T.genericHom₀ ψ).rowPairing_mapRows hσ v w
    exact h ▸ (hψ.mem_range_iff₀ _).1 ⟨_, rfl⟩ x hx
  · rw [T.lattice_eq₁ hψ hc hx] at hv hw
    refine apply_mem_regular (fun v w ↦ ?_) hv hw
    have h : T.fibrePairing ψ hσ (T.toFibre₁ ψ c v) (T.toFibre₁ ψ c w) = ψ (C.res₁ k _) :=
      (T.genericHom₁ ψ).rowPairing_mapRows hσ v w
    exact h ▸ (hψ.mem_range_iff₁ _).1 ⟨_, rfl⟩ x hx

/-- **A semistable bundle in two dual blocks** is polystable if one of the blocks is. -/
theorem isPolystableFamily_of_block (hψ : TwoChartCurve.IsFunctionField ψ)
    {V : BundleQuotient.BlockRepresentation k H} (hV : V.IsIrreducible)
    (hL : IsSemistableFamily (T.lattice ψ V.c)) {b b' : ℕ}
    (hb : ∀ i, V.block i = b ∨ V.block i = b') (hσ : ∀ i, V.block (V.σ i) ≠ V.block i)
    (hσ' : ∀ i, V.σ (V.σ i) = i) (h : IsPolystableFamily (T.lattice ψ (V.blockCoeff b))) :
    IsPolystableFamily (T.lattice ψ V.c) := by
  have := hψ.isCurveField
  have := T.finiteDimensional_fibre ψ V.isComatrix
  have := T.finiteDimensional_fibre ψ (V.isComatrix_blockCoeff b)
  let B := T.fibrePairing ψ V.isSelfPairing
  have hmem {β : ℕ} {v : T.Fibre ψ V.c} : v ∈ LinearMap.range (T.ofBlock ψ V β) ↔
      ∀ i, V.block i ≠ β → v.1 i = 0 := V.mem_range_ofBlock_iff β
  have hW : IsCompl (LinearMap.range (T.ofBlock ψ V b)) (LinearMap.range (T.ofBlock ψ V b')) := by
    refine ⟨Submodule.disjoint_def.2 fun v hv hv' ↦ ?_, codisjoint_iff.2 (top_unique ?_)⟩
    · have h1 (i) : v.1 i = 0 := by
        by_cases hi : V.block i = b
        · refine hmem.1 hv' i fun hi' ↦ hσ i ?_
          rcases hb (V.σ i) with h | h
          exacts [h.trans hi.symm, h.trans hi'.symm]
        · exact hmem.1 hv i hi
      exact Subtype.ext (funext h1)
    · rw [← T.sup_range_ofBlock ψ V]
      refine Finset.sup_le fun β hβ ↦ ?_
      obtain ⟨i, -, rfl⟩ := Finset.mem_image.1 hβ
      rcases hb i with h | h <;> rw [h]
      exacts [le_sup_left, le_sup_right]
  have hB : B.IsRefl := fun v w h ↦ (T.fibrePairing_comm ψ V.isSelfPairing hσ' w v).trans h
  have hB' : B.Nondegenerate := (LinearMap.IsRefl.nondegenerate_iff_separatingLeft hB).2
    fun v ↦ T.eq_zero_of_fibrePairing ψ V.isSelfPairing V.isComatrix
  have h1 : IsPolystableFamily (restrict (T.lattice ψ V.c) (LinearMap.range (T.ofBlock ψ V b))) :=
    h.of_equiv (LinearEquiv.ofInjective _ (T.injective_ofBlock ψ V b)) fun x v ↦
      T.ofBlock_mem_lattice_iff ψ V b
  refine .of_isCompl hL hW h1 (.of_isOrtho hL hB' hB (fun x v hv w hw ↦
    fibrePairing_mem_ring V.isSelfPairing hψ V.isComatrix hv hw) hW (fun v hv w hw ↦ ?_) ?_ h1)
  · refine (T.generic ψ).injective_algebraMap ?_
    rw [map_zero]
    refine (T.algebraMap_fibrePairing ψ V.isSelfPairing w v).trans (Finset.sum_eq_zero fun l _ ↦ ?_)
    by_cases hl : V.block l = b'
    · rw [hmem.1 hv _ (hl ▸ hσ l), mul_zero]
    · rw [hmem.1 hw _ hl, zero_mul]
  · have hc := V.isComatrix_blockCoeff b'
    exact (T.bundleDegree_restrict_range_ofBlock ψ (T.isLatticeFamily_lattice hψ hc)).trans
      (T.bundleDegree_lattice hψ hc (hV.det_blockCoeff b'))

end ClassicalLanglands.BunG.TwoChartTorsor
