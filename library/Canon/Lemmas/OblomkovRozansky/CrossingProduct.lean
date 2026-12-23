/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.OblomkovRozansky.CrossingChain
import Canon.Lemmas.OblomkovRozansky.GeneratorChain
import Canon.Lemmas.OblomkovRozansky.LocusPresentations

/-!
# A stabilisation times a crossing

Let `X` be a Koszul model of the equations of a stable subset `Z` of `𝒳_2` that does not depend on
the `Y`'s and has `X̃` upper triangular in both frames. Its convolution with a crossing, positive
or negative, resolves the fixed forms on the fibre product of `Z` with the graph closure of the
crossing, with values in one character. This is the general step of the relations between
crossings.

## Main results

* `OblomkovRozansky.exists_isResolvedBy_mul_crossing`.
-/

noncomputable section

open MatrixFactorization TensorProduct EquivariantFactorization

namespace OblomkovRozansky

attribute [local instance 1100] LinearOrder.toDecidableEq

variable {n : ℕ} {j : Fin (n - 1)}
  {X Y : MixedFactorization (configurationSpace n 2) (potential n)} {ι : Type} [Fintype ι]
  [LinearOrder ι]

/-- The character of a stabilisation of a crossing left on its last bottom. -/
def crossingTop (j : Fin (n - 1)) (χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ)
    (s : ScaledTorus n 2) : ℂˣ :=
  χ₀ ((1 : GL (Fin n) ℂ), s) * ∏ a ∈ crossingRoots j, crossingRowWeight j a (1, s)

/-- **A stabilisation times a crossing** resolves the fixed forms on the fibre over the graph
closure of the crossing. -/
theorem exists_isResolvedBy_mul_crossing
    {Z : SubMulAction (EquivGroup (GL (Fin n) ℂ) n 2) (configurationSpace n 2).Point}
    (hZY : ∀ ⦃w w' : (configurationSpace n 2).Point⦄, w.X = w'.X → w.g = w'.g → w ∈ Z → w' ∈ Z)
    (hX₀ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → framedX w k l = 0)
    (hX₁ : ∀ w ∈ Z, ∀ k l : Fin n, l < k → (((w.g 1)⁻¹).val * w.X * (w.g 1).val) k l = 0)
    {hX : X.LeftTrivial} {Φ : X.carrier ≃ₗ[ℂ] (Finset ι → ℂ)}
    {rowX : ι → (configurationSpace n 2).leftInvariants} (hMX : X.IsKoszulModel hX Φ rowX)
    (hDX : ∀ v, KoszulAugmentation.block hX Φ ∅ ∅
      ((1 : (configurationSpace n 2).InvariantForms) ⊗ₜ v) = 0)
    {χ₀ : StrongGroup (GL (Fin n) ℂ) n 2 → ℂˣ}
    (hY : IsKoszulStabilisation (crossingRow j) (crossingRowWeight j) χ₀ (lowerCount n + 1) Y)
    (hχ₀ : ∀ g, χ₀ (g, 1, 1) = 1)
    (hP : IsRelativePresentation (configurationSpace n 3)
      ((proj23 n).preimageLocus (parabolicGraph j)) (fibreProduct Z j)
      fun a => pullInvariant (proj12 n) (rowX a).2)
    (hPd : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (dualLocus Z j)
      fun _ : Fin 1 => fibreDual j)
    (hPe : IsRelativePresentation (configurationSpace n 3) (fibreLocus Z j) (equationLocus Z j)
      fun _ : Fin 1 => fibreEquation j) :
    ∃ (C : MixedFactorization (configurationSpace n 2) (potential n))
      (ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ),
      Nonempty (C ≅ convolutionObj X Y) ∧
      (∀ x v, ρ x v =
        KoszulAugmentation.bottomAction hMX (restrictTorus n (proj12 n).copies x.1, x.2) 1 *
          (crossingTop j χ₀ (restrictTorus n (proj23 n).copies x.1) : ℂ) *
          (((pairCharacter j x)⁻¹ : ℂˣ) : ℂ) * v) ∧
      C.IsResolvedBy ((proj13 n).locusInvariantsAction (equationLocus Z j) ρ)
        ((proj13 n).fixedEnd (BorelSpace.intertwinesUpTo_locusOperator_zero ρ)) := by
  have hχ := fun a μ => crossingRowWeight_scalingElement j a μ
  have hmem := crossingRow_mem (n := n) j
  have hG : ∀ a g, crossingRowWeight j a ((g, 1, 1) : StrongGroup (GL (Fin n) ℂ) n 2) = 1 :=
    fun a g => by
      by_cases h : a = crossingRoot j <;> simp [crossingRowWeight, unitRowWeight, h]
  obtain ⟨hYT, -, -, -, -⟩ := IsKoszulStabilisation.exists_isKoszulModel
    (row := fun a => (⟨crossingRow j a, hmem a⟩ : (configurationSpace n 2).leftInvariants))
    hY hχ hχ₀ hG
  obtain ⟨e, hS⟩ := IsKoszulStabilisation.exists_isSplitBasis (P := crossingRoots j) hY
    (crossingRowWeight_scalingPair j)
  let ρ : ScaledTorus n 3 × ℤˣ →* Module.End ℂ ℂ :=
    { toFun := fun x =>
        (KoszulAugmentation.bottomAction hMX (restrictTorus n (proj12 n).copies x.1, x.2) 1 *
          (crossingTop j χ₀ (restrictTorus n (proj23 n).copies x.1) : ℂ)) • LinearMap.id
      map_one' := LinearMap.ext fun v => by
        have h1 : crossingTop j χ₀ (1 : ScaledTorus n 2) = 1 := by
          have h2 : χ₀ ((1 : GL (Fin n) ℂ), (1 : ScaledTorus n 2)) = 1 := hχ₀ 1
          have h3 : ∀ a, crossingRowWeight j a
              ((1 : GL (Fin n) ℂ), (1 : ScaledTorus n 2)) = 1 := fun a => hG a 1
          simp [crossingTop, h2, h3]
        simp [h1, map_one, show restrictTorus n (proj12 n).copies 1 = 1 from map_one _,
          Prod.mk_one_one]
      map_mul' := fun x y => LinearMap.ext fun v => by
        have hb : ∀ p q : ScaledTorus n 2 × ℤˣ,
            KoszulAugmentation.bottomAction hMX (p * q) 1 =
              KoszulAugmentation.bottomAction hMX p 1 *
                KoszulAugmentation.bottomAction hMX q 1 := fun p q => by
          rw [map_mul, Module.End.mul_apply, ← smul_eq_mul,
            ← mul_one (KoszulAugmentation.bottomAction hMX q 1), ← smul_eq_mul, map_smul,
            smul_eq_mul, smul_eq_mul, smul_eq_mul]
          ring
        have ht : crossingTop j χ₀ (restrictTorus n (proj23 n).copies (x * y).1) =
            crossingTop j χ₀ (restrictTorus n (proj23 n).copies x.1) *
              crossingTop j χ₀ (restrictTorus n (proj23 n).copies y.1) := by
          have h : ∀ p : ScaledTorus n 2, ((crossingTop j χ₀ p : ℂˣ) : ℂ) • e (crossingRoots j) =
              Y.rep (strongIncl (GL (Fin n) ℂ) n 2 (1, p)) (e (crossingRoots j)) := fun p =>
            (hS.rep (1, p) (crossingRoots j)).symm
          refine Units.ext ?_
          have h2 := h (restrictTorus n (proj23 n).copies x.1 *
            restrictTorus n (proj23 n).copies y.1)
          rw [show ((1 : GL (Fin n) ℂ), restrictTorus n (proj23 n).copies x.1 *
              restrictTorus n (proj23 n).copies y.1) =
              ((1 : GL (Fin n) ℂ), restrictTorus n (proj23 n).copies x.1) *
              (1, restrictTorus n (proj23 n).copies y.1) by simp, map_mul, map_mul,
            Module.End.mul_apply, ← h, map_smul, ← h, smul_smul] at h2
          have h3 := congrArg (fun w => e.repr w (crossingRoots j)) h2
          simp only [map_smul, Finsupp.smul_apply, e.repr_self, Finsupp.single_eq_same,
            smul_eq_mul, mul_one] at h3
          rw [Prod.fst_mul, map_mul, Units.val_mul, h3, mul_comm]
        simp only [show (restrictTorus n (proj12 n).copies (x * y).1, (x * y).2) =
          (restrictTorus n (proj12 n).copies x.1, x.2) *
            (restrictTorus n (proj12 n).copies y.1, y.2) by simp, hb, ht,
          LinearMap.smul_apply, Module.End.mul_apply, LinearMap.id_coe, id_eq, smul_eq_mul,
          Units.val_mul]
        ring }
  have hρv : ∀ x v, ρ x v =
      KoszulAugmentation.bottomAction hMX (restrictTorus n (proj12 n).copies x.1, x.2) 1 *
        (crossingTop j χ₀ (restrictTorus n (proj23 n).copies x.1) : ℂ) * v := fun _ _ => rfl
  obtain ⟨C, hC, hres⟩ := exists_isResolvedBy_product (ρ := ρ) hYT hMX hDX hS even_crossing
    (fun r a _ => exists_lie_crossingRow_self r a) (fun a => (hmem a).1)
    (q := fun a => stageDual j a.1) (L := parabolicLocus j)
    (fun z => hasDualAt_crossing z.2)
    (row₁ := fun a => pullInvariant (proj23 n) (hmem a.1)) (fun _ _ => rfl)
    (row₂ := fun a => pullInvariant (proj23 n) (stageDual_mem (i := j) a.1)) (fun _ _ => rfl)
    (row₃ := fun a => pullInvariant (proj12 n) (rowX a).2) (fun _ _ => rfl)
    (isRelativePresentation_transitionRows (isPairProjection_proj23 n)
      (framedRoots_subset_crossingRoots j) (fun z => mem_parabolicLocus_iff)
      (fun a ha => crossingRow_of_ne j fun h => ha (mem_crossingRoots.2 (Or.inr h))) hmem)
    (isRelativePresentation_stageDual (isPairProjection_proj23 n)) hP (fun z hz => hz)
    hρv
  have hρ : ⨆ χ, weightVectors ρ χ = ⊤ := eq_top_iff.2 fun v _ =>
    Submodule.mem_iSup_of_mem
      (⟨⟨fun x => ρ x 1, by simp⟩, fun x y => by
        show ρ (x * y) 1 = ρ x 1 * ρ y 1
        rw [map_mul, Module.End.mul_apply, ← smul_eq_mul, ← mul_one (ρ y 1), ← smul_eq_mul,
          map_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul]
        ring⟩ : ScaledTorus n 3 × ℤˣ →* ℂ) fun x => by
        show ρ x v = ρ x 1 • v
        simp [ρ]
  obtain ⟨ρ', hρ', hres'⟩ := exists_isResolvedBy_equationLocus hX₀ hX₁ hρ hPd hPe
    (isResolvedBy_dualLocus hZY hX₀ hX₁ hres)
  refine ⟨C, ρ', hC, fun x v => ?_, hres'⟩
  rw [hρ', Units.smul_def, smul_eq_mul, hρv]
  ring

end OblomkovRozansky
