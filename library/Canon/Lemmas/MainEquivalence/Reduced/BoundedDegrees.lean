import Canon.Lemmas.LanglandsSpectral.LS.ParabolicChart.OrbitChart
import Canon.Lemmas.MainEquivalence.DeepCoweights.LeastVector
import Canon.Lemmas.MainEquivalence.Reduced.ReducedDegrees
import Canon.MainEquivalence.DegreeParts

/-!
# Bundles with bounded degrees and their Borel forms

The degrees of a reduced Borel form are bounded if those of the highest weights are bounded above
and those of the characters of the group are given. These bounds can be read on the first
cohomology.

## Main results

* `HopfAlgebra.CellDatum.exists_forall_abs_degree_le`: all degrees are bounded.
* `HopfAlgebra.CellDatum.hasDegreesLE_iff`: the bounds in terms of a Borel form.
-/

noncomputable section

universe u

open AlgebraicSet CurveField PositiveGradedBialgebra TensorProduct Matrix
open ClassicalLanglands.BunG
open ClassicalLanglands.Picard (TwoChartCurve)
open Multiplicative (ofAdd)

namespace HopfAlgebra.CellDatum

variable {k H F X : Type u} {ι Y : Type*} [Field k] [CommRing H] [HopfAlgebra k H]
  [AddCommGroup X] [AddCommGroup Y] [Field F] [Algebra k F] {D : CellDatum k H ι X Y} {b : D.P.Base}
  [Finite ι] {n : b.support → ℕ} (V : ∀ i : b.support, D.FundamentalRep b i (n i)) {r : ℕ}
  {κ : Fin r → H} {χ : Fin r → X}

/-- **Degrees are bounded** if those of the highest weights are bounded above, those of the simple
roots below, and those of sufficiently many characters are given. -/
theorem exists_forall_abs_degree_le
    (hχ : ∀ x : X, ∃ N : ℕ, 0 < N ∧
      N • x ∈ AddSubgroup.closure (Set.range D.P.root ∪ Set.range χ))
    (θ : b.support → ℤ) (d : Fin r → ℤ) (M : ℤ) (x : X) :
    ∃ B : ℤ, ∀ f : X →+ ℤ, (∀ i, f ((V i).weight 0) ≤ θ i) → (∀ a, f (χ a) = d a) →
      (∀ i ∈ b.support, -M ≤ f (D.P.root i)) → |f x| ≤ B := by
  let S : AddSubgroup X :=
    { carrier := {x | ∃ B : ℤ, ∀ f : X →+ ℤ, (∀ i, f ((V i).weight 0) ≤ θ i) →
        (∀ a, f (χ a) = d a) → (∀ i ∈ b.support, -M ≤ f (D.P.root i)) → |f x| ≤ B}
      add_mem' := fun ⟨B, hB⟩ ⟨B', hB'⟩ ↦ ⟨B + B', fun f h₁ h₂ h₃ ↦ by
        rw [map_add]
        exact (abs_add_le _ _).trans (add_le_add (hB f h₁ h₂ h₃) (hB' f h₁ h₂ h₃))⟩
      zero_mem' := ⟨0, fun f _ _ _ ↦ by simp⟩
      neg_mem' := fun ⟨B, hB⟩ ↦ ⟨B, fun f h₁ h₂ h₃ ↦ by
        rw [map_neg, abs_neg]
        exact hB f h₁ h₂ h₃⟩ }
  have hS : Set.range D.P.root ∪ Set.range χ ⊆ S := by
    refine Set.union_subset ?_ (Set.range_subset_iff.2 fun a ↦ ⟨|d a|, fun f _ h₂ _ ↦ by rw [h₂]⟩)
    have := Set.range_subset_iff.2 fun i ↦ b.root_mem_span_int i
    refine this.trans (Submodule.span_le (p := AddSubgroup.toIntSubmodule S).2 ?_)
    rintro _ ⟨i, hi, rfl⟩
    let A : Matrix b.support b.support ℚ := .of (weightMatrix V)
    have hA : ∀ v : b.support → ℚ, (∀ j, v j < 0 → 0 ≤ (A *ᵥ v) j) → 0 ≤ v :=
      fun v hv ↦ nonneg_of_weightMatrix V hv
    obtain ⟨w, -, hw⟩ := MainEquivalence.exists_eq_mulVec_eq hA ∅ fun _ ↦ (-M : ℚ)
    refine ⟨⌊∑ j, |A ⟨i, hi⟩ j| * max |w j| |(θ j : ℚ)|⌋, fun f h₁ _ h₃ ↦ Int.le_floor.2 ?_⟩
    let v (j : b.support) : ℚ := f ((V j).weight 0)
    have hv (j) : (A *ᵥ v) j = f (D.P.root j) := (eq_sum_weightMatrix V f j).symm
    have hwv : w ≤ v := sub_nonneg.1 (hA _ fun j _ ↦ by
      rw [Matrix.mulVec_sub, Pi.sub_apply, hv, hw j (Set.notMem_empty j), sub_nonneg]
      exact_mod_cast h₃ j j.2)
    rw [Int.cast_abs, ← hv ⟨i, hi⟩]
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ ↦ ?_)
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (abs_le_max_abs_abs (hwv j) (Int.cast_le.2 (h₁ j)))
      (abs_nonneg _)
  obtain ⟨N, hN, hx⟩ := hχ x
  obtain ⟨B, hB⟩ := (AddSubgroup.closure_le S).2 hS hx
  refine ⟨B, fun f h₁ h₂ h₃ ↦ le_trans ?_ (hB f h₁ h₂ h₃)⟩
  rw [map_nsmul, nsmul_eq_mul, abs_mul, Nat.abs_cast]
  exact le_mul_of_one_le_left (abs_nonneg _) (by exact_mod_cast hN)

variable [IsAlgClosed k] [CharZero k] [IsCurveField k F] {C : TwoChartCurve k}
  {ψ : k ⊗[k] C.A →ₐ[k] F} (hψ : TwoChartCurve.IsFunctionField ψ) {T : TwoChartTorsor H C k}
  {s : T.RationalPoint ψ} {β : D.BorelForm F b} (hβ : ∀ x, (s.act (β.point x)).IsRegularAt x)
  {δ : ℕ} (hδ : (δ : ℤ) = degree (poleDivisor (k := k) (ψ (C.coord k)))) [D.P.IsReduced]

include hψ hβ hδ

/-- The bound for the first cohomology of the line of a character is one for its degree. -/
theorem lineDegreeLE_character_iff {κ : H} {χ : X}
    (hκ : FDComod.IsComatrix (k := k) fun _ _ : Fin 1 ↦ κ)
    (hκχ : D.torus κ = AddMonoidAlgebra.single χ 1) {θ : ℤ} :
    T.LineDegreeLE (fun _ _ : Fin 1 ↦ κ) δ (genus k F) θ ↔ β.degree χ ≤ θ := by
  obtain ⟨r, hr⟩ := b.exists_forall_root'_pos
  have hχ : ∀ p q : Fin 1, D.torus κ = if p = q then AddMonoidAlgebra.single χ 1 else 0 :=
    fun p q ↦ by rw [if_pos (Subsingleton.elim p q), hκχ]
  have h1 (x : Place k F) : pointHom (β.point x) κ = β.torus x (ofAdd χ) := by
    refine (β.pointHom_point hκ hχ x 0 0).trans ?_
    rw [D.pointMatrix_apply_of_le hχ hκ hr (β.unipotent_mem x) le_rfl, Matrix.one_apply_eq, one_mul]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · refine TwoChartTorsor.le_of_lineDegreeLE hψ hκ hβ (a := 1)
      (t := fun x ↦ β.torus x (ofAdd χ)) one_ne_zero
      (fun x ↦ ((β.torus x).toHomUnits (ofAdd χ)).ne_zero)
      (β.finite_torus.subset fun x hx h ↦ hx (by simp [h])) (fun x v hv ↦ ?_) hδ h
    simpa [h1] using hv 0
  · refine TwoChartTorsor.lineDegreeLE_of_triangular hψ hκ hβ (deg := 0)
      (fun x p q _ ↦ .inl (Subsingleton.elim p q)) hδ (e := 0)
      (fun p hp ↦ absurd (Subsingleton.elim p 0) hp) ?_
      fun p hp ↦ absurd (Subsingleton.elim p 0) hp
    simp only [h1]
    exact h

/-- **Bounded degrees** in terms of a Borel form. -/
theorem hasDegreesLE_iff (hκ : ∀ a, FDComod.IsComatrix (k := k) (fun _ _ : Fin 1 ↦ κ a))
    (hκχ : ∀ a, D.torus (κ a) = AddMonoidAlgebra.single (χ a) 1) {θ : b.support → ℤ}
    {d : Fin r → ℤ} : D.HasDegreesLE V κ δ (genus k F) θ d T ↔
      (∀ i, T.LineDegreeLE (V i).c δ (genus k F) (θ i)) ∧ ∀ a, β.degree (χ a) = d a := by
  have h (a) := lineDegreeLE_character_iff hψ hβ hδ (hκ a) (hκχ a) (θ := d a)
  have h' (a) : T.LineDegreeLE (fun _ _ : Fin 1 ↦ antipode k (κ a)) δ (genus k F) (-d a) ↔
      d a ≤ β.degree (χ a) := by
    have h0 : D.torus (antipode k (κ a)) = AddMonoidAlgebra.single (-χ a) 1 := by
      simp [LanglandsSpectral.map_antipode, hκχ, AddMonoidAlgebra.antipode_single]
    rw [lineDegreeLE_character_iff hψ hβ hδ (hκ a).transpose_antipode h0, map_neg, neg_le_neg_iff]
  exact ⟨fun hT ↦ ⟨hT.weight_le, fun a ↦ le_antisymm ((h a).1 (hT.character_le a))
    ((h' a).1 (hT.le_character a))⟩, fun ⟨h₁, h₂⟩ ↦ ⟨h₁, fun a ↦ (h a).2 (h₂ a).le,
      fun a ↦ (h' a).2 (h₂ a).ge⟩⟩

end HopfAlgebra.CellDatum

end
