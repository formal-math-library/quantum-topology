/-
Bounds of unknowns and equations which are given by smooth functions with compact supports.
-/
import Canon.Lemmas.SeibergWitten.VortexSurface.BorderBounds
import Canon.Lemmas.SeibergWitten.VortexSurface.PathIntegral
import Canon.Lemmas.SeibergWitten.VortexSurface.SupBound

/-!
# Unknowns and equations given by smooth functions with compact supports

Combinations of finitely many smooth functions with compact supports are bounded if their
coefficients are. So are the unknowns and equations which they give.

## Main definition

* `SeibergWitten.VortexSurface.borderFunctions`: smooth functions with compact supports.

## Main results

* `SeibergWitten.VortexSurface.FunctionBorder.exists_forall_isBounded`: combinations of finitely
  many functions.
* `SeibergWitten.VortexSurface.FunctionBorder.exists_isBounded`: finitely many functions.
-/

open Manifold SeibergWitten.LargeField Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.VortexSurface

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]

/-- The smooth functions with compact supports in `Ω`. -/
def borderFunctions (Ω : Set (ℝ × Y)) : Submodule ℝ (ℝ → Y → ℍ[ℝ]) where
  carrier := {H | IsTestField Ω H}
  zero_mem' := ⟨contMDiff_const, .zero, (tsupport_eq_empty_iff.2 rfl).trans_subset (empty_subset Ω)⟩
  add_mem' h h' := ⟨h.1.add h'.1, h.2.1.add h'.2.1, (tsupport_add _ _).trans
    (union_subset h.2.2 h'.2.2)⟩
  smul_mem' c F h := by
    have h1 : IsTestField Ω fun t y => c • F t y :=
      ⟨(c • ContinuousLinearMap.id ℝ ℍ[ℝ]).contMDiff.comp h.1,
        h.2.1.smul_left (f := fun _ => c), (tsupport_smul_subset_right _ _).trans h.2.2⟩
    exact h1

variable [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y}
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)

include he

/-- Combinations of finitely many test fields with bounded coefficients are bounded. -/
private theorem exists_forall_norm_sum_le {ι : Type*} [Fintype ι] {V : ι → ℝ → Y → ℍ[ℝ]}
    (hV : ∀ j, IsTestField univ (V j)) (C : ℝ) : ∃ K, ∀ A : ι → ℝ, (∀ j, |A j| ≤ C) →
      let h t y := ∑ j, A j • V j t y
      (∀ t y i, ‖h t y‖ ≤ K ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K) ∧
        ∃ a, ∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K) := by
  have h0 {F : ℝ → Y → ℍ[ℝ]} (hF : IsTestField univ F) : ∃ B, ∀ t y, ‖F t y‖ ≤ B :=
    have ⟨B, hB⟩ := hF.1.continuous.bounded_above_of_compact_support hF.2.1
    ⟨B, fun t y => hB (t, y)⟩
  choose B hB using fun j => h0 (hV j)
  choose D hD using fun j i => h0 ((hV j).pathDeriv he (unit i))
  choose R hR using fun j => (hV j).exists_forall_eq_zero
  refine ⟨∑ j, C * |B j| + ∑ j, ∑ i, C * |D j i| + 2 * ∑ j, |R j|, fun A hA => ?_⟩
  intro h
  have hC (j : ι) : 0 ≤ C := (abs_nonneg _).trans (hA j)
  have h1 : 0 ≤ ∑ j, C * |B j| := Finset.sum_nonneg fun j _ => mul_nonneg (hC j) (abs_nonneg _)
  have h2 (j : ι) (i : Fin 4) : 0 ≤ C * |D j i| := mul_nonneg (hC j) (abs_nonneg _)
  have h3 : 0 ≤ ∑ j, ∑ i, C * |D j i| := Finset.sum_nonneg fun j _ => Finset.sum_nonneg fun i _ =>
    h2 j i
  have h4 : 0 ≤ ∑ j, |R j| := Finset.sum_nonneg fun j _ => abs_nonneg _
  refine ⟨fun t y i => ⟨?_, ?_⟩, -∑ j, |R j|, fun t y ht => ?_⟩
  · have h5 : ‖h t y‖ ≤ ∑ j, C * |B j| := (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => by
      rw [norm_smul]
      exact mul_le_mul (hA j) ((hB j t y).trans (le_abs_self _)) (norm_nonneg _) (hC j))
    linarith
  · have h5 : pathDeriv e h t y (unit i) = ∑ j, A j • pathDeriv e (V j) t y (unit i) :=
      pathDeriv_sum_clm (fun j => A j • ContinuousLinearMap.id ℝ ℍ[ℝ]) (fun j => (hV j).1) t y _
    have h6 : ‖pathDeriv e h t y (unit i)‖ ≤ ∑ j, ∑ i, C * |D j i| := by
      rw [h5]
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
      rw [norm_smul]
      exact (mul_le_mul (hA j) ((hD j i t y).trans (le_abs_self _)) (norm_nonneg _) (hC j)).trans
        (Finset.single_le_sum (f := fun i => C * |D j i|) (fun i _ => h2 j i) (Finset.mem_univ i))
    linarith
  · obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht
    have h5 : |t| ≤ ∑ j, |R j| := by
      by_contra h5
      have h6 : |R j| ≤ ∑ j, |R j| :=
        Finset.single_le_sum (f := fun j => |R j|) (fun i _ => abs_nonneg _) (Finset.mem_univ j)
      exact hj (by rw [hR j t y (((le_abs_self _).trans h6).trans_lt (not_le.1 h5)), smul_zero])
    have h6 := abs_le.1 h5
    exact ⟨h6.1, by linarith [h6.2]⟩

variable {Ω : Set (ℝ × Y)}

/-- Unknowns and equations that are combinations of finitely many test fields with bounded
coefficients are bounded. -/
theorem FunctionBorder.exists_forall_isBounded {p q : ℕ} (V : Fin p → borderFunctions Ω)
    (W : Fin q → borderFunctions Ω) (C : ℝ) : ∃ K Q, IsCompact Q ∧ Q ⊆ Ω ∧
      ∀ (r s : ℕ) (A : Fin r → Fin p → ℝ) (B : Fin s → Fin q → ℝ), (∀ i j, |A i j| ≤ C) →
        (∀ i j, |B i j| ≤ C) → (⟨r, s, fun i => (∑ j, A i j • V j : borderFunctions Ω),
          fun i => (∑ j, B i j • W j : borderFunctions Ω)⟩ : FunctionBorder Y).IsBounded e Q K := by
  have h0 {p : ℕ} (V : Fin p → borderFunctions Ω) : ∃ K Q, IsCompact Q ∧ Q ⊆ Ω ∧ ∀ A : Fin p → ℝ,
      (∀ j, |A j| ≤ C) → ∀ K' Q', K ≤ K' → Q ⊆ Q' →
        let h : ℝ → Y → ℍ[ℝ] := (∑ j, A j • V j : borderFunctions Ω)
        IsTestField Q' h ∧ (∀ t y i, ‖h t y‖ ≤ K' ∧ ‖pathDeriv e h t y (unit i)‖ ≤ K') ∧
          ∃ a, ∀ t y, h t y ≠ 0 → t ∈ Icc a (a + K') := by
    have h1 (j : Fin p) : IsTestField Ω (V j : ℝ → Y → ℍ[ℝ]) := (V j).2
    obtain ⟨K, hK⟩ := exists_forall_norm_sum_le he (V := fun j => V j)
      (fun j => ⟨(h1 j).1, (h1 j).2.1, subset_univ _⟩) C
    refine ⟨K, ⋃ j, tsupport fun p : ℝ × Y => (V j : ℝ → Y → ℍ[ℝ]) p.1 p.2,
      isCompact_iUnion fun j => (h1 j).2.1, iUnion_subset fun j => (h1 j).2.2,
      fun A hA K' Q' hKK' hQ => ?_⟩
    intro h
    have h2 (j : Fin p) : (V j : ℝ → Y → ℍ[ℝ]) ∈ borderFunctions Q' :=
      ⟨(h1 j).1, (h1 j).2.1, (subset_iUnion (fun j => tsupport fun p : ℝ × Y =>
        (V j : ℝ → Y → ℍ[ℝ]) p.1 p.2) j).trans hQ⟩
    have h3 : h = ∑ j, A j • (V j : ℝ → Y → ℍ[ℝ]) := by simp [h]
    have h4 : h = fun t y => ∑ j, A j • (V j : ℝ → Y → ℍ[ℝ]) t y := by
      ext1 t
      ext1 y
      simp [h3, Finset.sum_apply]
    obtain ⟨h5, a, h6⟩ := hK A hA
    rw [← h4] at h5 h6
    refine ⟨?_, fun t y i => ⟨(h5 t y i).1.trans hKK', (h5 t y i).2.trans hKK'⟩, a, fun t y ht =>
        Icc_subset_Icc_right (by linarith) (h6 t y ht)⟩
    rw [h3]
    exact (borderFunctions Q').sum_mem fun j _ => (borderFunctions Q').smul_mem _ (h2 j)
  obtain ⟨K, Q, hQ, hQΩ, hK⟩ := h0 V
  obtain ⟨K', Q', hQ', hQΩ', hK'⟩ := h0 W
  refine ⟨max K K', Q ∪ Q', hQ.union hQ', union_subset hQΩ hQΩ', fun r s A B hA hB => ?_⟩
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩)
  exacts [hK _ (hA i) _ _ (le_max_left _ _) subset_union_left,
    hK' _ (hB i) _ _ (le_max_right _ _) subset_union_right]

/-- Test fields are bounded. -/
theorem FunctionBorder.exists_isBounded {b : FunctionBorder Y}
    (h : ∀ i, IsTestField Ω (b.unknown i)) (h' : ∀ i, IsTestField Ω (b.equation i)) :
    ∃ K Q, IsCompact Q ∧ Q ⊆ Ω ∧ b.IsBounded e Q K := by
  obtain ⟨K, Q, hQ, hQΩ, hK⟩ := exists_forall_isBounded he (fun i => (⟨_, h i⟩ : borderFunctions Ω))
    (fun i => (⟨_, h' i⟩ : borderFunctions Ω)) 1
  have h1 {p : ℕ} (i j : Fin p) : |(Pi.single i 1 : Fin p → ℝ) j| ≤ 1 := by
    by_cases hij : j = i <;> simp [hij]
  refine ⟨K, Q, hQ, hQΩ, ?_⟩
  have h2 := hK b.m b.n (fun i => Pi.single i 1) (fun i => Pi.single i 1) h1 h1
  have h3 {p : ℕ} (V : Fin p → borderFunctions Ω) (i : Fin p) :
      ∑ j, (Pi.single i 1 : Fin p → ℝ) j • V j = V i := by
    simp [Pi.single_apply]
  simp only [h3] at h2
  exact h2

omit [IsManifold (𝓡 3) ∞ Y] he in
/-- Complex unknowns and equations given by test fields. -/
theorem FunctionBorder.isTestField_double {v : Y → Fin 3 → ℝ}
    (hv : ContMDiff (𝓡 3) 𝓘(ℝ, Fin 3 → ℝ) ∞ v) {b : FunctionBorder Y}
    (h : (∀ i, IsTestField Ω (b.unknown i)) ∧ ∀ i, IsTestField Ω (b.equation i)) :
    (∀ i, IsTestField Ω ((b.double v).unknown i)) ∧
      ∀ i, IsTestField Ω ((b.double v).equation i) := by
  have h1 {F : ℝ → Y → ℍ[ℝ]} (hF : IsTestField Ω F) (i : Fin 2) :
      IsTestField Ω fun t y => if i = 0 then F t y else F t y * imQ (v y) := by
    split_ifs
    · exact hF
    · exact hF.bilin (.mul ℝ ℍ[ℝ]) (g := fun _ y => imQ (v y))
        (imQCLM.contMDiff.comp (hv.comp contMDiff_snd))
  exact ⟨fun i => h1 (h.1 _) _, fun i => h1 (h.2 _) _⟩

omit [IsManifold (𝓡 3) ∞ Y] he

variable {b c : FunctionBorder Y} {K : ℝ}

namespace FunctionBorder.IsBounded

theorem append (h : b.IsBounded e Ω K) (h' : c.IsBounded e Ω K) :
    (b.append c).IsBounded e Ω K := by
  rintro _ (⟨i, rfl⟩ | ⟨i, rfl⟩) <;> refine i.addCases (fun i => ?_) fun i => ?_
  · exact h _ (.inl ⟨i, (Fin.append_left _ _ i).symm⟩)
  · exact h' _ (.inl ⟨i, (Fin.append_right _ _ i).symm⟩)
  · exact h _ (.inr ⟨i, (Fin.append_left _ _ i).symm⟩)
  · exact h' _ (.inr ⟨i, (Fin.append_right _ _ i).symm⟩)

theorem move (h : b.IsBounded e univ K) (a : ℝ) : (b.move a).IsBounded e univ K := by
  have h1 : (b.move a).move (-a) = b := by
    simp [FunctionBorder.move]
  exact of_move (a := -a) (by rwa [h1])

theorem of_isTestField {Ω' : Set (ℝ × Y)} (h : b.IsBounded e Ω' K)
    (h1 : ∀ i, IsTestField Ω (b.unknown i)) (h2 : ∀ i, IsTestField Ω (b.equation i)) :
    b.IsBounded e Ω K := fun f hf => ⟨by
      obtain ⟨i, rfl⟩ | ⟨i, rfl⟩ := hf
      exacts [h1 i, h2 i], (h f hf).2⟩

end FunctionBorder.IsBounded

end SeibergWitten.VortexSurface
