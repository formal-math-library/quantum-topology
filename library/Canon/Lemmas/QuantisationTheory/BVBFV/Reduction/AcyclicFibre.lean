/-
The fibres of a reduction of residual fields are acyclic.
-/
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.AcyclicDual
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.ResidualDifferential
import Canon.Lemmas.QuantisationTheory.BVBFV.Reduction.Subbundle

/-!
# The fibres of a reduction are acyclic

A closed residual field that a reduction carries to zero is the differential of another one: for
`A`-fields this is the acyclic complement of the smaller space, for `B`-fields its dual.

## Main results

* `QuantisationTheory.BVBFV.isAcyclic_ker_fibration`: the fibre over zero is acyclic.
-/

open scoped Manifold ContDiff Classical Matrix
open Module BVBFV FieldTheoryResults.BVBFV

set_option maxSynthPendingDepth 3

noncomputable section

namespace QuantisationTheory.BVBFV

variable {n : ℕ} {P : PolarisedManifold n} {W W' : ResidualSpace P} {ι : Type} [Fintype ι]
  {M : Bool → W'.Res → W.Res → ℝ}

/-- A residual field lies in the fibre over zero when its `A`-fields are carried to zero and its
`B`-fields pair to zero with the smaller space. -/
theorem mem_ker_fibration (hM : ∀ k t r, W.deg r ≠ W'.deg t → M k t r = 0) {g : ℤ}
    (v : residualPart W ι g) : v ∈ LinearMap.ker (fibration hM g) ↔
      ∀ i, projection M (fun r => v.1 (true, i, r)) = 0 ∧
        ∀ t, ∑ r, M true t r * v.1 (false, i, r) = 0 := by
  have h : ∀ k i t, (fibration hM g v).1 (k, i, t) = ∑ r, M (!k) t r * v.1 (k, i, r) :=
    mulVec_reductionMatrix_apply v.1
  rw [LinearMap.mem_ker, Subtype.ext_iff]
  refine ⟨fun e i => ⟨funext fun t => ?_, fun t => ?_⟩, fun e => funext fun ⟨k, i, t⟩ => ?_⟩
  · rw [projection_apply]
    exact (Finset.sum_congr rfl fun r _ => mul_comm _ _).trans ((h true i t).symm.trans
      (congrFun e _))
  · exact (h false i t).symm.trans (congrFun e _)
  · cases k
    · exact (h false i t).trans ((e i).2 t)
    · refine (h true i t).trans ((Finset.sum_congr rfl fun r _ => mul_comm _ _).trans ?_)
      exact (projection_apply _ t).symm.trans (congrFun (e i).1 t)

variable (hM : IsResidualReduction W W' M)
include hM

/-- **The fibre over zero is acyclic**: the complement of the smaller space of residual fields has
no cohomology. -/
theorem isAcyclic_ker_fibration :
    IsAcyclic (fieldDifferential W ι) fun g => LinearMap.ker (fibration (ι := ι) hM.1 g) := by
  have hsq : ∀ g : ℤ, ((g.negOnePow : ℤ) : ℝ) * ((g.negOnePow : ℤ) : ℝ) = 1 := fun g => by
    rw [← Int.cast_mul, ← Units.val_mul, Int.units_mul_self, Units.val_one, Int.cast_one]
  refine ⟨fun g c hc => LinearMap.mem_ker.2 ((fibration_fieldDifferential hM g c).trans (by
    rw [LinearMap.mem_ker.1 hc, map_zero])), fun g c hc hd => ?_⟩
  rw [mem_ker_fibration] at hc
  have hne : (((g - 1).negOnePow : ℤ) : ℝ) ≠ 0 := fun e => by
    have := hsq (g - 1)
    simp [e] at this
  have hA : ∀ i, ∃ a : W.Res → ℝ, (∀ r, 1 - (W.deg r : ℤ) ≠ g → a r = 0) ∧ projection M a = 0 ∧
      differentialA W a = fun r => c.1 (true, i, r) := fun i => by
    have h0 : ∀ r, (W.deg r : ℤ) ≠ 2 - g → c.1 (true, i, r) = 0 := fun r hr =>
      c.2 _ fun e => hr (by simp only [coordinateDegree, if_true] at e; omega)
    obtain ⟨q, hq⟩ | hq : (∃ q : ℕ, (q : ℤ) = 2 - g) ∨ ∀ q : ℕ, (q : ℤ) ≠ 2 - g := by
      by_cases h : ∃ q : ℕ, (q : ℤ) = 2 - g
      exacts [.inl h, .inr (not_exists.1 h)]
    · obtain ⟨a, h1, h2, h3⟩ := exists_primitive_of_projection_eq_zero hM (q := q)
        ⟨fun r hr => h0 r fun e => hr (by omega), funext fun s => by
          have h := congrFun (congrArg Subtype.val hd) (true, i, s)
          rw [fieldDifferential_apply, if_pos rfl] at h
          exact (mul_eq_zero.1 h).resolve_left hne⟩ (hc i).1
      exact ⟨a, fun r hr => h1 r fun e => hr (by omega), h2, h3⟩
    · exact ⟨0, fun r _ => rfl, map_zero _, (map_zero _).trans (funext fun r => (h0 r (hq _)).symm)⟩
  have hB : ∀ i, ∃ b : W.Res → ℝ, (∀ r, (W.deg r : ℤ) - 2 ≠ g → b r = 0) ∧
      (∀ t, ∑ r, M true t r * b r = 0) ∧ differentialB W b = fun r => c.1 (false, i, r) :=
    fun i => by
    have h0 : ∀ r, (W.deg r : ℤ) ≠ g + 1 → c.1 (false, i, r) = 0 := fun r hr =>
      c.2 _ fun e => hr (by simp only [coordinateDegree, Bool.false_eq_true, if_false] at e; omega)
    obtain ⟨q, hq⟩ | hq : (∃ q : ℕ, (q : ℤ) = g + 1) ∨ ∀ q : ℕ, (q : ℤ) ≠ g + 1 := by
      by_cases h : ∃ q : ℕ, (q : ℤ) = g + 1
      exacts [.inl h, .inr (not_exists.1 h)]
    · obtain ⟨b, h1, h2, h3⟩ := exists_primitive_of_pairing_eq_zero hM (q := q)
        (fun r hr => h0 r fun e => hr (by omega)) (funext fun s => by
          have h := congrFun (congrArg Subtype.val hd) (false, i, s)
          rw [fieldDifferential_apply, if_neg Bool.false_ne_true] at h
          exact (mul_eq_zero.1 ((mul_eq_zero.1 h).resolve_left hne)).resolve_left
            (pow_ne_zero _ (by norm_num))) (hc i).2
      exact ⟨b, fun r hr => h1 r fun e => hr (by omega), h2, h3⟩
    · exact ⟨0, fun r _ => rfl, fun t => by simp,
        (map_zero _).trans (funext fun r => (h0 r (hq _)).symm)⟩
  choose a ha hMa hda using hA
  choose b hb hMb hdb using hB
  let e : Bool × ι × W.Res → ℝ := fun y => ((g.negOnePow : ℤ) : ℝ) *
    if y.1 then a y.2.1 y.2.2 else (-1) ^ (n + W.deg y.2.2) * b y.2.1 y.2.2
  have he : e ∈ residualPart W ι g := by
    rintro ⟨_ | _, i, r⟩ hy
    · exact mul_eq_zero_of_right _ (mul_eq_zero_of_right _ (hb i r fun h => hy (by
        simpa [coordinateDegree] using h)))
    · exact mul_eq_zero_of_right _ (ha i r fun h => hy (by simpa [coordinateDegree] using h))
  have heA : ∀ i, (fun r => (⟨e, he⟩ : residualPart W ι g).1 (true, i, r)) =
      ((g.negOnePow : ℤ) : ℝ) • a i := fun i => rfl
  have heB : ∀ i r, (⟨e, he⟩ : residualPart W ι g).1 (false, i, r) =
      ((g.negOnePow : ℤ) : ℝ) * ((-1) ^ (n + W.deg r) * b i r) := fun i r => rfl
  refine ⟨⟨e, he⟩, (mem_ker_fibration _ _).2 fun i => ⟨?_, fun t => ?_⟩,
    Subtype.ext (funext fun ⟨k, i, s⟩ => ?_)⟩
  · rw [heA, map_smul, hMa, smul_zero]
  · rw [← mul_zero (((g.negOnePow : ℤ) : ℝ) * (-1) ^ (n + W'.deg t)), ← hMb i t, Finset.mul_sum]
    refine Finset.sum_congr rfl fun r _ => ?_
    by_cases hr : W.deg r = W'.deg t
    · rw [heB, hr]; ring
    · rw [hM.1 true t r hr]; ring
  · rw [fieldDifferential_apply]
    cases k
    · rw [if_neg Bool.false_ne_true, ← congrFun (hdb i) s, differentialB_apply, differentialB_apply,
        Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_congr rfl fun r _ => ?_
      by_cases hr : W.deg r = W.deg s + 1
      · have hsign : (-1 : ℝ) ^ (n + 1 + W.deg s) * (-1) ^ (n + (W.deg s + 1)) = 1 := by
          rw [show n + (W.deg s + 1) = n + 1 + W.deg s by ring, ← mul_pow]
          norm_num
        rw [heB, hr]
        linear_combination W.differential s r * b i r * (((g.negOnePow : ℤ) : ℝ) *
          ((g.negOnePow : ℤ) : ℝ) * hsign + hsq g)
      · rw [W.differential_eq_zero s r hr]; ring
    · rw [if_pos rfl, heA, map_smul, hda, Pi.smul_apply, smul_eq_mul, ← mul_assoc, hsq, one_mul]

end QuantisationTheory.BVBFV
