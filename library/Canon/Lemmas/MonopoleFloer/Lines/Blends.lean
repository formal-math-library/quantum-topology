/-
Convex combinations of perturbations of monopole Floer theory with weights that depend on the time.
-/
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Compactness.Slab
import Canon.Lemmas.FurtherProofs.MonopoleKnot.Existence.FamilyBound

/-!
# Blends of perturbations

The equations of continuation maps between perturbations of one datum, and those of homotopies,
contain convex combinations of these perturbations, with weights that depend on the time.  They
change during finitely many intervals of length one only, and a small one-form may be added there.

## Main definitions

* `FurtherProofs.MonopoleKnot.IsWeightFamily B c w`: the weights.
* `FurtherProofs.MonopoleKnot.IsSmallForm e ρ c b`: small one-forms.
* `FurtherProofs.MonopoleKnot.IsBlend e q B n ρ p`: convex combinations of the perturbations `q i`
  up to a small one-form.

## Main results

* `FurtherProofs.MonopoleKnot.IsBlend.combine`: convex combinations of blends.
* `FurtherProofs.MonopoleKnot.IsBlend.shift`: blends at other times.
-/

open Manifold MonopoleFloer Set
open scoped ContDiff Manifold

noncomputable section

namespace FurtherProofs.MonopoleKnot

variable {κ : Type*} [Fintype κ] {n n' : ℕ}

/-- The functions `w i` of the time are the weights of convex combinations.  They change during the
intervals `[c j, c j + 1]` only, and `B k` bounds their derivatives of the order `k`. -/
structure IsWeightFamily (B : ℕ → ℝ) (c : Fin n → ℝ) (w : κ → ℝ → ℝ) : Prop where
  contDiff (i : κ) : ContDiff ℝ ∞ (w i)
  nonneg (i : κ) (t : ℝ) : 0 ≤ w i t
  sum_eq_one (t : ℝ) : ∑ i, w i t = 1
  abs_iteratedDeriv_le (i : κ) (k : ℕ) (t : ℝ) : |iteratedDeriv k (w i) t| ≤ B k
  deriv_eq_zero (i : κ) {t : ℝ} : (∀ j, t ∉ Icc (c j) (c j + 1)) → deriv (w i) t = 0

section

variable {B : ℕ → ℝ} {c : Fin n → ℝ} {c' : Fin n' → ℝ} {w w' : κ → ℝ → ℝ}

/-- **Convex combinations** of families of weights. -/
theorem IsWeightFamily.combine (h : IsWeightFamily B c w) (h' : IsWeightFamily B c' w') {a : ℝ}
    (ha : a ∈ Icc (0 : ℝ) 1) :
    IsWeightFamily B (Fin.append c c') fun i t => (1 - a) * w i t + a * w' i t where
  contDiff i := (contDiff_const.mul (h.contDiff i)).add (contDiff_const.mul (h'.contDiff i))
  nonneg i t := add_nonneg (mul_nonneg (sub_nonneg.2 ha.2) (h.nonneg i t))
    (mul_nonneg ha.1 (h'.nonneg i t))
  sum_eq_one t := by
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum, h.sum_eq_one, h'.sum_eq_one]
    ring
  abs_iteratedDeriv_le i k t := by
    have hk : ((k : ℕ∞) : WithTop ℕ∞) ≤ ∞ := mod_cast le_top
    rw [iteratedDeriv_fun_add
      ((contDiff_const (c := 1 - a)).mul ((h.contDiff i).of_le hk)).contDiffAt
      ((contDiff_const (c := a)).mul ((h'.contDiff i).of_le hk)).contDiffAt,
      iteratedDeriv_const_mul_field, iteratedDeriv_const_mul_field]
    refine (abs_add_le _ _).trans ?_
    rw [abs_mul, abs_mul, abs_of_nonneg ha.1, abs_of_nonneg (sub_nonneg.2 ha.2)]
    nlinarith [mul_le_mul_of_nonneg_left (h.abs_iteratedDeriv_le i k t) (sub_nonneg.2 ha.2),
      mul_le_mul_of_nonneg_left (h'.abs_iteratedDeriv_le i k t) ha.1]
  deriv_eq_zero i {t} ht := by
    have h1 := h.deriv_eq_zero i fun j => by simpa using ht (Fin.castAdd n' j)
    have h2 := h'.deriv_eq_zero i fun j => by simpa using ht (Fin.natAdd n j)
    rw [deriv_fun_add (((h.contDiff i).differentiable (by simp)).const_mul _ t)
      (((h'.contDiff i).differentiable (by simp)).const_mul _ t), deriv_const_mul_field,
      deriv_const_mul_field, h1, h2, mul_zero, mul_zero, add_zero]

/-- Weights at other times. -/
theorem IsWeightFamily.shift (h : IsWeightFamily B c w) (s : ℝ) :
    IsWeightFamily B (fun j => c j - s) fun i t => w i (t + s) where
  contDiff i := (h.contDiff i).comp (contDiff_id.add contDiff_const)
  nonneg i t := h.nonneg i _
  sum_eq_one t := h.sum_eq_one _
  abs_iteratedDeriv_le i k t := by
    rw [iteratedDeriv_comp_add_const]
    exact h.abs_iteratedDeriv_le i k _
  deriv_eq_zero i {t} ht := by
    rw [deriv_comp_add_const]
    exact h.deriv_eq_zero i fun j hj => ht j ⟨by linarith [hj.1], by linarith [hj.2]⟩

end

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] [MeasurableSpace Y] [BorelSpace Y]
  (e : Fin 3 → (x : Y) → TangentSpace (𝓡 3) x)

/-- The path of one-forms `b` is small: its derivatives up to the order `ρ⁻¹` are bounded by `ρ`.
It is zero outside the intervals `[c j, c j + 1]`. -/
structure IsSmallForm (ρ : ℝ) (c : Fin n → ℝ) (b : ℝ → Y → Fin 3 → ℝ) : Prop where
  contMDiff : ContMDiff (𝓘(ℝ, ℝ).prod (𝓡 3)) 𝓘(ℝ, Fin 3 → ℝ) ∞ fun p : ℝ × Y => b p.1 p.2
  fieldNorm_timeDeriv_le (j k : ℕ) (t : ℝ) : j + k ≤ ρ⁻¹ →
    fieldNorm e k (timeDeriv j (fun s => (b s, 0)) t) ≤ ρ
  eq_zero {t : ℝ} : (∀ j, t ∉ Icc (c j) (c j + 1)) → b t = 0

/-- The perturbation `p t` at the time `t` is a convex combination of the perturbations `q i`, up to
a one-form which is bounded by `ρ`.  It changes during `n` intervals of length one only, and `B`
bounds the derivatives of the weights. -/
def IsBlend (q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) (B : ℕ → ℝ) (n : ℕ) (ρ : ℝ)
    (p : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y) : Prop :=
  ∃ (c : Fin n → ℝ) (w : κ → ℝ → ℝ) (b : ℝ → Y → Fin 3 → ℝ), IsWeightFamily B c w ∧
    IsSmallForm e ρ c b ∧ ∀ t x, p t x = ∑ i, w i t • q i x + (b t, 0)

variable {e} {B : ℕ → ℝ} {ρ : ℝ} {c : Fin n → ℝ} {c' : Fin n' → ℝ} {b b' : ℝ → Y → Fin 3 → ℝ}
  {q : κ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}
  {p p' : ℝ → MonopoleFloer.Field Y → MonopoleFloer.Field Y}

/-- Small one-forms at other times. -/
theorem IsSmallForm.shift (h : IsSmallForm e ρ c b) (s : ℝ) :
    IsSmallForm e ρ (fun j => c j - s) fun t => b (t + s) where
  contMDiff := h.contMDiff.comp ((contMDiff_fst.add contMDiff_const).prodMk contMDiff_snd)
  fieldNorm_timeDeriv_le j k t hjk := by
    refine le_of_eq_of_le (congrArg _ ?_) (h.fieldNorm_timeDeriv_le j k (t + s) hjk)
    simp only [timeDeriv]
    exact Prod.ext (funext fun y => congrFun (iteratedDeriv_comp_add_const j (b · y) s) t)
      (funext fun y => congrFun (iteratedDeriv_comp_add_const j (fun _ => 0) s) t)
  eq_zero {t} ht := h.eq_zero fun j hj => ht j ⟨by linarith [hj.1], by linarith [hj.2]⟩

/-- **Blends at other times.** -/
theorem IsBlend.shift (h : IsBlend e q B n ρ p) (s : ℝ) :
    IsBlend e q B n ρ fun t => p (t + s) := by
  obtain ⟨c, w, b, hw, hb, h⟩ := h
  exact ⟨_, _, _, hw.shift s, hb.shift s, fun t => h _⟩

variable [CompactSpace Y]
  (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ) {a : ℝ} (ha : a ∈ Icc (0 : ℝ) 1)
include he ha

/-- **Convex combinations** of small one-forms. -/
theorem IsSmallForm.combine (h : IsSmallForm e ρ c b) (h' : IsSmallForm e ρ c' b') :
    IsSmallForm e ρ (Fin.append c c') fun t => (1 - a) • b t + a • b' t where
  contMDiff := (((1 - a) • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h.contMDiff).add
    ((a • ContinuousLinearMap.id ℝ (Fin 3 → ℝ)).contMDiff.comp h'.contMDiff)
  fieldNorm_timeDeriv_le j k t hjk := by
    let z (b : ℝ → Y → Fin 3 → ℝ) (s : ℝ) : MonopoleFloer.Field Y := (b s, 0)
    have hz : IsSmoothFamily (z b) := ⟨h.contMDiff, contMDiff_const⟩
    have hz' : IsSmoothFamily (z b') := ⟨h'.contMDiff, contMDiff_const⟩
    have h1 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz j) t
    have h2 := isSmoothField_slice (MonopoleFloer.isSmoothFamily_timeDeriv hz' j) t
    have h3 : z (fun t => (1 - a) • b t + a • b' t) = z b + a • (z b' + (-1 : ℝ) • z b) :=
      funext fun s => Prod.ext
        (show (1 - a) • b s + a • b' s = b s + a • (b' s + (-1 : ℝ) • b s) by module)
        (by simp [z])
    have h4 : IsSmoothFamily (z b' + (-1 : ℝ) • z b) := by
      rw [neg_one_smul, ← sub_eq_add_neg]
      exact ⟨hz'.1.sub hz.1, hz'.2.sub hz.2⟩
    have h5 : timeDeriv j (z fun t => (1 - a) • b t + a • b' t) t =
        (1 - a) • timeDeriv j (z b) t + a • timeDeriv j (z b') t := by
      rw [h3, timeDeriv_add_smul j hz h4, timeDeriv_add_smul j hz' hz]
      module
    refine (congrArg (fieldNorm e k) h5).trans_le ((fieldNorm_add_le he k (isSmoothField_smul h1 _)
      (isSmoothField_smul h2 _)).trans ?_)
    rw [fieldNorm_smul he k h1, fieldNorm_smul he k h2, abs_of_nonneg ha.1,
      abs_of_nonneg (sub_nonneg.2 ha.2)]
    nlinarith [mul_le_mul_of_nonneg_left (h.fieldNorm_timeDeriv_le j k t hjk) (sub_nonneg.2 ha.2),
      mul_le_mul_of_nonneg_left (h'.fieldNorm_timeDeriv_le j k t hjk) ha.1]
  eq_zero {t} ht := by
    rw [h.eq_zero fun j => by simpa using ht (Fin.castAdd n' j),
      h'.eq_zero fun j => by simpa using ht (Fin.natAdd n j), smul_zero, smul_zero, add_zero]

/-- **Convex combinations of blends.** -/
theorem IsBlend.combine (h : IsBlend e q B n ρ p) (h' : IsBlend e q B n' ρ p') :
    IsBlend e q B (n + n') ρ fun t x => (1 - a) • p t x + a • p' t x := by
  obtain ⟨c, w, b, hw, hb, h⟩ := h
  obtain ⟨c', w', b', hw', hb', h'⟩ := h'
  refine ⟨_, _, _, hw.combine hw' ha, hb.combine he ha hb', fun t x => ?_⟩
  have h1 : ((((1 - a) • b t + a • b' t, 0) : MonopoleFloer.Field Y)) =
      (1 - a) • (b t, 0) + a • (b' t, 0) := Prod.ext rfl (by simp)
  beta_reduce
  rw [h1, h, h', smul_add, smul_add, Finset.smul_sum, Finset.smul_sum, add_add_add_comm,
    ← Finset.sum_add_distrib]
  simp only [add_smul, mul_smul]

end FurtherProofs.MonopoleKnot
