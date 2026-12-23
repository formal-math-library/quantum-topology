/-
The number of zeros of a section between spinors without zeros.
-/
import Canon.Lemmas.Manifold.SignedZeros.Restrict
import Canon.Lemmas.SeibergWitten.SpinorFlow.PathZeros
import Canon.Lemmas.Analysis.NormedShortcuts

/-!
# Zeros between two spinors

## Main result

* `SeibergWitten.SpinorFlow.eq_spinorDegree_sub`: the number of zeros of a function on the product
  of a line and a three-manifold is the difference of the degrees of the spinors at the two ends.
-/

open InstantonFloer.Closed (OrientedFrame)
open Manifold Set
open scoped ContDiff Manifold Quaternion

noncomputable section

namespace SeibergWitten.SpinorFlow

variable {M : Type} [TopologicalSpace M] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) M]
  [IsManifold (𝓡 3) ∞ M] [T2Space M] [CompactSpace M] [MeasurableSpace M] [BorelSpace M]
  {o : Manifold.Orientation (𝓡 3) M} (e : OrientedFrame o)

/-- **Zeros between two spinors.** The function `c` has no zeros before `s` and after `s'`, and the
paths `φ`, `φ'` lead without zeros to its values at these times. -/
theorem eq_spinorDegree_sub {c : ℝ × M → ℍ[ℝ]} (hc : Continuous c) {n : ℤ}
    (hn : SignedZeros.HasZeroNumber (cylinderChart e) univ (fun q : ℝ × M => ((c q).re,
      (!₂[(c q).imI, (c q).imJ, (c q).imK] : EuclideanSpace ℝ (Fin 3)))) n) {s s' : ℝ} (hs : s < s')
    (h0 : ∀ q, c q = 0 → q.1 ∈ Ioo s s') {φ φ' : ℝ → M → ℍ[ℝ]}
    (hφ : Continuous fun q : ℝ × M => φ q.1 q.2) (hφ' : Continuous fun q : ℝ × M => φ' q.1 q.2)
    (h1 : ∀ y, φ 1 y = c (s, y)) (h1' : ∀ y, φ' 1 y = c (s', y))
    (hφ0 : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, φ t y ≠ 0) (hφ0' : ∀ t ∈ Icc (0 : ℝ) 1, ∀ y, φ' t y ≠ 0)
    (hsm : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ 0)) (hsm' : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ (φ' 0)) :
    (n : ℝ) = spinorDegree e (φ' 0) - spinorDegree e (φ 0) := by
  let τ : ℍ[ℝ] → ℝ × EuclideanSpace ℝ (Fin 3) := fun q => (q.re, !₂[q.imI, q.imJ, q.imK])
  have hτ : Continuous τ := by
    refine Quaternion.continuous_re.prodMk ((PiLp.continuous_toLp 2 _).comp
      (continuous_pi fun i => ?_))
    fin_cases i
    exacts [Quaternion.continuous_imI, Quaternion.continuous_imJ, Quaternion.continuous_imK]
  have hτ0 (q : ℍ[ℝ]) : τ q = 0 ↔ q = 0 := by
    refine ⟨fun h => ?_, fun h => ?_⟩
    · have h2 := congrArg Prod.snd h
      refine QuaternionAlgebra.ext (congrArg Prod.fst h) ?_ ?_ ?_
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 0) h2
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 1) h2
      · exact congrArg (fun w : EuclideanSpace ℝ (Fin 3) => w 2) h2
    · subst h
      refine Prod.ext rfl (PiLp.ext fun i => ?_)
      fin_cases i <;> rfl
  -- the whole path
  let m (t : ℝ) : ℝ := 3 * (s' - s) * t + (2 * s - s')
  let P (t : ℝ) (y : M) : ℍ[ℝ] :=
    if t ≤ 1 / 3 then φ (3 * t) y else if t ≤ 2 / 3 then c (m t, y) else φ' (3 - 3 * t) y
  have hm1 : m (1 / 3) = s := by simp only [m]; ring
  have hm2 : m (2 / 3) = s' := by simp only [m]; ring
  have hP : Continuous fun q : ℝ × M => P q.1 q.2 := by
    refine Continuous.if_le (hφ.comp (f := fun q : ℝ × M => (3 * q.1, q.2)) (by fun_prop))
      (Continuous.if_le (hc.comp (f := fun q : ℝ × M => (m q.1, q.2)) (by fun_prop))
        (hφ'.comp (f := fun q : ℝ × M => (3 - 3 * q.1, q.2)) (by fun_prop)) continuous_fst
        continuous_const fun q hq => ?_) continuous_fst continuous_const fun q hq => ?_
    · show c (m q.1, q.2) = φ' (3 - 3 * q.1) q.2
      rw [hq, hm2, ← h1']
      norm_num
    · show φ (3 * q.1) q.2 = _
      rw [hq, if_pos (by norm_num), hm1, ← h1]
      norm_num
  have hmid (t : ℝ) (ht : t ∈ Ioo (1 / 3 : ℝ) (2 / 3)) (y : M) : P t y = c (m t, y) := by
    simp only [P, if_neg (not_le.2 ht.1), if_pos ht.2.le]
  have hPz (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) (y : M) (h : P t y = 0) :
      t ∈ Ioo (1 / 3 : ℝ) (2 / 3) := by
    by_contra hn
    simp only [P] at h
    split_ifs at h with h3 h4
    · exact hφ0 _ ⟨mul_nonneg (by norm_num) ht.1, by linarith⟩ y h
    · have h5 := h0 _ h
      refine hn ⟨not_le.1 h3, lt_of_le_of_ne h4 fun h6 => ?_⟩
      rw [h6, hm2] at h5
      exact lt_irrefl _ h5.2
    · exact hφ0' _
        ⟨sub_nonneg.2 (mul_le_of_le_one_right (by norm_num) ht.2), by linarith [not_le.1 h4]⟩ y h
  have hP0 : P 0 = φ 0 := funext fun y => by simp [P]
  have hP1 : P 1 = φ' 0 := funext fun y => by norm_num [P]
  obtain ⟨k, hk, hkd⟩ := exists_hasPathZeros e hP.continuousOn (by rwa [hP0]) (by rwa [hP1])
    (by rw [hP0]; exact hφ0 0 (left_mem_Icc.2 zero_le_one))
    (by rw [hP1]; exact hφ0' 0 (left_mem_Icc.2 zero_le_one))
  rw [hP0, hP1] at hkd
  rw [← hkd]
  -- its zeros are those of the function
  have hκ := isOrientedAtlas_cylinderChart e
  have hms : 0 < 3 * (s' - s) := mul_pos zero_lt_three (sub_pos.2 hs)
  have h2 := hκ.hasZeroNumber_comp_affine isOpen_univ (hτ.comp hc).continuousOn hn
    (b := 2 * s - s') hms
  have hcm : Continuous fun q : ℝ × M => τ (c (m q.1, q.2)) :=
    hτ.comp (hc.comp (f := fun q : ℝ × M => (m q.1, q.2)) (by fun_prop))
  have h3 : SignedZeros.HasZeroNumber (cylinderChart e) (Ioo (1 / 3 : ℝ) (2 / 3) ×ˢ univ)
      (fun q : ℝ × M => τ (c (m q.1, q.2))) n := by
    refine hκ.hasZeroNumber_of_subset isOpen_univ (isOpen_Ioo.prod isOpen_univ) hcm.continuousOn
      hcm.continuousOn h2 (fun q _ hq => ⟨?_, mem_univ _⟩) (fun _ _ _ => mem_univ _) fun _ _ => rfl
    have h4 := h0 _ ((hτ0 _).1 hq)
    rw [← hm1, ← hm2] at h4
    simp only [m, mem_Ioo] at h4
    exact ⟨by nlinarith, by nlinarith⟩
  have h4 : HasPathZeros e P n := by
    refine hκ.hasZeroNumber_of_subset (isOpen_Ioo.prod isOpen_univ) (isOpen_Ioo.prod isOpen_univ)
      hcm.continuousOn (hτ.comp hP).continuousOn h3
      (fun q hq _ => ⟨⟨lt_of_le_of_lt (by norm_num) hq.1.1, hq.1.2.trans_le (by norm_num)⟩, mem_univ
          _⟩)
      (fun q hq h => ⟨hPz q.1 ⟨hq.1.1.le, hq.1.2.le⟩ q.2 ((hτ0 _).1 h), mem_univ _⟩) fun q hq => ?_
    exact congrArg τ (hmid q.1 hq.1.1 q.2).symm
  exact congrArg _ (hκ.hasZeroNumber_unique (isOpen_Ioo.prod isOpen_univ)
    (hτ.comp hP).continuousOn h4 hk)

end SeibergWitten.SpinorFlow
