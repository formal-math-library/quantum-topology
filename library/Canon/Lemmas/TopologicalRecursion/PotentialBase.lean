/-
The potential of a multidifferential from any of its primitives.
-/
import Canon.Lemmas.TopologicalRecursion.PotentialPrimitive
import Canon.Lemmas.TopologicalRecursion.PotentialSeries

/-!
# The potential and the other primitives

The iterated integral of a holomorphic function `f` of several variables is based at the origin.  It
is the alternating sum of the values of any primitive of `f` at the point with some of its
coordinates replaced by `0`.  So another base, or another primitive, changes no coefficient of a
monomial in which all variables occur.

## Main results

* `TopologicalRecursion.potential_eq_sum_faceMap`: **the potential from any primitive**.
* `TopologicalRecursion.coeff_eq_of_iteratedFDeriv_eq`: **the coefficients of all primitives**.
-/

noncomputable section

open Metric Filter
open scoped Topology

namespace TopologicalRecursion

variable {n : ℕ} {r : ℝ}

/-- The projection that sets the coordinates in `J` to zero. -/
def faceMap (J : Finset (Fin n)) : (Fin n → ℂ) →L[ℂ] (Fin n → ℂ) :=
  ContinuousLinearMap.pi fun i => if i ∈ J then 0 else ContinuousLinearMap.proj i

/-- The coordinates of a projected point. -/
theorem faceMap_apply (J : Finset (Fin n)) (s : Fin n → ℂ) (i : Fin n) :
    faceMap J s i = if i ∈ J then 0 else s i := by
  rw [faceMap, ContinuousLinearMap.pi_apply]
  split_ifs <;> rfl

/-- A projected point of the polydisc lies in the polydisc. -/
theorem faceMap_mem_ball (J : Finset (Fin n)) {s : Fin n → ℂ} (hs : s ∈ ball 0 r) :
    faceMap J s ∈ ball (0 : Fin n → ℂ) r := by
  rw [mem_ball_zero_iff] at hs ⊢
  refine ((pi_norm_le_iff_of_nonneg (norm_nonneg s)).2 fun i => ?_).trans_lt hs
  rw [faceMap_apply]
  split_ifs
  · simp
  · exact norm_le_pi_norm s i

/-- The mixed derivative of a function that does not depend on some of the variables vanishes. -/
theorem iteratedFDeriv_comp_faceMap {G : (Fin n → ℂ) → ℂ} (hG : ContDiffOn ℂ n G (ball 0 r))
    (J : Finset (Fin n)) {s : Fin n → ℂ} (hs : s ∈ ball 0 r) :
    iteratedFDeriv ℂ n (G ∘ faceMap J) s (fun i => Pi.single i 1) =
      if J = ∅ then iteratedFDeriv ℂ n G s (fun i => Pi.single i 1) else 0 := by
  have hJ : faceMap J s ∈ ball (0 : Fin n → ℂ) r := faceMap_mem_ball J hs
  have hJo : IsOpen (faceMap J ⁻¹' ball (0 : Fin n → ℂ) r) :=
    isOpen_ball.preimage (faceMap J).continuous
  have h1 : iteratedFDeriv ℂ n (G ∘ faceMap J) s =
      (iteratedFDeriv ℂ n G (faceMap J s)).compContinuousLinearMap fun _ => faceMap J := by
    rw [← iteratedFDerivWithin_of_isOpen n hJo hJ,
      ← iteratedFDerivWithin_of_isOpen n isOpen_ball hJ]
    exact (faceMap J).iteratedFDerivWithin_comp_right hG isOpen_ball.uniqueDiffOn
      hJo.uniqueDiffOn hJ le_rfl
  rw [h1, ContinuousMultilinearMap.compContinuousLinearMap_apply]
  split_ifs with h
  · subst h
    have h1 (v : Fin n → ℂ) : faceMap ∅ v = v := funext fun i => by simp [faceMap_apply]
    simp only [h1]
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 h
    refine ContinuousMultilinearMap.map_coord_zero _ i (funext fun j => ?_)
    rw [faceMap_apply]
    split_ifs with hj
    · rfl
    · exact Pi.single_eq_of_ne (ne_of_mem_of_not_mem hi hj).symm _

/-- **The potential from any primitive**: it is the alternating sum of the values of the primitive
at the point with some of its coordinates replaced by `0`. -/
theorem potential_eq_sum_faceMap (hr : 0 < r) {f G : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hG : DifferentiableOn ℂ G (ball 0 r))
    (hd : ∀ s ∈ ball (0 : Fin n → ℂ) r, iteratedFDeriv ℂ n G s (fun i => Pi.single i 1) = f s)
    {s : Fin n → ℂ} (hs : s ∈ ball 0 r) :
    potential f s = ∑ J : Finset (Fin n), (-1) ^ J.card * G (faceMap J s) := by
  have hGc : ContDiffOn ℂ n G (ball 0 r) :=
    (StableMappingClass.Moduli.analyticOnNhd_of_differentiableOn isOpen_ball hG).contDiffOn
      isOpen_ball.uniqueDiffOn
  refine ((eqOn_potential_iff hr hf (G := fun s => ∑ J, (-1) ^ J.card * G (faceMap J s))).2
    ⟨?_, fun s hs => ?_, fun s hs ⟨i, hi⟩ => ?_⟩ hs).symm
  · refine DifferentiableOn.fun_sum fun J _ => ?_
    exact (hG.comp (faceMap J).differentiable.differentiableOn fun s hs =>
      faceMap_mem_ball J hs).const_mul _
  · have hc (J : Finset (Fin n)) : ContDiffAt ℂ n (G ∘ faceMap J) s :=
      (hGc.contDiffAt (isOpen_ball.mem_nhds (faceMap_mem_ball J hs))).comp s
        (faceMap J).contDiff.contDiffAt
    have hsum := iteratedFDeriv_fun_sum_apply (𝕜 := ℂ) (u := Finset.univ)
      (f := fun (J : Finset (Fin n)) s => (-1 : ℂ) ^ J.card • (G ∘ faceMap J) s) (n := n) (x := s)
      fun J _ => (hc J).const_smul _
    refine (congrArg (fun T : (Fin n → ℂ) [×n]→L[ℂ] ℂ => T fun i => Pi.single i 1) hsum).trans ?_
    rw [_root_.sum_apply, Finset.sum_eq_single ∅, Finset.card_empty]
    · simp only [pow_zero, one_smul]
      exact (iteratedFDeriv_comp_faceMap hGc ∅ hs).trans ((if_pos rfl).trans (hd s hs))
    · intro J _ hJ
      rw [iteratedFDeriv_const_smul_apply' (hc J), _root_.smul_apply,
        iteratedFDeriv_comp_faceMap hGc J hs, if_neg hJ, smul_zero]
    · simp
  · -- the faces with and without the coordinate cancel
    have h1 (J : Finset (Fin n)) : faceMap (symmDiff J {i}) s = faceMap J s := by
      funext j
      simp only [faceMap_apply, Finset.mem_symmDiff, Finset.mem_singleton]
      by_cases hj : j = i
      · subst hj; simp [hi]
      · simp [hj]
    refine Finset.sum_involution (fun J _ => symmDiff J {i}) (fun J _ => ?_) (fun J _ _ h => ?_)
      (fun J _ => Finset.mem_univ _) fun J _ => symmDiff_symmDiff_cancel_right _ _
    · rw [h1, ← add_mul]
      refine mul_eq_zero_of_left ?_ _
      by_cases hJ : i ∈ J
      · have h2 : symmDiff J {i} = J.erase i := by
          ext j
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
          grind
        rw [h2, ← Finset.card_erase_add_one hJ, pow_succ]
        ring
      · have h2 : symmDiff J {i} = insert i J := by
          ext j
          simp only [Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_insert]
          grind
        rw [h2, Finset.card_insert_of_notMem hJ, pow_succ]
        ring
    · exact Finset.singleton_ne_empty i (symmDiff_eq_left.1 h)

/-- **Another base changes no coefficient of a monomial with all exponents positive**: a holomorphic
function with the mixed derivative `f` has the same such coefficients as the potential of `f`. -/
theorem coeff_eq_of_iteratedFDeriv_eq (hr : 0 < r) {f G : (Fin n → ℂ) → ℂ}
    (hf : DifferentiableOn ℂ f (ball 0 r)) (hG : DifferentiableOn ℂ G (ball 0 r))
    (hd : ∀ s ∈ ball (0 : Fin n → ℂ) r, iteratedFDeriv ℂ n G s (fun i => Pi.single i 1) = f s)
    {b c : (Fin n → ℕ) → ℂ}
    (hb : ∀ᶠ s in 𝓝 (0 : Fin n → ℂ), HasSum (fun e => b e * ∏ i, s i ^ e i) (potential f s))
    (hc : ∀ᶠ s in 𝓝 (0 : Fin n → ℂ), HasSum (fun e => c e * ∏ i, s i ^ e i) (G s))
    {e : Fin n → ℕ} (he : ∀ i, e i ≠ 0) : c e = b e := by
  have hJ (J : Finset (Fin n)) : ∀ᶠ s in 𝓝 (0 : Fin n → ℂ),
      HasSum (fun e => (-1) ^ J.card * (c e * ∏ i, faceMap J s i ^ e i))
        ((-1) ^ J.card * G (faceMap J s)) := by
    have h1 : Tendsto (faceMap J) (𝓝 0) (𝓝 (0 : Fin n → ℂ)) :=
      (faceMap J).continuous.tendsto' _ _ (map_zero _)
    exact (h1.eventually hc).mono fun s hs => hs.mul_left _
  have hface (J : Finset (Fin n)) (s : Fin n → ℂ) (e : Fin n → ℕ) : ∏ i, faceMap J s i ^ e i =
      if ∀ i ∈ J, e i = 0 then ∏ i, s i ^ e i else 0 := by
    split_ifs with h
    · refine Finset.prod_congr rfl fun i _ => ?_
      rw [faceMap_apply]
      split_ifs with hi
      · rw [h i hi, pow_zero, pow_zero]
      · rfl
    · push Not at h
      obtain ⟨i, hi, h⟩ := h
      exact Finset.prod_eq_zero (Finset.mem_univ i) (by rw [faceMap_apply, if_pos hi, zero_pow h])
  have h := coeff_eq_zero_of_hasSum (c := fun e =>
      (∑ J : Finset (Fin n), (-1) ^ J.card * if ∀ i ∈ J, e i = 0 then c e else 0) - b e) (by
    filter_upwards [hb, eventually_all.2 hJ, isOpen_ball.mem_nhds (mem_ball_self hr)]
      with s h1 h2 h3
    have h4 := (hasSum_sum (s := Finset.univ) fun J _ => h2 J).sub h1
    rw [← potential_eq_sum_faceMap hr hf hG hd h3, sub_self] at h4
    refine h4.congr_fun fun e => ?_
    simp only [hface, sub_mul, Finset.sum_mul, mul_ite, ite_mul, mul_zero, zero_mul, mul_assoc])
  have h1 := congrFun h e
  rw [Finset.sum_eq_single ∅ (fun J _ hJ => ?_) (by simp)] at h1
  · simpa [sub_eq_zero] using h1
  · obtain ⟨i, hi⟩ := Finset.nonempty_iff_ne_empty.2 hJ
    rw [if_neg fun h => he i (h i hi), mul_zero]

end TopologicalRecursion
