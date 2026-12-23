/-
The norms of monopole Floer theory for two fields which give the same spin-c structure.
-/
import Canon.Lemmas.MonopoleFloer.Conjugate.Flow
import Canon.Lemmas.MonopoleFloer.TameMultiple

/-!
# Norms of conjugate pairs

Right multiplication of the spinors by a smooth map to the unit quaternions is bounded in all norms
of monopole Floer theory, and it preserves the covariant norms. So a perturbation that is conjugate
to a smooth map of Sobolev spaces is one.

## Main results

* `MonopoleFloer.exists_pathNormNat_conjugateVariation_le`,
  `MonopoleFloer.exists_dualPathNorm_conjugateVariation_le`: norms of conjugate paths.
* `MonopoleFloer.AreConjugate.extendsContinuously`: **smooth maps of Sobolev spaces.**
* `MonopoleFloer.AreConjugate.covariantNormSq`: covariant norms.
-/

open Filter Manifold MeasureTheory Quaternion SeibergWitten Set
open FarTopology.InstantonClosed (exists_jetNorm_clm_le)
open FurtherProofs.MonopoleKnot
open scoped ContDiff Manifold Quaternion RealInnerProductSpace

noncomputable section

namespace MonopoleFloer

variable {Y : Type*} [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y]
  [IsManifold (𝓡 3) ∞ Y] {e : Fin 3 → (y : Y) → TangentSpace (𝓡 3) y} {g : Y → ℍ[ℝ]}

section Norms

omit [IsManifold (𝓡 3) ∞ Y] in
/-- Derivatives in time of the variation of the conjugate pair. -/
theorem timeDeriv_conjugateVariation {z : ℝ → Field Y} (hz : IsSmoothFamily z) (j : ℕ) :
    timeDeriv j (fun t => conjugateVariation g (z t)) =
      fun t => conjugateVariation g (timeDeriv j z t) := by
  funext t
  refine Prod.ext rfl (funext fun y => ?_)
  have h1 : ContDiff ℝ ∞ fun s => (z s).2 y := contMDiff_iff_contDiff.1
    (hz.2.comp (contMDiff_id.prodMk contMDiff_const))
  have h2 := ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip (g y)).iteratedFDeriv_comp_left
    (h1.contDiffAt (x := t)) (i := j) (by exact_mod_cast le_top)
  exact congrArg (fun D => D fun _ => 1) h2

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Right multiplication by unit quaternions preserves the norm in the mean. -/
theorem fieldNorm_zero_conjugateVariation (hg1 : ∀ y, normSq (g y) = 1) (x : Field Y) :
    fieldNorm e 0 (conjugateVariation g x) = fieldNorm e 0 x := by
  simp [fieldNorm, derivNormSq, conjugateVariation, norm_eq_one_of_normSq (hg1 _)]

/-- Right multiplication by unit quaternions preserves the scalar product. -/
theorem fieldInner_conjugateVariation (hg1 : ∀ y, normSq (g y) = 1) (x w : Field Y) :
    fieldInner e (conjugateVariation g x) (conjugateVariation g w) = fieldInner e x w := by
  simp only [fieldInner, conjugateVariation, inner_mul_right_of_normSq_eq_one (hg1 _)]

variable [CompactSpace Y] (he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ)
  (hg : ContMDiff (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ∞ g)

include he hg

/-- The norms of the variation of the conjugate pair. -/
theorem exists_fieldNorm_conjugateVariation_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧ ∀ x, IsSmoothField x →
    fieldNorm e k (conjugateVariation g x) ≤ C * fieldNorm e k x := by
  obtain ⟨C, hC, h⟩ := exists_jetNorm_clm_le he k
    ((ContinuousLinearMap.mul ℝ ℍ[ℝ]).flip.contMDiff.comp hg)
  refine ⟨(k + 1) * (C * 2 ^ k + 3 * 2 ^ k), by positivity, fun x hx => ?_⟩
  have h1 := jetNorm_component_le he hx k
  refine (fieldNorm_le_jetNorm he (isSmoothField_conjugateVariation hg hx) k).trans ?_
  rw [mul_assoc]
  refine mul_le_mul_of_nonneg_left ((add_le_add ((h _ hx.2).trans
    (mul_le_mul_of_nonneg_left h1.1 hC)) (Finset.sum_le_sum fun i _ => h1.2 i)).trans_eq ?_)
      (by positivity)
  simp
  ring

/-- The norms of the variations of conjugate paths. -/
theorem exists_pathNormNat_conjugateVariation_le (k : ℕ) : ∃ C : ℝ, 0 ≤ C ∧
    ∀ z, IsSmoothFamily z →
      pathNormNat e k (fun t => conjugateVariation g (z t)) ≤ C * pathNormNat e k z := by
  choose C hC h using exists_fieldNorm_conjugateVariation_le he hg
  have hD : 0 ≤ ∑ m ∈ Finset.range (k + 1), C m := Finset.sum_nonneg fun m _ => hC m
  refine ⟨∑ m ∈ Finset.range (k + 1), C m, hD, fun z hz => ?_⟩
  rw [pathNormNat, pathNormNat, ← Real.sqrt_sq hD, ← Real.sqrt_mul (sq_nonneg _), Finset.mul_sum]
  refine Real.sqrt_le_sqrt (Finset.sum_le_sum fun j _ => ?_)
  have hj := isSmoothFamily_timeDeriv hz j
  rw [← integral_const_mul]
  refine integral_mono_of_nonneg (ae_of_all _ fun t => sq_nonneg _)
    ((continuous_fieldNorm_sq he hj _).const_mul _).integrableOn_Icc (ae_of_all _ fun t => ?_)
  simp only [timeDeriv_conjugateVariation hz, ← mul_pow]
  exact pow_le_pow_left₀ (Real.sqrt_nonneg _) ((h _ _ (isSmoothField_slice hj t)).trans
    (mul_le_mul_of_nonneg_right (Finset.single_le_sum (fun m _ => hC m)
      (Finset.mem_range.2 (by lia))) (Real.sqrt_nonneg _))) 2

/-- The dual norms of the variations of conjugate paths. -/
theorem exists_dualPathNorm_conjugateVariation_le (hg1 : ∀ y, normSq (g y) = 1) (k : ℕ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ z, IsSmoothFamily z →
      dualPathNorm e k (fun t => conjugateVariation g (z t)) ≤ C * dualPathNorm e k z := by
  have hg' := contMDiff_star_quaternion hg
  obtain ⟨C, hC, h⟩ := exists_pathNormNat_conjugateVariation_le he hg' k
  refine ⟨C, hC, fun z hz => Real.sSup_le ?_ (mul_nonneg hC (dualPathNorm_nonneg k z))⟩
  rintro r ⟨w, hw, hs, hn, rfl⟩
  have h1 : pathPairing e (fun t => conjugateVariation g (z t)) w =
      pathPairing e z fun t => conjugateVariation (fun y => star (g y)) (w t) := by
    simp only [pathPairing]
    refine integral_congr_ae (ae_of_all _ fun t => ?_)
    have h2 := fieldInner_conjugateVariation (e := e) (g := fun y => star (g y))
      (fun y => (normSq_star (a := g y)).trans (hg1 y)) (conjugateVariation g (z t)) (w t)
    rw [conjugateVariation_star hg1] at h2
    exact h2.symm
  have h2 : Function.support (fun t => conjugateVariation (fun y => star (g y)) (w t)) ⊆
      Function.support w := fun t ht h2 => ht (by
    simp only [h2]
    exact Prod.ext rfl (funext fun y => zero_mul _))
  rw [h1]
  refine (pathPairing_le_mul he hz (hw.conjugateVariation hg') ((closure_mono h2).trans hs)
    k).trans ?_
  rw [mul_comm]
  exact mul_le_mul_of_nonneg_right ((h w hw).trans (mul_le_of_le_one_right hC hn))
    (dualPathNorm_nonneg k z)

end Norms

variable {he : IsLocalFrameOn (𝓡 3) (EuclideanSpace ℝ (Fin 3)) ∞ e univ}
  {u u' : (y : Y) → TangentSpace (𝓡 3) y} {q q' : Field Y → Field Y}

omit [TopologicalSpace Y] [ChartedSpace (EuclideanSpace ℝ (Fin 3)) Y] [IsManifold (𝓡 3) ∞ Y] in
/-- Differences of variations of conjugate pairs. -/
theorem conjugateVariation_sub (x w : Field Y) :
    conjugateVariation g (x - w) = conjugateVariation g x - conjugateVariation g w :=
  Prod.ext rfl (funext fun _ => sub_mul _ _ _)

/-- Differences of conjugate pairs. -/
theorem conjugateField_sub (x w : Field Y) : conjugateField he u g x - conjugateField he u g w =
    conjugateVariation g (x - w) :=
  Prod.ext (add_sub_add_right_eq_sub _ _ _) (funext fun _ => (sub_mul _ _ _).symm)

/-- Derivatives of all orders of conjugate maps of pairs. -/
theorem fieldDerivative_conjugateField (hg1 : ∀ y, normSq (g y) = 1)
    (h : ∀ x, q' (conjugateField he u g x) = conjugateVariation g (q x)) {m : ℕ}
    (hs : Fin m → Field Y) (x : Field Y) :
    fieldDerivative q' (fun i => conjugateVariation g (hs i)) (conjugateField he u g x) =
      conjugateVariation g (fieldDerivative q hs x) := by
  induction m generalizing x with
  | zero => exact h x
  | succ m ih =>
    have h1 (s : ℝ) : fieldDerivative q' (Fin.tail fun i => conjugateVariation g (hs i))
        (conjugateField he u g x + s • conjugateVariation g (hs 0)) =
          conjugateVariation g (fieldDerivative q (Fin.tail hs) (x + s • hs 0)) := by
      rw [← ih, conjugateField_add_smul]
      rfl
    refine Prod.ext (funext fun y => ?_) (funext fun y => ?_)
    · simp only [fieldDerivative, h1]
      rfl
    · simp only [fieldDerivative, h1]
      exact deriv_mul_right_of_normSq_eq_one (hg1 y) _ 0

namespace AreConjugate

variable (h : AreConjugate he g u u' q q')
include h

/-- The values of the conjugate perturbation. -/
theorem apply_eq (x : Field Y) :
    q' x = conjugateVariation g (q (conjugateField he u' (fun y => star (g y)) x)) := by
  have h1 := h.symm.conjugateField_conjugateField x
  simp only [star_star] at h1
  rw [← h.perturbation, h1]

/-- Derivatives of the perturbations along paths. -/
theorem slicewiseDerivative {m : ℕ} (hs : Fin m → ℝ → Field Y) (z : ℝ → Field Y) :
    MonopoleFloer.slicewiseDerivative q' hs z = fun t => conjugateVariation g
      (MonopoleFloer.slicewiseDerivative q
        (fun i t => conjugateVariation (fun y => star (g y)) (hs i t))
        (fun t => conjugateField he u' (fun y => star (g y)) (z t)) t) := by
  funext t
  have h1 := h.symm.conjugateField_conjugateField (z t)
  have h2 (i : Fin m) := conjugateVariation_star h.symm.normSq_eq_one (hs i t)
  simp only [star_star] at h1 h2
  simp only [MonopoleFloer.slicewiseDerivative]
  rw [← fieldDerivative_conjugateField h.normSq_eq_one h.perturbation, h1]
  simp only [h2]

variable [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y]

/-- **Smooth maps of Sobolev spaces.** -/
theorem extendsContinuously {k m : ℕ} {σ : Fin m → (ℝ → Field Y) → ℝ} {l : (ℝ → Field Y) → ℝ}
    (hσ0 : ∀ i z, 0 ≤ σ i z) (hσ : ∀ i, ∃ C : ℝ, 0 ≤ C ∧ ∀ z, IsSmoothFamily z →
      σ i (fun t => conjugateVariation (fun y => star (g y)) (z t)) ≤ C * σ i z)
    (hl : ∃ C : ℝ, 0 ≤ C ∧ ∀ z, IsSmoothFamily z →
      l (fun t => conjugateVariation g (z t)) ≤ C * l z) (hq : IsSmoothMap q)
    (hqk : ExtendsContinuously e q k σ l) : ExtendsContinuously e q' k σ l := by
  choose C hC hσ using hσ
  obtain ⟨B, hB, hl⟩ := hl
  have hD : 0 ≤ ∏ i, C i := Finset.prod_nonneg fun i _ => hC i
  have hg' := h.symm.contMDiff
  have hz' {z : ℝ → Field Y} (hz : IsSmoothFamily z) :=
    hz.conjugateField h.symm.contMDiff_direction hg'
  have hp {hs : Fin m → ℝ → Field Y} (hhs : ∀ i, IsSmoothFamily (hs i)) :
      ∏ i, σ i (fun t => conjugateVariation (fun y => star (g y)) (hs i t)) ≤
        (∏ i, C i) * ∏ i, σ i (hs i) := by
    rw [← Finset.prod_mul_distrib]
    exact Finset.prod_le_prod (fun i _ => hσ0 i _) fun i _ => hσ i _ (hhs i)
  have hs0 (hs : Fin m → ℝ → Field Y) : 0 ≤ ∏ i, σ i (hs i) := Finset.prod_nonneg fun i _ => hσ0 i _
  have hd {hs : Fin m → ℝ → Field Y} (hhs : ∀ i, IsSmoothFamily (hs i)) {z : ℝ → Field Y}
      (hz : IsSmoothFamily z) : MonopoleFloer.slicewiseDerivative q
        (fun i t => conjugateVariation (fun y => star (g y)) (hs i t))
        (fun t => conjugateField he u' (fun y => star (g y)) (z t)) ∈ smoothPaths Y :=
    isSmoothFamily_fieldDerivative hq (fun i => (hhs i).conjugateVariation hg') (hz' hz)
  refine ⟨fun z hz => ?_, fun z hz hc ε hε => ?_⟩
  · obtain ⟨A, hA⟩ := hqk.1 _ (hz' hz)
    refine ⟨B * (|A| * ∏ i, C i), fun hs hhs => ?_⟩
    rw [h.slicewiseDerivative, mul_assoc, mul_assoc]
    refine (hl _ (hd hhs hz)).trans (mul_le_mul_of_nonneg_left ((hA _ fun i =>
      (hhs i).conjugateVariation hg').trans ?_) hB)
    exact (mul_le_mul_of_nonneg_right (le_abs_self A) (hs0 _)).trans
      (mul_le_mul_of_nonneg_left (hp hhs) (abs_nonneg A))
  · obtain ⟨C', hC', h'⟩ := exists_pathNormNat_conjugateVariation_le he hg' k
    have h1 := hqk.2 _ (fun i => hz' (hz i)) (squeeze_zero (fun p => Real.sqrt_nonneg _)
      (fun p => ?_) (by simpa using hc.const_mul C')) (ε / (B * ∏ i, C i + 1)) (by positivity)
    · filter_upwards [h1] with p hp' hs hhs
      rw [h.slicewiseDerivative, h.slicewiseDerivative]
      have h2 := hl _ ((smoothPaths Y).sub_mem (hd hhs (hz p.1)) (hd hhs (hz p.2)))
      have h3 := hp' _ fun i => (hhs i).conjugateVariation hg'
      have h4 (v w : ℝ → Field Y) : (fun t => conjugateVariation g ((v - w) t)) =
          (fun t => conjugateVariation g (v t)) - fun t => conjugateVariation g (w t) :=
        funext fun t => conjugateVariation_sub _ _
      rw [h4] at h2
      refine (h2.trans (mul_le_mul_of_nonneg_left (h3.trans (mul_le_mul_of_nonneg_left (hp hhs)
        (by positivity))) hB)).trans ?_
      rw [← mul_assoc, ← mul_assoc]
      refine mul_le_mul_of_nonneg_right ?_ (hs0 hs)
      rw [mul_div_assoc', div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
      nlinarith [mul_nonneg hB hD]
    · refine (le_of_eq (congrArg _ (funext fun t => ?_))).trans
        (h' _ ((smoothPaths Y).sub_mem (hz p.1) (hz p.2)))
      exact conjugateField_sub _ _

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- Covariant derivatives of the spinors of conjugate pairs. -/
theorem spinorDeriv {ψ : Y → ℍ[ℝ]} {y : Y} (hψ : MDifferentiableAt (𝓡 3) 𝓘(ℝ, ℍ[ℝ]) ψ y)
    (a : Fin 3 → ℝ) (i : Fin 3) :
    SeibergWitten.spinorDeriv he u' y (a + conjugationForm he u g y) (ψ y * g y)
        (fun j => frameDeriv e j (fun y => ψ y * g y) y) i =
      SeibergWitten.spinorDeriv he u y a (ψ y) (fun j => frameDeriv e j ψ y) i * g y := by
  have h1 := mul_conjVec_connection (h.normSq_eq_one y)
    (dotProduct_direction_self he u (h.field_ne_zero y)) (ψ y)
      (frameDeriv e i (direction he u) y) (mulFrameVec e g i y)
  have h2 := mul_imQ_conjVec (h.normSq_eq_one y) (ψ y) (direction he u y)
  have h3 : frameDeriv e i (fun y => imQ (direction he u y)) y =
      imQ (frameDeriv e i (direction he u) y) :=
    frameDeriv_clm_apply e i imQCLM (h.contMDiff_direction.mdifferentiableAt (by simp))
  simp only [SeibergWitten.spinorDeriv, direction_eq_conjVec h.imQ_direction y,
    frameDeriv_imQ_direction_conj h.contMDiff_direction h.contMDiff h.normSq_eq_one
      h.imQ_direction i y, h3, frameDeriv_fun_mul e i hψ (h.contMDiff.mdifferentiableAt (by simp)),
    frameDeriv_eq_imQ_mulFrameVec_mul h.contMDiff h.normSq_eq_one i y, Pi.add_apply,
    conjugationForm]
  rw [h2] at h1 ⊢
  rw [sub_sub, sub_eq_iff_eq_add] at h1
  simp only [← mul_assoc] at h1 ⊢
  rw [h1]
  simp only [add_mul, sub_mul, smul_mul_assoc, mul_assoc]
  module

omit [CompactSpace Y] in
/-- The covariant norms of conjugate paths. -/
theorem covariantNormSq (c : ℝ → Y → ℝ) (a : ℝ → Y → Fin 3 → ℝ) {w : ℝ → Field Y}
    (hw : IsSmoothFamily w) :
    MonopoleFloer.covariantNormSq he u' c (fun t => a t + conjugationForm he u g)
        (fun t => conjugateVariation g (w t)) = MonopoleFloer.covariantNormSq he u c a w := by
  have h1 (t : ℝ) (y : Y) : deriv (fun s => (w s).2 y * g y) t + (c t y / 2) •
      spinorSMul (direction he u' y) Complex.I ((w t).2 y * g y) =
        (deriv (fun s => (w s).2 y) t + (c t y / 2) •
          spinorSMul (direction he u y) Complex.I ((w t).2 y)) * g y := by
    rw [deriv_mul_right_of_normSq_eq_one (h.normSq_eq_one y), direction_eq_conjVec h.imQ_direction,
      spinorSMul_conjVec_mul (h.normSq_eq_one y), add_mul, smul_mul_assoc]
  have h2 (t : ℝ) (y : Y) := h.spinorDeriv
    ((isSmoothField_slice hw t).2.mdifferentiableAt (x := y) (by simp)) (a t y)
  simp only [MonopoleFloer.covariantNormSq, conjugateVariation, Pi.add_apply, h1, h2, norm_mul,
    norm_eq_one_of_normSq (h.normSq_eq_one _), mul_one]

omit [MeasurableSpace Y] [BorelSpace Y] [CompactSpace Y] in
/-- First derivatives of the perturbations. -/
theorem fieldDerivative_one (x w : Field Y) : MonopoleFloer.fieldDerivative q' ![w] x =
    conjugateVariation g (MonopoleFloer.fieldDerivative q
        ![conjugateVariation (fun y => star (g y)) w]
          (conjugateField he u' (fun y => star (g y)) x)) := by
  have h1 := congrFun (h.slicewiseDerivative (fun i _ => ![w] i) fun _ => x) 0
  simp only [MonopoleFloer.slicewiseDerivative] at h1
  refine h1.trans ?_
  congr 2
  funext i
  rw [Subsingleton.elim i 0]
  rfl

end AreConjugate

end MonopoleFloer
