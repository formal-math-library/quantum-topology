/-
Coulomb gauge with bounded harmonic part on a closed oriented Riemannian manifold.
-/
import Canon.Lemmas.Manifold.CircleLattice.FirstBetti
import Canon.Lemmas.Manifold.HodgeDecomposition.Coulomb

/-!
# Coulomb gauge with bounded harmonic part

Adding multiples of angular forms of maps to the circle brings every smooth one-form into the
kernel of the codifferential with a bounded harmonic part: exact forms cancel the exact part of
the Hodge decomposition, and the angular forms are cocompact among the harmonic forms.  In the
compactness of the Seiberg-Witten moduli space this fixes the gauge of a connection.

## Main results

* `Manifold.exists_angularForm_coulomb_bounded`: the gauge fixing.
-/

open Module MeasureTheory
open scoped Manifold ContDiff RealInnerProductSpace

set_option maxSynthPendingDepth 3

noncomputable section

namespace Manifold

variable {n : ℕ} [NeZero n] {M : Type} [TopologicalSpace M]
  [ChartedSpace (EuclideanSpace ℝ (Fin n)) M] [IsManifold (𝓡 n) ∞ M] [T2Space M] [CompactSpace M]
  {g : Bundle.ContMDiffRiemannianMetric (𝓡 n) ∞ (EuclideanSpace ℝ (Fin n))
    (fun x : M => TangentSpace (𝓡 n) x)}
  {o : Manifold.Orientation (𝓡 n) M}

/-- Adding `r` times `p - r⁻¹ d` cancels `d`. -/
theorem add_add_smul_cancel {V : Type*} [AddCommGroup V] [Module ℝ V] {r : ℝ} (hr : r ≠ 0)
    (h d c p : V) : h + d + c + r • (p + -r⁻¹ • d) = h + r • p + c := by
  rw [smul_add, smul_smul, mul_neg, mul_inv_cancel₀ hr, neg_one_smul]
  abel

/-- Inner products with a finite dimensional space of smooth forms are bounded by the norms. -/
theorem exists_abs_formInner_le {k : ℕ} {ι : Type*} [Fintype ι]
    (Φ : (ι → ℝ) →ₗ[ℝ] ((x : M) → TangentSpace (𝓡 n) x [⋀^Fin k]→L[ℝ] ℝ))
    (hs : ∀ w, IsSmoothForm (𝓡 n) (Φ w)) :
    ∃ C, 0 ≤ C ∧ ∀ η, IsSmoothForm (𝓡 n) η → ∀ w,
      |formInner g o η (Φ w)| ≤ C * ‖w‖ * Real.sqrt (formInner g o η η) := by
  classical
  let _ := (formCharts g o).normedAddCommGroup volume
  let _ := (formCharts g o).innerProductSpace volume
  let L : (ι → ℝ) →ₗ[ℝ] (formCharts g o).SmoothSection :=
    { toFun := fun w => formSection g o (Φ w) (hs w)
      map_add' := fun v w => Subtype.ext <| funext fun x => by
        show formSingle k (Φ (v + w)) x = formSingle k (Φ v) x + formSingle k (Φ w) x
        rw [map_add]
        exact Pi.single_add k _ _
      map_smul' := fun s w => Subtype.ext <| funext fun x => by
        show formSingle k (Φ (s • w)) x = s • formSingle k (Φ w) x
        rw [map_smul]
        exact Pi.single_smul k s _ }
  refine ⟨∑ i, ‖L (Pi.single i 1)‖, Finset.sum_nonneg fun i _ => norm_nonneg _,
    fun η hη w => ?_⟩
  have hw : ‖L w‖ ≤ (∑ i, ‖L (Pi.single i 1)‖) * ‖w‖ := by
    conv_lhs => rw [pi_eq_sum_univ' w, map_sum]
    refine (norm_sum_le _ _).trans ?_
    rw [Finset.sum_mul]
    refine Finset.sum_le_sum fun i _ => ?_
    rw [map_smul, norm_smul, mul_comm]
    exact mul_le_mul_of_nonneg_left (norm_le_pi_norm w i) (norm_nonneg _)
  refine (abs_real_inner_le_norm (formSection g o η hη) (L w)).trans ?_
  rw [mul_comm, norm_eq_sqrt_real_inner (formSection g o η hη)]
  exact mul_le_mul_of_nonneg_right hw (Real.sqrt_nonneg _)

omit [NeZero n] [T2Space M] [CompactSpace M] in
/-- An angular form plus an exact form is an angular form. -/
theorem exists_angularForm_eq_add {F : M → ℂ} (hF : ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ F)
    (h1 : ∀ x, ‖F x‖ = 1) {d : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ}
    (hd : d ∈ exactForms (𝓡 n) M 1) :
    ∃ G : M → ℂ, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ G ∧ (∀ x, ‖G x‖ = 1) ∧
      angularForm (𝓡 n) G = angularForm (𝓡 n) F + d := by
  obtain ⟨f, hf, hdf⟩ := (mem_exactForms_one_iff _).1 hd
  obtain ⟨G, hG, hG1, hGd⟩ := CircleLattice.exists_circleMap_add hF h1 hf
  refine ⟨G, hG, hG1, funext fun x => ContinuousAlternatingMap.ext_fin_one fun v => ?_⟩
  rw [hGd x v, Pi.add_apply, ContinuousAlternatingMap.add_apply, hdf x v]

variable (g o) in
/-- **Coulomb gauge with bounded harmonic part.**  Every smooth one-form becomes, after adding
`r` times the angular form of a map to the circle, a form without codifferential whose inner
products with the harmonic forms are bounded by their norms. -/
theorem exists_angularForm_coulomb_bounded {r : ℝ} (hr : r ≠ 0) :
    ∃ R : ℝ, ∀ a : (x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ, IsSmoothForm (𝓡 n) a →
      ∃ F : M → ℂ, ContMDiff (𝓡 n) 𝓘(ℝ, ℂ) ∞ F ∧ (∀ x, ‖F x‖ = 1) ∧
        codiff g o 0 (a + r • angularForm (𝓡 n) F) = 0 ∧
        ∀ k ∈ harmonicForms g o 1, |formInner g o (a + r • angularForm (𝓡 n) F) k| ≤
          R * Real.sqrt (formInner g o k k) := by
  have := finiteDimensional_harmonicForms g o 1
  let e := (finBasis ℝ (harmonicForms g o 1)).equivFun.symm
  let Φ : (Fin (finrank ℝ (harmonicForms g o 1)) → ℝ) →ₗ[ℝ]
      ((x : M) → TangentSpace (𝓡 n) x [⋀^Fin 1]→L[ℝ] ℝ) :=
    (harmonicForms g o 1).subtype ∘ₗ e.toLinearMap
  have hΦ : ∀ w, Φ w ∈ harmonicForms g o 1 := fun w => (e w).2
  obtain ⟨R, hR⟩ := CircleLattice.exists_bound_sub_angularForm Φ
    (fun w f hf hwf => e.injective (Subtype.ext
      ((eq_zero_of_mem_harmonicForms_of_mem_exactForms (hΦ w)
        ((mem_exactForms_one_iff _).2 ⟨f, hf, hwf⟩)).trans (congrArg Subtype.val (map_zero e)).symm)))
    (fun θ hθ hdθ => by
      obtain ⟨h, hh, d, hd, rfl⟩ := exists_harmonic_add_exact g o hθ hdθ
      obtain ⟨f, hf, hdf⟩ := (mem_exactForms_one_iff _).1 hd
      refine ⟨e.symm ⟨h, hh⟩, f, hf, fun x v => ?_⟩
      have hw : Φ (e.symm ⟨h, hh⟩) = h := congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩)
      rw [hw, ← hdf x v]
      rfl)
    (fun w => (hΦ w).1) fun w => (hΦ w).2.1
  obtain ⟨C, hC0, hC⟩ := exists_abs_formInner_le (g := g) (o := o) Φ fun w => (hΦ w).1
  refine ⟨C * (|r| * max R 0), fun a ha => ?_⟩
  obtain ⟨h, hh, d, hd, β, hβ, hsum⟩ := exists_hodge_decomposition g o ha
  let w := e.symm ⟨h, hh⟩
  obtain ⟨l, F, hF, hF1, hl, hwl⟩ := hR (-r⁻¹ • w)
  obtain ⟨G, hG, hG1, hGd'⟩ :=
    exists_angularForm_eq_add hF hF1 (Submodule.smul_mem _ (-r⁻¹) hd)
  have hΦw : Φ w = h := congrArg Subtype.val (e.apply_symm_apply ⟨h, hh⟩)
  have hnew : a + r • angularForm (𝓡 n) G = Φ (w + r • l) + codiff g o 1 β := by
    rw [hGd', ← hl, map_add, map_smul, hΦw, hsum]
    exact add_add_smul_cancel hr h d _ (Φ l)
  refine ⟨G, hG, hG1, ?_, fun k hk => ?_⟩
  · rw [hnew, codiff_add (hΦ _).1 hβ.codiff, codiff_eq_zero_of_mem_harmonicForms (hΦ _),
      codiff_codiff hβ, add_zero]
  · have horth : formInner g o (a + r • angularForm (𝓡 n) G) k =
        formInner g o k (Φ (w + r • l)) := by
      rw [hnew, formInner_comm ((hΦ _).1.add hβ.codiff) hk.1,
        formInner_add_right hk.1 (hΦ _).1 hβ.codiff, formInner_harmonic_codiff hk hβ, add_zero]
    have hlin : ‖w + r • l‖ ≤ |r| * max R 0 := by
      rw [show w + r • l = (-r) • (-r⁻¹ • w - l) by
        rw [smul_sub, smul_smul, show -r * -r⁻¹ = 1 by field_simp, one_smul, neg_smul, sub_neg_eq_add],
        norm_smul, norm_neg, Real.norm_eq_abs]
      exact mul_le_mul_of_nonneg_left (hwl.trans (le_max_left _ _)) (abs_nonneg r)
    rw [horth]
    refine (hC k hk.1 _).trans ?_
    exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlin hC0) (Real.sqrt_nonneg _)

end Manifold
