import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Isometry
import Canon.Other.Proofs.Lemmas.Manifold.Hyperbolic.Topology
import Canon.Other.Proofs.Lemmas.Manifold.LocalDegree

/-!
# Poincaré extensions preserve orientation

Every element of `SL(2, ℂ)` is joined to the identity by a path, and the induced path of small
spheres shows that its Poincaré extension has local degree one.
-/

noncomputable section

open Set Topology Filter Metric
open scoped MatrixGroups

namespace Canon.UpperHalfSpace3

/-- The point with the given Euclidean coordinates, for a positive third coordinate. -/
def euclideanChart : OpenPartialHomeomorph UpperHalfSpace3 (EuclideanSpace ℝ (Fin 3)) :=
  isOpenEmbedding_toEuclidean.toOpenPartialHomeomorph _

theorem euclideanChart_symm_toEuclidean (p : UpperHalfSpace3) :
    euclideanChart.symm p.toEuclidean = p :=
  euclideanChart.left_inv (by simp [euclideanChart])

theorem continuous_smul_of_continuous_entries {X : Type*} [TopologicalSpace X] {γ : X → SL(2, ℂ)}
    {q : X → UpperHalfSpace3} (hγ : ∀ i j, Continuous fun x => γ x i j) (hq : Continuous q) :
    Continuous fun x => γ x • q x := by
  have hz : Continuous fun x => (q x).base :=
    Complex.equivRealProdCLM.symm.continuous.comp <|
      (((EuclideanSpace.proj (0 : Fin 3)).continuous.comp continuous_toEuclidean).prodMk
        ((EuclideanSpace.proj (1 : Fin 3)).continuous.comp continuous_toEuclidean)).comp hq
  have ht : Continuous fun x => (q x).height := continuous_height.comp hq
  have hN : Continuous fun x => (q x).heightFactor (γ x) :=
    (Complex.continuous_normSq.comp (((hγ 1 0).mul hz).add (hγ 1 1))).add
      ((Complex.continuous_normSq.comp (hγ 1 0)).mul (ht.pow 2))
  refine isInducing_toEuclidean.continuous_iff.2
    ((PiLp.continuous_toLp 2 _).comp (continuous_pi fun i => ?_))
  have hbase : Continuous fun x => ((γ x • q x).base) := by
    refine ((((hγ 0 0).mul hz).add (hγ 0 1)).mul
      (Complex.continuous_conj.comp (((hγ 1 0).mul hz).add (hγ 1 1))) |>.add
        (((hγ 0 0).mul (Complex.continuous_conj.comp (hγ 1 0))).mul
          ((Complex.continuous_ofReal.comp ht).pow 2))).div
      (Complex.continuous_ofReal.comp hN) fun x => ?_
    exact_mod_cast ((q x).heightFactor_pos (γ x)).ne'
  fin_cases i
  exacts [Complex.continuous_re.comp hbase, Complex.continuous_im.comp hbase,
    ht.div hN fun x => ((q x).heightFactor_pos (γ x)).ne']

/-- A lower triangular unipotent matrix. -/
def lowerMatrix (c : ℂ) : SL(2, ℂ) :=
  ⟨!![1, 0; c, 1], by simp [Matrix.det_fin_two]⟩

theorem lowerMatrix_coe (c : ℂ) :
    (lowerMatrix c : Matrix (Fin 2) (Fin 2) ℂ) = !![1, 0; c, 1] := rfl

theorem translationMatrix_coe (w : ℂ) :
    (translationMatrix w : Matrix (Fin 2) (Fin 2) ℂ) = !![1, w; 0, 1] := rfl

/-- `SL(2, ℂ)` is path connected, with continuous entries along the paths. -/
theorem exists_path_to_one (g : SL(2, ℂ)) : ∃ γ : ℝ → SL(2, ℂ),
    (∀ i j, Continuous fun τ => γ τ i j) ∧ γ 0 = 1 ∧ γ 1 = g := by
  have main : ∀ g : SL(2, ℂ), g 1 0 ≠ 0 → ∃ γ : ℝ → SL(2, ℂ),
      (∀ i j, Continuous fun τ => γ τ i j) ∧ γ 0 = 1 ∧ γ 1 = g := by
    intro g hc
    set x := (g 0 0 - 1) / g 1 0 with hx
    set y := (g 1 1 - 1) / g 1 0 with hy
    refine ⟨fun τ => translationMatrix (τ * x) * lowerMatrix (τ * g 1 0) *
      translationMatrix (τ * y), fun i j => ?_, ?_, ?_⟩
    · fin_cases i <;> fin_cases j <;>
        simp [translationMatrix_coe, lowerMatrix_coe, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply,
          Fin.sum_univ_two] <;> fun_prop
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [translationMatrix_coe, lowerMatrix_coe,
        Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply, Fin.sum_univ_two]
    · have hdet := g.det_coe
      rw [Matrix.det_fin_two] at hdet
      ext i j
      fin_cases i <;> fin_cases j <;>
        simp [translationMatrix_coe, lowerMatrix_coe, Matrix.SpecialLinearGroup.coe_mul,
          Matrix.mul_apply,
          Fin.sum_univ_two, hx, hy] <;>
        field_simp <;> grind
  by_cases hc : g 1 0 = 0
  · have hne : (lowerMatrix 1 * g) 1 0 ≠ 0 := by
      have hdet := g.det_coe
      rw [Matrix.det_fin_two, hc, mul_zero, sub_zero] at hdet
      intro h
      simp [lowerMatrix_coe, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, hc] at h
      simp [h] at hdet
    obtain ⟨γ, hγ, h0, h1⟩ := main _ hne
    refine ⟨fun τ => lowerMatrix (-τ) * γ τ, fun i j => ?_, ?_, ?_⟩
    · have := hγ 0 j
      have := hγ 1 j
      fin_cases i <;> simp [lowerMatrix_coe, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two] <;> fun_prop
    · ext i j
      fin_cases i <;> fin_cases j <;> simp [lowerMatrix_coe, h0]
    · ext i j
      fin_cases i <;> fin_cases j <;>
        simp [lowerMatrix_coe, h1, Matrix.SpecialLinearGroup.coe_mul, Matrix.mul_apply,
          Fin.sum_univ_two, Matrix.vecMul, dotProduct, hc]
  · exact main g hc

/-- Poincaré extensions preserve the orientation of the upper half-space. -/
theorem isOrientationPreservingAt_smul (g : SL(2, ℂ)) (p : UpperHalfSpace3) :
    IsOrientationPreservingAt (fun v => (g • euclideanChart.symm v).toEuclidean) p.toEuclidean := by
  filter_upwards [Ioo_mem_nhdsGT p.height_pos] with r hr
  obtain ⟨hr0, hr1⟩ := hr
  have hpos : ∀ u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1,
      0 < p.height + r * (u : EuclideanSpace ℝ (Fin 3)) 2 := fun u => by
    have h := PiLp.norm_apply_le (u : EuclideanSpace ℝ (Fin 3)) 2
    rw [norm_eq_of_mem_sphere u, Real.norm_eq_abs, abs_le] at h
    nlinarith
  set q : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → UpperHalfSpace3 := fun u =>
    ⟨p.base + r * (⟨u.1 0, u.1 1⟩ : ℂ), p.height + r * u.1 2, hpos u⟩ with hq
  have hqe : ∀ u, (q u).toEuclidean = p.toEuclidean + r • (u : EuclideanSpace ℝ (Fin 3)) :=
    fun u => by
      ext i
      fin_cases i <;> simp [hq, toEuclidean]
  have hqc : Continuous q := by
    refine isInducing_toEuclidean.continuous_iff.2 ?_
    rw [show toEuclidean ∘ q = fun u : sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      p.toEuclidean + r • (u : EuclideanSpace ℝ (Fin 3)) from funext hqe]
    fun_prop
  obtain ⟨γ, hγ, h0, h1⟩ := exists_path_to_one g
  set H : ℝ → sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 → EuclideanSpace ℝ (Fin 3) := fun τ u =>
    ((1 - τ) + τ * r⁻¹) •
      ((γ (1 - τ) • q u).toEuclidean - (γ (1 - τ) • p).toEuclidean) with hH
  have hc : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
      H x.1 x.2 := by
    have hτ : Continuous fun x : unitInterval × sphere (0 : EuclideanSpace ℝ (Fin 3)) 1 =>
        (1 : ℝ) - x.1 := by fun_prop
    refine (hτ.add ((continuous_subtype_val.comp continuous_fst).mul continuous_const)).smul ?_
    exact (continuous_toEuclidean.comp (continuous_smul_of_continuous_entries
      (fun i j => (hγ i j).comp hτ) (hqc.comp continuous_snd))).sub
      (continuous_toEuclidean.comp (continuous_smul_of_continuous_entries
        (fun i j => (hγ i j).comp hτ) continuous_const))
  have hne : ∀ τ : unitInterval, ∀ u, H τ u ≠ 0 := fun τ u => by
    have hs : 0 < (1 - (τ : ℝ)) + τ * r⁻¹ := by
      rcases τ.2.1.eq_or_lt with h | h
      · simp [← h]
      · have := τ.2.2
        positivity
    refine smul_ne_zero hs.ne' (sub_ne_zero.2 fun h => ?_)
    have h' := congrArg toEuclidean
      (MulAction.injective (γ (1 - τ)) (toEuclidean_injective h))
    rw [hqe, add_eq_left, smul_eq_zero] at h'
    exact h'.elim hr0.ne' (ne_of_mem_sphere u.2 one_ne_zero)
  have hF : ∀ u, H 0 u = (g • q u).toEuclidean - (g • p).toEuclidean := fun u => by
    simp [hH, h1]
  refine ⟨⟨fun u => ⟨H 0 u, hne 0 u⟩, ?_⟩, fun u => ?_, ?_⟩
  · exact (hc.comp ((continuous_const (y := (0 : unitInterval))).prodMk continuous_id)).subtype_mk _
  · change H 0 u = _
    rw [hF, ← hqe, euclideanChart_symm_toEuclidean, euclideanChart_symm_toEuclidean]
  · refine homotopic_of_family H hc hne (fun _ => rfl) fun u => ?_
    simp [hH, h0, hqe, smul_smul, hr0.ne', sphereToPunctured]

end Canon.UpperHalfSpace3

end
