import Canon.Other.Proofs.Lemmas.Analysis.SpecialUnitaryExtension
import Canon.Other.Proofs.Lemmas.Manifold.ChernSimonsWinding.Degree

/-!
# The invariant of a pure gauge connection is an integer

For `n ≥ 3` the first column of a map of a three-manifold to `SU(n)` misses a point of the sphere,
so after a translation the map is joined to one with values in `SU(n - 1)` without changing the
invariant of `g⁻¹ dg`; for `n = 2` that invariant is a degree.

## Main statements

* `Canon.IsGaugeTransformation.exists_int_chernSimons`
-/

noncomputable section

open Set Module Matrix
open scoped Manifold ContDiff ComplexConjugate

namespace Canon

open SpecialUnitaryExtension

variable {m : ℕ}

/-- The segment from a vector to the first basis vector. -/
def columnSegment (σ : ℝ) (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : ℂ :=
  (1 - σ : ℂ) * v i + (σ : ℂ) * if i = 0 then 1 else 0

/-- The segment projected to the sphere. -/
def columnArc (σ : ℝ) (v : Fin (m + 1) → ℂ) (i : Fin (m + 1)) : ℂ :=
  ((Real.sqrt (sqLength (columnSegment σ v)))⁻¹ : ℝ) * columnSegment σ v i

theorem sqLength_columnSegment_pos {σ : ℝ} {v : Fin (m + 1) → ℂ}
    (hv : sqLength v = 1) (hv0 : v 0 ≠ -1) : 0 < sqLength (columnSegment σ v) := by
  refine (Finset.sum_nonneg fun i _ ↦ Complex.normSq_nonneg _).lt_of_ne fun h ↦ hv0 ?_
  have hz : ∀ i, columnSegment σ v i = 0 := fun i ↦ Complex.normSq_eq_zero.1
    ((Finset.sum_eq_zero_iff_of_nonneg fun i _ ↦ Complex.normSq_nonneg _).1 h.symm i
      (Finset.mem_univ i))
  have hσ : σ ≠ 1 := fun h ↦ by simpa [columnSegment, h] using hz 0
  have hσ' : (1 - σ : ℂ) ≠ 0 := sub_ne_zero.2 fun h ↦ hσ (by exact_mod_cast h.symm)
  have hs : ∀ i : Fin m, v i.succ = 0 := fun i ↦ by
    simpa [columnSegment, Fin.succ_ne_zero, hσ'] using hz i.succ
  have hn : Complex.normSq (v 0) = 1 := by
    rw [sqLength, Fin.sum_univ_succ] at hv
    simpa [hs] using hv
  have h00 : (1 - σ : ℂ) * v 0 = -(σ : ℂ) := by
    have := hz 0
    simp [columnSegment] at this
    linear_combination this
  have hre := congrArg Complex.re h00
  have him := congrArg Complex.im h00
  simp [sub_ne_zero.2 (Ne.symm hσ)] at hre him
  rcases mul_self_eq_one_iff.1 (by simpa [Complex.normSq_apply, him] using hn :
    (v 0).re * (v 0).re = 1) with hr | hr
  · rw [hr] at hre
    linarith
  · exact Complex.ext (by simpa using hr) (by simpa using him)

theorem columnArc_spec {σ : ℝ} {v : Fin (m + 1) → ℂ}
    (hv : sqLength v = 1) (hv0 : v 0 ≠ -1) :
    sqLength (columnArc σ v) = 1 ∧ columnArc σ v 0 ≠ -1 := by
  have hp := sqLength_columnSegment_pos (σ := σ) hv hv0
  set t := (Real.sqrt (sqLength (columnSegment σ v)))⁻¹ with ht
  have ht0 : 0 < t := inv_pos.2 (Real.sqrt_pos.2 hp)
  have hl : sqLength (columnArc σ v) = 1 := by
    simp only [sqLength, columnArc, map_mul, Complex.normSq_ofReal, ← Finset.mul_sum]
    rw [← sqLength, ← mul_inv, Real.mul_self_sqrt hp.le, inv_mul_cancel₀ hp.ne']
  refine ⟨hl, fun h ↦ ?_⟩
  have hl' := hl
  rw [sqLength, Fin.sum_univ_succ, h] at hl'
  simp only [Complex.normSq_neg, Complex.normSq_one, add_eq_left] at hl'
  have hs : ∀ i : Fin m, (t : ℂ) * ((1 - σ : ℂ) * v i.succ) = 0 := fun i ↦ by
    have := Complex.normSq_eq_zero.1 ((Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ Complex.normSq_nonneg _).1 hl' i (Finset.mem_univ i))
    simpa [columnArc, columnSegment, Fin.succ_ne_zero, t] using this
  have h00 : (t : ℂ) * ((1 - σ : ℂ) * v 0 + σ) = -1 := by
    simpa [columnArc, columnSegment, t] using h
  have hre := congrArg Complex.re h00
  have him := congrArg Complex.im h00
  have hσ : σ ≠ 1 := fun hs ↦ by simp [hs] at hre; linarith
  simp [ht0.ne', sub_ne_zero.2 (Ne.symm hσ)] at hre him
  have hσ' : (1 - σ : ℂ) ≠ 0 := sub_ne_zero.2 fun h ↦ hσ (by exact_mod_cast h.symm)
  have hvs : ∀ i : Fin m, v i.succ = 0 := fun i ↦ by simpa [hσ', ht0.ne'] using hs i
  have hn : Complex.normSq (v 0) = 1 := by
    rw [sqLength, Fin.sum_univ_succ] at hv
    simpa [hvs] using hv
  rcases mul_self_eq_one_iff.1 (by simpa [Complex.normSq_apply, him] using hn :
    (v 0).re * (v 0).re = 1) with hr | hr
  · rw [hr] at hre
    nlinarith
  · exact hv0 (Complex.ext (by simpa using hr) (by simpa using him))

theorem contDiffAt_columnArc {σ : ℝ} {v : Fin (m + 1) → ℂ} (hv : sqLength v = 1)
    (hv0 : v 0 ≠ -1) (l : Fin (m + 1)) :
    ContDiffAt ℝ ∞ (fun w : ℝ × (Fin (m + 1) → ℂ) ↦ columnArc w.1 w.2 l) (σ, v) := by
  have hseg : ∀ l, ContDiff ℝ ∞
      fun w : ℝ × (Fin (m + 1) → ℂ) ↦ columnSegment w.1 w.2 l := fun l ↦ by
    have hσ : ContDiff ℝ ∞ fun w : ℝ × (Fin (m + 1) → ℂ) ↦ (w.1 : ℂ) :=
      Complex.ofRealCLM.contDiff.comp contDiff_fst
    exact (((contDiff_const (c := (1 : ℂ))).sub hσ).mul
      ((contDiff_apply ℝ ℂ l).comp contDiff_snd)).add (hσ.mul contDiff_const)
  have hl : ContDiff ℝ ∞
      fun w : ℝ × (Fin (m + 1) → ℂ) ↦ sqLength (columnSegment w.1 w.2) := by
    simp only [sqLength, Complex.normSq_eq_norm_sq]
    exact ContDiff.sum fun l _ ↦ (contDiff_norm_sq ℝ).comp (hseg l)
  have hp := sqLength_columnSegment_pos (σ := σ) hv hv0
  have h0 : ContDiffAt ℝ ∞ (fun r : ℝ ↦ (Real.sqrt r)⁻¹) (sqLength (columnSegment σ v)) :=
    (Real.contDiffAt_sqrt hp.ne').inv (Real.sqrt_pos.2 hp).ne'
  have h1 := ContDiffAt.comp (g := fun r : ℝ ↦ (Real.sqrt r)⁻¹)
    (f := fun w : ℝ × (Fin (m + 1) → ℂ) ↦ sqLength (columnSegment w.1 w.2)) (σ, v)
    (by simpa only using h0) hl.contDiffAt
  have h2 := (ContDiffAt.comp (g := fun r : ℝ ↦ (r : ℂ)) (σ, v)
    Complex.ofRealCLM.contDiff.contDiffAt h1).mul (hseg l).contDiffAt
  exact h2

theorem columnArc_zero {v : Fin (m + 1) → ℂ} (hv : sqLength v = 1) : columnArc 0 v = v := by
  have h : columnSegment 0 v = v := funext fun i ↦ by simp [columnSegment]
  funext i
  simp [columnArc, h, hv]

theorem columnArc_one (v : Fin (m + 1) → ℂ) :
    columnArc 1 v = fun i ↦ if i = 0 then 1 else 0 := by
  have h : columnSegment 1 v = fun i : Fin (m + 1) ↦ if i = 0 then (1 : ℂ) else 0 :=
    funext fun i ↦ by simp [columnSegment]
  funext i
  simp [columnArc, h, sqLength, apply_ite Complex.normSq]

variable {E H M : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I ∞ M] [BoundarylessManifold I M] {o : ManifoldOrientation I M}

/-- The trace of a product of three matrices with vanishing first row and column. -/
theorem trace_mul_mul_submatrix {X Y Z : Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ}
    (hX : ∀ i, X i 0 = 0 ∧ X 0 i = 0) (hY : ∀ i, Y i 0 = 0 ∧ Y 0 i = 0) :
    Matrix.trace (X * Y * Z) = Matrix.trace (X.submatrix Fin.succ Fin.succ *
      Y.submatrix Fin.succ Fin.succ * Z.submatrix Fin.succ Fin.succ) := by
  simp [Matrix.trace, Matrix.mul_apply, Fin.sum_univ_succ, hX, hY]

namespace IsGaugeTransformation

omit [TopologicalSpace M] [BoundarylessManifold I M] in
/-- Along a parametrisation the form of `diag (1, k)` is `diag (0, k⁻¹ dk)`. -/
theorem pureGauge_oneBlock (k : M → Matrix (Fin m) (Fin m) ℂ) (p : (Fin 3 → ℝ) → M)
    (t v : Fin 3 → ℝ) :
    (∀ i, pureGauge ((fun x ↦ oneBlock (k x)) ∘ p) t v i 0 = 0 ∧
        pureGauge ((fun x ↦ oneBlock (k x)) ∘ p) t v 0 i = 0) ∧
      (pureGauge ((fun x ↦ oneBlock (k x)) ∘ p) t v).submatrix Fin.succ Fin.succ =
        pureGauge (k ∘ p) t v := by
  refine ⟨fun i ↦ ⟨?_, ?_⟩, ?_⟩
  · rw [pureGauge, Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ ↦ ?_
    induction l using Fin.cases <;> simp [matrixDeriv, oneBlock]
  · rw [pureGauge, Matrix.mul_apply, Fin.sum_univ_succ]
    induction i using Fin.cases <;> simp [matrixDeriv, oneBlock]
  · ext i j
    rw [submatrix_apply, pureGauge, pureGauge, Matrix.mul_apply, Fin.sum_univ_succ,
      Matrix.mul_apply]
    simp [matrixDeriv, oneBlock]

/-- The invariant of `diag (1, k)` is that of `k`. -/
theorem isChernSimonsInvariant_of_oneBlock [I.Boundaryless] (hm : 2 ≤ m)
    {k : M → Matrix (Fin m) (Fin m) ℂ} (hk : IsGaugeTransformation I k)
    (hK : IsGaugeTransformation I fun x ↦ oneBlock (k x)) {D : ℝ}
    (hD : IsChernSimonsInvariant o
      (gaugeTransform (fun x ↦ oneBlock (k x)) (0 : MatrixOneForm I M (m + 1))) D) :
    IsChernSimonsInvariant o (gaugeTransform k (0 : MatrixOneForm I M m)) D := by
  obtain ⟨-, -, N, U, p, ρ, hU, hρ, h1, rfl⟩ := hD
  refine ⟨hm, hk.isSUConnection_gaugeTransform isSUConnection_zero, N, U, p, ρ, hU, hρ, h1,
    Finset.sum_congr rfl fun i _ ↦ congrArg _ (MeasureTheory.setIntegral_congr_fun
      (hU i).isOpen.measurableSet fun t ht ↦ ?_)⟩
  simp only [hK.density_gaugeTransform_zero (hU i) ht, hk.density_gaugeTransform_zero (hU i) ht]
  congr 2
  refine Finset.sum_congr rfl fun π _ ↦ ?_
  rw [trace_mul_mul_submatrix (pureGauge_oneBlock k (p i) t _).1
    (pureGauge_oneBlock k (p i) t _).1]
  simp only [(pureGauge_oneBlock k (p i) t _).2]

omit [FiniteDimensional ℝ E] [IsManifold I ∞ M] [BoundarylessManifold I M] in
/-- The frame of a smooth family of vectors is smooth. -/
theorem contMDiff_specialFrame {v : ℝ × M → Fin (m + 2) → ℂ}
    (hv : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q ↦ v q l) (h : ∀ q, v q 0 ≠ -1)
    (i j : Fin (m + 2)) :
    ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q ↦ specialFrame (v q) i j := fun q ↦ by
  have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, Fin (m + 2) → ℂ) ∞ v q :=
    contMDiffAt_pi_space.2 fun l ↦ hv l q
  have ho : IsOpen {v : Fin (m + 2) → ℂ | v 0 ≠ -1} := isOpen_ne.preimage (continuous_apply 0)
  have h2 : ContDiffAt ℝ ∞ (fun w : Fin (m + 2) → ℂ ↦ specialFrame w i j) (v q) :=
    (contDiffOn_specialFrame (V := Fin (m + 2) → ℂ) (v := fun w ↦ w) (s := {v | v 0 ≠ -1})
      (fun l ↦ (contDiff_apply ℝ ℂ l).contDiffOn) (fun v hv ↦ hv) i j).contDiffAt
        (ho.mem_nhds (h q))
  have h3 := ContMDiffAt.comp (g := fun w : Fin (m + 2) → ℂ ↦ specialFrame w i j) q
    h2.contMDiffAt h1
  exact h3

omit [FiniteDimensional ℝ E] [BoundarylessManifold I M] in
/-- A map to `SU(m + 2)` whose first column avoids minus the first basis vector is joined to one
with values in `SU(m + 1)`. -/
theorem exists_family_firstColumn {g : M → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ}
    (hg : IsGaugeTransformation I g) (h0 : ∀ x, g x 0 0 ≠ -1) :
    ∃ F : ℝ → M → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ, (∀ s, IsGaugeTransformation I (F s)) ∧
      (∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × M ↦ F q.1 q.2 i j) ∧
      F 0 = g ∧ ∀ x i, F 1 x i 0 = if i = 0 then 1 else 0 := by
  set col : M → Fin (m + 2) → ℂ := fun x i ↦ g x i 0
  have hcol : ∀ x, sqLength (col x) = 1 := fun x ↦ sqLength_column (hg.mem x) 0
  have hw : ∀ s x, sqLength (columnArc s (col x)) = 1 ∧ columnArc s (col x) 0 ≠ -1 :=
    fun s x ↦ columnArc_spec (hcol x) (h0 x)
  have hcolm : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × M ↦ col q.2 l := fun l ↦
    (hg.smooth l 0).comp contMDiff_snd
  have harc : ∀ l, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞
      fun q : ℝ × M ↦ columnArc q.1 (col q.2) l := fun l q ↦ by
    have h1 : ContMDiffAt (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℝ × (Fin (m + 2) → ℂ)) ∞
        (fun q : ℝ × M ↦ (q.1, col q.2)) q :=
      (contMDiff_fst q).prodMk_space (contMDiffAt_pi_space.2 fun l ↦ hcolm l q)
    have h3 := ContMDiffAt.comp (g := fun w : ℝ × (Fin (m + 2) → ℂ) ↦ columnArc w.1 w.2 l) q
      (contDiffAt_columnArc (σ := q.1) (hcol q.2) (h0 q.2) l).contMDiffAt h1
    exact h3
  set F : ℝ → M → Matrix (Fin (m + 2)) (Fin (m + 2)) ℂ := fun s x ↦
    specialFrame (columnArc s (col x)) * ((specialFrame (col x))ᴴ * g x) with hF
  have hsm : ∀ i j, ContMDiff (𝓘(ℝ, ℝ).prod I) 𝓘(ℝ, ℂ) ∞ fun q : ℝ × M ↦ F q.1 q.2 i j :=
    contMDiff_entry_mul (f := fun q : ℝ × M ↦ specialFrame (columnArc q.1 (col q.2)))
      (g := fun q : ℝ × M ↦ (specialFrame (col q.2))ᴴ * g q.2)
      (contMDiff_specialFrame harc fun q ↦ (hw q.1 q.2).2)
      (contMDiff_entry_mul (f := fun q : ℝ × M ↦ (specialFrame (col q.2))ᴴ)
        (g := fun q : ℝ × M ↦ g q.2)
        (contMDiff_entry_conjTranspose (contMDiff_specialFrame hcolm fun q ↦ h0 q.2))
        fun i j ↦ (hg.smooth i j).comp contMDiff_snd)
  have hR : ∀ x, specialFrame (col x) ∈ specialUnitaryGroup (Fin (m + 2)) ℂ :=
    fun x ↦ specialFrame_mem (hcol x) (h0 x)
  refine ⟨F, fun s ↦ ⟨fun x ↦ mul_mem (specialFrame_mem (hw s x).1 (hw s x).2)
    (mul_mem (conjTranspose_mem (hR x)) (hg.mem x)), fun i j ↦
      ContMDiff.comp (f := fun x : M ↦ (s, x)) (g := fun q : ℝ × M ↦ F q.1 q.2 i j) (hsm i j)
        (contMDiff_const.prodMk contMDiff_id)⟩, hsm, funext fun x ↦ ?_, fun x i ↦ ?_⟩
  · simp only [hF, columnArc_zero (hcol x)]
    rw [← mul_assoc, ← star_eq_conjTranspose,
      mem_unitaryGroup_iff.1 (mem_specialUnitaryGroup_iff.1 (hR x)).1, one_mul]
  · have h1 : ∀ l, ((specialFrame (col x))ᴴ * g x) l 0 = if l = 0 then 1 else 0 := fun l ↦ by
      rw [← Matrix.one_apply, ← SpecialUnitaryExtension.conjTranspose_mul_self (hR x),
        Matrix.mul_apply, Matrix.mul_apply]
      simp only [specialFrame_zero, col]
    show (specialFrame (columnArc 1 (col x)) * ((specialFrame (col x))ᴴ * g x)) i 0 = _
    rw [Matrix.mul_apply]
    simp [h1, specialFrame_zero, columnArc_one]

variable [I.Boundaryless] [T2Space M] [CompactSpace M]

/-- **The invariant of `g⁻¹ dg` is an integer** on a closed oriented three-manifold. -/
theorem exists_int_chernSimons (h3 : finrank ℝ E = 3) {n : ℕ}
    {g : M → Matrix (Fin n) (Fin n) ℂ} (hg : IsGaugeTransformation I g) {D : ℝ}
    (hD : IsChernSimonsInvariant o (gaugeTransform g (0 : MatrixOneForm I M n)) D) :
    ∃ d : ℤ, D = d := by
  induction n, hD.1 using Nat.le_induction generalizing D with
  | base => exact hg.exists_int_chernSimons_two h3 hD
  | succ n hn ih =>
    obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
    obtain ⟨-, -, N, U, p, ρ, hU, hρ, h1, -⟩ := id hD
    obtain ⟨c, hc, hc0⟩ := exists_column_avoiding (V := Fin 3 → ℝ) (D := U)
      (g := fun k z ↦ g (p k z)) (by simp; omega) (fun k ↦ (hU k).isOpen)
      (fun k ↦ hg.contDiffOn_comp (hU k)) fun k z _ ↦ hg.mem _
    have hgc : IsGaugeTransformation I fun x ↦ c * g x :=
      IsGaugeTransformation.mul ⟨fun _ ↦ hc, fun _ _ ↦ contMDiff_const⟩ hg
    obtain ⟨F, hF, hsm, hF0, hF1⟩ := hgc.exists_family_firstColumn fun x ↦ by
      obtain ⟨k, -, hk⟩ := Finset.exists_ne_zero_of_sum_ne_zero
        (by rw [h1 x]; exact one_ne_zero : ∑ k, ρ k x ≠ 0)
      obtain ⟨z, hz, rfl⟩ := (hρ k).2 (subset_tsupport _ hk)
      exact hc0 k z hz
    obtain ⟨D', hD', -⟩ := existsUnique_isChernSimonsInvariant o h3 hD.1
      ((hF 1).isSUConnection_gaugeTransform isSUConnection_zero)
    rw [← hg.gaugeTransform_const_mul hc] at hD
    have hDD : D = D' := chernSimons_eq_of_family h3 hF hsm (by rw [hF0]; exact hD) hD'
    rw [hDD]
    set k : M → Matrix (Fin (m + 1)) (Fin (m + 1)) ℂ := fun x ↦
      (F 1 x).submatrix Fin.succ Fin.succ with hk
    have hb : ∀ x, k x ∈ specialUnitaryGroup (Fin (m + 1)) ℂ ∧ oneBlock (k x) = F 1 x :=
      fun x ↦ exists_oneBlock ((hF 1).mem x) (hF1 x)
    have hkg : IsGaugeTransformation I k := ⟨fun x ↦ (hb x).1, fun i j ↦ (hF 1).smooth _ _⟩
    have hKe : (fun x ↦ oneBlock (k x)) = F 1 := funext fun x ↦ (hb x).2
    exact ih hkg (hkg.isChernSimonsInvariant_of_oneBlock hn (hKe ▸ hF 1) (hKe ▸ hD'))

end IsGaugeTransformation

end Canon

end
