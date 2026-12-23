/-
Averages of matrix representations of compact groups and Schur orthogonality of characters.
-/
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.Instances.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Matrix
import Mathlib.LinearAlgebra.Eigenspace.Triangularizable

/-!
# Averages of matrix representations of compact groups

For a compact group `G` with an invariant probability measure `μ` and continuous homomorphisms
`π : G →* Matrix (Fin d) (Fin d) ℂ` this file gives the lemma of Schur, the orthogonality of
characters and the averages `∫ π a X π a⁻¹ = (tr X / d) • 1` and
`∫∫ π (a b a⁻¹ b⁻¹) = d⁻² • 1` behind the character formula for products of commutators.

* `WittenVolume.MatrixIrrep π`: `π` is continuous and leaves no subspace other than `⊥`, `⊤`.
* `WittenVolume.matrixAvg μ F`: the entrywise integral of a matrix-valued function.
-/

open Matrix MeasureTheory
open scoped BigOperators ComplexOrder

noncomputable section

namespace WittenVolume

variable {G : Type*} [Group G] {d e : ℕ}

/-- A continuous matrix representation of positive degree that leaves invariant no subspace
other than the zero one and the whole space. -/
structure MatrixIrrep [TopologicalSpace G] (π : G →* Matrix (Fin d) (Fin d) ℂ) : Prop where
  /-- The degree is positive. -/
  pos : 0 < d
  /-- The representation is continuous. -/
  continuous : Continuous π
  /-- Every invariant subspace is trivial. -/
  irreducible : ∀ W : Submodule ℂ (Fin d → ℂ),
    (∀ g, ∀ w ∈ W, π g *ᵥ w ∈ W) → W = ⊥ ∨ W = ⊤

section Schur

variable [TopologicalSpace G] {π : G →* Matrix (Fin d) (Fin d) ℂ}
  {σ : G →* Matrix (Fin e) (Fin e) ℂ}

/-- The lemma of Schur: a matrix commuting with an irreducible representation is a scalar. -/
theorem MatrixIrrep.exists_eq_smul_one (h : MatrixIrrep π) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ g, π g * M = M * π g) : ∃ c : ℂ, M = c • 1 := by
  have : Nonempty (Fin d) := ⟨⟨0, h.pos⟩⟩
  obtain ⟨c, hc⟩ := Module.End.exists_eigenvalue (Matrix.toLin' M)
  refine ⟨c, ?_⟩
  have hinv : ∀ g, ∀ w ∈ Module.End.eigenspace (Matrix.toLin' M) c,
      π g *ᵥ w ∈ Module.End.eigenspace (Matrix.toLin' M) c := by
    intro g w hw
    rw [Module.End.mem_eigenspace_iff, Matrix.toLin'_apply] at hw ⊢
    rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hw, mulVec_smul]
  rcases h.irreducible _ hinv with h0 | h1
  · exact absurd h0 hc
  · apply Matrix.toLin'.injective
    refine LinearMap.ext fun w => ?_
    have hw : w ∈ Module.End.eigenspace (Matrix.toLin' M) c := h1 ▸ Submodule.mem_top
    rw [Module.End.mem_eigenspace_iff] at hw
    rw [hw, map_smul, Matrix.toLin'_one]
    rfl

/-- The scalar of the lemma of Schur is the normalised trace. -/
theorem MatrixIrrep.eq_trace_smul_one (h : MatrixIrrep π) {M : Matrix (Fin d) (Fin d) ℂ}
    (hM : ∀ g, π g * M = M * π g) : M = (M.trace / d) • 1 := by
  obtain ⟨c, rfl⟩ := h.exists_eq_smul_one hM
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  congr 1
  rw [trace_smul, trace_one, Fintype.card_fin, smul_eq_mul, mul_div_assoc, div_self this, mul_one]

/-- An intertwiner between irreducible representations is zero or invertible; in the second case
the degrees agree. -/
theorem MatrixIrrep.eq_zero_or_bijective (hπ : MatrixIrrep π) (hσ : MatrixIrrep σ)
    {M : Matrix (Fin d) (Fin e) ℂ} (hM : ∀ g, π g * M = M * σ g) :
    M = 0 ∨ (d = e ∧ Function.Bijective M.mulVec) := by
  have hker : ∀ g, ∀ w ∈ LinearMap.ker M.mulVecLin, σ g *ᵥ w ∈ LinearMap.ker M.mulVecLin := by
    intro g w hw
    rw [LinearMap.mem_ker, mulVecLin_apply] at hw ⊢
    rw [mulVec_mulVec, ← hM, ← mulVec_mulVec, hw, mulVec_zero]
  have hrange : ∀ g, ∀ w ∈ LinearMap.range M.mulVecLin, π g *ᵥ w ∈ LinearMap.range M.mulVecLin := by
    rintro g _ ⟨v, rfl⟩
    exact ⟨σ g *ᵥ v, by simp only [mulVecLin_apply, mulVec_mulVec, hM]⟩
  rcases hσ.irreducible _ hker with hk | hk
  · rcases hπ.irreducible _ hrange with hr | hr
    · left
      apply Matrix.toLin'.injective
      rw [map_zero]
      exact LinearMap.range_eq_bot.1 hr
    · right
      have hbij : Function.Bijective M.mulVecLin :=
        ⟨LinearMap.ker_eq_bot.1 hk, LinearMap.range_eq_top.1 hr⟩
      refine ⟨?_, hbij⟩
      simpa using (LinearEquiv.ofBijective M.mulVecLin hbij).finrank_eq.symm
  · left
    apply Matrix.toLin'.injective
    rw [map_zero]
    exact LinearMap.ker_eq_top.1 hk

end Schur

section Average

variable {X : Type*} [MeasurableSpace X] {m n p : Type*}

/-- The entrywise integral of a matrix-valued function. -/
def matrixAvg (μ : Measure X) (F : X → Matrix m n ℂ) : Matrix m n ℂ :=
  Matrix.of fun i j => ∫ x, F x i j ∂μ

/-- The entries of the entrywise integral. -/
@[simp] theorem matrixAvg_apply (μ : Measure X) (F : X → Matrix m n ℂ) (i : m) (j : n) :
    matrixAvg μ F i j = ∫ x, F x i j ∂μ := rfl

/-- A constant factor on the left comes out of the entrywise integral. -/
theorem matrixAvg_const_mul [Fintype m] (μ : Measure X) (A : Matrix p m ℂ) (F : X → Matrix m n ℂ)
    (hF : ∀ i j, Integrable (fun x => F x i j) μ) :
    matrixAvg μ (fun x => A * F x) = A * matrixAvg μ F := by
  ext i j
  simp only [matrixAvg_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ => (hF k j).const_mul _]
  simp only [integral_const_mul]

/-- A constant factor on the right comes out of the entrywise integral. -/
theorem matrixAvg_mul_const [Fintype n] (μ : Measure X) (A : Matrix n p ℂ) (F : X → Matrix m n ℂ)
    (hF : ∀ i j, Integrable (fun x => F x i j) μ) :
    matrixAvg μ (fun x => F x * A) = matrixAvg μ F * A := by
  ext i j
  simp only [matrixAvg_apply, Matrix.mul_apply]
  rw [integral_finsetSum _ fun k _ => (hF i k).mul_const _]
  simp only [integral_mul_const]

/-- The trace commutes with the entrywise integral. -/
theorem trace_matrixAvg [Fintype m] (μ : Measure X) (F : X → Matrix m m ℂ)
    (hF : ∀ i, Integrable (fun x => F x i i) μ) :
    (matrixAvg μ F).trace = ∫ x, (F x).trace ∂μ := by
  simp only [Matrix.trace, Matrix.diag, matrixAvg_apply]
  rw [integral_finsetSum _ fun i _ => hF i]

end Average

section Compact

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant]

omit [Group G] [IsTopologicalGroup G] [μ.IsMulLeftInvariant] in
/-- The entries of a continuous matrix-valued function on a compact group are integrable. -/
theorem integrable_entry {m n : Type*} {F : G → Matrix m n ℂ} (hF : Continuous F) (i : m) (j : n) :
    Integrable (fun x => F x i j) μ :=
  (hF.matrix_elem i j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

variable {π : G →* Matrix (Fin d) (Fin d) ℂ} {σ : G →* Matrix (Fin e) (Fin e) ℂ}

/-- The average of `π a X σ a⁻¹` intertwines `σ` and `π`. -/
theorem matrixAvg_intertwines (hπ : Continuous π) (hσ : Continuous σ)
    (X : Matrix (Fin d) (Fin e) ℂ) (g : G) :
    π g * matrixAvg μ (fun a => π a * X * σ a⁻¹) =
      matrixAvg μ (fun a => π a * X * σ a⁻¹) * σ g := by
  have hc : Continuous fun a => π a * X * σ a⁻¹ :=
    (hπ.matrix_mul continuous_const).matrix_mul (hσ.comp continuous_inv)
  rw [← matrixAvg_const_mul μ _ _ (integrable_entry μ hc),
    ← matrixAvg_mul_const μ _ _ (integrable_entry μ hc)]
  ext i j
  simp only [matrixAvg_apply]
  rw [← integral_mul_left_eq_self (fun a => (π a * X * σ a⁻¹ * σ g) i j) g]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [map_mul, _root_.mul_inv_rev, Matrix.mul_assoc]
  rw [← map_mul σ g⁻¹ g, inv_mul_cancel, map_one, Matrix.mul_one]

/-- The average of `π a X π a⁻¹` for an irreducible `π` is `(tr X / d) • 1`. -/
theorem MatrixIrrep.matrixAvg_conj (h : MatrixIrrep π) (X : Matrix (Fin d) (Fin d) ℂ) :
    matrixAvg μ (fun a => π a * X * π a⁻¹) = (X.trace / d) • 1 := by
  have hc : Continuous fun a => π a * X * π a⁻¹ :=
    (h.continuous.matrix_mul continuous_const).matrix_mul (h.continuous.comp continuous_inv)
  rw [h.eq_trace_smul_one (matrixAvg_intertwines μ h.continuous h.continuous X),
    trace_matrixAvg μ _ fun i => integrable_entry μ hc i i]
  congr 2
  have : ∀ a : G, (π a * X * π a⁻¹).trace = X.trace := fun a => by
    rw [trace_mul_comm, ← Matrix.mul_assoc, ← map_mul, inv_mul_cancel, map_one, Matrix.one_mul]
  simp [this]

/-- Two irreducible representations that no bijective matrix intertwines have orthogonal
matrix coefficients. -/
theorem MatrixIrrep.matrixAvg_eq_zero (hπ : MatrixIrrep π) (hσ : MatrixIrrep σ)
    (hne : ∀ M : Matrix (Fin d) (Fin e) ℂ, (∀ g, π g * M = M * σ g) →
      ¬Function.Bijective M.mulVec)
    (X : Matrix (Fin d) (Fin e) ℂ) : matrixAvg μ (fun a => π a * X * σ a⁻¹) = 0 :=
  (hπ.eq_zero_or_bijective hσ (matrixAvg_intertwines μ hπ.continuous hσ.continuous X)).resolve_right
    fun h => hne _ (matrixAvg_intertwines μ hπ.continuous hσ.continuous X) h.2

omit [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [BorelSpace G]
  [IsProbabilityMeasure μ] [μ.IsMulLeftInvariant] in
/-- The integral of the product of an entry of `π` and an entry of `σ ∘ inv` is an entry of an
average. -/
theorem integral_entry_mul_entry_inv (i j : Fin d) (k l : Fin e) :
    ∫ a, π a i j * σ a⁻¹ k l ∂μ =
      matrixAvg μ (fun a => π a * Matrix.single j k (1 : ℂ) * σ a⁻¹) i l := by
  simp only [matrixAvg_apply]
  refine integral_congr_ae (.of_forall fun a => ?_)
  simp only [Matrix.mul_apply, Matrix.single_apply, mul_ite, mul_one, mul_zero, ite_mul, zero_mul,
    ite_and, Finset.sum_ite_eq, Finset.mem_univ, if_true]

/-- Orthogonality of the characters of two irreducible representations that are not
equivalent. -/
theorem MatrixIrrep.integral_trace_mul_trace_inv_eq_zero (hπ : MatrixIrrep π)
    (hσ : MatrixIrrep σ)
    (hne : ∀ M : Matrix (Fin d) (Fin e) ℂ, (∀ g, π g * M = M * σ g) →
      ¬Function.Bijective M.mulVec) :
    ∫ a, (π a).trace * (σ a⁻¹).trace ∂μ = 0 := by
  have hi : ∀ (i : Fin d) (k : Fin e), Integrable (fun a => π a i i * σ a⁻¹ k k) μ := fun i k =>
    ((hπ.continuous.matrix_elem i i).mul
      ((hσ.continuous.comp continuous_inv).matrix_elem k k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  refine Finset.sum_eq_zero fun i _ => ?_
  rw [integral_finsetSum _ fun k _ => hi i k]
  refine Finset.sum_eq_zero fun k _ => ?_
  rw [integral_entry_mul_entry_inv μ i i k k, hπ.matrixAvg_eq_zero μ hσ hne]
  rfl

/-- The character of an irreducible representation has norm one:
`∫ χ a χ a⁻¹ = 1`. -/
theorem MatrixIrrep.integral_trace_mul_trace_inv (h : MatrixIrrep π) :
    ∫ a, (π a).trace * (π a⁻¹).trace ∂μ = 1 := by
  have hi : ∀ (i k : Fin d), Integrable (fun a => π a i i * π a⁻¹ k k) μ := fun i k =>
    ((h.continuous.matrix_elem i i).mul
      ((h.continuous.comp continuous_inv).matrix_elem k k)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  simp only [Matrix.trace, Matrix.diag, Finset.sum_mul_sum]
  rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun k _ => hi i k]
  have key : ∀ i k : Fin d, ∫ a, π a i i * π a⁻¹ k k ∂μ = if i = k then (d : ℂ)⁻¹ else 0 := by
    intro i k
    rw [integral_entry_mul_entry_inv μ i i k k, h.matrixAvg_conj μ]
    by_cases hik : i = k <;> simp [hik]
  have : (d : ℂ) ≠ 0 := Nat.cast_ne_zero.2 h.pos.ne'
  simp only [integral_finsetSum _ fun k _ => hi _ k, key, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  simp [this]

/-- The average of `π b⁻¹` weighted by the character is `d⁻¹ • 1`. -/
theorem MatrixIrrep.matrixAvg_trace_smul_inv (h : MatrixIrrep π) :
    matrixAvg μ (fun b => (π b).trace • π b⁻¹) = (d : ℂ)⁻¹ • 1 := by
  ext i l
  simp only [matrixAvg_apply, Matrix.smul_apply, smul_eq_mul, Matrix.trace, Matrix.diag,
    Finset.sum_mul]
  have hi : ∀ j : Fin d, Integrable (fun a => π a j j * π a⁻¹ i l) μ := fun j =>
    ((h.continuous.matrix_elem j j).mul
      ((h.continuous.comp continuous_inv).matrix_elem i l)).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum _ fun j _ => hi j]
  simp only [integral_entry_mul_entry_inv μ _ _ i l, h.matrixAvg_conj μ]
  by_cases hil : i = l
  · subst hil
    simp [Matrix.one_apply]
  · simp [Matrix.one_apply, hil, Ne.symm hil]

/-- The average of an irreducible representation over the commutators is `d⁻² • 1`. -/
theorem MatrixIrrep.integral_integral_commutator (h : MatrixIrrep π) (i j : Fin d) :
    ∫ b, ∫ a, π (a * b * a⁻¹ * b⁻¹) i j ∂μ ∂μ = ((d : ℂ) ^ 2)⁻¹ * (1 : Matrix _ _ ℂ) i j := by
  have hin : ∀ b, ∫ a, π (a * b * a⁻¹ * b⁻¹) i j ∂μ
      = (d : ℂ)⁻¹ * ((π b).trace • π b⁻¹) i j := by
    intro b
    have hc : Continuous fun a => π a * π b * π a⁻¹ :=
      (h.continuous.matrix_mul continuous_const).matrix_mul (h.continuous.comp continuous_inv)
    have := congrFun (congrFun ((matrixAvg_mul_const μ (π b⁻¹) _ (integrable_entry μ hc)).trans
      (congrArg (· * π b⁻¹) (h.matrixAvg_conj μ (π b)))) i) j
    simp only [matrixAvg_apply, Matrix.smul_mul, Matrix.one_mul, Matrix.smul_apply, smul_eq_mul,
      ← map_mul] at this
    rw [this]
    simp [div_eq_inv_mul, mul_assoc]
  simp only [hin]
  rw [integral_const_mul]
  have := congrFun (congrFun (h.matrixAvg_trace_smul_inv μ) i) j
  rw [matrixAvg_apply] at this
  rw [this, Matrix.smul_apply, smul_eq_mul, ← mul_assoc, sq, mul_inv]

end Compact

section Characters

variable [TopologicalSpace G] [CompactSpace G] {π : G →* Matrix (Fin d) (Fin d) ℂ}

omit [Group G] in
/-- A continuous matrix-valued function on a compact space has bounded entries. -/
theorem exists_bound_entries {m n : Type*} [Finite m] [Finite n] {F : G → Matrix m n ℂ}
    (hF : Continuous F) : ∃ C : ℝ, ∀ x i j, ‖F x i j‖ ≤ C := by
  cases nonempty_fintype m
  cases nonempty_fintype n
  choose C hC using fun i j =>
    (isCompact_range (hF.matrix_elem i j)).isBounded.exists_norm_le
  refine ⟨∑ i, ∑ j, |C i j|, fun x i j => ?_⟩
  refine ((hC i j _ ⟨x, rfl⟩).trans (le_abs_self _)).trans ?_
  exact (Finset.single_le_sum (f := fun k => |C i k|) (fun _ _ => abs_nonneg _)
    (Finset.mem_univ j)).trans (Finset.single_le_sum (f := fun k => ∑ l, |C k l|)
      (fun _ _ => Finset.sum_nonneg fun _ _ => abs_nonneg _) (Finset.mem_univ i))

/-- The eigenvalues of a continuous representation of a compact group have absolute value at
most one. -/
theorem norm_le_one_of_mulVec_eq_smul (hπ : Continuous π) {g : G} {v : Fin d → ℂ} (hv : v ≠ 0)
    {c : ℂ} (hc : π g *ᵥ v = c • v) : ‖c‖ ≤ 1 := by
  obtain ⟨C, hC⟩ := exists_bound_entries hπ
  by_contra! hlt
  obtain ⟨i, hi⟩ := Function.ne_iff.1 hv
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt ((∑ j, C * ‖v j‖) / ‖v i‖) hlt
  have hpow : ∀ k : ℕ, π (g ^ k) *ᵥ v = c ^ k • v := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, map_mul, ← mulVec_mulVec, hc, mulVec_smul, ih, smul_smul, pow_succ,
        mul_comm]
  have h1 : ‖c‖ ^ k * ‖v i‖ ≤ ∑ j, C * ‖v j‖ := by
    rw [← norm_pow, ← norm_mul]
    have := congrFun (hpow k) i
    simp only [Pi.smul_apply, smul_eq_mul] at this
    rw [← this]
    simp only [Matrix.mulVec, dotProduct]
    refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun j _ => ?_)
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right (hC _ _ _) (norm_nonneg _)
  rw [div_lt_iff₀ (norm_pos_iff.2 hi)] at hk
  exact absurd (hk.trans_le h1) (lt_irrefl _)

/-- The absolute value of a character of a compact group is at most the degree. -/
theorem norm_trace_le (hπ : Continuous π) (g : G) : ‖(π g).trace‖ ≤ d := by
  rw [Matrix.trace_eq_sum_roots_charpoly]
  refine (norm_multiset_sum_le _).trans ?_
  have hroot : ∀ x ∈ (π g).charpoly.roots.map norm, x ≤ (1 : ℝ) := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := Multiset.mem_map.1 hx
    have hev : c ∈ spectrum ℂ (π g) := by
      rw [Matrix.mem_spectrum_iff_isRoot_charpoly]
      exact (Polynomial.mem_roots'.1 hc).2
    rw [← Matrix.spectrum_toLin', ← Module.End.hasEigenvalue_iff_mem_spectrum] at hev
    obtain ⟨v, hv⟩ := hev.exists_hasEigenvector
    exact norm_le_one_of_mulVec_eq_smul hπ hv.2
      (by simpa [Matrix.toLin'_apply] using hv.apply_eq_smul)
  have hd : Multiset.card (π g).charpoly.roots ≤ d :=
    ((π g).charpoly.card_roots').trans (by rw [Matrix.charpoly_natDegree_eq_dim, Fintype.card_fin])
  calc ((π g).charpoly.roots.map norm).sum
      ≤ Multiset.card ((π g).charpoly.roots.map norm) • (1 : ℝ) :=
        Multiset.sum_le_card_nsmul _ _ hroot
    _ ≤ d := by
      rw [Multiset.card_map, nsmul_one]
      exact_mod_cast hd

end Characters

section Unitary

variable [TopologicalSpace G] [IsTopologicalGroup G] [CompactSpace G] [MeasurableSpace G]
  [BorelSpace G] (μ : Measure G) [IsProbabilityMeasure μ] [μ.IsMulRightInvariant]
  {π : G →* Matrix (Fin d) (Fin d) ℂ}

include μ in
/-- A continuous representation of a compact group preserves the positive definite matrix
`H = ∫ (π a)ᴴ π a`. -/
theorem exists_invariant_form (hπ : Continuous π) :
    ∃ H : Matrix (Fin d) (Fin d) ℂ, H.PosDef ∧ ∀ g, (π g)ᴴ * H * π g = H := by
  have hc : Continuous fun a => (π a)ᴴ * π a := hπ.matrix_conjTranspose.matrix_mul hπ
  refine ⟨matrixAvg μ fun a => (π a)ᴴ * π a, ?_, fun g => ?_⟩
  · refine Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun u hu => ?_
    · ext i j
      simp only [conjTranspose_apply, matrixAvg_apply, Complex.star_def, ← integral_conj]
      refine integral_congr_ae (.of_forall fun a => ?_)
      show starRingEnd ℂ (((π a)ᴴ * π a) j i) = ((π a)ᴴ * π a) i j
      rw [← Complex.star_def, ← conjTranspose_apply ((π a)ᴴ * π a), conjTranspose_mul,
        conjTranspose_conjTranspose]
    have hq : ∀ a, star u ⬝ᵥ (((π a)ᴴ * π a) *ᵥ u) =
        ((∑ i, ‖(π a *ᵥ u) i‖ ^ 2 : ℝ) : ℂ) := by
      intro a
      rw [← mulVec_mulVec, dotProduct_mulVec, vecMul_conjTranspose, star_star]
      simp only [dotProduct, Pi.star_apply, Complex.star_def, Complex.conj_mul']
      push_cast
      rfl
    have hint : ((∫ a, (∑ i, ‖(π a *ᵥ u) i‖ ^ 2 : ℝ) ∂μ : ℝ) : ℂ) =
        star u ⬝ᵥ matrixAvg μ (fun a => (π a)ᴴ * π a) *ᵥ u := by
      rw [← integral_complex_ofReal]
      simp only [← hq]
      simp only [dotProduct, mulVec, matrixAvg_apply, Finset.mul_sum]
      rw [integral_finsetSum _ fun i _ => integrable_finsetSum _ fun j _ =>
        ((integrable_entry μ hc i j).mul_const _).const_mul _]
      simp only [integral_finsetSum _ fun j _ =>
        ((integrable_entry μ hc _ j).mul_const (u j)).const_mul (star u _)]
      simp only [integral_const_mul, integral_mul_const]
    have hfc : Continuous fun a => ∑ i, ‖(π a *ᵥ u) i‖ ^ 2 :=
      continuous_finsetSum _ fun i _ =>
        (((continuous_apply i).comp (hπ.matrix_mulVec continuous_const)).norm).pow 2
    have hpos : ∀ a, 0 < ∑ i, ‖(π a *ᵥ u) i‖ ^ 2 := by
      intro a
      refine (Finset.sum_nonneg fun i _ => sq_nonneg _).lt_of_ne fun h => hu ?_
      have hzero : π a *ᵥ u = 0 := funext fun i => by
        simpa using (Finset.sum_eq_zero_iff_of_nonneg fun i _ => sq_nonneg _).1 h.symm i
          (Finset.mem_univ i)
      calc u = π a⁻¹ *ᵥ (π a *ᵥ u) := by
              rw [mulVec_mulVec, ← map_mul, inv_mul_cancel, map_one, one_mulVec]
        _ = 0 := by rw [hzero, mulVec_zero]
    rw [← hint, Complex.zero_lt_real]
    refine (integral_nonneg fun a => (hpos a).le).lt_of_ne fun h => ?_
    obtain ⟨a, ha⟩ := ((integral_eq_zero_iff_of_nonneg_ae (.of_forall fun a => (hpos a).le)
      (hfc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _))).1 h.symm).exists
    exact (hpos a).ne' ha
  · rw [← matrixAvg_const_mul μ _ _ (integrable_entry μ hc),
      ← matrixAvg_mul_const μ _ _ fun i j => integrable_entry μ
        (continuous_const.matrix_mul hc) i j]
    ext i j
    simp only [matrixAvg_apply]
    refine (integral_congr_ae (.of_forall fun a => ?_)).trans
      (integral_mul_right_eq_self (fun a => ((π a)ᴴ * π a) i j) g)
    simp only [map_mul, conjTranspose_mul, Matrix.mul_assoc]

include μ in
/-- The character at the inverse is the complex conjugate of the character. -/
theorem trace_inv_eq_star (hπ : Continuous π) (g : G) : (π g⁻¹).trace = star (π g).trace := by
  obtain ⟨H, hH, hinv⟩ := exists_invariant_form μ hπ
  have h1 : (π g)ᴴ = H * π g⁻¹ * H⁻¹ := by
    have := congrArg (· * (π g⁻¹ * H⁻¹)) (hinv g)
    simp only [Matrix.mul_assoc] at this
    rw [← Matrix.mul_assoc (π g), ← map_mul, mul_inv_cancel, map_one, Matrix.one_mul,
      Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).1 hH.isUnit), Matrix.mul_one] at this
    rw [this, Matrix.mul_assoc]
  rw [← trace_conjTranspose, h1, trace_mul_cycle,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).1 hH.isUnit), Matrix.one_mul]

end Unitary

end WittenVolume
