/-
Gap levels of norm-continuous families of bounded operators on a real Hilbert space, each
diagonal in a Hilbert basis.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.Analysis.InnerProductSpace.l2Space
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.Normed.Algebra.Spectrum

/-!
# Gap levels of norm-continuous families on a Hilbert space

The spectral flow of `SpectralFlow.IsSpectralFlow` is counted on pieces of the interval with a
gap level (`SpectralFlow.IsGapLevel`), where the condition on the family is worded with
eigenvalues only: no eigenvalue enters or leaves a part of the window whose ends are not
eigenvalues.  Here this condition is derived from continuity for the operator norm, the
hypothesis of the usual setting of the spectral flow: a path of bounded self-adjoint operators
on a real Hilbert space that is continuous for the operator norm.

The operators are taken diagonal in a Hilbert basis, `B t (b t i) = lam t i • b t i` with real
`lam t i`; such an operator is self-adjoint.  If finitely many of the eigenvalues `lam t i` lie
in the window `[-a, a]` and neither `a` nor `-a` lies in the spectrum of `B t`, for all `t` in
`[σ, τ]`, then `a` is a gap level of the family over `[σ, τ]`.  It does not suffice that `a` and
`-a` are not eigenvalues, since eigenvalues may accumulate there.

The proof compares the numbers of eigenvalues in `[x, y]` of two operators `T`, `T'` that are
close in norm through the form `q_T (v) = ⟪T v - x • v, T v - y • v⟫`: in the coefficients of `v`
in the eigenbasis it is `∑ (lam i - x) * (lam i - y) * ⟪b i, v⟫²`, so it is at most `-c ‖v‖²` on
the spectral subspace of `T` for `[x, y]` and at least `c ‖v‖²` on its orthogonal complement,
where `c > 0` comes from the gaps of the eigenvalues at `x` and `y`, whereas `q_T'` is
non-positive on the spectral subspace of `T'` and non-negative on its orthogonal complement.  As
`q_T'` and `q_T` differ by little, either spectral subspace meets the orthogonal complement of
the other only in zero, and the dimensions agree.

## Main results

* `SpectralFlow.inner_hilbertBasis_apply`: an operator that is diagonal in a Hilbert basis
  multiplies the coefficients of every vector by its eigenvalues.
* `SpectralFlow.eigenspace_eq_bot_iff_forall_ne`: its eigenvalues are the numbers `lam i`.
* `SpectralFlow.finiteDimensional_spectralSubspace_of_finite`: finitely many `lam i` in a set
  give a finite-dimensional spectral subspace.
* `SpectralFlow.eigenCount_Icc_eq_of_norm_sub_lt`: two such operators that are close in norm
  have the same number of eigenvalues in `[x, y]`.
* `SpectralFlow.isGapLevel_of_hilbertBasis`: gap levels of a norm-continuous family.
-/

namespace SpectralFlow

open Module Filter Topology
open scoped InnerProductSpace

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H] {ι : Type*}

section Coefficients

variable {T : H →L[ℝ] H} {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- If the bounded operator `T` multiplies the vectors `b i` of a Hilbert basis by the numbers
`lam i`, then it multiplies the coefficients of every vector by them. -/
theorem inner_hilbertBasis_apply (hb : ∀ i, T (b i) = lam i • b i) (i : ι) (x : H) :
    ⟪b i, T x⟫_ℝ = lam i * ⟪b i, x⟫_ℝ := by
  classical
  have h := ((b.hasSum_repr x).mapL T).mapL (innerSL ℝ (b i))
  have e : (fun j => innerSL ℝ (b i) (T (b.repr x j • b j))) =
      fun j => if j = i then lam i * ⟪b i, x⟫_ℝ else 0 := by
    funext j
    rw [map_smul, hb, innerSL_apply_apply, real_inner_smul_right, real_inner_smul_right,
      orthonormal_iff_ite.mp b.orthonormal i j, b.repr_apply_apply]
    by_cases hij : j = i
    · subst hij
      simp [mul_comm]
    · have hji : ¬ i = j := fun h => hij h.symm
      simp [hij, hji]
  rw [e, innerSL_apply_apply] at h
  exact h.unique (hasSum_ite_eq i _)

/-- A vector all of whose coefficients in a Hilbert basis vanish is zero. -/
theorem eq_zero_of_inner_hilbertBasis_eq_zero {v : H} (hv : ∀ i, ⟪b i, v⟫_ℝ = 0) : v = 0 := by
  have h := b.hasSum_repr v
  simp only [b.repr_apply_apply, hv, zero_smul] at h
  exact h.unique hasSum_zero

/-- An eigenvector of `T` for `μ` has no coefficient at the basis vectors with `lam i ≠ μ`. -/
theorem inner_hilbertBasis_eq_zero_of_mem_eigenspace (hb : ∀ i, T (b i) = lam i • b i) {μ : ℝ}
    {v : H} (hv : v ∈ eigenspace ((T : H →ₗ[ℝ] H).toPMap ⊤) μ) {i : ι} (hi : lam i ≠ μ) :
    ⟪b i, v⟫_ℝ = 0 := by
  rw [eigenspace_toPMap, End.mem_eigenspace_iff] at hv
  have h := inner_hilbertBasis_apply hb i v
  have hv' : T v = μ • v := hv
  rw [hv', real_inner_smul_right] at h
  have h0 : (lam i - μ) * ⟪b i, v⟫_ℝ = 0 := by linarith
  exact (mul_eq_zero.mp h0).resolve_left (sub_ne_zero.mpr hi)

/-- A vector of the spectral subspace of `T` for the set `s` has no coefficient at the basis
vectors with `lam i ∉ s`. -/
theorem inner_hilbertBasis_eq_zero_of_mem_spectralSubspace (hb : ∀ i, T (b i) = lam i • b i)
    {s : Set ℝ} {v : H} (hv : v ∈ spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) s) {i : ι}
    (hi : lam i ∉ s) : ⟪b i, v⟫_ℝ = 0 := by
  have hle : spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) s ≤ (ℝ ∙ b i)ᗮ := by
    refine iSup₂_le fun μ hμ w hw => ?_
    rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
    exact inner_hilbertBasis_eq_zero_of_mem_eigenspace hb hw fun h => hi (h ▸ hμ)
  exact Submodule.mem_orthogonal_singleton_iff_inner_right.mp (hle hv)

/-- The basis vectors with `lam i ∈ s` lie in the spectral subspace of `T` for `s`. -/
theorem hilbertBasis_mem_spectralSubspace (hb : ∀ i, T (b i) = lam i • b i) {s : Set ℝ} {i : ι}
    (hi : lam i ∈ s) : b i ∈ spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) s := by
  refine eigenspace_le_spectralSubspace _ hi ?_
  rw [eigenspace_toPMap, End.mem_eigenspace_iff]
  exact hb i

/-- A vector orthogonal to the spectral subspace of `T` for `s` has no coefficient at the basis
vectors with `lam i ∈ s`. -/
theorem inner_hilbertBasis_eq_zero_of_mem_orthogonal (hb : ∀ i, T (b i) = lam i • b i)
    {s : Set ℝ} {v : H} (hv : v ∈ (spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) s)ᗮ) {i : ι}
    (hi : lam i ∈ s) : ⟪b i, v⟫_ℝ = 0 :=
  Submodule.inner_right_of_mem_orthogonal (hilbertBasis_mem_spectralSubspace hb hi) hv

/-- The number `μ` is not an eigenvalue of `T` exactly when it is none of the `lam i`. -/
theorem eigenspace_eq_bot_iff_forall_ne (hb : ∀ i, T (b i) = lam i • b i) {μ : ℝ} :
    eigenspace ((T : H →ₗ[ℝ] H).toPMap ⊤) μ = ⊥ ↔ ∀ i, lam i ≠ μ := by
  constructor
  · intro h i hi
    have hmem : b i ∈ eigenspace ((T : H →ₗ[ℝ] H).toPMap ⊤) μ := by
      rw [eigenspace_toPMap, End.mem_eigenspace_iff, ← hi]
      exact hb i
    rw [h, Submodule.mem_bot] at hmem
    exact b.orthonormal.ne_zero i hmem
  · intro h
    rw [eq_bot_iff]
    intro v hv
    rw [Submodule.mem_bot]
    exact eq_zero_of_inner_hilbertBasis_eq_zero (b := b) fun i =>
      inner_hilbertBasis_eq_zero_of_mem_eigenspace hb hv (h i)

/-- If only finitely many of the `lam i` lie in `s`, the spectral subspace of `T` for `s` is
finite-dimensional. -/
theorem finiteDimensional_spectralSubspace_of_finite (hb : ∀ i, T (b i) = lam i • b i)
    {s : Set ℝ} (hs : {i | lam i ∈ s}.Finite) :
    FiniteDimensional ℝ (spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) s) := by
  have hle : spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) s ≤
      Submodule.span ℝ (b '' {i | lam i ∈ s}) := by
    intro v hv
    have h := b.hasSum_repr v
    have h0 : ∀ i ∉ hs.toFinset, b.repr v i • b i = 0 := by
      intro i hi
      rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq] at hi
      rw [b.repr_apply_apply, inner_hilbertBasis_eq_zero_of_mem_spectralSubspace hb hv hi,
        zero_smul]
    rw [h.unique (hasSum_sum_of_ne_finset_zero h0)]
    refine Submodule.sum_mem _ fun i hi => Submodule.smul_mem _ _ (Submodule.subset_span ?_)
    exact Set.mem_image_of_mem _ (hs.mem_toFinset.mp hi)
  have := FiniteDimensional.span_of_finite ℝ (hs.image b)
  exact Submodule.finiteDimensional_of_le hle

end Coefficients

section Quadratic

variable {T : H →L[ℝ] H} {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}

/-- Parseval: the squares of the coefficients of a vector in a Hilbert basis add up to the square
of its norm. -/
theorem hasSum_inner_hilbertBasis_sq (b : HilbertBasis ι ℝ H) (v : H) :
    HasSum (fun i => ⟪b i, v⟫_ℝ ^ 2) (‖v‖ ^ 2) := by
  have h := b.hasSum_inner_mul_inner v v
  have e : (fun i => ⟪v, b i⟫_ℝ * ⟪b i, v⟫_ℝ) = fun i => ⟪b i, v⟫_ℝ ^ 2 := by
    funext i
    rw [real_inner_comm (b i) v, sq]
  rwa [e, real_inner_self_eq_norm_sq] at h

/-- The form `v ↦ ⟪T v - x • v, T v - y • v⟫` in the coefficients of `v`: the coefficient at
`b i` enters with the weight `(lam i - x) * (lam i - y)`, which is negative exactly when
`lam i` lies strictly between `x` and `y`. -/
theorem hasSum_inner_apply_sub_smul (hb : ∀ i, T (b i) = lam i • b i) (x y : ℝ) (v : H) :
    HasSum (fun i => (lam i - x) * (lam i - y) * ⟪b i, v⟫_ℝ ^ 2)
      ⟪T v - x • v, T v - y • v⟫_ℝ := by
  have h := b.hasSum_inner_mul_inner (T v - x • v) (T v - y • v)
  have e : (fun i => ⟪T v - x • v, b i⟫_ℝ * ⟪b i, T v - y • v⟫_ℝ) =
      fun i => (lam i - x) * (lam i - y) * ⟪b i, v⟫_ℝ ^ 2 := by
    funext i
    rw [real_inner_comm (b i) (T v - x • v), inner_sub_right, inner_sub_right,
      real_inner_smul_right, real_inner_smul_right, inner_hilbertBasis_apply hb]
    ring
  rwa [e] at h

/-- On the spectral subspace of `T` for `[x, y]` the form `⟪T v - x • v, T v - y • v⟫` is at
most `-c ‖v‖²`, if `c` bounds `(lam i - x) * (y - lam i)` from below for the `lam i` in
`[x, y]`. -/
theorem inner_apply_sub_smul_le_of_mem_spectralSubspace (hb : ∀ i, T (b i) = lam i • b i)
    {x y c : ℝ} (hc : ∀ i, lam i ∈ Set.Icc x y → c ≤ (lam i - x) * (y - lam i)) {v : H}
    (hv : v ∈ spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y)) :
    ⟪T v - x • v, T v - y • v⟫_ℝ ≤ -(c * ‖v‖ ^ 2) := by
  refine hasSum_le (fun i => ?_) (hasSum_inner_apply_sub_smul hb x y v)
    ((hasSum_inner_hilbertBasis_sq b v).mul_left c).neg
  by_cases hi : lam i ∈ Set.Icc x y
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hc i hi)) (sq_nonneg ⟪b i, v⟫_ℝ)]
  · rw [inner_hilbertBasis_eq_zero_of_mem_spectralSubspace hb hv hi]
    simp

/-- On the orthogonal complement of the spectral subspace of `T` for `[x, y]` the form
`⟪T v - x • v, T v - y • v⟫` is at least `c ‖v‖²`, if `c` bounds `(lam i - x) * (lam i - y)`
from below for the `lam i` outside `[x, y]`. -/
theorem le_inner_apply_sub_smul_of_mem_orthogonal (hb : ∀ i, T (b i) = lam i • b i)
    {x y c : ℝ} (hc : ∀ i, lam i ∉ Set.Icc x y → c ≤ (lam i - x) * (lam i - y)) {v : H}
    (hv : v ∈ (spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y))ᗮ) :
    c * ‖v‖ ^ 2 ≤ ⟪T v - x • v, T v - y • v⟫_ℝ := by
  refine hasSum_le (fun i => ?_) ((hasSum_inner_hilbertBasis_sq b v).mul_left c)
    (hasSum_inner_apply_sub_smul hb x y v)
  by_cases hi : lam i ∈ Set.Icc x y
  · rw [inner_hilbertBasis_eq_zero_of_mem_orthogonal hb hv hi]
    simp
  · nlinarith [mul_nonneg (sub_nonneg.mpr (hc i hi)) (sq_nonneg ⟪b i, v⟫_ℝ)]

/-- The form `⟪T v - x • v, T v - y • v⟫` depends continuously on the operator, for the
operator norm. -/
theorem abs_inner_apply_sub_smul_sub_le (T T' : H →L[ℝ] H) (x y : ℝ) (v : H) :
    |⟪T' v - x • v, T' v - y • v⟫_ℝ - ⟪T v - x • v, T v - y • v⟫_ℝ| ≤
      ‖T' - T‖ * (‖T'‖ + ‖T‖ + |x| + |y|) * ‖v‖ ^ 2 := by
  have e : ⟪T' v - x • v, T' v - y • v⟫_ℝ - ⟪T v - x • v, T v - y • v⟫_ℝ =
      ⟪(T' - T) v, T' v - y • v⟫_ℝ + ⟪T v - x • v, (T' - T) v⟫_ℝ := by
    simp only [sub_apply, inner_sub_left, inner_sub_right]
    ring
  have hd : ‖(T' - T) v‖ ≤ ‖T' - T‖ * ‖v‖ := (T' - T).le_opNorm v
  have h1 : ‖T' v - y • v‖ ≤ (‖T'‖ + |y|) * ‖v‖ :=
    calc ‖T' v - y • v‖ ≤ ‖T' v‖ + ‖y • v‖ := norm_sub_le _ _
      _ ≤ ‖T'‖ * ‖v‖ + |y| * ‖v‖ :=
        add_le_add (T'.le_opNorm v) (by rw [norm_smul, Real.norm_eq_abs])
      _ = (‖T'‖ + |y|) * ‖v‖ := by ring
  have h2 : ‖T v - x • v‖ ≤ (‖T‖ + |x|) * ‖v‖ :=
    calc ‖T v - x • v‖ ≤ ‖T v‖ + ‖x • v‖ := norm_sub_le _ _
      _ ≤ ‖T‖ * ‖v‖ + |x| * ‖v‖ :=
        add_le_add (T.le_opNorm v) (by rw [norm_smul, Real.norm_eq_abs])
      _ = (‖T‖ + |x|) * ‖v‖ := by ring
  rw [e]
  calc |⟪(T' - T) v, T' v - y • v⟫_ℝ + ⟪T v - x • v, (T' - T) v⟫_ℝ|
      ≤ |⟪(T' - T) v, T' v - y • v⟫_ℝ| + |⟪T v - x • v, (T' - T) v⟫_ℝ| := abs_add_le _ _
    _ ≤ ‖(T' - T) v‖ * ‖T' v - y • v‖ + ‖T v - x • v‖ * ‖(T' - T) v‖ :=
      add_le_add (abs_real_inner_le_norm _ _) (abs_real_inner_le_norm _ _)
    _ ≤ ‖T' - T‖ * ‖v‖ * ((‖T'‖ + |y|) * ‖v‖) + (‖T‖ + |x|) * ‖v‖ * (‖T' - T‖ * ‖v‖) := by
      gcongr
    _ = ‖T' - T‖ * (‖T'‖ + ‖T‖ + |x| + |y|) * ‖v‖ ^ 2 := by ring

end Quadratic

/-- A subspace that meets the orthogonal complement of a finite-dimensional subspace `L` only in
zero is finite-dimensional, of dimension at most that of `L`: the orthogonal projection to `L`
is injective on it. -/
theorem finrank_le_of_forall_mem_orthogonal_eq_zero {K L : Submodule ℝ H} [FiniteDimensional ℝ L]
    (h : ∀ v ∈ K, v ∈ Lᗮ → v = 0) : FiniteDimensional ℝ K ∧ finrank ℝ K ≤ finrank ℝ L := by
  have hf : Function.Injective ((L.orthogonalProjectionOnto : H →ₗ[ℝ] L).comp K.subtype) := by
    rw [← LinearMap.ker_eq_bot, LinearMap.ker_eq_bot']
    intro v hv
    exact Subtype.ext (h v v.2 (Submodule.orthogonalProjectionOnto_eq_zero_iff.mp hv))
  exact ⟨Module.Finite.of_injective _ hf, LinearMap.finrank_le_finrank_of_injective hf⟩

section Count

variable {ι' : Type*} {T T' : H →L[ℝ] H} {b : HilbertBasis ι ℝ H} {lam : ι → ℝ}
  {b' : HilbertBasis ι' ℝ H} {lam' : ι' → ℝ}

/-- Two bounded operators, each diagonal in a Hilbert basis, that are close in the operator norm
have the same number of eigenvalues in `[x, y]`, counted with multiplicity, if the first has
finitely many there and `c > 0` measures the gaps of its eigenvalues `lam i` at `x` and `y`:
`c ≤ (lam i - x) * (y - lam i)` for those in `[x, y]` and `c ≤ (lam i - x) * (lam i - y)` for
the others. -/
theorem eigenCount_Icc_eq_of_norm_sub_lt (hb : ∀ i, T (b i) = lam i • b i)
    (hb' : ∀ i, T' (b' i) = lam' i • b' i) {x y c : ℝ} (hxy : x ≤ y)
    (hfin : {i | lam i ∈ Set.Icc x y}.Finite)
    (hin : ∀ i, lam i ∈ Set.Icc x y → c ≤ (lam i - x) * (y - lam i))
    (hout : ∀ i, lam i ∉ Set.Icc x y → c ≤ (lam i - x) * (lam i - y))
    (hT : ‖T' - T‖ * (‖T'‖ + ‖T‖ + |x| + |y|) < c) :
    eigenCount ((T' : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y) =
      eigenCount ((T : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y) := by
  have := finiteDimensional_spectralSubspace_of_finite hb hfin
  have hin' : ∀ i, lam' i ∈ Set.Icc x y → (0 : ℝ) ≤ (lam' i - x) * (y - lam' i) := fun i hi =>
    mul_nonneg (sub_nonneg.mpr hi.1) (sub_nonneg.mpr hi.2)
  have hout' : ∀ i, lam' i ∉ Set.Icc x y → (0 : ℝ) ≤ (lam' i - x) * (lam' i - y) := by
    intro i hi
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · exact mul_nonneg_of_nonpos_of_nonpos (by linarith) (by linarith)
    · exact mul_nonneg (by linarith) (by linarith)
  have hzero : ∀ v : H, (c - ‖T' - T‖ * (‖T'‖ + ‖T‖ + |x| + |y|)) * ‖v‖ ^ 2 ≤ 0 → v = 0 := by
    intro v hv
    have h0 : ‖v‖ ^ 2 ≤ 0 := by
      refine le_of_mul_le_mul_left ?_ (sub_pos.mpr hT)
      rwa [mul_zero]
    exact norm_eq_zero.mp (pow_eq_zero_iff two_ne_zero |>.mp (le_antisymm h0 (sq_nonneg _)))
  have h1 : ∀ v ∈ spectralSubspace ((T' : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y),
      v ∈ (spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y))ᗮ → v = 0 := by
    intro v hv' hv
    have hq := (abs_le.mp (abs_inner_apply_sub_smul_sub_le T T' x y v)).1
    have hlow := le_inner_apply_sub_smul_of_mem_orthogonal hb hout hv
    have hup := inner_apply_sub_smul_le_of_mem_spectralSubspace hb' hin' hv'
    exact hzero v (by linarith)
  obtain ⟨hfd, hle'⟩ := finrank_le_of_forall_mem_orthogonal_eq_zero h1
  have h2 : ∀ v ∈ spectralSubspace ((T : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y),
      v ∈ (spectralSubspace ((T' : H →ₗ[ℝ] H).toPMap ⊤) (Set.Icc x y))ᗮ → v = 0 := by
    intro v hv hv'
    have hq := (abs_le.mp (abs_inner_apply_sub_smul_sub_le T T' x y v)).2
    have hup := inner_apply_sub_smul_le_of_mem_spectralSubspace hb hin hv
    have hlow := le_inner_apply_sub_smul_of_mem_orthogonal hb' hout' hv'
    exact hzero v (by linarith)
  exact le_antisymm hle' (finrank_le_of_forall_mem_orthogonal_eq_zero h2).2

end Count

section Gap

variable {lam : ι → ℝ}

/-- If finitely many of the numbers `lam i` lie in the window `[-a, a]` and all of them keep a
distance `δ > 0` from `a` and from `-a`, then they keep a positive distance from every point of
the window that is none of them. -/
theorem exists_pos_le_abs_sub_of_finite {a δ : ℝ} (hfin : {i | lam i ∈ Set.Icc (-a) a}.Finite)
    (hδ : 0 < δ) (hgap : ∀ i, δ ≤ |lam i - a| ∧ δ ≤ |lam i + a|) {x : ℝ}
    (hx : x ∈ Set.Icc (-a) a) (hne : ∀ i, lam i ≠ x) : ∃ ε > 0, ∀ i, ε ≤ |lam i - x| := by
  obtain ⟨ε, hε, hεJ⟩ : ∃ ε > 0, ∀ i ∈ hfin.toFinset, ε ≤ |lam i - x| := by
    rcases hfin.toFinset.eq_empty_or_nonempty with h | h
    · exact ⟨1, one_pos, fun i hi => absurd (h ▸ hi) (Finset.notMem_empty i)⟩
    · obtain ⟨i₀, -, hi₀⟩ := Finset.exists_min_image _ (fun i => |lam i - x|) h
      exact ⟨|lam i₀ - x|, abs_pos.mpr (sub_ne_zero.mpr (hne i₀)), hi₀⟩
  refine ⟨min δ ε, lt_min hδ hε, fun i => ?_⟩
  by_cases hi : lam i ∈ Set.Icc (-a) a
  · exact (min_le_right _ _).trans (hεJ i (hfin.mem_toFinset.mpr hi))
  · refine (min_le_left _ _).trans ?_
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · have h1 := (hgap i).2
      rw [abs_of_neg (by linarith)] at h1
      rw [abs_of_neg (by linarith [hx.1])]
      linarith [hx.1]
    · have h1 := (hgap i).1
      rw [abs_of_pos (by linarith)] at h1
      rw [abs_of_pos (by linarith [hx.2])]
      linarith [hx.2]

/-- A real number outside the spectrum of a bounded operator that is diagonal in a Hilbert basis
keeps a positive distance from its eigenvalues `lam i`. -/
theorem exists_pos_le_abs_sub_of_notMem_spectrum {T : H →L[ℝ] H} {b : HilbertBasis ι ℝ H}
    (hb : ∀ i, T (b i) = lam i • b i) {z : ℝ} (hz : z ∉ spectrum ℝ T) :
    ∃ ε > 0, ∀ i, ε ≤ |lam i - z| := by
  obtain ⟨R, hR⟩ := (spectrum.notMem_iff.mp hz).exists_left_inv
  refine ⟨1 / (‖R‖ + 1), by positivity, fun i => ?_⟩
  have h1 : R ((z - lam i) • b i) = b i := by
    have h := congrArg (fun f : H →L[ℝ] H => f (b i)) hR
    simpa [hb, sub_smul, Algebra.algebraMap_eq_smul_one] using h
  have h2 : (1 : ℝ) ≤ |lam i - z| * ‖R‖ := by
    have h3 : ‖b i‖ ≤ ‖R‖ * ‖(z - lam i) • b i‖ := by
      conv_lhs => rw [← h1]
      exact R.le_opNorm _
    rw [norm_smul, b.orthonormal.norm_eq_one i, mul_one, Real.norm_eq_abs, abs_sub_comm] at h3
    linarith
  rw [div_le_iff₀ (by positivity)]
  nlinarith [abs_nonneg (lam i - z), norm_nonneg R]

end Gap

section Family

variable {B : ℝ → H →L[ℝ] H} {σ τ a : ℝ}

/-- A family of bounded operators on a real Hilbert space that is continuous for the operator
norm has the gap level `a > 0` over `[σ, τ]` if every operator of the family is diagonal in a
Hilbert basis, with finitely many of its eigenvalues `lam t i` in the window `[-a, a]`, and the
eigenvalues keep a positive distance from `a` and from `-a`. -/
theorem isGapLevel_of_hilbertBasis_of_gap (ha : 0 < a) (hB : ContinuousOn B (Set.Icc σ τ))
    (b : ℝ → HilbertBasis ι ℝ H) (lam : ℝ → ι → ℝ)
    (hb : ∀ t ∈ Set.Icc σ τ, ∀ i, B t (b t i) = lam t i • b t i)
    (hfin : ∀ t ∈ Set.Icc σ τ, {i | lam t i ∈ Set.Icc (-a) a}.Finite)
    (hgap : ∀ t ∈ Set.Icc σ τ, ∃ δ > 0, ∀ i, δ ≤ |lam t i - a| ∧ δ ≤ |lam t i + a|) :
    IsGapLevel (fun t => (B t : H →ₗ[ℝ] H).toPMap ⊤) σ τ a := by
  refine ⟨ha, fun t ht => ?_⟩
  obtain ⟨δ, hδ, hδa⟩ := hgap t ht
  have hne : ∀ i, lam t i ≠ a ∧ lam t i ≠ -a := by
    intro i
    constructor
    · intro h
      have := (hδa i).1
      rw [h, sub_self, abs_zero] at this
      linarith
    · intro h
      have := (hδa i).2
      rw [h, neg_add_cancel, abs_zero] at this
      linarith
  refine ⟨(eigenspace_eq_bot_iff_forall_ne (hb t ht)).mpr fun i => (hne i).1,
    (eigenspace_eq_bot_iff_forall_ne (hb t ht)).mpr fun i => (hne i).2,
    finiteDimensional_spectralSubspace_of_finite (hb t ht) (hfin t ht), ?_⟩
  intro x hx y hy hx0 hy0
  rcases lt_or_ge y x with hxy | hxy
  · have h0 : ∀ T : H →ₗ.[ℝ] H, eigenCount T (Set.Icc x y) = 0 := by
      intro T
      have hbot : spectralSubspace T (Set.Icc x y) = ⊥ :=
        eq_bot_iff.mpr (iSup₂_le fun μ hμ => absurd hμ (Set.Icc_eq_empty (not_le.mpr hxy) ▸
          Set.notMem_empty μ))
      rw [eigenCount, hbot, finrank_bot]
    exact Filter.Eventually.of_forall fun s => (h0 _).trans (h0 _).symm
  obtain ⟨εx, hεx, hx1⟩ := exists_pos_le_abs_sub_of_finite (hfin t ht) hδ hδa hx
    ((eigenspace_eq_bot_iff_forall_ne (hb t ht)).mp hx0)
  obtain ⟨εy, hεy, hy1⟩ := exists_pos_le_abs_sub_of_finite (hfin t ht) hδ hδa hy
    ((eigenspace_eq_bot_iff_forall_ne (hb t ht)).mp hy0)
  have hin : ∀ i, lam t i ∈ Set.Icc x y → εx * εy ≤ (lam t i - x) * (y - lam t i) := by
    intro i hi
    have h1 := hx1 i
    have h2 := hy1 i
    rw [abs_of_nonneg (sub_nonneg.mpr hi.1)] at h1
    rw [abs_of_nonpos (sub_nonpos.mpr hi.2), neg_sub] at h2
    exact mul_le_mul h1 h2 hεy.le (sub_nonneg.mpr hi.1)
  have hout : ∀ i, lam t i ∉ Set.Icc x y → εx * εy ≤ (lam t i - x) * (lam t i - y) := by
    intro i hi
    have h1 := hx1 i
    have h2 := hy1 i
    rw [Set.mem_Icc, not_and_or, not_le, not_le] at hi
    rcases hi with hi | hi
    · rw [abs_of_neg (by linarith)] at h1 h2
      nlinarith
    · rw [abs_of_pos (by linarith)] at h1 h2
      nlinarith
  have hfin' : {i | lam t i ∈ Set.Icc x y}.Finite :=
    (hfin t ht).subset fun i hi => ⟨hx.1.trans hi.1, hi.2.trans hy.2⟩
  have hN : 0 < 2 * ‖B t‖ + 1 + |x| + |y| := by positivity
  have hη : 0 < min 1 (εx * εy / (2 * ‖B t‖ + 1 + |x| + |y|)) :=
    lt_min one_pos (div_pos (mul_pos hεx hεy) hN)
  filter_upwards [(hB t ht).eventually (Metric.ball_mem_nhds (B t) hη), self_mem_nhdsWithin]
    with s hs hsmem
  rw [dist_eq_norm] at hs
  have hs1 : ‖B s - B t‖ < 1 := hs.trans_le (min_le_left _ _)
  have hs2 : ‖B s - B t‖ < εx * εy / (2 * ‖B t‖ + 1 + |x| + |y|) := hs.trans_le (min_le_right _ _)
  have hnorm : ‖B s‖ ≤ ‖B t‖ + 1 := by
    have := norm_sub_norm_le (B s) (B t)
    linarith
  refine eigenCount_Icc_eq_of_norm_sub_lt (hb t ht) (hb s hsmem) hxy hfin' hin hout ?_
  calc ‖B s - B t‖ * (‖B s‖ + ‖B t‖ + |x| + |y|)
      ≤ ‖B s - B t‖ * (2 * ‖B t‖ + 1 + |x| + |y|) :=
        mul_le_mul_of_nonneg_left (by linarith) (norm_nonneg _)
    _ < εx * εy / (2 * ‖B t‖ + 1 + |x| + |y|) * (2 * ‖B t‖ + 1 + |x| + |y|) :=
        mul_lt_mul_of_pos_right hs2 hN
    _ = εx * εy := div_mul_cancel₀ _ hN.ne'

/-- A family of bounded operators on a real Hilbert space that is continuous for the operator
norm has the gap level `a > 0` over `[σ, τ]` if every operator of the family is diagonal in a
Hilbert basis, with finitely many of its eigenvalues `lam t i` in the window `[-a, a]`, and
neither `a` nor `-a` lies in its spectrum. -/
theorem isGapLevel_of_hilbertBasis (ha : 0 < a) (hB : ContinuousOn B (Set.Icc σ τ))
    (b : ℝ → HilbertBasis ι ℝ H) (lam : ℝ → ι → ℝ)
    (hb : ∀ t ∈ Set.Icc σ τ, ∀ i, B t (b t i) = lam t i • b t i)
    (hfin : ∀ t ∈ Set.Icc σ τ, {i | lam t i ∈ Set.Icc (-a) a}.Finite)
    (hpos : ∀ t ∈ Set.Icc σ τ, a ∉ spectrum ℝ (B t))
    (hneg : ∀ t ∈ Set.Icc σ τ, -a ∉ spectrum ℝ (B t)) :
    IsGapLevel (fun t => (B t : H →ₗ[ℝ] H).toPMap ⊤) σ τ a := by
  refine isGapLevel_of_hilbertBasis_of_gap ha hB b lam hb hfin fun t ht => ?_
  obtain ⟨ε₁, hε₁, h1⟩ := exists_pos_le_abs_sub_of_notMem_spectrum (hb t ht) (hpos t ht)
  obtain ⟨ε₂, hε₂, h2⟩ := exists_pos_le_abs_sub_of_notMem_spectrum (hb t ht) (hneg t ht)
  refine ⟨min ε₁ ε₂, lt_min hε₁ hε₂, fun i => ⟨(min_le_left _ _).trans (h1 i), ?_⟩⟩
  have := h2 i
  rw [sub_neg_eq_add] at this
  exact (min_le_right _ _).trans this

end Family

end SpectralFlow
