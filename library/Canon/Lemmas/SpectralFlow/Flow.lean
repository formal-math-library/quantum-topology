/-
Lemmas on the spectral flow of a family of operators: independence of the partition,
concatenation, and families that are diagonal in a fixed basis.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SpectralFlow.Diagonal
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Topology.Algebra.Order.Field
import Mathlib.Topology.Connected.Basic
import Mathlib.Algebra.BigOperators.Finprod
import Mathlib.LinearAlgebra.DFinsupp
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas
import Mathlib.Order.CompactlyGenerated.Basic
import Mathlib.Algebra.DirectSum.Module
import Mathlib.LinearAlgebra.Eigenspace.Basic
import Mathlib.Tactic

/-!
# Lemmas on spectral flow

General properties of `SpectralFlow.IsSpectralFlow`: the count of a partition with gap levels
does not depend on the partition and the levels, so a family has a spectral flow as soon as it
has a partition with gap levels; concatenation of intervals, change of parameter; and the
computation for families of operators that are diagonal in a fixed basis with continuous
eigenvalue functions, where the spectral flow is the number of eigenvalue functions that are
non-negative at the end minus the number of those non-negative at the start.

## Main results

* `SpectralFlow.IsPartitionCount.unique`: two partitions with gap levels count the same.
* `SpectralFlow.isSpectralFlow_iff_isPartitionCount`: the count of a partition is the spectral
  flow.
* `SpectralFlow.IsSpectralFlow.append`: spectral flows over adjacent intervals add up.
* `SpectralFlow.IsSpectralFlow.eq_finsum_diagonal`: the value for a diagonal family.
* `SpectralFlow.isSpectralFlow_diagonal_iff`: the diagonal case on a finite basis.
* `SpectralFlow.isSpectralFlow_scalar_iff`: the case of one eigenvalue function on the real line.
* `SpectralFlow.isGapLevel_smul_of_iSup_eigenspace_eq_top`: gap levels of the multiples of a
  diagonalisable operator.
-/

namespace SpectralFlow

open Module Filter Topology

section Basic

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- Membership in the eigenspace of a partially defined operator in a vector space over `𝕜`,
with the real eigenvalue written as a scalar of `𝕜`. -/
theorem mem_eigenspace_iff_ofReal {T : V →ₗ.[𝕜] V} {μ : ℝ} {x : V} :
    x ∈ eigenspace T μ ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = (μ : 𝕜) • x := by
  unfold eigenspace
  simp only [Submodule.mem_map, LinearMap.mem_ker, LinearMap.sub_apply, LinearMap.smul_apply,
    Submodule.subtype_apply, sub_eq_zero]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨y.2, hy⟩
  · rintro ⟨hx, h⟩
    exact ⟨⟨x, hx⟩, h, rfl⟩

/-- Membership in the eigenspace of a partially defined operator.  The real eigenvalue acts on
the vectors through the real structure of the space. -/
theorem mem_eigenspace [Module ℝ V] [IsScalarTower ℝ 𝕜 V] {T : V →ₗ.[𝕜] V} {μ : ℝ} {x : V} :
    x ∈ eigenspace T μ ↔ ∃ hx : x ∈ T.domain, T ⟨x, hx⟩ = μ • x := by
  rw [mem_eigenspace_iff_ofReal, RCLike.ofReal_alg, smul_assoc, one_smul]

/-- For an operator defined on the whole space the eigenspaces are Mathlib's, for the real
eigenvalue as a scalar of `𝕜`. -/
theorem eigenspace_toPMap_ofReal (T : End 𝕜 V) (μ : ℝ) :
    eigenspace (T.toPMap ⊤) μ = T.eigenspace (μ : 𝕜) := by
  ext x
  rw [mem_eigenspace_iff_ofReal, End.mem_eigenspace_iff]
  constructor
  · rintro ⟨hx, h⟩
    exact h
  · intro h
    exact ⟨Submodule.mem_top, h⟩

/-- For an operator defined on the whole of a real vector space the eigenspaces are
Mathlib's. -/
theorem eigenspace_toPMap {V : Type*} [AddCommGroup V] [Module ℝ V] (T : End ℝ V) (μ : ℝ) :
    eigenspace (T.toPMap ⊤) μ = T.eigenspace μ :=
  eigenspace_toPMap_ofReal T μ

/-- The spectral subspace of an operator `T` defined everywhere is the span of Mathlib's
eigenspaces of `T` for the numbers of the set, as scalars of `𝕜`. -/
theorem spectralSubspace_toPMap_eq_iSup (T : End 𝕜 V) (s : Set ℝ) :
    spectralSubspace (T.toPMap ⊤) s = ⨆ μ ∈ s, End.eigenspace T ((μ : ℝ) : 𝕜) := by
  unfold spectralSubspace
  simp_rw [eigenspace_toPMap_ofReal]

/-- The number of eigenvalues in `s` of an operator `T` defined everywhere is the dimension
over `𝕜` of the span of Mathlib's eigenspaces of `T` for the numbers of `s`. -/
theorem eigenCount_toPMap_eq_finrank (T : End 𝕜 V) (s : Set ℝ) :
    eigenCount (T.toPMap ⊤) s = finrank 𝕜 ↥(⨆ μ ∈ s, End.eigenspace T ((μ : ℝ) : 𝕜)) := by
  unfold eigenCount
  rw [spectralSubspace_toPMap_eq_iSup]

/-- An eigenvector lies in the domain. -/
theorem eigenspace_le (T : V →ₗ.[𝕜] V) (μ : ℝ) : eigenspace T μ ≤ T.domain := by
  intro x hx
  exact (mem_eigenspace_iff_ofReal.mp hx).1

/-- The eigenspace for a number of the set `s` lies in the spectral subspace for `s`. -/
theorem eigenspace_le_spectralSubspace (T : V →ₗ.[𝕜] V) {s : Set ℝ} {μ : ℝ} (hμ : μ ∈ s) :
    eigenspace T μ ≤ spectralSubspace T s :=
  le_iSup₂_of_le μ hμ le_rfl

end Basic

section SpectralSubspace

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]

/-- A finite sum of eigenvectors `x μ` of a partially defined operator lies in its domain, and
the operator sends it to the sum of the `μ • x μ`. -/
theorem exists_apply_sum_eigenvector_eq (T : V →ₗ.[𝕜] V) (s : Finset ℝ) (x : ℝ → V)
    (hx : ∀ μ ∈ s, x μ ∈ eigenspace T μ) :
    ∃ h : ∑ μ ∈ s, x μ ∈ T.domain, T ⟨∑ μ ∈ s, x μ, h⟩ = ∑ μ ∈ s, (μ : 𝕜) • x μ := by
  classical
  induction s using Finset.induction_on with
  | empty =>
    refine ⟨by simp, ?_⟩
    have h0 : (⟨∑ μ ∈ (∅ : Finset ℝ), x μ, by simp⟩ : T.domain) = 0 := Subtype.ext (by simp)
    rw [h0, T.map_zero]
    simp
  | insert μ₀ s hμ₀ ih =>
    obtain ⟨h1, e1⟩ := ih fun μ hμ => hx μ (Finset.mem_insert_of_mem hμ)
    obtain ⟨h2, e2⟩ := mem_eigenspace_iff_ofReal.mp (hx μ₀ (Finset.mem_insert_self μ₀ s))
    have hsum : ∑ μ ∈ insert μ₀ s, x μ = x μ₀ + ∑ μ ∈ s, x μ := Finset.sum_insert hμ₀
    refine ⟨hsum ▸ T.domain.add_mem h2 h1, ?_⟩
    have h0 : (⟨∑ μ ∈ insert μ₀ s, x μ, hsum ▸ T.domain.add_mem h2 h1⟩ : T.domain) =
        ⟨x μ₀, h2⟩ + ⟨∑ μ ∈ s, x μ, h1⟩ := Subtype.ext hsum
    rw [h0, T.map_add, e1, e2, Finset.sum_insert hμ₀]

/-- Eigenvectors of a partially defined operator for different eigenvalues are linearly
independent: if a finite sum of eigenvectors `x μ` vanishes, so does every `x μ`. -/
theorem eigenvector_eq_zero_of_sum_eq_zero (T : V →ₗ.[𝕜] V) (s : Finset ℝ) (x : ℝ → V)
    (hx : ∀ μ ∈ s, x μ ∈ eigenspace T μ) (h : ∑ μ ∈ s, x μ = 0) : ∀ μ ∈ s, x μ = 0 := by
  classical
  induction s using Finset.induction_on generalizing x with
  | empty => simp
  | insert μ₀ s hμ₀ ih =>
    obtain ⟨h1, e1⟩ := exists_apply_sum_eigenvector_eq T (insert μ₀ s) x hx
    have h0 : (⟨∑ μ ∈ insert μ₀ s, x μ, h1⟩ : T.domain) = 0 := Subtype.ext h
    rw [h0, T.map_zero] at e1
    have key : ∑ μ ∈ s, ((μ - μ₀ : ℝ) : 𝕜) • x μ = 0 := by
      have e2 : ∑ μ ∈ insert μ₀ s, ((μ - μ₀ : ℝ) : 𝕜) • x μ = 0 := by
        simp only [RCLike.ofReal_sub, sub_smul, Finset.sum_sub_distrib, ← Finset.smul_sum, h,
          smul_zero, sub_zero]
        exact e1.symm
      rwa [Finset.sum_insert hμ₀, sub_self, RCLike.ofReal_zero, zero_smul, zero_add] at e2
    have hs : ∀ μ ∈ s, x μ = 0 := fun μ hμ => by
      have := ih (fun ν => ((ν - μ₀ : ℝ) : 𝕜) • x ν)
        (fun ν hν => (eigenspace T ν).smul_mem _ (hx ν (Finset.mem_insert_of_mem hν))) key μ hμ
      have hne : ((μ - μ₀ : ℝ) : 𝕜) ≠ 0 :=
        RCLike.ofReal_ne_zero.mpr (sub_ne_zero.mpr fun e => hμ₀ (e ▸ hμ))
      exact (smul_eq_zero.mp this).resolve_left hne
    intro μ hμ
    rcases Finset.mem_insert.mp hμ with rfl | hμ
    · rw [Finset.sum_insert hμ₀, Finset.sum_eq_zero hs, add_zero] at h
      exact h
    · exact hs μ hμ

/-- The eigenspaces of a partially defined operator are independent. -/
theorem iSupIndep_eigenspace (T : V →ₗ.[𝕜] V) : iSupIndep (eigenspace T) := by
  classical
  refine iSupIndep_of_dfinsupp_lsum_injective _ ?_
  refine (injective_iff_map_eq_zero _).mpr fun v hv => ?_
  rw [DFinsupp.lsum_apply_apply, DFinsupp.sumAddHom_apply] at hv
  ext μ
  by_cases hμ : μ ∈ v.support
  · exact eigenvector_eq_zero_of_sum_eq_zero T v.support (fun ν => (v ν : V))
      (fun ν _ => (v ν).2) hv μ hμ
  · simpa using DFinsupp.notMem_support_iff.mp hμ

/-- The spectral subspaces of a partially defined operator for disjoint sets of numbers meet
only in zero. -/
theorem disjoint_spectralSubspace (T : V →ₗ.[𝕜] V) {s s' : Set ℝ} (h : Disjoint s s') :
    Disjoint (spectralSubspace T s) (spectralSubspace T s') :=
  (iSupIndep_eigenspace T).disjoint_biSup_biSup h

/-- The spectral subspace for a union is the sum of the spectral subspaces. -/
theorem spectralSubspace_union (T : V →ₗ.[𝕜] V) (s s' : Set ℝ) :
    spectralSubspace T (s ∪ s') = spectralSubspace T s ⊔ spectralSubspace T s' :=
  iSup_union

/-- Spectral subspaces grow with the set of numbers. -/
theorem spectralSubspace_mono (T : V →ₗ.[𝕜] V) {s s' : Set ℝ} (h : s ⊆ s') :
    spectralSubspace T s ≤ spectralSubspace T s' :=
  biSup_mono h

/-- A number that is not an eigenvalue may be added to the set without changing the spectral
subspace. -/
theorem spectralSubspace_insert (T : V →ₗ.[𝕜] V) {μ : ℝ} (hμ : eigenspace T μ = ⊥) (s : Set ℝ) :
    spectralSubspace T (insert μ s) = spectralSubspace T s := by
  unfold spectralSubspace
  rw [iSup_insert, hμ, bot_sup_eq]

/-- Numbers that are not eigenvalues may be added to the set without changing the spectral
subspace. -/
theorem spectralSubspace_eq_of_subset (T : V →ₗ.[𝕜] V) {s s' : Set ℝ} (h : s ⊆ s')
    (h' : ∀ μ ∈ s', μ ∉ s → eigenspace T μ = ⊥) :
    spectralSubspace T s' = spectralSubspace T s := by
  refine le_antisymm (iSup₂_le fun μ hμ => ?_) (spectralSubspace_mono T h)
  by_cases hs : μ ∈ s
  · exact le_biSup (eigenspace T) hs
  · rw [h' μ hμ hs]
    exact bot_le

/-- The eigenspace is the spectral subspace of a single number. -/
theorem spectralSubspace_Icc_self (T : V →ₗ.[𝕜] V) (μ : ℝ) :
    spectralSubspace T (Set.Icc μ μ) = eigenspace T μ := by
  unfold spectralSubspace
  rw [Set.Icc_self, iSup_singleton]

/-- The numbers of eigenvalues in two disjoint sets add up, as long as the spectral subspaces
are finite-dimensional. -/
theorem eigenCount_union (T : V →ₗ.[𝕜] V) {s s' : Set ℝ} (h : Disjoint s s')
    [FiniteDimensional 𝕜 (spectralSubspace T s)] [FiniteDimensional 𝕜 (spectralSubspace T s')] :
    eigenCount T (s ∪ s') = eigenCount T s + eigenCount T s' := by
  unfold eigenCount
  rw [spectralSubspace_union]
  have h1 := Submodule.finrank_sup_add_finrank_inf_eq (spectralSubspace T s)
    (spectralSubspace T s')
  rw [(disjoint_spectralSubspace T h).eq_bot, finrank_bot, add_zero] at h1
  exact h1

end SpectralSubspace

section GapLevel

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D D' : ℝ → (V →ₗ.[𝕜] V)} {σ τ a : ℝ}

/-- Along an interval with the gap level `a`, the number of eigenvalues in a part `[x, y]` of
the window `[-a, a]` is constant, provided `x` and `y` are not eigenvalues anywhere on the
interval. -/
theorem IsGapLevel.eigenCount_eq_of_forall (h : IsGapLevel D σ τ a) {x y : ℝ}
    (hx : x ∈ Set.Icc (-a) a) (hy : y ∈ Set.Icc (-a) a)
    (hxe : ∀ t ∈ Set.Icc σ τ, eigenspace (D t) x = ⊥)
    (hye : ∀ t ∈ Set.Icc σ τ, eigenspace (D t) y = ⊥) {t t' : ℝ} (ht : t ∈ Set.Icc σ τ)
    (ht' : t' ∈ Set.Icc σ τ) :
    eigenCount (D t) (Set.Icc x y) = eigenCount (D t') (Set.Icc x y) := by
  have hcont : ContinuousOn (fun s => eigenCount (D s) (Set.Icc x y)) (Set.Icc σ τ) := by
    intro t₀ ht₀
    exact continuousWithinAt_const.congr_of_eventuallyEq
      ((h.2 t₀ ht₀).2.2.2 x hx y hy (hxe t₀ ht₀) (hye t₀ ht₀)) rfl
  exact isPreconnected_Icc.constant hcont ht ht'

/-- Along an interval with the gap level `a`, the number of eigenvalues in the window `[-a, a]`
is constant. -/
theorem IsGapLevel.eigenCount_window_eq (h : IsGapLevel D σ τ a) {t t' : ℝ}
    (ht : t ∈ Set.Icc σ τ) (ht' : t' ∈ Set.Icc σ τ) :
    eigenCount (D t) (Set.Icc (-a) a) = eigenCount (D t') (Set.Icc (-a) a) :=
  h.eigenCount_eq_of_forall ⟨le_rfl, by linarith [h.1]⟩ ⟨by linarith [h.1], le_rfl⟩
    (fun s hs => (h.2 s hs).2.1) (fun s hs => (h.2 s hs).1) ht ht'

/-- A gap level over an interval is a gap level over every subinterval. -/
theorem IsGapLevel.mono {σ' τ' : ℝ} (h : IsGapLevel D σ τ a) (hσ : σ ≤ σ') (hτ : τ' ≤ τ) :
    IsGapLevel D σ' τ' a := by
  have hsub : Set.Icc σ' τ' ⊆ Set.Icc σ τ := Set.Icc_subset_Icc hσ hτ
  refine ⟨h.1, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.2 t (hsub ht)
  exact ⟨e1, e2, e3, fun x hx y hy hxe hye =>
    (e4 x hx y hy hxe hye).filter_mono (nhdsWithin_mono t hsub)⟩

/-- A gap level stays a gap level for a family that agrees with the given one on the
interval. -/
theorem IsGapLevel.congr_family (h : ∀ t ∈ Set.Icc σ τ, D t = D' t) (ha : IsGapLevel D σ τ a) :
    IsGapLevel D' σ τ a := by
  refine ⟨ha.1, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := ha.2 t ht
  rw [← h t ht]
  refine ⟨e1, e2, e3, fun x hx y hy hxe hye => ?_⟩
  filter_upwards [e4 x hx y hy hxe hye, self_mem_nhdsWithin] with s hs hsI
  rw [← h s hsI]
  exact hs

/-- A constant family has every level that is a gap level of its operator. -/
theorem isGapLevel_constant {T : V →ₗ.[𝕜] V} (ha : 0 < a) (h1 : eigenspace T a = ⊥)
    (h2 : eigenspace T (-a) = ⊥)
    (h3 : FiniteDimensional 𝕜 (spectralSubspace T (Set.Icc (-a) a))) (σ τ : ℝ) :
    IsGapLevel (fun _ => T) σ τ a :=
  ⟨ha, fun _ _ => ⟨h1, h2, h3, fun _ _ _ _ _ _ => Eventually.of_forall fun _ => rfl⟩⟩

/-- Gap levels of a family and of its translate in the parameter. -/
theorem IsGapLevel.shift (c : ℝ) (h : IsGapLevel (fun t => D (t + c)) σ τ a) :
    IsGapLevel D (σ + c) (τ + c) a := by
  refine ⟨h.1, fun s hs => ?_⟩
  have hs' : s - c ∈ Set.Icc σ τ := ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hsc : s - c + c = s := sub_add_cancel s c
  obtain ⟨e1, e2, e3, e4⟩ := h.2 (s - c) hs'
  beta_reduce at e1 e2 e3 e4
  rw [hsc] at e1 e2 e3 e4
  refine ⟨e1, e2, e3, fun x hx y hy hxe hye => ?_⟩
  have htend : Tendsto (fun u : ℝ => u - c) (𝓝[Set.Icc (σ + c) (τ + c)] s)
      (𝓝[Set.Icc σ τ] (s - c)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      (((continuous_sub_right c).tendsto s).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨by linarith [hu.1], by linarith [hu.2]⟩
  have key := htend.eventually (e4 x hx y hy hxe hye)
  simpa only [sub_add_cancel] using key

/-- Gap levels of a family and of the family run backwards. -/
theorem IsGapLevel.neg (h : IsGapLevel D σ τ a) : IsGapLevel (fun t => D (-t)) (-τ) (-σ) a := by
  refine ⟨h.1, fun s hs => ?_⟩
  have hs' : -s ∈ Set.Icc σ τ := ⟨by linarith [hs.2], by linarith [hs.1]⟩
  obtain ⟨e1, e2, e3, e4⟩ := h.2 (-s) hs'
  refine ⟨e1, e2, e3, fun x hx y hy hxe hye => ?_⟩
  have htend : Tendsto (fun u : ℝ => -u) (𝓝[Set.Icc (-τ) (-σ)] s) (𝓝[Set.Icc σ τ] (-s)) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _
      ((continuous_neg.tendsto s).mono_left nhdsWithin_le_nhds) ?_
    filter_upwards [self_mem_nhdsWithin] with u hu
    exact ⟨by linarith [hu.2], by linarith [hu.1]⟩
  exact htend.eventually (e4 x hx y hy hxe hye)

/-- Two gap levels `a ≤ b` over the same interval count the same change of the number of
eigenvalues: the number of eigenvalues in `(a, b]` is constant along the interval. -/
theorem IsGapLevel.eigenCount_sub_eq_of_le {b : ℝ} (hστ : σ ≤ τ) (ha : IsGapLevel D σ τ a)
    (hb : IsGapLevel D σ τ b) (hab : a ≤ b) :
    (eigenCount (D τ) (Set.Icc 0 a) : ℤ) - eigenCount (D σ) (Set.Icc 0 a) =
      eigenCount (D τ) (Set.Icc 0 b) - eigenCount (D σ) (Set.Icc 0 b) := by
  have hσ : σ ∈ Set.Icc σ τ := ⟨le_rfl, hστ⟩
  have hτ : τ ∈ Set.Icc σ τ := ⟨hστ, le_rfl⟩
  -- finite-dimensionality of the pieces
  have hfin : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-b) b →
      FiniteDimensional 𝕜 (spectralSubspace (D t) s) := fun t ht s hs =>
    haveI := (hb.2 t ht).2.2.1
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D t) hs)
  have hIcc : Set.Icc 0 a ⊆ Set.Icc (-b) b := fun u hu =>
    ⟨(neg_nonpos.mpr hb.1.le).trans hu.1, hu.2.trans hab⟩
  have hIoc : Set.Ioc a b ⊆ Set.Icc (-b) b := fun u hu =>
    ⟨(neg_nonpos.mpr hb.1.le).trans (ha.1.le.trans hu.1.le), hu.2⟩
  -- the count in `[0, b]` is the count in `[0, a]` plus the count in `[a, b]`
  have hsplit : ∀ t ∈ Set.Icc σ τ, eigenCount (D t) (Set.Icc 0 b) =
      eigenCount (D t) (Set.Icc 0 a) + eigenCount (D t) (Set.Icc a b) := by
    intro t ht
    have := hfin t ht _ hIcc
    have := hfin t ht _ hIoc
    have hdisj : Disjoint (Set.Icc (0 : ℝ) a) (Set.Ioc a b) :=
      Set.disjoint_left.mpr fun u hu hu' => absurd hu.2 (not_le.mpr hu'.1)
    rw [← Set.Icc_union_Ioc_eq_Icc ha.1.le hab, eigenCount_union (D t) hdisj]
    congr 1
    unfold eigenCount
    rw [← Set.Ioc_insert_left hab, spectralSubspace_insert (D t) (ha.2 t ht).1]
  -- the count in `[a, b]` is constant
  have hconst : eigenCount (D τ) (Set.Icc a b) = eigenCount (D σ) (Set.Icc a b) :=
    hb.eigenCount_eq_of_forall ⟨(neg_nonpos.mpr hb.1.le).trans ha.1.le, hab⟩
      ⟨(neg_nonpos.mpr hb.1.le).trans hb.1.le, le_rfl⟩ (fun t ht => (ha.2 t ht).1)
      (fun t ht => (hb.2 t ht).1) hτ hσ
  rw [hsplit τ hτ, hsplit σ hσ, hconst]
  push_cast
  ring

/-- Any two gap levels over the same interval count the same change of the number of
eigenvalues. -/
theorem IsGapLevel.eigenCount_sub_eq {b : ℝ} (hστ : σ ≤ τ) (ha : IsGapLevel D σ τ a)
    (hb : IsGapLevel D σ τ b) :
    (eigenCount (D τ) (Set.Icc 0 a) : ℤ) - eigenCount (D σ) (Set.Icc 0 a) =
      eigenCount (D τ) (Set.Icc 0 b) - eigenCount (D σ) (Set.Icc 0 b) := by
  rcases le_total a b with hab | hab
  · exact ha.eigenCount_sub_eq_of_le hστ hb hab
  · exact (hb.eigenCount_sub_eq_of_le hστ ha hab).symm

end GapLevel

section PartitionCount

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D D' : ℝ → (V →ₗ.[𝕜] V)} {α β γ : ℝ} {n m : ℤ}

/-- Over a degenerate interval the empty partition counts zero. -/
theorem IsPartitionCount.refl (D : ℝ → (V →ₗ.[𝕜] V)) (α : ℝ) : IsPartitionCount D α α 0 :=
  ⟨0, fun _ => α, fun _ => 1, rfl, rfl, by simp, by simp⟩

/-- The partition points increase, so the interval is not reversed. -/
theorem IsPartitionCount.left_le (h : IsPartitionCount D α β n) : α ≤ β := by
  obtain ⟨k, t, a, h0, hk, hstep, -⟩ := h
  subst h0 hk
  have : ∀ j ≤ k, t 0 ≤ t j := by
    intro j
    induction j with
    | zero => intro _; exact le_rfl
    | succ j ih => intro hj; exact (ih (by omega)).trans (hstep j (by omega)).1
  exact this k le_rfl

/-- One piece: a gap level over the whole interval counts the difference of the numbers of
eigenvalues in `[0, a]` at the two ends. -/
theorem IsGapLevel.isPartitionCount {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a) :
    IsPartitionCount D α β
      ((eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ)) := by
  refine ⟨1, fun i => if i = 0 then α else β, fun _ => a, by simp, by simp, ?_, by simp⟩
  intro i hi
  have : i = 0 := by omega
  subst this
  simpa using ⟨hαβ, ha⟩

/-- Appending one more piece to a partition. -/
theorem IsPartitionCount.snoc {a : ℝ} (h : IsPartitionCount D α β n) (hβγ : β ≤ γ)
    (ha : IsGapLevel D β γ a) :
    IsPartitionCount D α γ
      (n + ((eigenCount (D γ) (Set.Icc 0 a) : ℤ) - (eigenCount (D β) (Set.Icc 0 a) : ℤ))) := by
  obtain ⟨k, t, b, h0, hk, hstep, rfl⟩ := h
  refine ⟨k + 1, fun i => if i ≤ k then t i else γ, fun i => if i < k then b i else a,
    by simpa using h0, by simp, ?_, ?_⟩
  · intro i hi
    rcases Nat.lt_succ_iff_lt_or_eq.mp hi with hlt | rfl
    · have h1 : i ≤ k := hlt.le
      have h2 : i + 1 ≤ k := hlt
      simpa [h1, h2, hlt] using hstep i hlt
    · simpa [hk] using ⟨hβγ, ha⟩
  · rw [Finset.sum_range_succ]
    congr 1
    · apply Finset.sum_congr rfl
      intro i hi
      have hlt : i < k := Finset.mem_range.mp hi
      have h1 : i ≤ k := hlt.le
      have h2 : i + 1 ≤ k := hlt
      simp [h1, h2, hlt]
    · simp [hk]

/-- Induction on the number of pieces of the partition, peeling off the last piece. -/
theorem IsPartitionCount.induction
    {motive : (β : ℝ) → (n : ℤ) → IsPartitionCount D α β n → Prop}
    (refl : motive α 0 (IsPartitionCount.refl D α))
    (step : ∀ (β γ : ℝ) (n : ℤ) (a : ℝ) (h : IsPartitionCount D α β n), motive β n h →
      ∀ (hle : β ≤ γ) (ha : IsGapLevel D β γ a), motive γ
        (n + ((eigenCount (D γ) (Set.Icc 0 a) : ℤ) - (eigenCount (D β) (Set.Icc 0 a) : ℤ)))
        (h.snoc hle ha))
    (h : IsPartitionCount D α β n) : motive β n h := by
  obtain ⟨k, t, a, h0, hk, hstep, rfl⟩ := h
  subst h0
  induction k generalizing β with
  | zero => subst hk; simpa using refl
  | succ k ih =>
    subst hk
    have hk' : ∀ i < k, t i ≤ t (i + 1) ∧ IsGapLevel D (t i) (t (i + 1)) (a i) :=
      fun i hi => hstep i (by omega)
    have key := step (t k) (t (k + 1)) _ (a k) ⟨k, t, a, rfl, rfl, hk', rfl⟩ (ih rfl hk')
      (hstep k (by omega)).1 (hstep k (by omega)).2
    simp only [Finset.sum_range_succ]
    exact key

/-- The counts of partitions of adjacent intervals add up. -/
theorem IsPartitionCount.append (h₁ : IsPartitionCount D α β n)
    (h₂ : IsPartitionCount D β γ m) : IsPartitionCount D α γ (n + m) := by
  induction h₂ using IsPartitionCount.induction with
  | refl => simpa using h₁
  | step β' γ' m' a _ ih hle ha =>
    rw [← add_assoc]
    exact ih.snoc hle ha

/-- Over a degenerate interval every partition counts zero. -/
theorem isPartitionCount_same_iff : IsPartitionCount D α α n ↔ n = 0 := by
  constructor
  · intro h
    suffices ∀ β n, IsPartitionCount D α β n → β = α → n = 0 from this α n h rfl
    intro β n h
    induction h using IsPartitionCount.induction with
    | refl => intro _; rfl
    | step β' γ' m' a h' ih hle ha =>
      intro hγ
      have h1 : α ≤ β' := h'.left_le
      have h2 : β' = α := le_antisymm (hγ ▸ hle) h1
      subst hγ
      rw [ih h2, h2]; simp
  · rintro rfl; exact IsPartitionCount.refl D α

/-- A family with a partition of a non-degenerate interval has a gap level at the initial
point. -/
theorem IsPartitionCount.exists_isGapLevel_left (h : IsPartitionCount D α β n) (hlt : α < β) :
    ∃ a, 0 < a ∧ eigenspace (D α) a = ⊥ ∧ eigenspace (D α) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D α) (Set.Icc (-a) a)) := by
  obtain ⟨k, t, a, h0, hk, hstep, -⟩ := h
  have hk0 : 0 < k := by
    rcases Nat.eq_zero_or_pos k with rfl | hpos
    · exact absurd (h0.symm.trans hk) hlt.ne
    · exact hpos
  obtain ⟨hle, ha, hall⟩ := hstep 0 hk0
  obtain ⟨e1, e2, e3, -⟩ := hall (t 0) ⟨le_rfl, hle⟩
  rw [h0] at e1 e2 e3
  exact ⟨a 0, ha, e1, e2, e3⟩

/-- A family with a partition of a non-degenerate interval has a gap level over an interval
`[σ, β]` that ends at the final point, with `σ < β`. -/
theorem IsPartitionCount.exists_isGapLevel_right (h : IsPartitionCount D α β n) (hlt : α < β) :
    ∃ a σ, α ≤ σ ∧ σ < β ∧ IsGapLevel D σ β a := by
  induction h using IsPartitionCount.induction with
  | refl => exact absurd hlt (lt_irrefl _)
  | step β' γ' n' a h' ih hle ha =>
    rcases hle.lt_or_eq with hlt' | rfl
    · exact ⟨a, β', h'.left_le, hlt', ha⟩
    · exact ih hlt

/-- Putting a piece in front of a partition. -/
theorem IsPartitionCount.prepend {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a)
    (h : IsPartitionCount D β γ n) :
    IsPartitionCount D α γ
      (((eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ)) + n) :=
  (IsGapLevel.isPartitionCount hαβ ha).append h

/-- The count of a partition of `[α, β]` only depends on the operators `D t` with `t` in
`[α, β]`. -/
theorem IsPartitionCount.congr_family (h : ∀ t ∈ Set.Icc α β, D t = D' t)
    (hD : IsPartitionCount D α β n) : IsPartitionCount D' α β n := by
  suffices key : ∀ β' n', IsPartitionCount D α β' n' → β' ≤ β → IsPartitionCount D' α β' n' from
    key β n hD le_rfl
  intro β' n' h'
  induction h' using IsPartitionCount.induction with
  | refl => intro _; exact IsPartitionCount.refl D' α
  | step β₁ γ₁ n₁ a h₁ ih hle ha =>
    intro hγ
    have hsub : Set.Icc β₁ γ₁ ⊆ Set.Icc α β := Set.Icc_subset_Icc h₁.left_le hγ
    have key := (ih (hle.trans hγ)).snoc hle (ha.congr_family fun t ht => h t (hsub ht))
    rw [← h γ₁ (hsub ⟨hle, le_rfl⟩), ← h β₁ (hsub ⟨le_rfl, hle⟩)] at key
    exact key

/-- Every partition of a constant family counts zero. -/
theorem IsPartitionCount.eq_zero_of_constant {T : V →ₗ.[𝕜] V}
    (h : IsPartitionCount (fun _ => T) α β n) : n = 0 := by
  induction h using IsPartitionCount.induction with
  | refl => rfl
  | step β₁ γ₁ n₁ a h₁ ih hle ha => rw [ih]; simp

/-- The count of a partition is unchanged by a translation of the parameter. -/
theorem IsPartitionCount.shift (c : ℝ) (h : IsPartitionCount (fun t => D (t + c)) α β n) :
    IsPartitionCount D (α + c) (β + c) n := by
  induction h using IsPartitionCount.induction with
  | refl => exact IsPartitionCount.refl D (α + c)
  | step β₁ γ₁ n₁ a h₁ ih hle ha =>
    exact ih.snoc (by linarith) ha.shift

/-- Running a family backwards changes the sign of the count of a partition. -/
theorem IsPartitionCount.neg (h : IsPartitionCount D α β n) :
    IsPartitionCount (fun t => D (-t)) (-β) (-α) (-n) := by
  induction h using IsPartitionCount.induction with
  | refl => simpa using IsPartitionCount.refl (fun t => D (-t)) (-α)
  | step β₁ γ₁ n₁ a h₁ ih hle ha =>
    have key := IsPartitionCount.prepend (neg_le_neg hle) ha.neg ih
    simp only [neg_neg] at key
    convert key using 1
    ring

/-- A partition can be cut at an intermediate point of the interval: the two parts have
partitions whose counts add up to it. -/
theorem IsPartitionCount.split (h : IsPartitionCount D α β n) {c : ℝ} (hαc : α ≤ c)
    (hcβ : c ≤ β) :
    ∃ n₁ n₂ : ℤ, IsPartitionCount D α c n₁ ∧ IsPartitionCount D c β n₂ ∧ n = n₁ + n₂ := by
  induction h using IsPartitionCount.induction generalizing c with
  | refl =>
    obtain rfl : c = α := le_antisymm hcβ hαc
    exact ⟨0, 0, IsPartitionCount.refl D _, IsPartitionCount.refl D _, by simp⟩
  | step β' γ' n' a h' ih hle ha =>
    rcases le_or_gt c β' with hc | hc
    · obtain ⟨n₁, n₂, h1, h2, rfl⟩ := ih hαc hc
      exact ⟨n₁, _, h1, h2.snoc hle ha, by ring⟩
    · exact ⟨_, _, h'.snoc hc.le (ha.mono le_rfl hcβ),
        IsGapLevel.isPartitionCount hcβ (ha.mono hc.le le_rfl), by ring⟩

/-- The count of a partition of an interval that has a single gap level `a` is the change of
the number of eigenvalues in `[0, a]`. -/
theorem IsPartitionCount.eq_of_isGapLevel {a : ℝ} (ha : IsGapLevel D α β a)
    (h : IsPartitionCount D α β n) :
    n = (eigenCount (D β) (Set.Icc 0 a) : ℤ) - eigenCount (D α) (Set.Icc 0 a) := by
  suffices key : ∀ β' n', IsPartitionCount D α β' n' → β' ≤ β →
      n' = (eigenCount (D β') (Set.Icc 0 a) : ℤ) - eigenCount (D α) (Set.Icc 0 a) from
    key β n h le_rfl
  intro β' n' h'
  induction h' using IsPartitionCount.induction with
  | refl => intro _; simp
  | step β₁ γ₁ n₁ b h₁ ih hle hb =>
    intro hγ
    rw [ih (hle.trans hγ), ← (ha.mono h₁.left_le hγ).eigenCount_sub_eq hle hb]
    ring

/-- **The count does not depend on the partition and the levels**: two partitions of the same
interval with gap levels count the same integer. -/
theorem IsPartitionCount.unique (hn : IsPartitionCount D α β n)
    (hm : IsPartitionCount D α β m) : n = m := by
  suffices key : ∀ β' n', IsPartitionCount D α β' n' → β' ≤ β →
      ∀ m', IsPartitionCount D α β' m' → n' = m' from key β n hn le_rfl m hm
  intro β' n' h'
  induction h' using IsPartitionCount.induction with
  | refl =>
    intro _ m' hm'
    exact (isPartitionCount_same_iff.mp hm').symm
  | step β₁ γ₁ n₁ a h₁ ih hle ha =>
    intro hγ m' hm'
    obtain ⟨m₁, m₂, hm₁, hm₂, rfl⟩ := hm'.split h₁.left_le hle
    rw [ih (hle.trans hγ) m₁ hm₁, hm₂.eq_of_isGapLevel ha]

end PartitionCount

section Structure

variable {𝕜 : Type*} [RCLike 𝕜] {V : Type*} [AddCommGroup V] [Module 𝕜 V]
  {D D' : ℝ → (V →ₗ.[𝕜] V)} {α β γ : ℝ} {n m : ℤ}

/-- **The count of a partition is the spectral flow**: the spectral flow is, by definition, the
integer counted by a partition with gap levels; all partitions count the same
(`SpectralFlow.IsPartitionCount.unique`). -/
theorem isSpectralFlow_iff_isPartitionCount :
    IsSpectralFlow D α β n ↔ IsPartitionCount D α β n :=
  Iff.rfl

/-- The count of a partition with gap levels is the spectral flow. -/
theorem IsPartitionCount.isSpectralFlow (h : IsPartitionCount D α β n) :
    IsSpectralFlow D α β n :=
  isSpectralFlow_iff_isPartitionCount.mpr h

/-- The spectral flow is counted by a partition with gap levels. -/
theorem IsSpectralFlow.isPartitionCount (h : IsSpectralFlow D α β n) :
    IsPartitionCount D α β n :=
  h

/-- **Uniqueness of the spectral flow**: a family has at most one spectral flow over an
interval. -/
theorem IsSpectralFlow.unique (hn : IsSpectralFlow D α β n) (hm : IsSpectralFlow D α β m) :
    n = m :=
  hn.isPartitionCount.unique hm.isPartitionCount

/-- Over a degenerate interval the spectral flow is zero. -/
theorem IsSpectralFlow.refl (D : ℝ → (V →ₗ.[𝕜] V)) (α : ℝ) : IsSpectralFlow D α α 0 :=
  (IsPartitionCount.refl D α).isSpectralFlow

/-- A family has a spectral flow only over an interval that is not reversed. -/
theorem IsSpectralFlow.left_le (h : IsSpectralFlow D α β n) : α ≤ β :=
  h.isPartitionCount.left_le

/-- One piece: a gap level over the whole interval gives the difference of the numbers of
eigenvalues in `[0, a]` at the two ends. -/
theorem IsGapLevel.isSpectralFlow {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a) :
    IsSpectralFlow D α β
      ((eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ)) :=
  (ha.isPartitionCount hαβ).isSpectralFlow

/-- Over an interval with a single gap level `a` the spectral flow is the change of the number
of eigenvalues in `[0, a]`. -/
theorem IsSpectralFlow.eq_of_isGapLevel {a : ℝ} (ha : IsGapLevel D α β a)
    (h : IsSpectralFlow D α β n) :
    n = (eigenCount (D β) (Set.Icc 0 a) : ℤ) - eigenCount (D α) (Set.Icc 0 a) :=
  h.isPartitionCount.eq_of_isGapLevel ha

/-- Appending one more piece to a spectral flow. -/
theorem IsSpectralFlow.snoc {a : ℝ} (h : IsSpectralFlow D α β n) (hβγ : β ≤ γ)
    (ha : IsGapLevel D β γ a) :
    IsSpectralFlow D α γ
      (n + ((eigenCount (D γ) (Set.Icc 0 a) : ℤ) - (eigenCount (D β) (Set.Icc 0 a) : ℤ))) :=
  (h.isPartitionCount.snoc hβγ ha).isSpectralFlow

/-- Spectral flows over adjacent intervals add up (concatenation of paths). -/
theorem IsSpectralFlow.append (h₁ : IsSpectralFlow D α β n) (h₂ : IsSpectralFlow D β γ m) :
    IsSpectralFlow D α γ (n + m) :=
  (h₁.isPartitionCount.append h₂.isPartitionCount).isSpectralFlow

/-- A spectral flow can be cut at an intermediate point of the interval: the two parts have
spectral flows that add up to it. -/
theorem IsSpectralFlow.split (h : IsSpectralFlow D α β n) {c : ℝ} (hαc : α ≤ c) (hcβ : c ≤ β) :
    ∃ n₁ n₂ : ℤ, IsSpectralFlow D α c n₁ ∧ IsSpectralFlow D c β n₂ ∧ n = n₁ + n₂ := by
  obtain ⟨n₁, n₂, h1, h2, e⟩ := h.isPartitionCount.split hαc hcβ
  exact ⟨n₁, n₂, h1.isSpectralFlow, h2.isSpectralFlow, e⟩

/-- Over a degenerate interval the only spectral flow is zero. -/
theorem isSpectralFlow_same_iff : IsSpectralFlow D α α n ↔ n = 0 := by
  rw [isSpectralFlow_iff_isPartitionCount, isPartitionCount_same_iff]

/-- A family with a spectral flow over a non-degenerate interval has a gap level at the initial
point; in particular some window `[-a, a]` around zero holds only finitely many eigenvalues
there, each of finite multiplicity. -/
theorem IsSpectralFlow.exists_isGapLevel_left (h : IsSpectralFlow D α β n) (hlt : α < β) :
    ∃ a, 0 < a ∧ eigenspace (D α) a = ⊥ ∧ eigenspace (D α) (-a) = ⊥ ∧
      FiniteDimensional 𝕜 (spectralSubspace (D α) (Set.Icc (-a) a)) :=
  h.isPartitionCount.exists_isGapLevel_left hlt

/-- A family with a spectral flow over a non-degenerate interval has a gap level over an
interval `[σ, β]` that ends at the final point, with `σ < β`. -/
theorem IsSpectralFlow.exists_isGapLevel_right (h : IsSpectralFlow D α β n) (hlt : α < β) :
    ∃ a σ, α ≤ σ ∧ σ < β ∧ IsGapLevel D σ β a :=
  h.isPartitionCount.exists_isGapLevel_right hlt

/-- Putting a piece in front of a spectral flow. -/
theorem IsSpectralFlow.prepend {a : ℝ} (hαβ : α ≤ β) (ha : IsGapLevel D α β a)
    (h : IsSpectralFlow D β γ n) :
    IsSpectralFlow D α γ
      (((eigenCount (D β) (Set.Icc 0 a) : ℤ) - (eigenCount (D α) (Set.Icc 0 a) : ℤ)) + n) :=
  (h.isPartitionCount.prepend hαβ ha).isSpectralFlow

/-- The spectral flow over `[α, β]` only depends on the operators `D t` with `t` in `[α, β]`. -/
theorem IsSpectralFlow.congr_family (h : ∀ t ∈ Set.Icc α β, D t = D' t)
    (hD : IsSpectralFlow D α β n) : IsSpectralFlow D' α β n :=
  (hD.isPartitionCount.congr_family h).isSpectralFlow

/-- The spectral flow of a constant family is zero. -/
theorem IsSpectralFlow.eq_zero_of_constant {T : V →ₗ.[𝕜] V}
    (h : IsSpectralFlow (fun _ => T) α β n) : n = 0 :=
  h.isPartitionCount.eq_zero_of_constant

/-- A constant family has spectral flow zero as soon as the operator has a gap level. -/
theorem isSpectralFlow_constant {T : V →ₗ.[𝕜] V} {a : ℝ} (hαβ : α ≤ β) (ha : 0 < a)
    (h1 : eigenspace T a = ⊥) (h2 : eigenspace T (-a) = ⊥)
    (h3 : FiniteDimensional 𝕜 (spectralSubspace T (Set.Icc (-a) a))) :
    IsSpectralFlow (fun _ => T) α β 0 := by
  simpa using IsGapLevel.isSpectralFlow hαβ (isGapLevel_constant ha h1 h2 h3 α β)

/-- Spectral flow is unchanged by a translation of the parameter. -/
theorem IsSpectralFlow.shift (c : ℝ) (h : IsSpectralFlow (fun t => D (t + c)) α β n) :
    IsSpectralFlow D (α + c) (β + c) n :=
  (h.isPartitionCount.shift c).isSpectralFlow

/-- Running a family backwards changes the sign of the spectral flow. -/
theorem IsSpectralFlow.neg (h : IsSpectralFlow D α β n) :
    IsSpectralFlow (fun t => D (-t)) (-β) (-α) (-n) :=
  h.isPartitionCount.neg.isSpectralFlow

end Structure

section Window

variable {𝕜 : Type*} [RCLike 𝕜] {V W : Type*} [AddCommGroup V] [Module 𝕜 V] [AddCommGroup W]
  [Module 𝕜 W]
  {D : ℝ → (V →ₗ.[𝕜] V)} {T : ℝ → (W →ₗ.[𝕜] W)} {σ τ a : ℝ}

/-- If the eigenspaces of `D` for the numbers in `s` are the images, under a linear map `c`, of
those of `T`, then so is the spectral subspace for `s`. -/
theorem spectralSubspace_eq_map_of_forall_eigenspace (c : W →ₗ[𝕜] V) {D : V →ₗ.[𝕜] V}
    {T : W →ₗ.[𝕜] W} {s : Set ℝ} (h : ∀ μ ∈ s, eigenspace D μ = (eigenspace T μ).map c) :
    spectralSubspace D s = (spectralSubspace T s).map c := by
  unfold spectralSubspace
  rw [Submodule.map_iSup]
  refine iSup_congr fun μ => ?_
  rw [Submodule.map_iSup]
  exact iSup_congr fun hμ => h μ hμ

/-- If the eigenspaces of `D` for the numbers in `s` are the images, under an injective linear
map, of those of `T`, then `D` and `T` have the same number of eigenvalues in `s`. -/
theorem eigenCount_eq_of_forall_eigenspace (c : W →ₗ[𝕜] V) (hc : Function.Injective c)
    {D : V →ₗ.[𝕜] V} {T : W →ₗ.[𝕜] W} {s : Set ℝ}
    (h : ∀ μ ∈ s, eigenspace D μ = (eigenspace T μ).map c) :
    eigenCount D s = eigenCount T s := by
  unfold eigenCount
  rw [spectralSubspace_eq_map_of_forall_eigenspace c h]
  exact (Submodule.equivMapOfInjective c hc _).finrank_eq.symm

/-- **Gap levels through a window.**  Suppose that over `[σ, τ]` the eigenvectors of `D t` for
the eigenvalues in `[-a, a]` are the images, under a fixed injective linear map, of the
eigenvectors of operators `T t` on another space.  Then a gap level `a` of the family `T` is a
gap level of `D`: only the eigenvalues in the window matter. -/
theorem IsGapLevel.of_eigenspace_eq_map (c : W →ₗ[𝕜] V) (hc : Function.Injective c)
    (h : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = (eigenspace (T t) μ).map c)
    (hT : IsGapLevel T σ τ a) : IsGapLevel D σ τ a := by
  have hbot : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (T t) μ = ⊥ → eigenspace (D t) μ = ⊥ := fun t ht μ hμ hTμ => by
    rw [h t ht μ hμ, hTμ, Submodule.map_bot]
  have hbot' : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = ⊥ → eigenspace (T t) μ = ⊥ := fun t ht μ hμ hDμ => by
    rw [h t ht μ hμ] at hDμ
    exact (Submodule.map_injective_of_injective hc).eq_iff.mp (hDμ.trans (Submodule.map_bot c).symm)
  have hcount : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      eigenCount (D t) s = eigenCount (T t) s := fun t ht s hs =>
    eigenCount_eq_of_forall_eigenspace c hc fun μ hμ => h t ht μ (hs hμ)
  have ha : 0 < a := hT.1
  have hmema : a ∈ Set.Icc (-a) a := ⟨by linarith, le_rfl⟩
  have hmemna : -a ∈ Set.Icc (-a) a := ⟨le_rfl, by linarith⟩
  refine ⟨ha, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := hT.2 t ht
  refine ⟨hbot t ht a hmema e1, hbot t ht (-a) hmemna e2, ?_, fun x hx y hy hxe hye => ?_⟩
  · rw [spectralSubspace_eq_map_of_forall_eigenspace c (h t ht)]
    exact LinearEquiv.finiteDimensional (Submodule.equivMapOfInjective c hc _)
  · filter_upwards [e4 x hx y hy (hbot' t ht x hx hxe) (hbot' t ht y hy hye),
      self_mem_nhdsWithin] with s hs hsI
    rw [hcount s hsI _ (Set.Icc_subset_Icc hx.1 hy.2), hcount t ht _ (Set.Icc_subset_Icc hx.1 hy.2),
      hs]

/-- **Spectral flow through a window.**  Suppose that over `[σ, τ]` the eigenvectors of `D t`
for the eigenvalues in `[-a, a]` are the images, under a fixed injective linear map, of the
eigenvectors of operators `T t` on another space, for which `a` is a gap level.  Then the
spectral flow of `D` over `[σ, τ]` is the change of the number of eigenvalues of `T` in
`[0, a]`. -/
theorem IsGapLevel.isSpectralFlow_of_eigenspace_eq_map (c : W →ₗ[𝕜] V)
    (hc : Function.Injective c) (hστ : σ ≤ τ)
    (h : ∀ t ∈ Set.Icc σ τ, ∀ μ ∈ Set.Icc (-a) a,
      eigenspace (D t) μ = (eigenspace (T t) μ).map c)
    (hT : IsGapLevel T σ τ a) :
    IsSpectralFlow D σ τ
      ((eigenCount (T τ) (Set.Icc 0 a) : ℤ) - (eigenCount (T σ) (Set.Icc 0 a) : ℤ)) := by
  have hsub : Set.Icc 0 a ⊆ Set.Icc (-a) a := Set.Icc_subset_Icc (by linarith [hT.1]) le_rfl
  have key := (hT.of_eigenspace_eq_map c hc h).isSpectralFlow hστ
  rwa [eigenCount_eq_of_forall_eigenspace c hc fun μ hμ => h τ ⟨hστ, le_rfl⟩ μ (hsub hμ),
    eigenCount_eq_of_forall_eigenspace c hc fun μ hμ => h σ ⟨le_rfl, hστ⟩ μ (hsub hμ)] at key

end Window

section Diagonal

variable {𝕜 : Type*} [RCLike 𝕜] {V ι : Type*} [AddCommGroup V] [Module 𝕜 V] [Module ℝ V]
  [IsScalarTower ℝ 𝕜 V]

omit [Module ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- The spectral subspace, for a set `s` of reals, of an operator defined everywhere: the span
of Mathlib's eigenspaces for the numbers of `s`, as scalars of `𝕜`. -/
theorem spectralSubspace_toPMap (T : End 𝕜 V) (s : Set ℝ) :
    spectralSubspace (T.toPMap ⊤) s = ⨆ ν ∈ (RCLike.ofReal '' s : Set 𝕜), T.eigenspace ν := by
  unfold spectralSubspace
  simp_rw [eigenspace_toPMap_ofReal]
  rw [iSup_image]

omit [Module ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- For an operator defined everywhere and diagonal in a basis, with real diagonal entries
written as scalars of `𝕜`, the number of eigenvalues in `s` is the number of diagonal entries in
`s`. -/
theorem eigenCount_diagonal_ofReal (b : Basis ι 𝕜 V) (T : End 𝕜 V) (d : ι → ℝ)
    (h : ∀ i, T (b i) = (d i : 𝕜) • b i) (s : Set ℝ) :
    eigenCount (T.toPMap ⊤) s = Set.ncard {i | d i ∈ s} := by
  unfold eigenCount
  rw [spectralSubspace_toPMap, finrank_iSup_eigenspace_of_diag b T (fun i => (d i : 𝕜)) h]
  congr 1
  ext i
  exact (RCLike.ofReal_injective (K := 𝕜)).mem_set_image

omit [Module ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- The eigenvalues among the reals of an operator that is diagonal in a basis with real
diagonal entries, written as scalars of `𝕜`, are the diagonal entries. -/
theorem eigenspace_toPMap_eq_bot_iff_of_diag_ofReal (b : Basis ι 𝕜 V) (T : End 𝕜 V)
    (d : ι → ℝ) (h : ∀ i, T (b i) = (d i : 𝕜) • b i) (μ : ℝ) :
    eigenspace (T.toPMap ⊤) μ = ⊥ ↔ ∀ i, d i ≠ μ := by
  rw [eigenspace_toPMap_ofReal, ← not_iff_not, ← Ne, ← End.hasEigenvalue_iff,
    hasEigenvalue_iff_of_diag b T (fun i => (d i : 𝕜)) h]
  simp

omit [Module ℝ V] [IsScalarTower ℝ 𝕜 V] in
/-- The spectral subspace, for a set `s` of reals, of an operator that is diagonal in a basis
with real diagonal entries, written as scalars of `𝕜`, is finite-dimensional exactly when
finitely many diagonal entries lie in `s`. -/
theorem finiteDimensional_spectralSubspace_iff_of_diag_ofReal (b : Basis ι 𝕜 V) (T : End 𝕜 V)
    (d : ι → ℝ) (h : ∀ i, T (b i) = (d i : 𝕜) • b i) (s : Set ℝ) :
    FiniteDimensional 𝕜 (spectralSubspace (T.toPMap ⊤) s) ↔ {i | d i ∈ s}.Finite := by
  rw [spectralSubspace_toPMap,
    finiteDimensional_iSup_eigenspace_iff_of_diag b T (fun i => (d i : 𝕜)) h]
  have : {i | (d i : 𝕜) ∈ (RCLike.ofReal '' s : Set 𝕜)} = {i | d i ∈ s} := by
    ext i
    exact (RCLike.ofReal_injective (K := 𝕜)).mem_set_image
  rw [this]

/-- A real multiple of a vector, through the real structure of the space, is its multiple by
the real number as a scalar of `𝕜`. -/
theorem ofReal_smul_eq (μ : ℝ) (x : V) : (μ : 𝕜) • x = μ • x := by
  rw [RCLike.ofReal_alg, smul_assoc, one_smul]

/-- For an operator defined everywhere and diagonal in a basis, the number of eigenvalues in `s`
is the number of diagonal entries in `s`. -/
theorem eigenCount_diagonal (b : Basis ι 𝕜 V) (T : End 𝕜 V) (d : ι → ℝ)
    (h : ∀ i, T (b i) = d i • b i) (s : Set ℝ) :
    eigenCount (T.toPMap ⊤) s = Set.ncard {i | d i ∈ s} :=
  eigenCount_diagonal_ofReal b T d (fun i => by rw [h i, ofReal_smul_eq]) s

/-- A continuous function on an interval that never takes the value `a` stays on one side of
`a`. -/
theorem lt_iff_lt_of_continuousOn_ne {f : ℝ → ℝ} {σ τ a : ℝ}
    (hf : ContinuousOn f (Set.Icc σ τ)) (hne : ∀ t ∈ Set.Icc σ τ, f t ≠ a) {t : ℝ}
    (ht : t ∈ Set.Icc σ τ) : f σ < a ↔ f t < a := by
  have hsub : Set.Icc σ t ⊆ Set.Icc σ τ := Set.Icc_subset_Icc le_rfl ht.2
  have hf' : ContinuousOn f (Set.Icc σ t) := hf.mono hsub
  constructor
  · intro h
    by_contra hnot
    have hmem : a ∈ Set.Icc (f σ) (f t) := ⟨h.le, not_lt.mp hnot⟩
    obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc ht.1 hf' hmem
    exact hne x (hsub hx) hxa
  · intro h
    by_contra hnot
    have hmem : a ∈ Set.Icc (f t) (f σ) := ⟨h.le, not_lt.mp hnot⟩
    obtain ⟨x, hx, hxa⟩ := intermediate_value_Icc' ht.1 hf' hmem
    exact hne x (hsub hx) hxa

/-- For a family of operators defined everywhere and diagonal in a fixed basis, with eigenvalue
functions `lam i` that are continuous on the interval, a gap level is a positive number that no
`lam i` attains up to sign on the interval and whose window `[-a, a]` holds finitely many of the
values `lam i t` for each `t`. -/
theorem isGapLevel_diagonal_iff (b : Basis ι 𝕜 V) (D : ℝ → End 𝕜 V) (lam : ι → ℝ → ℝ)
    (h : ∀ t i, D t (b i) = lam i t • b i) {σ τ : ℝ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc σ τ)) (a : ℝ) :
    IsGapLevel (fun t => (D t).toPMap ⊤) σ τ a ↔ 0 < a ∧ ∀ t ∈ Set.Icc σ τ,
      (∀ i, lam i t ≠ a) ∧ (∀ i, lam i t ≠ -a) ∧ {i | lam i t ∈ Set.Icc (-a) a}.Finite := by
  have h' : ∀ t i, D t (b i) = (lam i t : 𝕜) • b i := fun t i => by rw [h t i, ofReal_smul_eq]
  have hev : ∀ t μ : ℝ, eigenspace ((D t).toPMap ⊤) μ = ⊥ ↔ ∀ i, lam i t ≠ μ := fun t μ =>
    eigenspace_toPMap_eq_bot_iff_of_diag_ofReal b (D t) (fun i => lam i t) (h' t) μ
  have hS : ∀ t, FiniteDimensional 𝕜 (spectralSubspace ((D t).toPMap ⊤) (Set.Icc (-a) a)) ↔
      {i | lam i t ∈ Set.Icc (-a) a}.Finite := fun t =>
    finiteDimensional_spectralSubspace_iff_of_diag_ofReal b (D t) (fun i => lam i t) (h' t) _
  constructor
  · rintro ⟨ha, hall⟩
    refine ⟨ha, fun t ht => ?_⟩
    obtain ⟨e1, e2, e3, -⟩ := hall t ht
    exact ⟨(hev t a).mp e1, (hev t (-a)).mp e2, (hS t).mp e3⟩
  · rintro ⟨ha, hall⟩
    refine ⟨ha, fun t ht => ⟨(hev t a).mpr (hall t ht).1, (hev t (-a)).mpr (hall t ht).2.1,
      (hS t).mpr (hall t ht).2.2, ?_⟩⟩
    intro x hx y hy hxe hye
    -- the eigenvalue functions that meet the window are the same all along the interval
    have hwin : ∀ s ∈ Set.Icc σ τ, ∀ i, lam i s ∈ Set.Icc (-a) a → lam i t ∈ Set.Icc (-a) a := by
      intro s hs i hi
      have h1 := lt_iff_lt_of_continuousOn_ne (hc i) (fun u hu => (hall u hu).1 i) hs
      have h1' := lt_iff_lt_of_continuousOn_ne (hc i) (fun u hu => (hall u hu).1 i) ht
      have h2 := lt_iff_lt_of_continuousOn_ne (hc i) (fun u hu => (hall u hu).2.1 i) hs
      have h2' := lt_iff_lt_of_continuousOn_ne (hc i) (fun u hu => (hall u hu).2.1 i) ht
      have hs1 : lam i s < a := lt_of_le_of_ne hi.2 ((hall s hs).1 i)
      have hs2 : ¬ lam i s < -a := not_lt.mpr hi.1
      exact ⟨not_lt.mp fun hlt => hs2 (h2.mp (h2'.mpr hlt)), (h1'.mp (h1.mpr hs1)).le⟩
    have hfin := (hall t ht).2.2
    have hi : ∀ i ∈ {i | lam i t ∈ Set.Icc (-a) a}, ∀ᶠ s in 𝓝[Set.Icc σ τ] t,
        (lam i s ∈ Set.Icc x y ↔ lam i t ∈ Set.Icc x y) := by
      intro i _
      exact eventually_mem_Icc_iff_of_tendsto (hc i t ht) ((hev t x).mp hxe i)
        ((hev t y).mp hye i)
    filter_upwards [(Filter.eventually_all_finite hfin).mpr hi, self_mem_nhdsWithin]
      with s hs1 hsI
    have hset : {i | lam i s ∈ Set.Icc x y} = {i | lam i t ∈ Set.Icc x y} := by
      ext i
      by_cases his : lam i t ∈ Set.Icc (-a) a
      · exact hs1 i his
      · exact iff_of_false
          (fun h' => his (hwin s hsI i ⟨hx.1.trans h'.1, h'.2.trans hy.2⟩))
          (fun h' => his ⟨hx.1.trans h'.1, h'.2.trans hy.2⟩)
    rw [eigenCount_diagonal b (D s) (fun i => lam i s) (h s),
      eigenCount_diagonal b (D t) (fun i => lam i t) (h t)]
    exact congrArg Set.ncard hset

/-- One piece of a partition, for a family that is diagonal in a fixed basis with continuous
eigenvalue functions `lam i`: the change of the number of eigenvalues in `[0, a]` is the number
of `lam i` that become non-negative minus the number that become negative. -/
theorem diagonal_piece (lam : ι → ℝ → ℝ) {σ τ a : ℝ} (hστ : σ ≤ τ)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc σ τ)) (ha : 0 < a)
    (hgap : ∀ t ∈ Set.Icc σ τ, (∀ i, lam i t ≠ a) ∧ (∀ i, lam i t ≠ -a))
    (hfin : {i | lam i σ ∈ Set.Icc (-a) a}.Finite) :
    ((Set.ncard {i | lam i τ ∈ Set.Icc 0 a} : ℤ) - (Set.ncard {i | lam i σ ∈ Set.Icc 0 a} : ℤ)
        = ∑ᶠ i, ((if 0 ≤ lam i τ then 1 else 0) - (if 0 ≤ lam i σ then 1 else 0) : ℤ)) ∧
      (Function.support fun i =>
        ((if 0 ≤ lam i τ then 1 else 0) - (if 0 ≤ lam i σ then 1 else 0) : ℤ)).Finite := by
  classical
  have hσ : σ ∈ Set.Icc σ τ := ⟨le_rfl, hστ⟩
  have hτ : τ ∈ Set.Icc σ τ := ⟨hστ, le_rfl⟩
  have h1 : ∀ i, lam i σ < a ↔ lam i τ < a := fun i =>
    lt_iff_lt_of_continuousOn_ne (hc i) (fun t ht => (hgap t ht).1 i) hτ
  have h2 : ∀ i, lam i σ < -a ↔ lam i τ < -a := fun i =>
    lt_iff_lt_of_continuousOn_ne (hc i) (fun t ht => (hgap t ht).2 i) hτ
  have hmem : ∀ t ∈ Set.Icc σ τ, ∀ i, lam i t ∈ Set.Icc (-a) a ↔ ¬ lam i t < -a ∧ lam i t < a := by
    intro t ht i
    rw [Set.mem_Icc, not_lt]
    exact and_congr Iff.rfl ⟨fun h => lt_of_le_of_ne h ((hgap t ht).1 i), le_of_lt⟩
  have hF : ∀ i, i ∈ hfin.toFinset ↔ ¬ lam i σ < -a ∧ lam i σ < a := by
    intro i
    rw [Set.Finite.mem_toFinset, Set.mem_ofPred_eq, hmem σ hσ i]
  have hFτ : ∀ i, i ∈ hfin.toFinset ↔ ¬ lam i τ < -a ∧ lam i τ < a := by
    intro i
    rw [hF, h1, h2]
  have hcount : ∀ t ∈ Set.Icc σ τ, (∀ i, i ∈ hfin.toFinset ↔ ¬ lam i t < -a ∧ lam i t < a) →
      (Set.ncard {i | lam i t ∈ Set.Icc 0 a} : ℤ)
        = ∑ i ∈ hfin.toFinset, (if 0 ≤ lam i t then 1 else 0 : ℤ) := by
    intro t ht hFt
    have hset : {i | lam i t ∈ Set.Icc 0 a} = ↑(hfin.toFinset.filter fun i => 0 ≤ lam i t) := by
      ext i
      rw [Finset.mem_coe, Finset.mem_filter, hFt i]
      change lam i t ∈ Set.Icc 0 a ↔ _
      rw [Set.mem_Icc]
      constructor
      · rintro ⟨h0, ha'⟩
        refine ⟨⟨?_, lt_of_le_of_ne ha' ((hgap t ht).1 i)⟩, h0⟩
        intro hlt
        linarith
      · rintro ⟨⟨-, hlt⟩, h0⟩
        exact ⟨h0, hlt.le⟩
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  have hsupp : (Function.support fun i =>
      ((if 0 ≤ lam i τ then 1 else 0) - (if 0 ≤ lam i σ then 1 else 0) : ℤ)) ⊆ ↑hfin.toFinset := by
    intro i hi
    by_contra hnot
    apply hi
    have hnσ := (not_congr (hF i)).mp hnot
    have hnτ := (not_congr (hFτ i)).mp hnot
    by_cases hlt : lam i σ < -a
    · have hltτ := (h2 i).mp hlt
      have e1 : ¬ (0 ≤ lam i σ) := by intro h0; linarith
      have e2 : ¬ (0 ≤ lam i τ) := by intro h0; linarith
      simp [e1, e2]
    · have hge : ¬ lam i σ < a := fun h => hnσ ⟨hlt, h⟩
      have hgeτ : ¬ lam i τ < a := fun h => hge ((h1 i).mpr h)
      have e1 : 0 ≤ lam i σ := by linarith [not_lt.mp hge]
      have e2 : 0 ≤ lam i τ := by linarith [not_lt.mp hgeτ]
      simp [e1, e2]
  refine ⟨?_, (Finset.finite_toSet _).subset hsupp⟩
  rw [hcount τ hτ hFτ, hcount σ hσ hF, ← Finset.sum_sub_distrib]
  exact (finsum_eq_sum_of_support_subset _ hsupp).symm

/-- For a family that is diagonal in a fixed basis with continuous eigenvalue functions
`lam i`, the count of a partition equals the number of `lam i` that are negative at `α` and
non-negative at `β`, minus the number that are non-negative at `α` and negative at `β`. -/
theorem IsPartitionCount.eq_finsum_diagonal (b : Basis ι 𝕜 V) {D : ℝ → End 𝕜 V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} {n : ℤ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β))
    (h : IsPartitionCount (fun t => (D t).toPMap ⊤) α β n) :
    n = ∑ᶠ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ) := by
  suffices key : ∀ β' n', IsPartitionCount (fun t => (D t).toPMap ⊤) α β' n' → β' ≤ β →
      (n' = ∑ᶠ i, ((if 0 ≤ lam i β' then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ)) ∧
      (Function.support fun i =>
        ((if 0 ≤ lam i β' then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ)).Finite from
    (key β n h le_rfl).1
  intro β' n' h'
  induction h' using IsPartitionCount.induction with
  | refl => intro _; simp
  | step β₁ γ₁ n₁ a h₁ ih hle ha =>
    intro hγ
    obtain ⟨ih1, ih2⟩ := ih (hle.trans hγ)
    have hsub : Set.Icc β₁ γ₁ ⊆ Set.Icc α β := Set.Icc_subset_Icc h₁.left_le hγ
    rw [isGapLevel_diagonal_iff b D lam hD (fun i => (hc i).mono hsub)] at ha
    obtain ⟨ha0, hgap⟩ := ha
    obtain ⟨p1, p2⟩ := diagonal_piece lam hle (fun i => (hc i).mono hsub) ha0
      (fun t ht => ⟨(hgap t ht).1, (hgap t ht).2.1⟩) (hgap β₁ ⟨le_rfl, hle⟩).2.2
    rw [eigenCount_diagonal b (D γ₁) (fun i => lam i γ₁) (hD γ₁),
      eigenCount_diagonal b (D β₁) (fun i => lam i β₁) (hD β₁), p1, ih1,
      ← finsum_add_distrib ih2 p2]
    constructor
    · apply finsum_congr
      intro i
      ring
    · refine (ih2.union p2).subset ?_
      intro i hi
      by_contra hnot
      rw [Set.mem_union, not_or, Function.notMem_support, Function.notMem_support] at hnot
      apply hi
      have := hnot.1
      have := hnot.2
      simp only at *
      linarith

/-- For a family that is diagonal in a fixed basis with continuous eigenvalue functions
`lam i`, the spectral flow equals the number of `lam i` that are negative at `α` and
non-negative at `β`, minus the number that are non-negative at `α` and negative at `β`. -/
theorem IsSpectralFlow.eq_finsum_diagonal (b : Basis ι 𝕜 V) {D : ℝ → End 𝕜 V} (lam : ι → ℝ → ℝ)
    (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} {n : ℤ}
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β))
    (h : IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n) :
    n = ∑ᶠ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ) :=
  h.isPartitionCount.eq_finsum_diagonal b lam hD hc

/-- A family that is diagonal in a finite basis with continuous eigenvalue functions has a
spectral flow, given by a single piece: the number of eigenvalue functions that are non-negative
at `β` minus the number that are non-negative at `α`. -/
theorem isSpectralFlow_diagonal [Fintype ι] (b : Basis ι 𝕜 V) {D : ℝ → End 𝕜 V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β
      (∑ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ)) := by
  classical
  choose C hC using fun i => isCompact_Icc.exists_bound_of_continuousOn (hc i)
  have hbound : ∀ i, ∀ t ∈ Set.Icc α β, |lam i t| < ∑ j, |C j| + 1 := by
    intro i t ht
    have h1 : |lam i t| ≤ C i := by simpa using hC i t ht
    have h2 : |C i| ≤ ∑ j, |C j| :=
      Finset.single_le_sum (f := fun j => |C j|) (fun j _ => abs_nonneg (C j)) (Finset.mem_univ i)
    have h3 := le_abs_self (C i)
    linarith
  have ha : 0 < ∑ j, |C j| + 1 := by
    have : 0 ≤ ∑ j, |C j| := Finset.sum_nonneg fun j _ => abs_nonneg (C j)
    linarith
  have hgap : IsGapLevel (fun t => (D t).toPMap ⊤) α β (∑ j, |C j| + 1) := by
    rw [isGapLevel_diagonal_iff b D lam hD hc]
    refine ⟨ha, fun t ht => ⟨fun i h => ?_, fun i h => ?_, Set.toFinite _⟩⟩
    · have := hbound i t ht
      rw [h, abs_of_pos ha] at this
      exact lt_irrefl _ this
    · have := hbound i t ht
      rw [h, abs_neg, abs_of_pos ha] at this
      exact lt_irrefl _ this
  have hcount : ∀ s ∈ Set.Icc α β,
      (eigenCount ((D s).toPMap ⊤) (Set.Icc 0 (∑ j, |C j| + 1)) : ℤ)
      = ∑ i, (if 0 ≤ lam i s then 1 else 0 : ℤ) := by
    intro s hs
    rw [eigenCount_diagonal b (D s) (fun i => lam i s) (hD s)]
    have hset : {i | lam i s ∈ Set.Icc 0 (∑ j, |C j| + 1)}
        = ↑(Finset.univ.filter fun i => 0 ≤ lam i s) := by
      ext i
      simp only [Set.mem_ofPred_eq, Set.mem_Icc, Finset.coe_filter, Finset.mem_univ, true_and,
        and_iff_left_iff_imp]
      intro _
      exact (abs_le.mp (hbound i s hs).le).2
    rw [hset, Set.ncard_coe_finset, Finset.card_filter]
    push_cast
    rfl
  have := IsGapLevel.isSpectralFlow hαβ hgap
  rw [hcount β ⟨hαβ, le_rfl⟩, hcount α ⟨le_rfl, hαβ⟩, ← Finset.sum_sub_distrib] at this
  exact this

/-- The spectral flow of a family that is diagonal in a finite basis with continuous eigenvalue
functions is the net number of eigenvalue functions that pass from negative to non-negative
values. -/
theorem isSpectralFlow_diagonal_iff [Fintype ι] (b : Basis ι 𝕜 V) {D : ℝ → End 𝕜 V}
    (lam : ι → ℝ → ℝ) (hD : ∀ t i, D t (b i) = lam i t • b i) {α β : ℝ} (hαβ : α ≤ β)
    (hc : ∀ i, ContinuousOn (lam i) (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => (D t).toPMap ⊤) α β n ↔
      n = ∑ i, ((if 0 ≤ lam i β then 1 else 0) - (if 0 ≤ lam i α then 1 else 0) : ℤ) := by
  constructor
  · intro h
    rw [h.eq_finsum_diagonal b lam hD hc, finsum_eq_sum_of_fintype]
  · rintro rfl
    exact isSpectralFlow_diagonal b lam hD hαβ hc

end Diagonal

section Scalar

/-- The number of eigenvalues in `s` of multiplication by `c` on the real line: one if `c`
lies in `s`, zero otherwise. -/
theorem eigenCount_scalar (c : ℝ) (s : Set ℝ) :
    eigenCount ((c • (1 : End ℝ ℝ)).toPMap ⊤) s = Set.indicator s 1 c := by
  rw [eigenCount_diagonal (Basis.singleton Unit ℝ) (c • (1 : End ℝ ℝ)) (fun _ => c)
    (by intro i; simp)]
  by_cases hc : c ∈ s
  · have : {_i : Unit | c ∈ s} = Set.univ := by ext; simp [hc]
    rw [this, Set.ncard_univ, Set.indicator_of_mem hc]; simp
  · have : {_i : Unit | c ∈ s} = ∅ := by ext; simp [hc]
    rw [this, Set.ncard_empty, Set.indicator_of_notMem hc]

/-- Multiplication by `c` on the real line has the single eigenvalue `c`. -/
theorem eigenspace_scalar_eq_bot_iff (c μ : ℝ) :
    eigenspace ((c • (1 : End ℝ ℝ)).toPMap ⊤) μ = ⊥ ↔ c ≠ μ := by
  rw [eigenspace_toPMap, ← not_iff_not, ← Ne, ← End.hasEigenvalue_iff,
    hasEigenvalue_iff_of_diag (Basis.singleton Unit ℝ) (c • (1 : End ℝ ℝ)) (fun _ => c)
      (by intro i; simp)]
  simp

/-- Gap levels of a continuous family of multiplication operators on the real line: the
positive numbers that the multiplier does not attain up to sign on the interval. -/
theorem isGapLevel_scalar_iff {c : ℝ → ℝ} {σ τ : ℝ} (hc : ContinuousOn c (Set.Icc σ τ))
    (a : ℝ) :
    IsGapLevel (fun t => (c t • (1 : End ℝ ℝ)).toPMap ⊤) σ τ a ↔
      0 < a ∧ ∀ t ∈ Set.Icc σ τ, c t ≠ a ∧ c t ≠ -a := by
  rw [isGapLevel_diagonal_iff (Basis.singleton Unit ℝ) (fun t => c t • (1 : End ℝ ℝ))
    (fun _ => c) (by intro t i; simp) (fun _ => hc) a]
  refine and_congr Iff.rfl (forall₂_congr fun t _ => ?_)
  simp [Set.toFinite]

/-- The spectral flow of a continuous family of multiplication operators on the real line is
`1` if the multiplier passes from negative to non-negative, `-1` if it passes from non-negative
to negative, and `0` otherwise. -/
theorem isSpectralFlow_scalar_iff {c : ℝ → ℝ} {α β : ℝ} (hαβ : α ≤ β)
    (hc : ContinuousOn c (Set.Icc α β)) (n : ℤ) :
    IsSpectralFlow (fun t => (c t • (1 : End ℝ ℝ)).toPMap ⊤) α β n ↔
      n = (if 0 ≤ c β then 1 else 0) - (if 0 ≤ c α then 1 else 0) := by
  rw [isSpectralFlow_diagonal_iff (Basis.singleton Unit ℝ) (fun _ => c)
    (by intro t i; simp) hαβ (fun _ => hc) n]
  simp

end Scalar

section Eigenbasis

universe u

variable {W : Type u} [AddCommGroup W] [Module ℝ W]

/-- An operator whose eigenvectors span the space has a basis of eigenvectors. -/
theorem exists_basis_eigenvectors (N : End ℝ W) (h : ⨆ μ : ℝ, N.eigenspace μ = ⊤) :
    ∃ (ι : Type u) (b : Basis ι ℝ W) (κ : ι → ℝ), ∀ i, N (b i) = κ i • b i := by
  classical
  have hint : DirectSum.IsInternal fun μ : ℝ => N.eigenspace μ :=
    DirectSum.isInternal_submodule_of_iSupIndep_of_iSup_eq_top N.eigenspaces_iSupIndep h
  exact ⟨_, hint.collectedBasis fun μ => Basis.ofVectorSpace ℝ (N.eigenspace μ), fun i => i.1,
    fun i => End.mem_eigenspace_iff.mp (hint.collectedBasis_mem _ i)⟩

/-- **Multiples of a diagonalisable operator.**  Let `N` be an operator on a finite-dimensional
space whose eigenvectors span the space, and `c` a continuous function on `[σ, τ]`.  A positive
number `a` that is not, up to sign, a product `c t * μ` of a value of `c` on the interval and an
eigenvalue `μ` of `N` is a gap level of the family `c t • N`. -/
theorem isGapLevel_smul_of_iSup_eigenspace_eq_top [FiniteDimensional ℝ W] (N : End ℝ W)
    (h : ⨆ μ : ℝ, N.eigenspace μ = ⊤) {c : ℝ → ℝ} {σ τ a : ℝ}
    (hc : ContinuousOn c (Set.Icc σ τ)) (ha : 0 < a)
    (hgap : ∀ t ∈ Set.Icc σ τ, ∀ μ : ℝ, N.HasEigenvalue μ → c t * μ ≠ a ∧ c t * μ ≠ -a) :
    IsGapLevel (fun t => (c t • N).toPMap ⊤) σ τ a := by
  obtain ⟨ι, b, κ, hb⟩ := exists_basis_eigenvectors N h
  have : Finite ι := Module.Finite.finite_basis b
  have hκ : ∀ i, N.HasEigenvalue (κ i) := fun i =>
    End.hasEigenvalue_of_hasEigenvector ⟨End.mem_eigenspace_iff.mpr (hb i), b.ne_zero i⟩
  refine (isGapLevel_diagonal_iff b (fun t => c t • N) (fun i t => c t * κ i)
    (fun t i => by rw [LinearMap.smul_apply, hb i, smul_smul])
    (fun i => hc.mul continuousOn_const) a).mpr
    ⟨ha, fun t ht => ⟨fun i => (hgap t ht _ (hκ i)).1, fun i => (hgap t ht _ (hκ i)).2,
      Set.toFinite _⟩⟩

end Eigenbasis

end SpectralFlow
