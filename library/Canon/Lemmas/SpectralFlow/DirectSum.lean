/-
Additivity of the spectral flow under direct sums of families of operators.
-/
import Canon.Analysis.SpectralFlow
import Canon.Lemmas.SpectralFlow.Flow
import Mathlib.LinearAlgebra.Prod
import Mathlib.LinearAlgebra.Dimension.Constructions
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Topology.UnitInterval
import Mathlib.Tactic

/-!
# Spectral flow of a direct sum

The direct sum of two partially defined operators, on the product of their spaces, has as
eigenspaces the products of the eigenspaces, so its numbers of eigenvalues in a window are the
sums of those of the summands.  The spectral flows of two families over one interval are counted
by partitions that need not agree, with levels that need not agree either; near every parameter
a common level below both that avoids the eigenvalues there is a gap level of both families, and
compactness of the interval gives one partition with common levels.  Hence the spectral flow of
the direct sum of two families is the sum of their spectral flows.

## Main results

* `SpectralFlow.directSum S T`: the direct sum of two partially defined operators.
* `SpectralFlow.directSum_toPMap`: for operators defined everywhere it is `LinearMap.prodMap`.
* `SpectralFlow.eigenCount_directSum`: its number of eigenvalues in a set.
* `SpectralFlow.IsGapLevel.directSum`: a common gap level is a gap level of the direct sum.
* `SpectralFlow.IsSpectralFlow.directSum`: the spectral flows add up.
-/

namespace SpectralFlow

open Module Filter Topology

section Operator

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]

/-- The direct sum of two partially defined operators `S` in `V` and `T` in `W`: the operator in
`V × W` whose domain is the product of the domains and which sends `(x, y)` to `(S x, T y)`. -/
def directSum (S : V →ₗ.[ℝ] V) (T : W →ₗ.[ℝ] W) : (V × W) →ₗ.[ℝ] (V × W) where
  domain := S.domain.prod T.domain
  toFun :=
    { toFun := fun x => (S ⟨x.1.1, x.2.1⟩, T ⟨x.1.2, x.2.2⟩)
      map_add' := fun x y => Prod.ext (S.map_add ⟨x.1.1, x.2.1⟩ ⟨y.1.1, y.2.1⟩)
        (T.map_add ⟨x.1.2, x.2.2⟩ ⟨y.1.2, y.2.2⟩)
      map_smul' := fun c x => Prod.ext (S.map_smul c ⟨x.1.1, x.2.1⟩)
        (T.map_smul c ⟨x.1.2, x.2.2⟩) }

/-- The direct sum of two operators defined everywhere is Mathlib's product map. -/
theorem directSum_toPMap (S : End ℝ V) (T : End ℝ W) :
    directSum (S.toPMap ⊤) (T.toPMap ⊤) = (S.prodMap T).toPMap ⊤ :=
  LinearPMap.ext Submodule.prod_top fun _ _ _ => rfl

/-- A vector is an eigenvector of a direct sum exactly when its two components are eigenvectors
of the summands, for the same number. -/
theorem mem_eigenspace_directSum {S : V →ₗ.[ℝ] V} {T : W →ₗ.[ℝ] W} {μ : ℝ} {x : V × W} :
    x ∈ eigenspace (directSum S T) μ ↔ x.1 ∈ eigenspace S μ ∧ x.2 ∈ eigenspace T μ := by
  simp only [mem_eigenspace]
  constructor
  · rintro ⟨hx, h⟩
    exact ⟨⟨hx.1, congrArg Prod.fst h⟩, ⟨hx.2, congrArg Prod.snd h⟩⟩
  · rintro ⟨⟨h1, e1⟩, ⟨h2, e2⟩⟩
    exact ⟨⟨h1, h2⟩, Prod.ext e1 e2⟩

/-- The eigenspaces of a direct sum are the products of the eigenspaces of the summands. -/
theorem eigenspace_directSum (S : V →ₗ.[ℝ] V) (T : W →ₗ.[ℝ] W) (μ : ℝ) :
    eigenspace (directSum S T) μ = (eigenspace S μ).prod (eigenspace T μ) := by
  ext x
  rw [mem_eigenspace_directSum, Submodule.mem_prod]

/-- The spectral subspaces of a direct sum are the products of the spectral subspaces of the
summands. -/
theorem spectralSubspace_directSum (S : V →ₗ.[ℝ] V) (T : W →ₗ.[ℝ] W) (s : Set ℝ) :
    spectralSubspace (directSum S T) s = (spectralSubspace S s).prod (spectralSubspace T s) := by
  unfold spectralSubspace
  simp only [eigenspace_directSum]
  refine le_antisymm (iSup₂_le fun μ hμ => Submodule.prod_mono (le_biSup (eigenspace S) hμ)
    (le_biSup (eigenspace T) hμ)) ?_
  rw [LinearMap.prod_eq_sup_map]
  refine sup_le ?_ ?_
  · rw [Submodule.map_iSup]
    refine iSup_le fun μ => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hμ => le_iSup₂_of_le μ hμ ?_
    rw [Submodule.map_inl]
    exact Submodule.prod_mono le_rfl bot_le
  · rw [Submodule.map_iSup]
    refine iSup_le fun μ => ?_
    rw [Submodule.map_iSup]
    refine iSup_le fun hμ => le_iSup₂_of_le μ hμ ?_
    rw [Submodule.map_inr]
    exact Submodule.prod_mono bot_le le_rfl

/-- The product of two subspaces, as a space, is the product of the two spaces. -/
def prodSubmoduleEquiv (p : Submodule ℝ V) (q : Submodule ℝ W) : ↥(p.prod q) ≃ₗ[ℝ] ↥p × ↥q where
  toFun x := (⟨x.1.1, x.2.1⟩, ⟨x.1.2, x.2.2⟩)
  invFun y := ⟨(y.1.1, y.2.1), ⟨y.1.2, y.2.2⟩⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv _ := rfl
  right_inv _ := rfl

/-- The product of two finite-dimensional subspaces is finite-dimensional. -/
theorem finiteDimensional_prod (p : Submodule ℝ V) (q : Submodule ℝ W)
    [FiniteDimensional ℝ p] [FiniteDimensional ℝ q] : FiniteDimensional ℝ ↥(p.prod q) :=
  LinearEquiv.finiteDimensional (prodSubmoduleEquiv p q).symm

/-- The number of eigenvalues of a direct sum in a set is the sum of the numbers of eigenvalues
of the summands, as long as their spectral subspaces are finite-dimensional. -/
theorem eigenCount_directSum (S : V →ₗ.[ℝ] V) (T : W →ₗ.[ℝ] W) (s : Set ℝ)
    [FiniteDimensional ℝ (spectralSubspace S s)] [FiniteDimensional ℝ (spectralSubspace T s)] :
    eigenCount (directSum S T) s = eigenCount S s + eigenCount T s := by
  unfold eigenCount
  rw [spectralSubspace_directSum, (prodSubmoduleEquiv _ _).finrank_eq, Module.finrank_prod]

end Operator

section Levels

variable {V : Type*} [AddCommGroup V] [Module ℝ V] {D : ℝ → (V →ₗ.[ℝ] V)} {σ τ a : ℝ}

/-- An operator has finitely many eigenvalues in a set whose spectral subspace is
finite-dimensional. -/
theorem finite_setOf_eigenspace_ne_bot (T : V →ₗ.[ℝ] V) (s : Set ℝ)
    [FiniteDimensional ℝ (spectralSubspace T s)] : {μ ∈ s | eigenspace T μ ≠ ⊥}.Finite := by
  classical
  by_contra hinf
  obtain ⟨F, hF, hcard⟩ := (Set.not_finite.mp hinf).exists_subset_card_eq
    (finrank ℝ (spectralSubspace T s) + 1)
  have hv : ∀ μ : F, ∃ v, v ∈ eigenspace T μ ∧ v ≠ 0 := fun μ =>
    (Submodule.ne_bot_iff _).mp (hF μ.2).2
  choose v hv1 hv2 using hv
  have hli : LinearIndependent ℝ v :=
    ((iSupIndep_eigenspace T).comp Subtype.val_injective).linearIndependent
      (fun μ : F => eigenspace T μ) hv1 hv2
  have hli' : LinearIndependent ℝ (fun μ : F =>
      (⟨v μ, eigenspace_le_spectralSubspace T (hF μ.2).1 (hv1 μ)⟩ : spectralSubspace T s)) :=
    LinearIndependent.of_comp (spectralSubspace T s).subtype hli
  have hle := hli'.fintype_card_le_finrank
  rw [Fintype.card_coe, hcard] at hle
  omega

/-- Below a positive number `m` such that the spectral subspaces of two operators for `[-m, m]`
are finite-dimensional there is a positive number `c` such that neither `c` nor `-c` is an
eigenvalue of either operator. -/
theorem exists_pos_le_forall_eigenspace_eq_bot {W : Type*} [AddCommGroup W] [Module ℝ W]
    (S : V →ₗ.[ℝ] V) (T : W →ₗ.[ℝ] W) {m : ℝ} (hm : 0 < m)
    [FiniteDimensional ℝ (spectralSubspace S (Set.Icc (-m) m))]
    [FiniteDimensional ℝ (spectralSubspace T (Set.Icc (-m) m))] :
    ∃ c, 0 < c ∧ c ≤ m ∧ eigenspace S c = ⊥ ∧ eigenspace S (-c) = ⊥ ∧
      eigenspace T c = ⊥ ∧ eigenspace T (-c) = ⊥ := by
  have h1 := finite_setOf_eigenspace_ne_bot S (Set.Icc (-m) m)
  have h2 := finite_setOf_eigenspace_ne_bot T (Set.Icc (-m) m)
  have hbad := ((h1.union (h1.image Neg.neg)).union h2).union (h2.image Neg.neg)
  obtain ⟨c, hc, hcb⟩ := ((Set.Ioc_infinite hm).sdiff hbad).nonempty
  have hc1 : c ∈ Set.Icc (-m) m := ⟨by linarith [hc.1], hc.2⟩
  have hc2 : -c ∈ Set.Icc (-m) m := ⟨by linarith [hc.2], by linarith [hc.1]⟩
  refine ⟨c, hc.1, hc.2, ?_, ?_, ?_, ?_⟩
  · by_contra h
    exact hcb (Or.inl (Or.inl (Or.inl ⟨hc1, h⟩)))
  · by_contra h
    exact hcb (Or.inl (Or.inl (Or.inr ⟨-c, ⟨hc2, h⟩, neg_neg c⟩)))
  · by_contra h
    exact hcb (Or.inl (Or.inr ⟨hc1, h⟩))
  · by_contra h
    exact hcb (Or.inr ⟨-c, ⟨hc2, h⟩, neg_neg c⟩)

/-- Along an interval with the gap level `a`, a number of the window `[-a, a]` that is not an
eigenvalue at `t₀` is not an eigenvalue near `t₀`. -/
theorem IsGapLevel.eventually_eigenspace_eq_bot (h : IsGapLevel D σ τ a) {t₀ μ : ℝ}
    (ht₀ : t₀ ∈ Set.Icc σ τ) (hμ : μ ∈ Set.Icc (-a) a) (hμe : eigenspace (D t₀) μ = ⊥) :
    ∀ᶠ s in 𝓝[Set.Icc σ τ] t₀, eigenspace (D s) μ = ⊥ := by
  filter_upwards [(h.2 t₀ ht₀).2.2.2 μ hμ μ hμ hμe hμe, self_mem_nhdsWithin] with s hs hsI
  unfold eigenCount at hs
  rw [spectralSubspace_Icc_self, spectralSubspace_Icc_self, hμe, finrank_bot] at hs
  have := (h.2 s hsI).2.2.1
  have : FiniteDimensional ℝ (eigenspace (D s) μ) :=
    Submodule.finiteDimensional_of_le (eigenspace_le_spectralSubspace (D s) hμ)
  exact Submodule.finrank_eq_zero.mp hs

/-- A positive number below a gap level is a gap level over the same interval, as soon as
neither it nor its negative is an eigenvalue there. -/
theorem IsGapLevel.of_le (h : IsGapLevel D σ τ a) {c : ℝ} (hc : 0 < c) (hca : c ≤ a)
    (hne : ∀ t ∈ Set.Icc σ τ, eigenspace (D t) c = ⊥ ∧ eigenspace (D t) (-c) = ⊥) :
    IsGapLevel D σ τ c := by
  have hsub : Set.Icc (-c) c ⊆ Set.Icc (-a) a := Set.Icc_subset_Icc (by linarith) hca
  refine ⟨hc, fun t ht => ?_⟩
  obtain ⟨-, -, e3, e4⟩ := h.2 t ht
  exact ⟨(hne t ht).1, (hne t ht).2,
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D t) hsub),
    fun x hx y hy => e4 x (hsub hx) y (hsub hy)⟩

/-- A level that is a gap level over two adjacent intervals is a gap level over their union. -/
theorem IsGapLevel.union {ρ : ℝ} (h₁ : IsGapLevel D σ ρ a) (h₂ : IsGapLevel D ρ τ a)
    (hσρ : σ ≤ ρ) (hρτ : ρ ≤ τ) : IsGapLevel D σ τ a := by
  have hunion : Set.Icc σ τ = Set.Icc σ ρ ∪ Set.Icc ρ τ :=
    (Set.Icc_union_Icc_eq_Icc hσρ hρτ).symm
  refine ⟨h₁.1, fun t ht => ?_⟩
  have key : ∀ {σ' τ' : ℝ}, IsGapLevel D σ' τ' a → ∀ x ∈ Set.Icc (-a) a,
      ∀ y ∈ Set.Icc (-a) a, eigenspace (D t) x = ⊥ → eigenspace (D t) y = ⊥ →
      ∀ᶠ s in 𝓝[Set.Icc σ' τ'] t,
        eigenCount (D s) (Set.Icc x y) = eigenCount (D t) (Set.Icc x y) := by
    intro σ' τ' h x hx y hy hxe hye
    by_cases ht' : t ∈ Set.Icc σ' τ'
    · exact (h.2 t ht').2.2.2 x hx y hy hxe hye
    · have hbot : 𝓝[Set.Icc σ' τ'] t = ⊥ := by
        rw [← notMem_closure_iff_nhdsWithin_eq_bot, isClosed_Icc.closure_eq]
        exact ht'
      rw [hbot]
      exact Filter.eventually_bot
  rcases le_total t ρ with htρ | htρ
  · obtain ⟨e1, e2, e3, -⟩ := h₁.2 t ⟨ht.1, htρ⟩
    refine ⟨e1, e2, e3, fun x hx y hy hxe hye => ?_⟩
    rw [hunion, nhdsWithin_union]
    exact Filter.eventually_sup.mpr ⟨key h₁ x hx y hy hxe hye, key h₂ x hx y hy hxe hye⟩
  · obtain ⟨e1, e2, e3, -⟩ := h₂.2 t ⟨htρ, ht.2⟩
    refine ⟨e1, e2, e3, fun x hx y hy hxe hye => ?_⟩
    rw [hunion, nhdsWithin_union]
    exact Filter.eventually_sup.mpr ⟨key h₁ x hx y hy hxe hye, key h₂ x hx y hy hxe hye⟩

/-- **Smaller levels near a parameter.**  If `D` has gap levels over `[σ, t₀]` and over
`[t₀, τ]`, then a positive number `c` below both, such that neither `c` nor `-c` is an
eigenvalue of `D t₀`, is a gap level over an interval `[σ', τ']` around `t₀` that reaches as
far to either side of `t₀` as the given intervals allow. -/
theorem IsGapLevel.exists_isGapLevel_of_le {b c t₀ : ℝ} (h₁ : IsGapLevel D σ t₀ a)
    (h₂ : IsGapLevel D t₀ τ b) (hσ : σ ≤ t₀) (hτ : t₀ ≤ τ) (hc : 0 < c) (hca : c ≤ a)
    (hcb : c ≤ b) (hc1 : eigenspace (D t₀) c = ⊥) (hc2 : eigenspace (D t₀) (-c) = ⊥) :
    ∃ σ' τ', σ ≤ σ' ∧ σ' ≤ t₀ ∧ t₀ ≤ τ' ∧ τ' ≤ τ ∧ (σ < t₀ → σ' < t₀) ∧ (t₀ < τ → t₀ < τ') ∧
      IsGapLevel D σ' τ' c := by
  -- to the left of `t₀`
  have evl : ∀ᶠ s in 𝓝[Set.Icc σ t₀] t₀, eigenspace (D s) c = ⊥ ∧ eigenspace (D s) (-c) = ⊥ :=
    (h₁.eventually_eigenspace_eq_bot ⟨hσ, le_rfl⟩ ⟨by linarith, hca⟩ hc1).and
      (h₁.eventually_eigenspace_eq_bot ⟨hσ, le_rfl⟩ ⟨by linarith, by linarith⟩ hc2)
  obtain ⟨U, hU, hUp⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp evl
  obtain ⟨l, u, hlu, hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU
  have hl : (l + t₀) / 2 < t₀ := by linarith [hlu.1]
  have gl : IsGapLevel D (max σ ((l + t₀) / 2)) t₀ c :=
    (h₁.mono (le_max_left _ _) le_rfl).of_le hc hca fun t ht =>
      hUp ⟨hsub ⟨lt_of_lt_of_le (by linarith [hlu.1]) ((le_max_right _ _).trans ht.1),
        lt_of_le_of_lt ht.2 hlu.2⟩, (le_max_left _ _).trans ht.1, ht.2⟩
  -- to the right of `t₀`
  have evr : ∀ᶠ s in 𝓝[Set.Icc t₀ τ] t₀, eigenspace (D s) c = ⊥ ∧ eigenspace (D s) (-c) = ⊥ :=
    (h₂.eventually_eigenspace_eq_bot ⟨le_rfl, hτ⟩ ⟨by linarith, hcb⟩ hc1).and
      (h₂.eventually_eigenspace_eq_bot ⟨le_rfl, hτ⟩ ⟨by linarith, by linarith⟩ hc2)
  obtain ⟨U', hU', hUp'⟩ := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp evr
  obtain ⟨l', u', hlu', hsub'⟩ := mem_nhds_iff_exists_Ioo_subset.mp hU'
  have hu : t₀ < (u' + t₀) / 2 := by linarith [hlu'.2]
  have gr : IsGapLevel D t₀ (min τ ((u' + t₀) / 2)) c :=
    (h₂.mono le_rfl (min_le_left _ _)).of_le hc hcb fun t ht =>
      hUp' ⟨hsub' ⟨lt_of_lt_of_le hlu'.1 ht.1,
        lt_of_le_of_lt (ht.2.trans (min_le_right _ _)) (by linarith [hlu'.2])⟩, ht.1,
        ht.2.trans (min_le_left _ _)⟩
  exact ⟨max σ ((l + t₀) / 2), min τ ((u' + t₀) / 2), le_max_left _ _, max_le hσ hl.le,
    le_min hτ hu.le, min_le_left _ _, fun h => max_lt h hl, fun h => lt_min h hu,
    gl.union gr (max_le hσ hl.le) (le_min hτ hu.le)⟩

end Levels

section Flow

variable {V W : Type*} [AddCommGroup V] [Module ℝ V] [AddCommGroup W] [Module ℝ W]
  {D₁ : ℝ → (V →ₗ.[ℝ] V)} {D₂ : ℝ → (W →ₗ.[ℝ] W)} {α β σ τ a : ℝ} {n m : ℤ}

/-- A common gap level of two families is a gap level of their direct sum. -/
theorem IsGapLevel.directSum (h₁ : IsGapLevel D₁ σ τ a) (h₂ : IsGapLevel D₂ σ τ a) :
    IsGapLevel (fun t => directSum (D₁ t) (D₂ t)) σ τ a := by
  have hfin₁ : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      FiniteDimensional ℝ (spectralSubspace (D₁ t) s) := fun t ht s hs =>
    have := (h₁.2 t ht).2.2.1
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D₁ t) hs)
  have hfin₂ : ∀ t ∈ Set.Icc σ τ, ∀ s : Set ℝ, s ⊆ Set.Icc (-a) a →
      FiniteDimensional ℝ (spectralSubspace (D₂ t) s) := fun t ht s hs =>
    have := (h₂.2 t ht).2.2.1
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D₂ t) hs)
  refine ⟨h₁.1, fun t ht => ?_⟩
  obtain ⟨e1, e2, e3, e4⟩ := h₁.2 t ht
  obtain ⟨f1, f2, f3, f4⟩ := h₂.2 t ht
  refine ⟨?_, ?_, ?_, fun x hx y hy hxe hye => ?_⟩
  · rw [eigenspace_directSum, e1, f1, Submodule.prod_bot]
  · rw [eigenspace_directSum, e2, f2, Submodule.prod_bot]
  · rw [spectralSubspace_directSum]
    exact finiteDimensional_prod _ _
  · rw [eigenspace_directSum, Submodule.prod_eq_bot_iff] at hxe hye
    have hsub : Set.Icc x y ⊆ Set.Icc (-a) a := Set.Icc_subset_Icc hx.1 hy.2
    filter_upwards [e4 x hx y hy hxe.1 hye.1, f4 x hx y hy hxe.2 hye.2, self_mem_nhdsWithin]
      with s hs1 hs2 hsI
    have := hfin₁ s hsI _ hsub
    have := hfin₂ s hsI _ hsub
    have := hfin₁ t ht _ hsub
    have := hfin₂ t ht _ hsub
    rw [eigenCount_directSum, eigenCount_directSum, hs1, hs2]

/-- A family with a partition of `[α, β]` has a gap level over an interval that ends at a given
point `t₀ > α` of `[α, β]`. -/
theorem IsPartitionCount.exists_isGapLevel_Icc_left (h : IsPartitionCount D₁ α β n) {t₀ : ℝ}
    (h1 : α < t₀) (h2 : t₀ ≤ β) : ∃ a σ, α ≤ σ ∧ σ < t₀ ∧ IsGapLevel D₁ σ t₀ a := by
  obtain ⟨n₁, n₂, hn₁, -, -⟩ := h.split h1.le h2
  exact hn₁.exists_isGapLevel_right h1

/-- A family with a partition of `[α, β]` has a gap level over an interval that begins at a
given point `t₀ < β` of `[α, β]`. -/
theorem IsPartitionCount.exists_isGapLevel_Icc_right (h : IsPartitionCount D₁ α β n) {t₀ : ℝ}
    (h1 : α ≤ t₀) (h2 : t₀ < β) : ∃ a τ, t₀ < τ ∧ τ ≤ β ∧ IsGapLevel D₁ t₀ τ a := by
  obtain ⟨n₁, n₂, -, hn₂, -⟩ := h.split h1 h2.le
  obtain ⟨a, σ, hσ1, hσ2, ha⟩ := hn₂.neg.exists_isGapLevel_right (neg_lt_neg h2)
  refine ⟨a, -σ, by linarith, by linarith, ?_⟩
  have key := ha.neg
  simpa only [neg_neg] using key

/-- A family with a partition of a non-degenerate interval `[α, β]` has, at every point `t₀` of
the interval, gap levels over an interval `[σ, t₀]` and over an interval `[t₀, τ]`, which reach
to the left and to the right of `t₀` unless `t₀` is the end `α` or the end `β`. -/
theorem IsPartitionCount.exists_isGapLevel_Icc (h : IsPartitionCount D₁ α β n) (hαβ : α < β)
    {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc α β) :
    ∃ a σ b τ, σ ≤ t₀ ∧ t₀ ≤ τ ∧ (σ < t₀ ∨ t₀ = α) ∧ (t₀ < τ ∨ t₀ = β) ∧
      IsGapLevel D₁ σ t₀ a ∧ IsGapLevel D₁ t₀ τ b := by
  rcases ht₀.1.lt_or_eq with h1 | h1
  · obtain ⟨a, σ, -, hσ, ha⟩ := h.exists_isGapLevel_Icc_left h1 ht₀.2
    rcases ht₀.2.lt_or_eq with h2 | h2
    · obtain ⟨b, τ, hτ, -, hb⟩ := h.exists_isGapLevel_Icc_right h1.le h2
      exact ⟨a, σ, b, τ, hσ.le, hτ.le, Or.inl hσ, Or.inl hτ, ha, hb⟩
    · exact ⟨a, σ, a, t₀, hσ.le, le_rfl, Or.inl hσ, Or.inr h2, ha, ha.mono hσ.le le_rfl⟩
  · have h2 : t₀ < β := h1 ▸ hαβ
    obtain ⟨b, τ, hτ, -, hb⟩ := h.exists_isGapLevel_Icc_right ht₀.1 h2
    exact ⟨b, t₀, b, τ, le_rfl, hτ.le, Or.inr h1.symm, Or.inl hτ, hb.mono le_rfl hτ.le, hb⟩

/-- An interval around a point `t₀` of `[α, β]` that reaches to the left of `t₀` unless
`t₀ = α`, and to the right of `t₀` unless `t₀ = β`, is a neighbourhood of `t₀` within
`[α, β]`. -/
theorem Icc_mem_nhdsWithin_Icc {t₀ : ℝ} (hσ : σ ≤ t₀) (hτ : t₀ ≤ τ) (hl : σ < t₀ ∨ t₀ = α)
    (hr : t₀ < τ ∨ t₀ = β) : Set.Icc σ τ ∈ 𝓝[Set.Icc α β] t₀ := by
  refine mem_nhdsWithin.mpr ⟨Set.Ioo (if σ < t₀ then σ else t₀ - 1) (if t₀ < τ then τ else t₀ + 1),
    isOpen_Ioo, ⟨?_, ?_⟩, ?_⟩
  · split_ifs with h
    · exact h
    · linarith
  · split_ifs with h
    · exact h
    · linarith
  · rintro x ⟨⟨hx1, hx2⟩, hx3, hx4⟩
    constructor
    · rcases hl with h | h
      · rw [if_pos h] at hx1
        exact hx1.le
      · linarith
    · rcases hr with h | h
      · rw [if_pos h] at hx2
        exact hx2.le
      · linarith

/-- **Common levels.**  Two families with partitions of a non-degenerate interval `[α, β]` have,
near every point of the interval, a common gap level: a level below gap levels of both that
avoids the eigenvalues of the two operators at the point. -/
theorem IsPartitionCount.exists_common_isGapLevel (h₁ : IsPartitionCount D₁ α β n)
    (h₂ : IsPartitionCount D₂ α β m) (hαβ : α < β) {t₀ : ℝ} (ht₀ : t₀ ∈ Set.Icc α β) :
    ∃ c σ τ, Set.Icc σ τ ∈ 𝓝[Set.Icc α β] t₀ ∧ IsGapLevel D₁ σ τ c ∧ IsGapLevel D₂ σ τ c := by
  obtain ⟨a₁, σ₁, b₁, τ₁, hσ₁, hτ₁, hl₁, hr₁, ga₁, gb₁⟩ := h₁.exists_isGapLevel_Icc hαβ ht₀
  obtain ⟨a₂, σ₂, b₂, τ₂, hσ₂, hτ₂, hl₂, hr₂, ga₂, gb₂⟩ := h₂.exists_isGapLevel_Icc hαβ ht₀
  -- a common level below the four levels that avoids the eigenvalues at `t₀`
  have hm : 0 < min (min a₁ b₁) (min a₂ b₂) :=
    lt_min (lt_min ga₁.1 gb₁.1) (lt_min ga₂.1 gb₂.1)
  have hsub₁ : Set.Icc (-(min (min a₁ b₁) (min a₂ b₂))) (min (min a₁ b₁) (min a₂ b₂)) ⊆
      Set.Icc (-a₁) a₁ :=
    Set.Icc_subset_Icc (neg_le_neg ((min_le_left _ _).trans (min_le_left _ _)))
      ((min_le_left _ _).trans (min_le_left _ _))
  have hsub₂ : Set.Icc (-(min (min a₁ b₁) (min a₂ b₂))) (min (min a₁ b₁) (min a₂ b₂)) ⊆
      Set.Icc (-a₂) a₂ :=
    Set.Icc_subset_Icc (neg_le_neg ((min_le_right _ _).trans (min_le_left _ _)))
      ((min_le_right _ _).trans (min_le_left _ _))
  have hf₁ : FiniteDimensional ℝ (spectralSubspace (D₁ t₀)
      (Set.Icc (-(min (min a₁ b₁) (min a₂ b₂))) (min (min a₁ b₁) (min a₂ b₂)))) :=
    have := (ga₁.2 t₀ ⟨hσ₁, le_rfl⟩).2.2.1
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D₁ t₀) hsub₁)
  have hf₂ : FiniteDimensional ℝ (spectralSubspace (D₂ t₀)
      (Set.Icc (-(min (min a₁ b₁) (min a₂ b₂))) (min (min a₁ b₁) (min a₂ b₂)))) :=
    have := (ga₂.2 t₀ ⟨hσ₂, le_rfl⟩).2.2.1
    Submodule.finiteDimensional_of_le (spectralSubspace_mono (D₂ t₀) hsub₂)
  obtain ⟨c, hc, hcm, e1, e2, f1, f2⟩ := exists_pos_le_forall_eigenspace_eq_bot (D₁ t₀) (D₂ t₀) hm
  have hca₁ : c ≤ a₁ := hcm.trans ((min_le_left _ _).trans (min_le_left _ _))
  have hcb₁ : c ≤ b₁ := hcm.trans ((min_le_left _ _).trans (min_le_right _ _))
  have hca₂ : c ≤ a₂ := hcm.trans ((min_le_right _ _).trans (min_le_left _ _))
  have hcb₂ : c ≤ b₂ := hcm.trans ((min_le_right _ _).trans (min_le_right _ _))
  -- it is a gap level of each family near `t₀`
  obtain ⟨σ₁', τ₁', -, k1, k2, -, k3, k4, g₁⟩ :=
    ga₁.exists_isGapLevel_of_le gb₁ hσ₁ hτ₁ hc hca₁ hcb₁ e1 e2
  obtain ⟨σ₂', τ₂', -, l1, l2, -, l3, l4, g₂⟩ :=
    ga₂.exists_isGapLevel_of_le gb₂ hσ₂ hτ₂ hc hca₂ hcb₂ f1 f2
  have hn₁ : Set.Icc σ₁' τ₁' ∈ 𝓝[Set.Icc α β] t₀ :=
    Icc_mem_nhdsWithin_Icc k1 k2 (hl₁.imp_left k3) (hr₁.imp_left k4)
  have hn₂ : Set.Icc σ₂' τ₂' ∈ 𝓝[Set.Icc α β] t₀ :=
    Icc_mem_nhdsWithin_Icc l1 l2 (hl₂.imp_left l3) (hr₂.imp_left l4)
  refine ⟨c, max σ₁' σ₂', min τ₁' τ₂', ?_, g₁.mono (le_max_left _ _) (min_le_left _ _),
    g₂.mono (le_max_right _ _) (min_le_right _ _)⟩
  rw [← Set.Icc_inter_Icc]
  exact Filter.inter_mem hn₁ hn₂

/-- **Common partitions.**  Two families with partitions of `[α, β]` have a common partition
with common gap levels. -/
theorem IsPartitionCount.exists_common_partition (h₁ : IsPartitionCount D₁ α β n)
    (h₂ : IsPartitionCount D₂ α β m) (hαβ : α < β) :
    ∃ (k : ℕ) (t c : ℕ → ℝ), t 0 = α ∧ t k = β ∧ ∀ i < k, t i ≤ t (i + 1) ∧
      IsGapLevel D₁ (t i) (t (i + 1)) (c i) ∧ IsGapLevel D₂ (t i) (t (i + 1)) (c i) := by
  choose c σ τ hnhds hg₁ hg₂ using fun t₀ : Set.Icc α β =>
    h₁.exists_common_isGapLevel h₂ hαβ t₀.2
  choose U hUo hUt hU using fun t₀ : Set.Icc α β => mem_nhdsWithin.mp (hnhds t₀)
  obtain ⟨t, ht0, htm, ⟨k, hk⟩, hc⟩ := exists_monotone_Icc_subset_open_cover_Icc hαβ.le
    (c := fun i => Subtype.val ⁻¹' U i) (fun i => (hUo i).preimage continuous_subtype_val)
    (fun x _ => Set.mem_iUnion.mpr ⟨x, hUt x⟩)
  choose i hi using hc
  refine ⟨k, fun j => (t j : ℝ), fun j => c (i j), ht0, hk k le_rfl, fun j _ => ?_⟩
  have hle : (t j : ℝ) ≤ t (j + 1) := htm (Nat.le_succ j)
  have hin : ∀ s ∈ Set.Icc (t j : ℝ) (t (j + 1)), s ∈ Set.Icc (σ (i j)) (τ (i j)) := by
    intro s hs
    have hsI : s ∈ Set.Icc α β := ⟨(t j).2.1.trans hs.1, hs.2.trans (t (j + 1)).2.2⟩
    exact hU (i j) ⟨hi j (show (⟨s, hsI⟩ : Set.Icc α β) ∈ Set.Icc (t j) (t (j + 1)) from
      ⟨hs.1, hs.2⟩), hsI⟩
  have hσ := (hin _ ⟨le_rfl, hle⟩).1
  have hτ := (hin _ ⟨hle, le_rfl⟩).2
  exact ⟨hle, (hg₁ (i j)).mono hσ hτ, (hg₂ (i j)).mono hσ hτ⟩

/-- **Additivity under direct sums**, for the counts of partitions: if partitions of `[α, β]`
count `n` for the family `D₁` and `m` for the family `D₂`, a partition counts `n + m` for the
family of the direct sums. -/
theorem IsPartitionCount.directSum (h₁ : IsPartitionCount D₁ α β n)
    (h₂ : IsPartitionCount D₂ α β m) :
    IsPartitionCount (fun t => directSum (D₁ t) (D₂ t)) α β (n + m) := by
  rcases h₁.left_le.lt_or_eq with hαβ | rfl
  · obtain ⟨k, t, c, ht0, htk, hstep⟩ := h₁.exists_common_partition h₂ hαβ
    have hn : n = ∑ i ∈ Finset.range k,
        ((eigenCount (D₁ (t (i + 1))) (Set.Icc 0 (c i)) : ℤ) -
          (eigenCount (D₁ (t i)) (Set.Icc 0 (c i)) : ℤ)) :=
      h₁.unique ⟨k, t, c, ht0, htk, fun i hi => ⟨(hstep i hi).1, (hstep i hi).2.1⟩, rfl⟩
    have hm : m = ∑ i ∈ Finset.range k,
        ((eigenCount (D₂ (t (i + 1))) (Set.Icc 0 (c i)) : ℤ) -
          (eigenCount (D₂ (t i)) (Set.Icc 0 (c i)) : ℤ)) :=
      h₂.unique ⟨k, t, c, ht0, htk, fun i hi => ⟨(hstep i hi).1, (hstep i hi).2.2⟩, rfl⟩
    refine ⟨k, t, c, ht0, htk, fun i hi =>
      ⟨(hstep i hi).1, (hstep i hi).2.1.directSum (hstep i hi).2.2⟩, ?_⟩
    rw [hn, hm, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun i hi => ?_
    obtain ⟨hle, g₁, g₂⟩ := hstep i (Finset.mem_range.mp hi)
    have hsub : Set.Icc 0 (c i) ⊆ Set.Icc (-(c i)) (c i) :=
      Set.Icc_subset_Icc (by linarith [g₁.1]) le_rfl
    have hfin₁ : ∀ s ∈ Set.Icc (t i) (t (i + 1)),
        FiniteDimensional ℝ (spectralSubspace (D₁ s) (Set.Icc 0 (c i))) := fun s hs =>
      have := (g₁.2 s hs).2.2.1
      Submodule.finiteDimensional_of_le (spectralSubspace_mono (D₁ s) hsub)
    have hfin₂ : ∀ s ∈ Set.Icc (t i) (t (i + 1)),
        FiniteDimensional ℝ (spectralSubspace (D₂ s) (Set.Icc 0 (c i))) := fun s hs =>
      have := (g₂.2 s hs).2.2.1
      Submodule.finiteDimensional_of_le (spectralSubspace_mono (D₂ s) hsub)
    have := hfin₁ _ ⟨le_rfl, hle⟩
    have := hfin₂ _ ⟨le_rfl, hle⟩
    have := hfin₁ _ ⟨hle, le_rfl⟩
    have := hfin₂ _ ⟨hle, le_rfl⟩
    rw [eigenCount_directSum, eigenCount_directSum]
    push_cast
    ring
  · rw [isPartitionCount_same_iff.mp h₁, isPartitionCount_same_iff.mp h₂, add_zero]
    exact IsPartitionCount.refl _ α

/-- **Additivity of the spectral flow under direct sums**: if `D₁` has spectral flow `n` and
`D₂` has spectral flow `m` over `[α, β]`, the family of the direct sums `D₁ t ⊕ D₂ t` has
spectral flow `n + m`. -/
theorem IsSpectralFlow.directSum (h₁ : IsSpectralFlow D₁ α β n) (h₂ : IsSpectralFlow D₂ α β m) :
    IsSpectralFlow (fun t => directSum (D₁ t) (D₂ t)) α β (n + m) :=
  (h₁.isPartitionCount.directSum h₂.isPartitionCount).isSpectralFlow

end Flow

end SpectralFlow
