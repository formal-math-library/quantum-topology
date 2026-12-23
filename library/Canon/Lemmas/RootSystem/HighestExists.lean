/-
Existence of the highest root and of the highest short root.
-/
import Canon.Lemmas.RootSystem.RootSum
import Mathlib.Order.Preorder.Finite

/-!
# Existence of the highest root

Let `C` be an indecomposable Cartan datum of finite type.  A nonempty set `S` of roots that is
stable under the simple reflections of the root lattice has a greatest element for the order in
which `β ≤ γ` when `γ - β` is a nonnegative combination of simple roots
(`IsFiniteType.exists_isGreatest_of_stable`).  A maximal element of `S` has a dominant weight,
as a simple reflection would raise it otherwise; so it is a positive root, and all its
coefficients are positive, as the datum is indecomposable.  Two maximal elements therefore have
positive form, their difference is zero or a root, and a root is positive or negative: the two
are comparable, hence equal.

So `C` has a highest root (`IsFiniteType.isGreatest_highestRoot`) and a highest short root
(`IsFiniteType.isGreatest_highestShortRoot`): the values `C.highestRoot` and
`C.highestShortRoot` are not the default `0`.
-/

namespace QuantumGroup

namespace CartanDatum

variable {I : Type*} [Fintype I] {C : CartanDatum I}

/-- In a datum of finite type, a maximal element of a set of roots that is stable under the
simple reflections has a dominant weight. -/
theorem IsFiniteType.toWeight_nonneg_of_maximal [DecidableEq I] {S : Set (I → ℤ)}
    (hstable : ∀ i, ∀ β ∈ S, C.rootReflection i β ∈ S) {θ : I → ℤ} (hθ : Maximal (· ∈ S) θ)
    (i : I) : 0 ≤ C.toWeight θ i := by
  by_contra hneg
  have hle : θ ≤ C.rootReflection i θ := fun j => by
    by_cases hj : j = i
    · subst hj
      simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul]
      omega
    · simp [rootReflection, Pi.single_eq_of_ne hj]
  have h := hθ.2 (hstable i θ hθ.1) hle i
  simp only [rootReflection, Pi.sub_apply, Pi.smul_apply, Pi.single_eq_same, smul_eq_mul] at h
  omega

/-- In an indecomposable datum of finite type, all coefficients of a maximal element of a set
of roots that is stable under the simple reflections are positive. -/
theorem IsFiniteType.pos_of_maximal [DecidableEq I] (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {S : Set (I → ℤ)} (hSr : S ⊆ C.roots)
    (hstable : ∀ i, ∀ β ∈ S, C.rootReflection i β ∈ S) {θ : I → ℤ} (hθ : Maximal (· ∈ S) θ)
    (i : I) : 0 < θ i := by
  have hdom := IsFiniteType.toWeight_nonneg_of_maximal hstable hθ
  have hθ0 : θ ≠ 0 := ne_zero_of_mem_roots (hSr hθ.1)
  have hd : ∀ j, (0 : ℤ) < C.d j := fun j => by exact_mod_cast C.d_pos j
  have hnonneg : 0 ≤ θ := by
    rcases hC.nonneg_or_nonpos_of_mem_roots (hSr hθ.1) with h | h
    · exact h
    · exfalso
      have h1 : C.rootNorm θ ≤ 0 :=
        Finset.sum_nonpos fun j _ => mul_nonpos_of_nonpos_of_nonneg (h j)
          (mul_nonneg (hd j).le (hdom j))
      have h2 := hC θ hθ0
      omega
  have hJ := hind.2 (Finset.univ.filter fun j => 0 < θ j) ?_ ?_
  · have hi := Finset.mem_univ i
    rw [← hJ] at hi
    exact (Finset.mem_filter.mp hi).2
  · obtain ⟨j, hj⟩ := Function.ne_iff.mp hθ0
    exact ⟨j, Finset.mem_filter.mpr ⟨Finset.mem_univ j, lt_of_le_of_ne (hnonneg j) (Ne.symm hj)⟩⟩
  · intro j hj l hl
    by_contra hjl
    have hθj : 0 < θ j := (Finset.mem_filter.mp hj).2
    have hθl : θ l = 0 := by
      have h1 : ¬ 0 < θ l := fun h => hl (Finset.mem_filter.mpr ⟨Finset.mem_univ l, h⟩)
      have h2 := hnonneg l
      simp only [Pi.zero_apply] at h2
      omega
    have hlj : l ≠ j := by
      rintro rfl
      omega
    have hneg : C.cartan l j < 0 :=
      lt_of_le_of_ne (C.cartan_nonpos l j hlj) fun h => hjl ((C.cartan_eq_zero_iff j l).mpr h)
    have h3 : C.toWeight θ l < 0 := by
      rw [toWeight_apply]
      refine Finset.sum_neg' (fun k _ => ?_) ⟨j, Finset.mem_univ j, mul_neg_of_pos_of_neg hθj hneg⟩
      by_cases hk : k = l
      · subst hk
        rw [hθl, zero_mul]
      · exact mul_nonpos_of_nonneg_of_nonpos (hnonneg k) (C.cartan_nonpos l k (Ne.symm hk))
    have h4 := hdom l
    omega

/-- In an indecomposable datum of finite type, a nonempty set of roots that is stable under the
simple reflections of the root lattice has a greatest element, for the order in which `β ≤ γ`
when `γ - β` is a nonnegative combination of simple roots. -/
theorem IsFiniteType.exists_isGreatest_of_stable [DecidableEq I] (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) {S : Set (I → ℤ)} (hne : S.Nonempty) (hSr : S ⊆ C.roots)
    (hstable : ∀ i, ∀ β ∈ S, C.rootReflection i β ∈ S) : ∃ θ, IsGreatest S θ := by
  have hfin : S.Finite := hC.finite_roots.subset hSr
  have hd : ∀ j, (0 : ℤ) < C.d j := fun j => by exact_mod_cast C.d_pos j
  have huniq : ∀ θ θ' : I → ℤ, Maximal (· ∈ S) θ → Maximal (· ∈ S) θ' → θ' = θ := by
    intro θ θ' hθ hθ'
    by_contra hne'
    have hdom := IsFiniteType.toWeight_nonneg_of_maximal hstable hθ
    have hpos' := hC.pos_of_maximal hind hSr hstable hθ'
    have hform : 0 < C.form θ' (C.toWeight θ) := by
      obtain ⟨j, hj⟩ : ∃ j, C.toWeight θ j ≠ 0 := by
        by_contra hall
        have h0 : C.toWeight θ = C.toWeight 0 := by
          rw [toWeight_zero]
          exact funext fun j => not_not.mp fun hj => hall ⟨j, hj⟩
        exact ne_zero_of_mem_roots (hSr hθ.1) (hC.toWeight_injective h0)
      refine Finset.sum_pos' (fun k _ => mul_nonneg (hpos' k).le (mul_nonneg (hd k).le (hdom k)))
        ⟨j, Finset.mem_univ j, mul_pos (hpos' j) (mul_pos (hd j) ?_)⟩
      exact lt_of_le_of_ne (hdom j) (Ne.symm hj)
    have hroot := hC.sub_mem_roots (hSr hθ'.1) (hSr hθ.1) hform hne'
    rcases hC.nonneg_or_nonpos_of_mem_roots hroot with h | h
    · have h1 : θ ≤ θ' := fun j => by
        have := h j
        simp only [Pi.zero_apply, Pi.sub_apply] at this
        exact sub_nonneg.mp this
      exact hne' (le_antisymm (hθ.2 hθ'.1 h1) h1)
    · have h1 : θ' ≤ θ := fun j => by
        have := h j
        simp only [Pi.zero_apply, Pi.sub_apply] at this
        exact sub_nonpos.mp this
      exact hne' (le_antisymm h1 (hθ'.2 hθ.1 h1))
  obtain ⟨β₀, hβ₀⟩ := hne
  obtain ⟨θ, -, hθ⟩ := hfin.exists_le_maximal hβ₀
  refine ⟨θ, hθ.1, fun β hβ => ?_⟩
  obtain ⟨θ', hle, hθ'⟩ := hfin.exists_le_maximal hβ
  rwa [huniq θ θ' hθ hθ'] at hle

/-- An indecomposable datum of finite type has a greatest root. -/
theorem IsFiniteType.exists_isGreatest_roots (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    ∃ θ, IsGreatest C.roots θ := by
  classical
  obtain ⟨i⟩ := hind.1
  exact hC.exists_isGreatest_of_stable hind ⟨_, C.single_mem_roots i⟩ subset_rfl
    fun i _ hβ => C.rootReflection_mem_roots i hβ

/-- An indecomposable datum of finite type has a greatest short root. -/
theorem IsFiniteType.exists_isGreatest_shortRoots (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) : ∃ φ, IsGreatest C.shortRoots φ := by
  classical
  have : Nonempty I := hind.1
  obtain ⟨i₀, hmin⟩ := Finite.exists_min C.d
  refine hC.exists_isGreatest_of_stable hind ⟨Pi.single i₀ 1, C.single_mem_roots i₀, ?_⟩
    (fun _ h => h.1) fun i β hβ => ⟨C.rootReflection_mem_roots i hβ.1, fun γ hγ => ?_⟩
  · intro γ hγ
    obtain ⟨j, hj⟩ := C.exists_rootNorm_eq_of_mem_roots hγ
    rw [rootNorm_single, hj]
    have := hmin j
    omega
  · rw [rootNorm_rootReflection]
    exact hβ.2 γ hγ

/-- The highest root of an indecomposable datum of finite type is its greatest root. -/
theorem IsFiniteType.isGreatest_highestRoot (hC : C.IsFiniteType) (hind : C.IsIndecomposable) :
    IsGreatest C.roots C.highestRoot :=
  isGreatest_greatestRoot (hC.exists_isGreatest_roots hind)

/-- The highest short root of an indecomposable datum of finite type is its greatest short
root. -/
theorem IsFiniteType.isGreatest_highestShortRoot (hC : C.IsFiniteType)
    (hind : C.IsIndecomposable) : IsGreatest C.shortRoots C.highestShortRoot :=
  isGreatest_greatestRoot (hC.exists_isGreatest_shortRoots hind)

end CartanDatum

end QuantumGroup
