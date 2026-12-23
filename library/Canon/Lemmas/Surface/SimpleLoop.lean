/-
Compact connected sets around the origin meet their rotations of finite order.
-/
import Mathlib.Topology.Connected.LocallyConnected
import Mathlib.Topology.Connected.Clopen
import Mathlib.Topology.Homeomorph.Lemmas
import Mathlib.Topology.Order.Compact
import Mathlib.Analysis.Normed.Module.Basic
import Mathlib.Analysis.Normed.Module.Convex
import Mathlib.Analysis.Complex.Basic
import Mathlib.Topology.Algebra.Module.LocallyConvex
import Mathlib.Analysis.LocallyConvex.WithSeminorms

/-!
# A set going around the origin meets its rotations

Let `K` be a compact connected subset of the plane such that the origin lies in a bounded
connected component of the complement of `K`: the set `K` goes around the origin.  Then `K`
meets its image under every homeomorphism of the plane of finite order that fixes the origin,
for instance under every rotation by a root of unity
(`Surface.SimpleLoop.nonempty_inter_image`).

The proof needs no Jordan curve theorem.  If `K` and its image `K'` were disjoint, the
components `U`, `U'` of the origin in the two complements would be nested: this is clear when
`K'` misses `U` or `K` misses `U'`, and otherwise `K'` lies in `U` and `K` lies in `U'`, which is
impossible because a point of `K ∪ K'` farthest from the origin can be joined to infinity
outside the other set.  A homeomorphism of finite order cannot map a set into a proper subset of
itself, so `U = U'`; but the frontier of `U` lies in `K` and that of `U'` in `K'`, so `U` would
be open and closed.
-/

open Set Metric Topology

namespace Surface.SimpleLoop

/-- In a locally connected space, the frontier of a connected component of the complement of a
closed set `K` is contained in `K`. -/
theorem frontier_connectedComponentIn_compl_subset {X : Type*} [TopologicalSpace X]
    [LocallyConnectedSpace X] {K : Set X} (hK : IsClosed K) (x : X) :
    frontier (connectedComponentIn Kᶜ x) ⊆ K := by
  intro y hy
  by_contra hyK
  have hopen : IsOpen (connectedComponentIn Kᶜ x) := hK.isOpen_compl.connectedComponentIn
  rw [frontier, hopen.interior_eq] at hy
  have hne : (connectedComponentIn Kᶜ x).Nonempty := by
    by_contra hemp
    rw [not_nonempty_iff_eq_empty] at hemp
    rw [hemp, closure_empty] at hy
    exact hy.1
  have hx : x ∈ Kᶜ := by
    by_contra hx
    rw [connectedComponentIn_eq_empty hx] at hne
    exact not_nonempty_empty hne
  have hpre : IsPreconnected (insert y (connectedComponentIn Kᶜ x)) :=
    isPreconnected_connectedComponentIn.subset_closure (subset_insert _ _)
      (insert_subset hy.1 subset_closure)
  have hsub : insert y (connectedComponentIn Kᶜ x) ⊆ connectedComponentIn Kᶜ x :=
    hpre.subset_connectedComponentIn (mem_insert_of_mem _ (mem_connectedComponentIn hx))
      (insert_subset hyK (connectedComponentIn_subset _ _))
  exact hy.2 (hsub (mem_insert _ _))

/-- A nonempty bounded subset of the plane has a frontier point. -/
theorem frontier_nonempty_of_isBounded {U : Set ℂ} (hne : U.Nonempty)
    (hb : Bornology.IsBounded U) : (frontier U).Nonempty := by
  by_contra h
  rw [not_nonempty_iff_eq_empty, ← isClopen_iff_frontier_eq_empty, isClopen_iff] at h
  rcases h with h | h
  · exact hne.ne_empty h
  · rw [h] at hb
    exact NormedSpace.unbounded_univ ℝ ℂ hb

/-- Let `m` be a point of `A`, different from the origin and at least as far from the origin as
every point of `B`, and let `A` and `B` be disjoint.  Then the connected component of `m` in the
complement of `B` is unbounded: it contains the ray from `m` to infinity. -/
theorem not_isBounded_connectedComponentIn_of_max {A B : Set ℂ} {m : ℂ} (hmA : m ∈ A)
    (hm0 : m ≠ 0) (hmax : ∀ z ∈ B, ‖z‖ ≤ ‖m‖) (hAB : Disjoint A B) {x : ℂ}
    (hm : m ∈ connectedComponentIn Bᶜ x) :
    ¬ Bornology.IsBounded (connectedComponentIn Bᶜ x) := by
  intro hb
  have hm0' : 0 < ‖m‖ := norm_pos_iff.2 hm0
  have hray : IsPreconnected ((fun t : ℝ => (t : ℂ) * m) '' Ici 1) :=
    isPreconnected_Ici.image _ (Continuous.continuousOn (by fun_prop))
  have hrayB : (fun t : ℝ => (t : ℂ) * m) '' Ici 1 ⊆ Bᶜ := by
    rintro _ ⟨t, ht, rfl⟩ hB
    have ht1 : (1 : ℝ) ≤ t := ht
    have hle := hmax _ hB
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (zero_le_one.trans ht1)] at hle
    have ht' : t = 1 := by
      refine le_antisymm ?_ ht1
      by_contra hlt
      rw [not_le] at hlt
      nlinarith
    have hB' : ((t : ℝ) : ℂ) * m ∈ B := hB
    rw [ht', Complex.ofReal_one, one_mul] at hB'
    exact disjoint_left.1 hAB hmA hB'
  have hmray : m ∈ (fun t : ℝ => (t : ℂ) * m) '' Ici 1 :=
    ⟨1, mem_Ici.2 le_rfl, by simp⟩
  have hsub : (fun t : ℝ => (t : ℂ) * m) '' Ici 1 ⊆ connectedComponentIn Bᶜ x := by
    rw [connectedComponentIn_eq hm]
    exact hray.subset_connectedComponentIn hmray hrayB
  obtain ⟨C, hC⟩ := hb.exists_norm_le
  have hmem : ((max 1 ((C + 1) / ‖m‖) : ℝ) : ℂ) * m ∈ connectedComponentIn Bᶜ x :=
    hsub ⟨max 1 ((C + 1) / ‖m‖), mem_Ici.2 (le_max_left _ _), rfl⟩
  have hle := hC _ hmem
  rw [norm_mul, Complex.norm_real,
    Real.norm_of_nonneg (zero_le_one.trans (le_max_left 1 ((C + 1) / ‖m‖)))] at hle
  have h1 : (C + 1) / ‖m‖ * ‖m‖ ≤ max 1 ((C + 1) / ‖m‖) * ‖m‖ :=
    mul_le_mul_of_nonneg_right (le_max_right _ _) hm0'.le
  rw [div_mul_cancel₀ _ hm0'.ne'] at h1
  linarith

/-- **A set going around the origin meets its rotations.**  Let `K` be a compact connected
subset of the plane such that the connected component of the origin in the complement of `K`
is bounded, and let `R` be a homeomorphism of the plane that fixes the origin and has finite
order.  Then `K` meets its image under `R`. -/
theorem nonempty_inter_image {K : Set ℂ} (hK : IsCompact K) (hKc : IsConnected K)
    (h0 : (0 : ℂ) ∉ K) (hU : Bornology.IsBounded (connectedComponentIn Kᶜ 0))
    (R : ℂ ≃ₜ ℂ) (hR0 : R 0 = 0) {d : ℕ} (hd : d ≠ 0) (hRd : ∀ z, R^[d] z = z) :
    (K ∩ R '' K).Nonempty := by
  by_contra hdis
  rw [not_nonempty_iff_eq_empty] at hdis
  have hdisj : Disjoint K (R '' K) := disjoint_iff_inter_eq_empty.2 hdis
  have h0' : (0 : ℂ) ∉ R '' K := by
    rintro ⟨z, hz, hz0⟩
    rw [← hR0] at hz0
    exact h0 (R.injective hz0 ▸ hz)
  have hK' : IsCompact (R '' K) := hK.image R.continuous
  have hKc' : IsConnected (R '' K) := hKc.image _ R.continuous.continuousOn
  -- the two components of the origin
  have hU' : R '' connectedComponentIn Kᶜ 0 = connectedComponentIn (R '' K)ᶜ 0 := by
    rw [R.image_connectedComponentIn h0, hR0, image_compl_eq R.bijective]
  have hUb' : Bornology.IsBounded (connectedComponentIn (R '' K)ᶜ 0) := by
    rw [← hU']
    exact ((hU.isCompact_closure.image R.continuous).isBounded).subset
      (image_mono subset_closure)
  have hopen : IsOpen (connectedComponentIn Kᶜ 0) := hK.isClosed.isOpen_compl.connectedComponentIn
  have hmem : (0 : ℂ) ∈ connectedComponentIn Kᶜ 0 := mem_connectedComponentIn h0
  have hmem' : (0 : ℂ) ∈ connectedComponentIn (R '' K)ᶜ 0 := mem_connectedComponentIn h0'
  -- step 1: the components are nested
  have hnest : connectedComponentIn Kᶜ 0 ⊆ R '' connectedComponentIn Kᶜ 0 ∨
      R '' connectedComponentIn Kᶜ 0 ⊆ connectedComponentIn Kᶜ 0 := by
    rw [hU']
    by_cases h1 : Disjoint (R '' K) (connectedComponentIn Kᶜ 0)
    · left
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hmem
        (fun z hz hzK => disjoint_left.1 h1 hzK hz)
    by_cases h2 : Disjoint K (connectedComponentIn (R '' K)ᶜ 0)
    · right
      exact isPreconnected_connectedComponentIn.subset_connectedComponentIn hmem'
        (fun z hz hzK => disjoint_left.1 h2 hzK hz)
    exfalso
    obtain ⟨y₁, hy₁K, hy₁U⟩ := not_disjoint_iff.1 h1
    obtain ⟨y, hyK, hyU⟩ := not_disjoint_iff.1 h2
    have hK'U : R '' K ⊆ connectedComponentIn Kᶜ 0 := by
      rw [connectedComponentIn_eq hy₁U]
      exact hKc'.isPreconnected.subset_connectedComponentIn hy₁K
        (fun z hz hzK => disjoint_left.1 hdisj hzK hz)
    have hKU' : K ⊆ connectedComponentIn (R '' K)ᶜ 0 := by
      rw [connectedComponentIn_eq hyU]
      exact hKc.isPreconnected.subset_connectedComponentIn hyK
        (fun z hz hzK => disjoint_left.1 hdisj hz hzK)
    obtain ⟨m, hm, hmax⟩ := (hK.union hK').exists_isMaxOn (hKc.nonempty.mono subset_union_left)
      continuous_norm.continuousOn
    have hmax' : ∀ z ∈ K ∪ R '' K, ‖z‖ ≤ ‖m‖ := fun z hz => hmax hz
    rcases hm with hmK | hmK'
    · have hm0 : m ≠ 0 := fun h => h0 (h ▸ hmK)
      exact not_isBounded_connectedComponentIn_of_max hmK hm0
        (fun z hz => hmax' z (Or.inr hz)) hdisj (hKU' hmK) hUb'
    · have hm0 : m ≠ 0 := fun h => h0' (h ▸ hmK')
      exact not_isBounded_connectedComponentIn_of_max hmK' hm0
        (fun z hz => hmax' z (Or.inl hz)) hdisj.symm (hK'U hmK') hU
  -- step 2: finite order forces equality
  have hiter : ∀ k : ℕ, R^[k + 1] '' connectedComponentIn Kᶜ 0 =
      R '' (R^[k] '' connectedComponentIn Kᶜ 0) := by
    intro k
    rw [Function.iterate_succ', image_comp]
  have hid : R^[d] '' connectedComponentIn Kᶜ 0 = connectedComponentIn Kᶜ 0 := by
    ext z
    constructor
    · rintro ⟨w, hw, rfl⟩
      rwa [hRd]
    · intro hz
      exact ⟨z, hz, hRd z⟩
  have hS0 : R^[0] '' connectedComponentIn Kᶜ 0 = connectedComponentIn Kᶜ 0 := by
    rw [Function.iterate_zero, image_id]
  have hS1 : R^[1] '' connectedComponentIn Kᶜ 0 = R '' connectedComponentIn Kᶜ 0 := by
    rw [Function.iterate_one]
  have hd1 : 1 ≤ d := Nat.one_le_iff_ne_zero.2 hd
  have hkey : R '' connectedComponentIn Kᶜ 0 = connectedComponentIn Kᶜ 0 := by
    rcases hnest with h | h
    · have hmono : Monotone fun k : ℕ => R^[k] '' connectedComponentIn Kᶜ 0 := by
        refine monotone_nat_of_le_succ fun k => ?_
        induction k with
        | zero => rw [hS0, hS1]; exact h
        | succ k ih => rw [hiter k, hiter (k + 1)]; exact image_mono ih
      refine Subset.antisymm ?_ h
      have hsub : R^[1] '' connectedComponentIn Kᶜ 0 ⊆ R^[d] '' connectedComponentIn Kᶜ 0 :=
        hmono hd1
      rwa [hS1, hid] at hsub
    · have hanti : Antitone fun k : ℕ => R^[k] '' connectedComponentIn Kᶜ 0 := by
        refine antitone_nat_of_succ_le fun k => ?_
        induction k with
        | zero => rw [hS0, hS1]; exact h
        | succ k ih => rw [hiter k, hiter (k + 1)]; exact image_mono ih
      refine Subset.antisymm h ?_
      have hsub : R^[d] '' connectedComponentIn Kᶜ 0 ⊆ R^[1] '' connectedComponentIn Kᶜ 0 :=
        hanti hd1
      rwa [hS1, hid] at hsub
  -- step 3: the common component would be open and closed
  obtain ⟨y, hy⟩ := frontier_nonempty_of_isBounded ⟨0, hmem⟩ hU
  have hyK : y ∈ K := frontier_connectedComponentIn_compl_subset hK.isClosed 0 hy
  have hyK' : y ∈ R '' K := by
    refine frontier_connectedComponentIn_compl_subset hK'.isClosed 0 ?_
    rw [← hU', hkey]
    exact hy
  have : y ∈ K ∩ R '' K := ⟨hyK, hyK'⟩
  rw [hdis] at this
  exact this

end Surface.SimpleLoop
