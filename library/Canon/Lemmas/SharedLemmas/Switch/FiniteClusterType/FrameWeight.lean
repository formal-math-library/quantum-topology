import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.ColumnFrame
import Mathlib.Algebra.Order.Ring.GeomSum

/-!
# The number of frames

There are finitely many frames of roots of a Cartan datum of finite type, and a bounded weight of
the columns increases under each mutation at a positive column.
-/

open Cluster Finset QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [DecidableEq ι] [Fintype ι] {r : ι → ℕ} {C : CartanDatum ι}
  (hC : C.IsFiniteType)
include hC

/-- Some bounded weight of the columns increases under each mutation of a frame at a positive
column. -/
theorem exists_weight (hr : r.Injective) :
    ∃ (μ : (ι → ι → ℤ) → ℕ) (N : ℕ), (∀ B c, Frame r C B c → μ c ≤ N) ∧
      ∀ B c k, Frame r C B c → 0 ≤ c k → μ c < μ (columnMutation B k c) := by
  classical
  obtain ⟨key, hkey⟩ := exists_isRootKey hr hC
  set S := hC.finite_roots.toFinset
  set K := S.sup key + 1
  let idx : (ι → ℤ) → ℕ := fun v => if 0 ≤ v then key v else K + key (-v)
  have hneg : ∀ v ∈ C.roots, ¬ 0 ≤ v → -v ∈ C.positiveRoots := fun v hv hv' =>
    ⟨C.neg_mem_roots hv, (nonneg_neg_iff hC hv).2 hv'⟩
  have hK : ∀ v ∈ C.roots, key v < K := fun v hv =>
    Nat.lt_succ_of_le (le_sup (by simpa [S] using hv))
  have hidx : ∀ v ∈ C.roots, idx v < 2 * K := fun v hv => by
    have := hK v hv
    have := hK (-v) (C.neg_mem_roots hv)
    simp only [idx]
    split_ifs <;> omega
  have hinj : ∀ v ∈ C.roots, ∀ w ∈ C.roots, idx v = idx w → v = w := by
    intro v hv w hw e
    have h1 := hK v hv
    have h2 := hK w hw
    simp only [idx] at e
    split_ifs at e with hp hq hq
    · exact (hkey v ⟨hv, hp⟩ w ⟨hw, hq⟩).1 e
    · omega
    · omega
    · exact neg_injective ((hkey _ (hneg v hv hp) _ (hneg w hw hq)).1 (by omega))
  have hsum : ∀ B c (T : Finset ι) (E : ℕ), Frame r C B c → (∀ j ∈ T, idx (c j) < E) →
      ∑ j ∈ T, 2 ^ idx (c j) < 2 ^ E := by
    intro B c T E h hT
    have hinjOn : Set.InjOn (fun j => idx (c j)) T := fun a _ b _ e => by
      by_contra hab
      exact (h.ne_and_ne_neg hab 0).1 (by simp [hinj _ (h.root a) _ (h.root b) e])
    rw [← sum_image (f := fun x => 2 ^ x) hinjOn]
    refine lt_of_le_of_lt (sum_le_sum_of_subset (t := range E) ?_) ?_
    · intro x hx
      obtain ⟨j, hj, rfl⟩ := mem_image.1 hx
      exact mem_range.2 (hT j hj)
    · exact Nat.geomSum_lt le_rfl (fun x hx => mem_range.1 hx)
  refine ⟨fun c => ∑ j, 2 ^ idx (c j), 2 ^ (2 * K),
    fun B c h => (hsum B c univ _ h fun j _ => hidx _ (h.root j)).le, fun B c k h hk => ?_⟩
  have hne : ∀ j, j ≠ k → columnMutation B k c j = c j + max (B k j) 0 • c k := fun j hj =>
    columnMutation_of_nonneg B c hk hj
  set T : Finset ι := univ.filter fun j => j = k ∨ 0 < max (B k j) 0
  show ∑ j, 2 ^ idx (c j) < ∑ j, 2 ^ idx (columnMutation B k c j)
  rw [← sum_filter_add_sum_filter_not univ (fun j => j = k ∨ 0 < max (B k j) 0),
    ← sum_filter_add_sum_filter_not univ (fun j => j = k ∨ 0 < max (B k j) 0)
      (fun j => 2 ^ idx (columnMutation B k c j))]
  refine add_lt_add_of_lt_of_le ?_ (le_of_eq <| sum_congr rfl fun j hj => ?_)
  · have hnk : ¬ 0 ≤ -c k := fun h' => (nonneg_neg_iff hC (h.root k)).1 h' hk
    have hidxk : idx (-c k) = K + key (c k) := by
      simp only [idx, if_neg hnk, neg_neg]
    refine lt_of_lt_of_le (hsum B c T (K + key (c k)) h fun j hj => ?_) ?_
    · have := hK _ (h.root j)
      simp only [idx]
      split_ifs with hp
      · omega
      · have hj' := (mem_filter.1 hj).2
        rcases eq_or_ne j k with rfl | hjk
        · exact absurd hk hp
        · have := (h.key_moved hC hr hkey hk hjk (hj'.resolve_left hjk) hp).1
          omega
    · rw [← hidxk, ← columnMutation_self B k c]
      exact single_le_sum (f := fun j => 2 ^ idx (columnMutation B k c j))
        (fun _ _ => Nat.zero_le _) (mem_filter.2 ⟨mem_univ _, Or.inl rfl⟩)
  · obtain ⟨h1, h2⟩ := not_or.1 (mem_filter.1 hj).2
    rw [hne j h1, le_antisymm (not_lt.1 h2) (le_max_right _ _), zero_smul, add_zero]

variable (r) in
/-- There are finitely many frames. -/
theorem finite_setOf_frame :
    {p : Matrix ι ι ℤ × (ι → ι → ℤ) | Frame r C p.1 p.2}.Finite := by
  refine Set.Finite.of_finite_image (f := Prod.snd) ?_ ?_
  · refine (Set.Finite.pi' fun _ : ι => hC.finite_roots).subset ?_
    rintro _ ⟨p, hp, rfl⟩ j
    exact hp.root j
  · rintro ⟨B₁, c₁⟩ h₁ ⟨B₂, c₂⟩ h₂ (rfl : c₁ = c₂)
    exact Prod.ext (h₁.matrix_unique h₂) rfl

end SharedLemmas.ClusterType
