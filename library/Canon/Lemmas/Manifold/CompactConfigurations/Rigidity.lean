/-
Points of strata are determined by their directions.
-/
import Canon.Lemmas.Manifold.CompactConfigurations.Directions

/-!
# Points of strata are determined by their directions

The family and the screens of a point of a stratum are determined by the directions of the points of
each set of coinciding points: the screen of the smallest set of the family that contains them, up
to translations and scalings.

## Main results

* `Manifold.IsStratumPoint.sets_eq`: the family.
* `Manifold.IsStratumPoint.screen_eq`: the screens.
-/

open Set Jacobi.PointClusters

noncomputable section

namespace Manifold.IsStratumPoint

variable {m : ℕ} {M : Type*} {𝒮 𝒮' : Finset (Finset (Fin m))} {x : Fin m → M}
  {u : ↥𝒮 → Fin m → E3} {u' : ↥𝒮' → Fin m → E3}

/-- The directions of the points of each set are the same for two families with screens. -/
def SameDirections (u : ↥𝒮 → Fin m → E3) (u' : ↥𝒮' → Fin m → E3) : Prop :=
  ∀ (A : Finset (Fin m)) (T : ↥𝒮) (T' : ↥𝒮'), 2 ≤ A.card →
    A ⊆ T.1 → (∀ R ∈ 𝒮, A ⊆ R → T.1 ⊆ R) → A ⊆ T'.1 → (∀ R ∈ 𝒮', A ⊆ R → T'.1 ⊆ R) →
      ∀ k ∈ A, ∃ r : ℝ, 0 < r ∧ ∀ i ∈ A, u' T' i - u' T' k = r • (u T i - u T k)

theorem SameDirections.symm (H : SameDirections u u') : SameDirections u' u := by
  intro A T' T hA hT' hm' hT hm k hk
  obtain ⟨r, hr, h⟩ := H A T T' hA hT hm hT' hm' k hk
  exact ⟨r⁻¹, inv_pos.2 hr, fun i hi => by rw [h i hi, inv_smul_smul₀ hr.ne']⟩

variable (h : IsStratumPoint 𝒮 x u) (h' : IsStratumPoint 𝒮' x u')

include h h'

theorem mem_of_sameDirections (H : SameDirections u u') {S : Finset (Fin m)} (hS : S ∈ 𝒮) :
    S ∈ 𝒮' := by
  have hc := h.two_le_card S hS
  obtain ⟨T', hT', hmin'⟩ := h'.exists_smallest hc fun i hi j hj =>
    (h.eq_iff i j).2 (Or.inr ⟨S, hS, hi, hj⟩)
  by_contra hn
  obtain ⟨l, hl, hlS⟩ := Finset.exists_of_ssubset (hT'.ssubset_of_ne fun e => hn (e ▸ T'.2))
  have hA : insert l S ⊆ T'.1 := Finset.insert_subset hl hT'
  have hAc : 2 ≤ (insert l S).card := hc.trans (Finset.card_le_card (Finset.subset_insert l S))
  obtain ⟨T, hT, hmin⟩ := h.exists_smallest hAc fun i hi j hj =>
    (h'.eq_iff i j).2 (Or.inr ⟨T'.1, T'.2, hA hi, hA hj⟩)
  obtain ⟨k, hk⟩ : S.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨i, hi, hne⟩ := h'.exists_screen_ne hT' hmin' hc hk
  obtain ⟨r, -, hr⟩ := H _ T T' hAc hT hmin hA (fun R hR hAR =>
    hmin' R hR ((Finset.subset_insert l S).trans hAR)) k (Finset.mem_insert_of_mem hk)
  have hST : S ⊂ T.1 := ((Finset.subset_insert l S).trans hT).ssubset_of_ne fun e =>
    hlS (e ▸ hT (Finset.mem_insert_self l S))
  refine hne (sub_eq_zero.1 ?_)
  rw [hr i (Finset.mem_insert_of_mem hi), h.constant T S hS hST i hi k hk, sub_self, smul_zero]

/-- **The family** is determined by the directions. -/
theorem sets_eq (H : SameDirections u u') : 𝒮 = 𝒮' :=
  Finset.Subset.antisymm (fun _ => h.mem_of_sameDirections h' H)
    fun _ => h'.mem_of_sameDirections h H.symm

omit h h'

/-- **The screens** are determined by the directions. -/
theorem screen_eq {v : ↥𝒮 → Fin m → E3} (h : IsStratumPoint 𝒮 x u) (h' : IsStratumPoint 𝒮 x v)
    (H : SameDirections u v) : u = v := by
  funext S
  have hc := h.two_le_card S.1 S.2
  obtain ⟨k, hk⟩ : S.1.Nonempty := Finset.card_pos.1 (by omega)
  obtain ⟨r, hr, hi⟩ := H S.1 S S hc Finset.Subset.rfl (fun _ _ => id) Finset.Subset.rfl
    (fun _ _ => id) k hk
  have h1 : v S k = r • u S k := by
    have h2 := Finset.sum_congr rfl hi
    rw [Finset.sum_sub_distrib, ← Finset.smul_sum, Finset.sum_sub_distrib, h.sum_eq_zero,
      h'.sum_eq_zero, Finset.sum_const, Finset.sum_const, zero_sub, zero_sub, smul_neg, neg_inj,
      ← Nat.cast_smul_eq_nsmul ℝ, ← Nat.cast_smul_eq_nsmul ℝ, smul_comm] at h2
    exact smul_right_injective _ (Nat.cast_ne_zero.2 (by omega : S.1.card ≠ 0)) h2
  have h3 : ∀ i ∈ S.1, v S i = r • u S i := fun i hi' => by
    have h2 := hi i hi'
    rwa [smul_sub, ← h1, sub_left_inj] at h2
  have h4 : r = 1 := by
    have h5 := h'.norm_eq_one S
    rw [Finset.sum_congr rfl fun i hi => by rw [h3 i hi, norm_smul, mul_pow], ← Finset.mul_sum,
      h.norm_eq_one, mul_one, Real.norm_eq_abs, sq_abs] at h5
    nlinarith
  funext i
  by_cases hi' : i ∈ S.1
  · rw [h3 i hi', h4, one_smul]
  · rw [h.eq_zero S i hi', h'.eq_zero S i hi']

end Manifold.IsStratumPoint

end
