import Mathlib.Algebra.Module.Projective
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.FreeModule.Finite.Basic
import Mathlib.LinearAlgebra.FreeModule.PID
import Mathlib.RingTheory.Int.Basic
import Mathlib.Tactic.LinearCombination

/-!
# Parry's lemma: all types give torsion

A finite set of integer vectors, each with absolute sum at least two, such that every vector of
signs agrees or disagrees with one of them in every coordinate, has a subset spanning a lattice
that is not saturated.

The proof takes a real point at which every vector takes a value within a half of half its sum,
pushes it until the set of extreme values is maximal, and replaces it by an integer point with
the same values. Twice this point minus one has odd entries and pairs with every vector to `-1`,
`0` or `1`, so its signs are a type that no vector represents.

## Main results

* `Canon.exists_span_not_saturated_of_allTypes`
-/

namespace Canon

open Matrix

variable {ι : Type*} [Fintype ι]

/-- A functional with integer values on a set spanning a saturated sublattice has the values of an
integer point on that set. -/
private theorem exists_int_point (T : Finset (ι → ℤ))
    (hsat : ∀ v : ι → ℤ, ∀ k : ℤ, k ≠ 0 → k • v ∈ Submodule.span ℤ (T : Set (ι → ℤ)) →
      v ∈ Submodule.span ℤ (T : Set (ι → ℤ)))
    (x : ι → ℝ) (hx : ∀ t ∈ T, ∃ c : ℤ, (fun i => (t i : ℝ)) ⬝ᵥ x = c) :
    ∃ z : ι → ℤ, ∀ t ∈ T, (fun i => (t i : ℝ)) ⬝ᵥ x = ((t ⬝ᵥ z : ℤ) : ℝ) := by
  classical
  set L := Submodule.span ℤ (T : Set (ι → ℤ))
  let f : (ι → ℤ) →ₗ[ℤ] ℝ :=
    { toFun := fun v => (fun i => (v i : ℝ)) ⬝ᵥ x
      map_add' := fun v w => by simp [dotProduct, add_mul, Finset.sum_add_distrib]
      map_smul' := fun k v => by simp [dotProduct, Finset.mul_sum, mul_assoc] }
  have hf : ∀ v ∈ L, ∃ c : ℤ, f v = c := fun v hv => by
    induction hv using Submodule.span_induction with
    | mem t ht => exact hx t ht
    | zero => exact ⟨0, by simp⟩
    | add v w _ _ hv hw =>
      obtain ⟨c, hc⟩ := hv
      obtain ⟨d, hd⟩ := hw
      exact ⟨c + d, by simp [hc, hd]⟩
    | smul k v _ hv =>
      obtain ⟨c, hc⟩ := hv
      exact ⟨k * c, by rw [map_smul, hc, zsmul_eq_mul]; push_cast; ring⟩
  have : Module.IsTorsionFree ℤ ((ι → ℤ) ⧸ L) := by
    refine Module.isTorsionFree_iff_smul_eq_zero.2 fun k q h => ?_
    induction q using Submodule.Quotient.induction_on with
    | _ v =>
      rw [← Submodule.Quotient.mk_smul, Submodule.Quotient.mk_eq_zero] at h
      rw [Submodule.Quotient.mk_eq_zero]
      rcases eq_or_ne k 0 with rfl | hk
      · exact .inl rfl
      · exact .inr (hsat v k hk h)
  have : Module.Free ℤ ((ι → ℤ) ⧸ L) := Module.free_of_finite_type_torsion_free'
  obtain ⟨s, hs⟩ := Module.projective_lifting_property L.mkQ LinearMap.id L.mkQ_surjective
  -- the part of a vector in the sublattice
  let p : (ι → ℤ) →ₗ[ℤ] (ι → ℤ) := LinearMap.id - s.comp L.mkQ
  have hp : ∀ v, p v ∈ L := fun v => by
    rw [← Submodule.Quotient.mk_eq_zero]
    have := DFunLike.congr_fun hs (Submodule.Quotient.mk v)
    simp only [LinearMap.comp_apply, Submodule.mkQ_apply, LinearMap.id_apply] at this
    simp [p, this]
  have hpL : ∀ v ∈ L, p v = v := fun v hv => by
    simp [p, (Submodule.Quotient.mk_eq_zero L).2 hv]
  choose z hz using fun i : ι => hf _ (hp (Pi.single i 1))
  refine ⟨z, fun t ht => ?_⟩
  have e : t = ∑ i, t i • (Pi.single i 1 : ι → ℤ) := by
    ext j; simp [Finset.sum_apply, Pi.single_apply]
  calc (fun i => (t i : ℝ)) ⬝ᵥ x = f t := rfl
    _ = f (p t) := by rw [hpL t (Submodule.subset_span ht)]
    _ = f (p (∑ i, t i • (Pi.single i 1 : ι → ℤ))) := by rw [← e]
    _ = ((t ⬝ᵥ z : ℤ) : ℝ) := by
      simp only [map_sum, map_smul, hz]
      simp [dotProduct, zsmul_eq_mul]

/-- Parry's lemma: if every vector of signs agrees or disagrees entry by entry with one of finitely
many integer vectors of absolute sum at least two, some of these vectors span a sublattice with
torsion in the quotient. -/
theorem exists_span_not_saturated_of_allTypes (S : Finset (ι → ℤ))
    (hnorm : ∀ r ∈ S, 2 ≤ ∑ i, |r i|)
    (htypes : ∀ τ : ι → ℤˣ, ∃ r ∈ S,
      (∀ i, 0 ≤ (τ i : ℤ) * r i) ∨ ∀ i, (τ i : ℤ) * r i ≤ 0) :
    ∃ T ⊆ S, ∃ v : ι → ℤ, ∃ k : ℤ, k ≠ 0 ∧ k • v ∈ Submodule.span ℤ (T : Set (ι → ℤ)) ∧
      v ∉ Submodule.span ℤ (T : Set (ι → ℤ)) := by
  classical
  by_contra! hsat
  -- the value of a vector at a real point, and its bounds
  let val : (ι → ℤ) → (ι → ℝ) → ℝ := fun r x => (fun i => (r i : ℝ)) ⬝ᵥ x
  let lo : (ι → ℤ) → ℤ := fun r => ⌊((∑ i, r i : ℤ) : ℝ) / 2⌋
  let hi : (ι → ℤ) → ℤ := fun r => ⌈((∑ i, r i : ℤ) : ℝ) / 2⌉
  let A : Set (ι → ℝ) := {x | ∀ r ∈ S, (lo r : ℝ) ≤ val r x ∧ val r x ≤ hi r}
  let tight : (ι → ℝ) → Finset (ι → ℤ) := fun x =>
    S.filter fun r => val r x = lo r ∨ val r x = hi r
  have hA : (fun _ => (1 / 2 : ℝ)) ∈ A := fun r _ => by
    have e : val r (fun _ => (1 / 2 : ℝ)) = ((∑ i, r i : ℤ) : ℝ) / 2 := by
      simp only [val, dotProduct, Int.cast_sum]
      rw [← Finset.sum_mul, mul_one_div]
    rw [e]
    exact ⟨Int.floor_le _, Int.le_ceil _⟩
  obtain ⟨x, hxA, hmax⟩ : ∃ x ∈ A, ∀ y ∈ A, (tight y).card ≤ (tight x).card := by
    let P : ℕ → Prop := fun k => ∃ y ∈ A, (tight y).card = k
    obtain ⟨x, hx, hk⟩ : P (Nat.findGreatest P S.card) :=
      Nat.findGreatest_spec (m := (tight fun _ => (1 / 2 : ℝ)).card) (Finset.card_filter_le _ _)
        ⟨_, hA, rfl⟩
    exact ⟨x, hx, fun y hy =>
      hk ▸ Nat.le_findGreatest (Finset.card_filter_le _ _) ⟨y, hy, rfl⟩⟩
  have hval : ∀ r x d (s : ℝ), val r (x + s • d) = val r x + s * val r d := fun r x d s => by
    simp only [val, dotProduct_add, dotProduct_smul, smul_eq_mul]
  -- no direction keeps the tight vectors and moves another one
  have hdir : ∀ d : ι → ℝ, (∀ t ∈ tight x, val t d = 0) → ∀ r ∈ S, val r d = 0 := by
    intro d hd r hr
    by_contra hrd
    set M := S.filter fun q => val q d ≠ 0
    let room : (ι → ℤ) → ℝ := fun q =>
      if 0 < val q d then (hi q - val q x) / val q d else (lo q - val q x) / val q d
    obtain ⟨q, hqM, hqmin⟩ := Finset.exists_min_image M room ⟨r, by simp [M, hr, hrd]⟩
    have hroom : ∀ p ∈ M, 0 ≤ room p := fun p hp => by
      obtain ⟨hpS, hpd⟩ := Finset.mem_filter.1 hp
      rcases lt_or_gt_of_ne hpd with h | h
      · simp only [room, if_neg h.not_gt]
        exact div_nonneg_of_nonpos (by linarith [(hxA p hpS).1]) h.le
      · simp only [room, if_pos h]
        exact div_nonneg (by linarith [(hxA p hpS).2]) h.le
    have hs := hroom q hqM
    have hyA : x + room q • d ∈ A := fun p hpS => by
      rw [hval]
      by_cases hpd : val p d = 0
      · simpa [hpd] using hxA p hpS
      have hle := hqmin p (by simp [M, hpS, hpd])
      obtain ⟨h₁, h₂⟩ := hxA p hpS
      rcases lt_or_gt_of_ne hpd with h | h
      · have e : room p * val p d = lo p - val p x := by
          simp only [room, if_neg h.not_gt]; field_simp
        exact ⟨by nlinarith, by nlinarith⟩
      · have e : room p * val p d = hi p - val p x := by
          simp only [room, if_pos h]; field_simp
        exact ⟨by nlinarith, by nlinarith⟩
    obtain ⟨hqS, hqd⟩ := Finset.mem_filter.1 hqM
    have hq : q ∈ tight (x + room q • d) := by
      refine Finset.mem_filter.2 ⟨hqS, ?_⟩
      rw [hval]
      by_cases h : 0 < val q d
      · right; simp only [room, if_pos h]; field_simp; ring
      · left; simp only [room, if_neg h]; field_simp; ring
    have hsub : tight x ⊂ tight (x + room q • d) := by
      refine ⟨fun t ht => Finset.mem_filter.2 ⟨(Finset.mem_filter.1 ht).1, ?_⟩,
        fun h => hqd (hd q (h hq))⟩
      rw [hval, hd t ht, mul_zero, add_zero]
      exact (Finset.mem_filter.1 ht).2
    exact (hmax _ hyA).not_gt (Finset.card_lt_card hsub)
  -- an integer point with the same values
  obtain ⟨z, hz⟩ := exists_int_point (tight x)
    (fun v k hk h => hsat _ (Finset.filter_subset _ _) v k hk h) x fun t ht => by
      rcases (Finset.mem_filter.1 ht).2 with h | h <;> exact ⟨_, h⟩
  have hzval : ∀ r, ((r ⬝ᵥ z : ℤ) : ℝ) = val r fun i => (z i : ℝ) := fun r => by
    simp [val, dotProduct]
  have hzA : ∀ r ∈ S, lo r ≤ r ⬝ᵥ z ∧ r ⬝ᵥ z ≤ hi r := fun r hr => by
    have h := hdir (x - fun i => (z i : ℝ)) (fun t ht => by
      simp only [val, dotProduct_sub]
      rw [sub_eq_zero]
      exact (hz t ht).trans (hzval t)) r hr
    simp only [val, dotProduct_sub, sub_eq_zero] at h
    obtain ⟨h₁, h₂⟩ := hxA r hr
    simp only [val] at h₁ h₂
    have e := hzval r
    simp only [val] at e
    rw [h, ← e] at h₁ h₂
    exact ⟨Int.cast_le.1 h₁, Int.cast_le.1 h₂⟩
  -- the signs of `2 z - 1` are a type that no vector represents
  let τ : ι → ℤˣ := fun i => if 1 ≤ z i then 1 else -1
  obtain ⟨r, hr, h⟩ := htypes τ
  have hτ : ∀ i, |r i| ≤ |r i * (2 * z i - 1)| := fun i => by
    rw [abs_mul]
    exact le_mul_of_one_le_right (abs_nonneg _) (Int.one_le_abs (by omega))
  have hsum : ∑ i, r i * (2 * z i - 1) = 2 * (r ⬝ᵥ z) - ∑ i, r i := by
    simp only [dotProduct, Finset.mul_sum, ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun i _ => by ring
  have hbound : |∑ i, r i * (2 * z i - 1)| ≤ 1 := by
    obtain ⟨h₁, h₂⟩ := hzA r hr
    simp only [lo, hi] at h₁ h₂
    have k₁ : ((∑ i, r i : ℤ) : ℝ) / 2 < (r ⬝ᵥ z : ℤ) + 1 :=
      lt_of_lt_of_le (Int.lt_floor_add_one _) (by exact_mod_cast Int.add_le_add_right h₁ 1)
    have k₂ : ((r ⬝ᵥ z : ℤ) : ℝ) < ((∑ i, r i : ℤ) : ℝ) / 2 + 1 :=
      lt_of_le_of_lt (by exact_mod_cast h₂) (Int.ceil_lt_add_one _)
    rw [hsum, abs_le]
    constructor
    · have : ((∑ i, r i : ℤ) : ℝ) < ((2 * (r ⬝ᵥ z) + 2 : ℤ) : ℝ) := by push_cast at *; linarith
      have := Int.cast_lt.1 this
      omega
    · have : ((2 * (r ⬝ᵥ z) : ℤ) : ℝ) < (((∑ i, r i) + 2 : ℤ) : ℝ) := by push_cast at *; linarith
      have := Int.cast_lt.1 this
      omega
  have hsign : ∀ i, 0 ≤ (τ i : ℤ) * (2 * z i - 1) ∧ (τ i : ℤ) * τ i = 1 := fun i => by
    by_cases hi : 1 ≤ z i <;> simp [τ, hi] <;> omega
  have habs : |∑ i, r i * (2 * z i - 1)| = ∑ i, |r i * (2 * z i - 1)| := by
    have key : ∀ i, r i * (2 * z i - 1) = ((τ i : ℤ) * r i) * ((τ i : ℤ) * (2 * z i - 1)) :=
      fun i => by linear_combination -(r i * (2 * z i - 1)) * (hsign i).2
    rcases h with h | h
    · have hn : ∀ i, 0 ≤ r i * (2 * z i - 1) := fun i => key i ▸ mul_nonneg (h i) (hsign i).1
      rw [abs_of_nonneg (Finset.sum_nonneg fun i _ => hn i)]
      exact Finset.sum_congr rfl fun i _ => (abs_of_nonneg (hn i)).symm
    · have hn : ∀ i, r i * (2 * z i - 1) ≤ 0 := fun i =>
        key i ▸ mul_nonpos_of_nonpos_of_nonneg (h i) (hsign i).1
      rw [abs_of_nonpos (Finset.sum_nonpos fun i _ => hn i), ← Finset.sum_neg_distrib]
      exact Finset.sum_congr rfl fun i _ => (abs_of_nonpos (hn i)).symm
  have h₂ := (hnorm r hr).trans (Finset.sum_le_sum fun i _ => hτ i)
  omega

end Canon
