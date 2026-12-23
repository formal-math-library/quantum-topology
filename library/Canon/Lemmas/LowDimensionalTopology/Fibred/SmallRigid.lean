/-
The conditions of a rigid splitting at small vertices.
-/
import Canon.Lemmas.LowDimensionalTopology.Fibred.SmallEnds

/-!
# Small vertices of rigid splittings

For each kind of small vertex: a subgroup `Q` that misses the reflections has no torsion, its
and squares in it commute.

## Main results

* `LowDimensionalTopology.Fibred.IsKleinVertex.eq_one_of_pow`, `.commute_sq`.
* `LowDimensionalTopology.Fibred.IsMirroredCusp.eq_one_of_pow`, `.commute_sq`.
* `LowDimensionalTopology.Fibred.IsMoebiusVertex.eq_one_of_pow`, `.commute_sq`.
-/

open LowDimensionalTopology.GraphSystems DihedralGroup Multiplicative

namespace LowDimensionalTopology.Fibred

variable {G : Type*} [Group G] {E Q : Subgroup G}

/-- An element outside a subgroup of index two carries everything outside into it. -/
theorem mem_or_inv_mul_mem_of_index_two (hE : E.index = 2) {g : G} (hg : g ∉ E) (k : G) :
    k ∈ E ∨ g⁻¹ * k ∈ E :=
  or_iff_not_imp_left.2 fun hk =>
    (Subgroup.mul_mem_iff_of_index_two hE).2 (iff_of_false (fun h => hg (inv_mem_iff.1 h)) hk)

namespace IsKleinVertex

variable {a t : G}

/-- The square of an element outside the edge group is an odd power of the square of `t`. -/
theorem exists_sq_eq (h : IsKleinVertex E a t) {x : G} (hx : x ∉ E) :
    ∃ k : ℤ, x * x = (t * t) ^ (2 * k + 1) := by
  obtain ⟨m, n, hmn⟩ :=
    (h.basis.mem_iff _).1 (mul_inv_mem_of_index_two h.index_eq h.not_mem hx)
  refine ⟨n, ?_⟩
  calc x * x = x * t⁻¹ * (t * (x * t⁻¹) * t⁻¹) * (t * t) := by group
    _ = _ := by
      rw [hmn, h.conj_apply, h.basis.pow_mul_pow, add_neg_cancel, zpow_zero, one_mul, two_mul,
        zpow_add_one]

/-- **A Klein vertex has no torsion.** -/
theorem eq_one_of_pow (h : IsKleinVertex E a t) {x : G} {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) :
    x = 1 := by
  by_cases hxE : x ∈ E
  · obtain ⟨i, j, rfl⟩ := (h.basis.mem_iff x).1 hxE
    rw [(h.basis.commute.zpow_zpow i j).mul_pow, ← zpow_natCast, ← zpow_natCast, ← zpow_mul,
      ← zpow_mul] at hx
    obtain ⟨hi, hj⟩ := h.basis.eq_zero _ _ hx
    rw [(mul_eq_zero.1 hi).resolve_right (by omega), (mul_eq_zero.1 hj).resolve_right (by omega),
      zpow_zero, zpow_zero, one_mul]
  · obtain ⟨k, hk⟩ := h.exists_sq_eq hxE
    have e : a ^ (0 : ℤ) * (t * t) ^ ((2 * k + 1) * n) = 1 := by
      rw [zpow_zero, one_mul, zpow_mul, ← hk, zpow_natCast, (Commute.refl x).mul_pow, hx, one_mul]
    have := (mul_eq_zero.1 (h.basis.eq_zero _ _ e).2).resolve_right (by omega)
    omega

/-- **Squares at a Klein vertex commute.** -/
theorem commute_sq (h : IsKleinVertex E a t) (x y : G) : Commute (x * x) (y * y) :=
  h.basis.commute_of_mem (Subgroup.mul_self_mem_of_index_two h.index_eq x)
    (Subgroup.mul_self_mem_of_index_two h.index_eq y)

end IsKleinVertex

namespace IsMirroredCusp

variable {ι : TorusEnd →* G} {r : G}

/-- The edge group of a mirrored cusp is commutative. -/
theorem commute_of_mem {x y : G} (hx : x ∈ ι.range) (hy : y ∈ ι.range) : Commute x y := by
  obtain ⟨u, rfl⟩ := hx
  obtain ⟨v, rfl⟩ := hy
  exact (Commute.all u v).map ι

/-- **Away from the reflection a mirrored cusp has no torsion.** -/
theorem eq_one_of_pow (h : IsMirroredCusp ι.range r) (hι : Function.Injective ι) (hr : r ∉ Q)
    {x : G} (hxQ : x ∈ Q) {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  have hE : ∀ z ∈ ι.range, ∀ k : ℕ, 0 < k → z ^ k = 1 → z = 1 := by
    rintro _ ⟨v, rfl⟩ k hk e
    rw [← map_pow, ← map_one ι] at e
    have e' := congrArg toAdd (hι e)
    simp only [toAdd_pow, toAdd_one] at e'
    rw [toAdd.injective (((smul_eq_zero.1 e').resolve_left (by omega)).trans toAdd_one.symm),
      map_one]
  by_cases hxE : x ∈ ι.range
  · exact hE x hxE n hn hx
  · have hmem := mul_inv_mem_of_index_two h.index_eq h.not_mem hxE
    have hrr : r⁻¹ = r := inv_eq_of_mul_eq_one_right h.sq_eq_one
    have hsq : x * x = x * r⁻¹ * (x * r⁻¹) := by
      calc x * x = x * r⁻¹ * (r * (x * r⁻¹) * r⁻¹) * (r * r) := by group
        _ = _ := by rw [(h.commute _ hmem).eq, mul_inv_cancel_right, h.sq_eq_one, mul_one]
    have e : x * r⁻¹ = 1 := hE _ hmem (2 * n) (by omega) <| by
      rw [pow_mul, sq, ← hsq, (Commute.refl x).mul_pow, hx, one_mul]
    exact absurd (mul_inv_eq_one.1 e ▸ hxQ) hr

/-- **Squares at a mirrored cusp commute.** -/
theorem commute_sq (h : IsMirroredCusp ι.range r) (x y : G) : Commute (x * x) (y * y) :=
  commute_of_mem (Subgroup.mul_self_mem_of_index_two h.index_eq x)
    (Subgroup.mul_self_mem_of_index_two h.index_eq y)

end IsMirroredCusp

namespace IsMoebiusVertex

variable {ι : AnnulusEnd →* G} {g : G}

/-- The translations of the annular model commute. -/
theorem commute_translation (s t : Multiplicative ℤ) (i j : ZMod 0) :
    Commute (ι (s, r i)) (ι (t, r j)) :=
  Commute.map (show Commute ((s, r i) : AnnulusEnd) (t, r j) by
    rw [commute_iff_eq]
    simp [mul_comm, add_comm]) ι

/-- The square of every element is a translation of the end. -/
theorem exists_sq_eq (h : IsMoebiusVertex ι g) (x : G) :
    ∃ t i, x * x = ι (t, r i) ∧ (x ∉ ι.range → t.toAdd % 2 = 1) := by
  by_cases hx : x ∈ ι.range
  · obtain ⟨⟨t, i | i⟩, rfl⟩ := hx
    · exact ⟨t * t, i + i, by rw [← map_mul]; simp, fun e => absurd ⟨_, rfl⟩ e⟩
    · exact ⟨t * t, 0, by rw [← map_mul]; simp, fun e => absurd ⟨_, rfl⟩ e⟩
  · obtain ⟨⟨t, y⟩, hy⟩ := mul_inv_mem_of_index_two h.index_eq h.not_mem hx
    have e : x * x = ι ((t, y) * annulusMap 1 (-1) (t, y) * (ofAdd 1, 1)) := by
      rw [map_mul, map_mul, hy, ← h.conj, hy, ← h.sq_eq]
      group
    rcases y with i | i
    · refine ⟨t * t * ofAdd 1, i + -i, e.trans ?_, fun _ => ?_⟩
      · simp [annulusMap_apply, pairMap]
      · simp only [toAdd_mul, toAdd_ofAdd]
        omega
    · refine ⟨t * t * ofAdd 1, 1 - i - i, e.trans ?_, fun _ => ?_⟩
      · simp [annulusMap_apply, pairMap]
      · simp only [toAdd_mul, toAdd_ofAdd]
        omega

/-- **Squares at a Moebius vertex commute.** -/
theorem commute_sq (h : IsMoebiusVertex ι g) (x y : G) : Commute (x * x) (y * y) := by
  obtain ⟨s, i, hs, -⟩ := h.exists_sq_eq x
  obtain ⟨t, j, ht, -⟩ := h.exists_sq_eq y
  rw [hs, ht]
  exact commute_translation s t i j

/-- A normal subgroup without the first reflection has no reflection of the end. -/
theorem sr_notMem [hQ : Q.Normal] (h : IsMoebiusVertex ι g) (h0 : ι (1, sr 0) ∉ Q) (i : ZMod 0) :
    ι (1, sr i) ∉ Q := by
  have hrot : ∀ (j k : ZMod 0), ι (1, sr k) ∈ Q → ι (1, sr (k + 2 * j)) ∈ Q := fun j k hk => by
    have e := hQ.conj_mem _ hk (ι (1, r (-j)))
    rw [← map_inv, ← map_mul, ← map_mul,
      show ((1, r (-j)) * (1, sr k) * (1, r (-j))⁻¹ : AnnulusEnd) = (1, sr (k + 2 * j)) by
        simp [Prod.ext_iff]; ring] at e
    exact e
  intro hi
  obtain ⟨n, hn | hn⟩ : ∃ n : ZMod 0, i = 2 * n ∨ i = 2 * n + 1 := Int.even_or_odd' i
  · refine h0 ?_
    have := hrot (-n) i hi
    rwa [hn, show 2 * n + 2 * -n = 0 by ring] at this
  · refine h0 ?_
    have h1 := hrot (-n) i hi
    rw [hn, show 2 * n + 1 + 2 * -n = 1 by ring] at h1
    have e := hQ.conj_mem _ h1 g
    rw [h.conj] at e
    simpa [annulusMap_apply, pairMap] using e

/-- **Away from the reflections a Moebius vertex has no torsion.** -/
theorem eq_one_of_pow [Q.Normal] (h : IsMoebiusVertex ι g) (h0 : ι (1, sr 0) ∉ Q) {x : G}
    (hxQ : x ∈ Q) {n : ℕ} (hn : 0 < n) (hx : x ^ n = 1) : x = 1 := by
  have h2 : (x * x) ^ n = 1 := by rw [(Commute.refl x).mul_pow, hx, one_mul]
  by_cases hxE : x ∈ ι.range
  · obtain ⟨⟨t, y⟩, rfl⟩ := hxE
    rw [← map_pow, ← map_one ι] at hx
    have e := h.injective hx
    have ht : t = 1 := by
      have := congrArg (fun z : AnnulusEnd => z.1.toAdd) e
      simp only [Prod.pow_fst, toAdd_pow, Prod.fst_one, toAdd_one] at this
      exact toAdd.injective (((smul_eq_zero.1 this).resolve_left (by omega)).trans toAdd_one.symm)
    subst ht
    rcases y with i | i
    · have hi := congrArg Prod.snd e
      simp only [Prod.pow_snd, Prod.snd_one, r_pow, one_def, DihedralGroup.r.injEq] at hi
      have hi' : i = 0 := by
        rcases mul_eq_zero.1 (show (show ℤ from i) * (n : ℤ) = 0 from hi) with h | h
        · exact h
        · omega
      rw [hi', r_zero, Prod.mk_one_one, map_one]
    · exact absurd hxQ (h.sr_notMem h0 i)
  · obtain ⟨t, i, hsq, hodd⟩ := h.exists_sq_eq x
    rw [hsq, ← map_pow, ← map_one ι] at h2
    have := congrArg (fun z : AnnulusEnd => z.1.toAdd) (h.injective h2)
    simp only [Prod.pow_fst, toAdd_pow, Prod.fst_one, toAdd_one] at this
    have ht : t.toAdd = 0 := (smul_eq_zero.1 this).resolve_left (by omega)
    have := hodd hxE
    omega

end IsMoebiusVertex

end LowDimensionalTopology.Fibred
