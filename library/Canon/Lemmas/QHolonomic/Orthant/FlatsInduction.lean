/-
Finite determination on the orthant from recursions along flats.
-/
import Canon.Lemmas.QHolonomic.Orthant.Defs
import Mathlib.Order.WellQuasiOrder

/-!
# Finite determination on the orthant: the induction on flats

Let `f` be a function on the points of the lattice with non-negative coordinates whose extension
by zero has recursions along the directions of the flats of the lattice
(`QHolonomic.Orthant.HasRelationsAlongFlats`).  Call a function `h` on the same points a
solution if every relation of the extension of `f` with non-negative exponents holds for the
extension of `h` at the points with non-negative coordinates.  This file proves that a solution
which vanishes on a certain finite set vanishes everywhere.

The proof is an induction on the dimension of a flat.  If a flat has infinitely many points with
non-negative coordinates, two of them are comparable (Dickson's lemma) and their difference `u`
is a direction of the flat with non-negative coordinates.  The recursion along `u` computes the
value of a solution at a point `n` of the flat from its values at the points `n - j u`, unless
`n - k₁ u` has a negative coordinate or the top coefficient vanishes there; these exceptional
points lie on finitely many flats of smaller dimension.

## Main results

* `QHolonomic.Orthant.exists_le_ne_of_infinite`: Dickson's lemma for an infinite set.
* `QHolonomic.Orthant.mem_latticeFlat_inf_ker`: the points of a flat on a hyperplane form a flat.
* `QHolonomic.Orthant.exists_finset_forall_eq_zero_on_flat`: the induction.
* `QHolonomic.Orthant.exists_finset_forall_eq_zero_of_hasRelationsAlongFlats`: the statement for
  the whole lattice.

Everything here is a helper for proofs; no notion of the library is defined in this file.
-/

open Finset Module

noncomputable section

namespace QHolonomic.Orthant

variable {K₀ : Type*} [Field K₀] {K : Type*} [Field K] [Algebra K₀ K]
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

omit [Fintype ι] [DecidableEq ι] in
/-- **Dickson's lemma.** An infinite set of points with natural coordinates, finitely many in
number, contains two distinct points of which the first is at most the second in every
coordinate. -/
theorem exists_le_ne_of_infinite [Finite ι] {A : Set (ι → ℕ)} (hA : A.Infinite) :
    ∃ n₁ ∈ A, ∃ n₂ ∈ A, n₁ ≤ n₂ ∧ n₁ ≠ n₂ := by
  obtain ⟨m, n, hmn, hle⟩ :=
    (wellQuasiOrdered_le (α := ι → ℕ)) fun k => (hA.natEmbedding A k : ι → ℕ)
  exact ⟨_, (hA.natEmbedding A m).2, _, (hA.natEmbedding A n).2, hle,
    fun h => hmn.ne ((hA.natEmbedding A).injective (Subtype.ext h))⟩

omit [DecidableEq ι] in
/-- The points of a flat that lie on the hyperplane `a ⬝ n = a ⬝ P'` through a point `P'` of the
flat form the flat through `P'` whose direction space is cut by the kernel of the linear form
with coefficients `a`. -/
theorem mem_latticeFlat_inf_ker (W : Submodule ℚ (ι → ℚ)) {P P' : ι → ℤ} (a : ι → ℤ)
    (hP' : P' ∈ latticeFlat W P) (n : ι → ℤ) :
    n ∈ latticeFlat (W ⊓ LinearMap.ker (Fintype.linearCombination ℚ fun i => (a i : ℚ))) P' ↔
      n ∈ latticeFlat W P ∧ ∑ i, a i * n i = ∑ i, a i * P' i := by
  have h1 : (fun i => ((n i - P' i : ℤ) : ℚ)) =
      (fun i => ((n i - P i : ℤ) : ℚ)) - fun i => ((P' i - P i : ℤ) : ℚ) := by
    funext i
    simp only [Pi.sub_apply]
    push_cast
    ring
  have h2 : (Fintype.linearCombination ℚ fun i => (a i : ℚ)) (fun i => ((n i - P' i : ℤ) : ℚ)) =
      ((∑ i, a i * n i - ∑ i, a i * P' i : ℤ) : ℚ) := by
    rw [Fintype.linearCombination_apply]
    push_cast
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [smul_eq_mul]
    ring
  simp only [latticeFlat, Set.mem_ofPred_eq, Submodule.mem_inf, LinearMap.mem_ker] at hP' ⊢
  rw [h2, h1]
  constructor
  · rintro ⟨hW, hk⟩
    refine ⟨?_, ?_⟩
    · have := W.add_mem hW hP'
      rwa [sub_add_cancel] at this
    · have hk' : (∑ i, a i * n i - ∑ i, a i * P' i : ℤ) = 0 := by exact_mod_cast hk
      exact sub_eq_zero.1 hk'
  · rintro ⟨hW, hk⟩
    refine ⟨W.sub_mem hW hP', ?_⟩
    rw [hk, sub_self, Int.cast_zero]

omit [DecidableEq ι] in
/-- The kernel of a linear form that does not vanish on a subspace cuts the subspace in a
subspace of smaller dimension. -/
theorem finrank_inf_ker_lt (W : Submodule ℚ (ι → ℚ)) (a : ι → ℤ) {w : ι → ℚ} (hw : w ∈ W)
    (ha : ∑ i, (a i : ℚ) * w i ≠ 0) :
    finrank ℚ ↥(W ⊓ LinearMap.ker (Fintype.linearCombination ℚ fun i => (a i : ℚ))) <
      finrank ℚ ↥W := by
  refine Submodule.finrank_lt_finrank_of_lt (lt_of_le_of_ne inf_le_left fun h => ha ?_)
  have hw' : w ∈ W ⊓ LinearMap.ker (Fintype.linearCombination ℚ fun i => (a i : ℚ)) := by
    rw [h]
    exact hw
  have h0 := LinearMap.mem_ker.1 hw'.2
  rw [Fintype.linearCombination_apply] at h0
  rw [← h0]
  exact Finset.sum_congr rfl fun i _ => by rw [smul_eq_mul, mul_comm]

omit [DecidableEq ι] in
/-- A recursion `∑ k ≤ M, (∑ c k a * v₀ ^ (a ⬝ n)) G (n + k u)` along a direction `u` with
non-negative coordinates, with non-negative exponent vectors, is a combination of shifts with
non-negative exponents. -/
theorem exists_relSum_eq {v : Kˣ} {v₀ : K₀ˣ} (hv₀ : (v : K) = algebraMap K₀ K v₀) {u : ι → ℤ}
    (hu : 0 ≤ u) (M : ℕ) (c : ℕ → ((ι → ℤ) →₀ K₀)) (hc : ∀ k, ∀ a ∈ (c k).support, 0 ≤ a) :
    ∃ c' : (ι → ℤ) × (ι → ℤ) →₀ K₀, (∀ p ∈ c'.support, 0 ≤ p.1 ∧ 0 ≤ p.2) ∧
      ∀ (G : (ι → ℤ) → K) (x : ι → ℤ), relSum K₀ v G c' x =
        ∑ k ∈ Finset.range (M + 1), algebraMap K₀ K (charSum v₀ (c k) x) * G (x + k • u) := by
  classical
  refine ⟨∑ k ∈ Finset.range (M + 1), (c k).mapDomain fun a => (a, k • u), fun p hp => ?_,
    fun G x => ?_⟩
  · obtain ⟨k, -, hk⟩ := Finset.mem_biUnion.1 (Finsupp.support_finsetSum hp)
    obtain ⟨a, ha, rfl⟩ := Finset.mem_image.1 (Finsupp.mapDomain_support hk)
    exact ⟨hc k a ha, nsmul_nonneg hu k⟩
  · rw [map_sum, Finset.sum_apply]
    refine Finset.sum_congr rfl fun k _ => ?_
    rw [relSum, Finsupp.linearCombination_mapDomain, Finsupp.linearCombination_apply,
      Finsupp.sum, Finset.sum_apply, charSum, Finsupp.sum, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Pi.smul_apply, Function.comp_apply, shiftGen, qchar_eq_algebraMap hv₀, Algebra.smul_def,
      map_mul, mul_assoc]

/-- **The induction on flats.** Let the extension by zero of `f` have recursions along the
directions of the flats.  For every flat of the lattice whose direction space has dimension less
than `d` there is a finite set of points with non-negative coordinates such that a solution `h`
which vanishes on this set vanishes at all points of the flat with non-negative coordinates.
Here `h` is a solution when every relation of the extension of `f` with non-negative exponents
holds for the extension of `h` at the points with non-negative coordinates. -/
theorem exists_finset_forall_eq_zero_on_flat {v : Kˣ} {v₀ : K₀ˣ}
    (hv₀ : (v : K) = algebraMap K₀ K v₀) (f : (ι → ℕ) → K)
    (hf : HasRelationsAlongFlats v₀ (zeroExtend f)) (d : ℕ) :
    ∀ (W : Submodule ℚ (ι → ℚ)) (P : ι → ℤ), finrank ℚ ↥W < d →
      ∃ S : Finset (ι → ℕ), ∀ h : (ι → ℕ) → K,
        (∀ c : (ι → ℤ) × (ι → ℤ) →₀ K₀, (∀ p ∈ c.support, 0 ≤ p.1 ∧ 0 ≤ p.2) →
          relSum K₀ v (zeroExtend f) c = 0 →
          ∀ n : ι → ℕ, relSum K₀ v (zeroExtend h) c (fun i => (n i : ℤ)) = 0) →
        (∀ n ∈ S, h n = 0) →
        ∀ n : ι → ℕ, (fun i => (n i : ℤ)) ∈ latticeFlat W P → h n = 0 := by
  induction d with
  | zero => exact fun W P hW => absurd hW (Nat.not_lt_zero _)
  | succ d ih =>
    intro W P hW
    by_cases hfin : {n : ι → ℕ | (fun i => (n i : ℤ)) ∈ latticeFlat W P}.Finite
    · exact ⟨hfin.toFinset, fun h _ hS n hn => hS n (hfin.mem_toFinset.2 hn)⟩
    -- a direction of the flat with non-negative coordinates
    obtain ⟨n₁, hn₁, n₂, hn₂, hle, hne⟩ := exists_le_ne_of_infinite hfin
    obtain ⟨u, hu⟩ : ∃ u : ι → ℤ, u = fun i => (n₂ i : ℤ) - n₁ i := ⟨_, rfl⟩
    have hu0 : 0 ≤ u := fun i => by
      rw [hu]
      exact sub_nonneg.2 (Int.ofNat_le.2 (hle i))
    have hune : u ≠ 0 := fun h0 => hne (funext fun i => by
      have := congrFun h0 i
      rw [hu] at this
      have h3 : (n₂ i : ℤ) - n₁ i = 0 := this
      have h4 : (n₁ i : ℤ) = n₂ i := (sub_eq_zero.1 h3).symm
      exact_mod_cast h4)
    have huW : (fun i => (u i : ℚ)) ∈ W := by
      have h3 := W.sub_mem hn₂ hn₁
      have h4 : (fun i => (u i : ℚ)) = (fun i => ((((n₂ i : ℕ) : ℤ) - P i : ℤ) : ℚ)) -
          fun i => ((((n₁ i : ℕ) : ℤ) - P i : ℤ) : ℚ) := by
        funext i
        rw [hu]
        simp only [Pi.sub_apply]
        push_cast
        ring
      rw [h4]
      exact h3
    obtain ⟨i₁, hi₁⟩ : ∃ i, 0 < u i := by
      obtain ⟨i, hi⟩ := Function.ne_iff.1 hune
      exact ⟨i, lt_of_le_of_ne (hu0 i) (Ne.symm hi)⟩
    have hcast : ∀ i, ((u i).toNat : ℤ) = u i := fun i => Int.toNat_of_nonneg (hu0 i)
    have hcastQ : ∀ i, ((u i).toNat : ℚ) = u i := fun i => by
      have h3 : (((u i).toNat : ℤ) : ℚ) = ((u i : ℤ) : ℚ) := congrArg _ (hcast i)
      rwa [Int.cast_natCast] at h3
    -- the recursion along `u`
    obtain ⟨k₁, M, c, Z, hc0, hrel, hk₁, hhigh, hZ, hzero⟩ := hf W P u huW hune
    obtain ⟨c', hc', hc'val⟩ := exists_relSum_eq (K := K) hv₀ hu0 M c hc0
    -- the points of the flat on a hyperplane: a flat of smaller dimension
    have sub : ∀ (a : ι → ℤ) (e : ℤ), (∃ w ∈ W, ∑ i, (a i : ℚ) * w i ≠ 0) →
        ∃ S : Finset (ι → ℕ), ∀ h : (ι → ℕ) → K,
          (∀ c : (ι → ℤ) × (ι → ℤ) →₀ K₀, (∀ p ∈ c.support, 0 ≤ p.1 ∧ 0 ≤ p.2) →
            relSum K₀ v (zeroExtend f) c = 0 →
            ∀ n : ι → ℕ, relSum K₀ v (zeroExtend h) c (fun i => (n i : ℤ)) = 0) →
          (∀ n ∈ S, h n = 0) →
          ∀ n : ι → ℕ, (fun i => (n i : ℤ)) ∈ latticeFlat W P → ∑ i, a i * (n i : ℤ) = e →
            h n = 0 := by
      rintro a e ⟨w, hw, hw0⟩
      by_cases hex : ∃ P' : ι → ℤ, P' ∈ latticeFlat W P ∧ ∑ i, a i * P' i = e
      · obtain ⟨P', hP', hP'e⟩ := hex
        obtain ⟨S, hS⟩ := ih (W ⊓ LinearMap.ker (Fintype.linearCombination ℚ fun i => (a i : ℚ)))
          P' (lt_of_lt_of_le (finrank_inf_ker_lt W a hw hw0) (Nat.lt_succ_iff.1 hW))
        exact ⟨S, fun h hh hS0 n hn hne => hS h hh hS0 n
          ((mem_latticeFlat_inf_ker W a hP' _).2 ⟨hn, hne.trans hP'e.symm⟩)⟩
      · exact ⟨∅, fun h _ _ n hn hne => absurd ⟨_, hn, hne⟩ hex⟩
    choose! S hS using sub
    refine ⟨(Finset.univ.biUnion fun i =>
        (Finset.range (k₁ * (u i).toNat)).biUnion fun j => S (Pi.single i 1) j) ∪
      Z.biUnion fun z => S z.1 (z.2 + k₁ * ∑ i, z.1 i * u i), fun h hh hS0 => ?_⟩
    -- the recursion for the solution `h`
    have hrelh : ∀ n : ι → ℕ, ∑ k ∈ Finset.range (M + 1),
        algebraMap K₀ K (charSum v₀ (c k) fun i => (n i : ℤ)) *
          zeroExtend h ((fun i => (n i : ℤ)) + k • u) = 0 := by
      intro n
      rw [← hc'val]
      refine hh c' hc' (funext fun x => ?_) n
      rw [hc'val]
      exact hrel x
    -- induction on the sum of the coordinates
    have key : ∀ N : ℕ, ∀ n : ι → ℕ, ∑ i, n i = N →
        (fun i => (n i : ℤ)) ∈ latticeFlat W P → h n = 0 := by
      intro N
      induction N using Nat.strong_induction_on with
      | _ N IH =>
        intro n hnN hn
        by_cases h1 : ∃ i, (n i : ℤ) < k₁ * u i
        · -- the point `n - k₁ u` has a negative coordinate
          obtain ⟨i, hi⟩ := h1
          have hui : 0 < u i := by
            by_contra hcon
            have h0 : u i = 0 := le_antisymm (not_lt.1 hcon) (hu0 i)
            rw [h0, mul_zero] at hi
            exact absurd hi (not_lt.2 (Int.natCast_nonneg _))
          refine hS (Pi.single i 1) (n i) ⟨fun j => (u j : ℚ), huW, ?_⟩ h hh
            (fun m hm => hS0 m (Finset.mem_union_left _ (Finset.mem_biUnion.2
              ⟨i, Finset.mem_univ i, Finset.mem_biUnion.2 ⟨n i, ?_, hm⟩⟩))) n hn ?_
          · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
              (fun hi' => absurd (Finset.mem_univ i) hi')]
            simpa using hui.ne'
          · rw [Finset.mem_range]
            have h5 : ((n i : ℕ) : ℤ) < ((k₁ * (u i).toNat : ℕ) : ℤ) := by
              rw [Nat.cast_mul, hcast]
              exact hi
            exact_mod_cast h5
          · rw [Finset.sum_eq_single i (fun j _ hj => by simp [Pi.single_eq_of_ne hj])
              (fun hi' => absurd (Finset.mem_univ i) hi')]
            simp
        · -- the point `n₀ = n - k₁ u` of the flat has non-negative coordinates
          have h1' : ∀ i, k₁ * (u i).toNat ≤ n i := fun i => by
            have h5 : ((k₁ * (u i).toNat : ℕ) : ℤ) ≤ ((n i : ℕ) : ℤ) := by
              rw [Nat.cast_mul, hcast]
              exact not_lt.1 fun hlt => h1 ⟨i, hlt⟩
            exact_mod_cast h5
          obtain ⟨n₀, hn₀⟩ : ∃ n₀ : ι → ℕ, n₀ = fun i => n i - k₁ * (u i).toNat := ⟨_, rfl⟩
          have hn₀n : ∀ i, n₀ i + k₁ * (u i).toNat = n i := fun i => by
            rw [hn₀]
            exact Nat.sub_add_cancel (h1' i)
          have hn₀z : ∀ i, (n i : ℤ) = n₀ i + k₁ * u i := fun i => by
            rw [← hn₀n i]
            push_cast
            rw [hcast]
          -- the points `n₀ + k u`
          have hpt : ∀ k : ℕ, ((fun i => (n₀ i : ℤ)) + k • u) =
              fun i => ((n₀ i + k * (u i).toNat : ℕ) : ℤ) := fun k => by
            funext i
            rw [Pi.add_apply, Pi.smul_apply, nsmul_eq_mul]
            push_cast
            rw [hcast]
          have hflat : ∀ k : ℕ, (fun i => ((n₀ i + k * (u i).toNat : ℕ) : ℤ)) ∈
              latticeFlat W P := fun k => by
            have h5 : (fun i => ((((n₀ i + k * (u i).toNat : ℕ) : ℤ) - P i : ℤ) : ℚ)) =
                (fun i => ((((n i : ℕ) : ℤ) - P i : ℤ) : ℚ)) +
                  ((k : ℚ) - k₁) • fun i => (u i : ℚ) := by
              funext i
              simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul]
              rw [hn₀z i]
              push_cast
              rw [hcastQ]
              ring
            simp only [latticeFlat, Set.mem_ofPred_eq]
            rw [h5]
            exact W.add_mem hn (W.smul_mem _ huW)
          have hn₀flat : (fun i => (n₀ i : ℤ)) ∈ latticeFlat W P := by
            have := hflat 0
            simpa using this
          by_cases h2 : charSum v₀ (c k₁) (fun i => (n₀ i : ℤ)) = 0
          · -- the top coefficient vanishes at `n₀`
            obtain ⟨z, hz, hze⟩ := hzero _ hn₀flat h2
            obtain ⟨w, hw, hw0⟩ := hZ z hz
            refine hS z.1 (z.2 + k₁ * ∑ i, z.1 i * u i) ⟨w, hw, hw0⟩ h hh
              (fun m hm => hS0 m (Finset.mem_union_right _ (Finset.mem_biUnion.2 ⟨z, hz, hm⟩)))
              n hn ?_
            have h5 : ∀ i, z.1 i * (n i : ℤ) = z.1 i * (n₀ i : ℤ) + k₁ * (z.1 i * u i) :=
              fun i => by
                rw [hn₀z i]
                ring
            rw [Finset.sum_congr rfl fun i _ => h5 i, Finset.sum_add_distrib, hze,
              Finset.mul_sum]
          · -- the recursion at `n₀` computes `h n`
            have hr := hrelh n₀
            rw [Finset.sum_eq_single k₁ (fun k _ hk => ?_)
              (fun hk => absurd (Finset.mem_range.2 (Nat.lt_succ_of_le hk₁)) hk)] at hr
            · rw [hpt k₁, zeroExtend_natCast, funext hn₀n] at hr
              exact (mul_eq_zero.1 hr).resolve_left fun h0 =>
                h2 ((map_eq_zero (algebraMap K₀ K)).1 h0)
            · rcases lt_or_gt_of_ne hk with hlt | hgt
              · -- a point of the flat with a smaller sum of coordinates
                rw [hpt k, zeroExtend_natCast,
                  IH (∑ i, (n₀ i + k * (u i).toNat)) ?_ _ rfl (hflat k), mul_zero]
                rw [← hnN]
                refine Finset.sum_lt_sum (fun i _ => ?_) ⟨i₁, Finset.mem_univ i₁, ?_⟩
                · rw [← hn₀n i]
                  exact Nat.add_le_add_left (Nat.mul_le_mul_right _ hlt.le) _
                · rw [← hn₀n i₁]
                  have h6 : 0 < (u i₁).toNat := by
                    have : (0 : ℤ) < ((u i₁).toNat : ℤ) := by
                      rw [hcast]
                      exact hi₁
                    exact_mod_cast this
                  exact Nat.add_lt_add_left (Nat.mul_lt_mul_of_pos_right hlt h6) _
              · rw [hhigh _ hn₀flat k hgt, map_zero, zero_mul]
    exact fun n hn => key _ n rfl hn

/-- **Finite determination on the orthant.** Let the extension by zero of a function `f` on the
points with non-negative coordinates have recursions along the directions of the flats of the
lattice.  There is a finite set of such points with this property: a function `h` on the points
with non-negative coordinates that vanishes on the set is zero, provided that every relation of
the extension of `f` with non-negative exponents holds for the extension of `h` at the points
with non-negative coordinates. -/
theorem exists_finset_forall_eq_zero_of_hasRelationsAlongFlats {v : Kˣ} {v₀ : K₀ˣ}
    (hv₀ : (v : K) = algebraMap K₀ K v₀) (f : (ι → ℕ) → K)
    (hf : HasRelationsAlongFlats v₀ (zeroExtend f)) :
    ∃ S : Finset (ι → ℕ), ∀ h : (ι → ℕ) → K,
      (∀ c : (ι → ℤ) × (ι → ℤ) →₀ K₀, (∀ p ∈ c.support, 0 ≤ p.1 ∧ 0 ≤ p.2) →
        relSum K₀ v (zeroExtend f) c = 0 →
        ∀ n : ι → ℕ, relSum K₀ v (zeroExtend h) c (fun i => (n i : ℤ)) = 0) →
      (∀ n ∈ S, h n = 0) → h = 0 := by
  obtain ⟨S, hS⟩ := exists_finset_forall_eq_zero_on_flat hv₀ f hf
    (finrank ℚ ↥(⊤ : Submodule ℚ (ι → ℚ)) + 1) (⊤ : Submodule ℚ (ι → ℚ)) (0 : ι → ℤ)
    (Nat.lt_succ_self _)
  refine ⟨S, fun h hh hS0 => funext fun n => hS h hh hS0 n ?_⟩
  simp only [latticeFlat, Set.mem_ofPred_eq]
  exact Submodule.mem_top

end QHolonomic.Orthant

end
