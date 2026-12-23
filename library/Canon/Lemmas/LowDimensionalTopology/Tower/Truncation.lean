/-
Truncations of realisations at marked vertices and their clamps.
-/
import Canon.Lemmas.LowDimensionalTopology.Tower.PiecesOn
import Canon.Triangulation.Basic
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.Convex.StdSimplex

/-!
# Truncations and clamps

Let `A` be a set of vertices of a complex, at most one in each face.  The truncation at `b` is where
no vertex of `A` weighs more than `b`.  In the tail sums of the other weights the map to the lower
level is `P ↦ min (s P) (P + D)`.

## Main definitions and results

* `LowDimensionalTopology.Tower.truncation`: the truncation.
* `LowDimensionalTopology.Tower.exists_clamp`: a retraction to a lower truncation with boundedly many pieces.
-/

open Set

noncomputable section

namespace LowDimensionalTopology.Tower

variable {n : ℕ} {K : AbstractSimplicialComplex (Fin n)} {A : Finset (Fin n)} {b c : ℝ}
  {x : Fin n → ℝ}

/-- The points of the realisation in which no vertex of `A` weighs more than `c`. -/
def truncation (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n)) (c : ℝ) :
    Set (Fin n → ℝ) :=
  K.stdRealization ∩ {x | ∀ a ∈ A, x a ≤ c}

theorem mem_stdRealization_iff : x ∈ K.stdRealization ↔
    ∃ F ∈ K.faces, (∀ i, 0 ≤ x i) ∧ ∑ i, x i = 1 ∧ ∀ i, i ∉ F → x i = 0 := by
  simp only [AbstractSimplicialComplex.stdRealization, mem_iUnion, exists_prop]
  exact ⟨fun ⟨F, hF, ⟨h, h'⟩, h''⟩ => ⟨F, hF, h, h', h''⟩,
    fun ⟨F, hF, h, h', h''⟩ => ⟨F, hF, ⟨h, h'⟩, h''⟩⟩

/-- At most one vertex of `A` has weight at a point of the realisation. -/
theorem eq_of_weight_ne_zero (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hx : x ∈ K.stdRealization)
    {a a' : Fin n} (ha : a ∈ A) (ha' : a' ∈ A) (h : x a ≠ 0) (h' : x a' ≠ 0) : a = a' := by
  obtain ⟨F, hF, -, -, hz⟩ := mem_stdRealization_iff.1 hx
  exact Finset.card_le_one.1 (hA F hF) a
    (Finset.mem_inter.2 ⟨not_not.1 fun hn => h (hz a hn), ha⟩) a'
    (Finset.mem_inter.2 ⟨not_not.1 fun hn => h' (hz a' hn), ha'⟩)

/-- The weight of the vertices off `A` from the `k`-th on. -/
def tailWeight (A : Finset (Fin n)) (k : ℕ) : (Fin n → ℝ) →ₗ[ℝ] ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A ∧ k ≤ i.val), LinearMap.proj i

theorem tailWeight_apply (k : ℕ) (x : Fin n → ℝ) :
    tailWeight A k x = ∑ i ∈ Finset.univ.filter (fun i : Fin n => i ∉ A ∧ k ≤ i.val), x i := by
  simp [tailWeight, LinearMap.sum_apply]

theorem tailWeight_succ (i : Fin n) (x : Fin n → ℝ) :
    tailWeight A i x = (if i ∈ A then 0 else x i) + tailWeight A (i + 1) x := by
  simp only [tailWeight_apply, Finset.sum_filter]
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i),
    ← Finset.add_sum_erase (a := i) _ _ (Finset.mem_univ i), ← add_assoc]
  congr 1
  · split_ifs <;> simp_all
  · refine Finset.sum_congr rfl fun j hj => if_congr (and_congr_right fun _ => ?_) rfl rfl
    have : j.val ≠ i.val := fun h => (Finset.mem_erase.1 hj).1 (Fin.ext h)
    omega

theorem tailWeight_of_le {k : ℕ} (hk : n ≤ k) (x : Fin n → ℝ) : tailWeight A k x = 0 := by
  rw [tailWeight_apply]
  exact Finset.sum_eq_zero fun i hi => absurd i.isLt (by simp at hi; omega)

theorem tailWeight_nonneg (hx : ∀ i, 0 ≤ x i) (k : ℕ) : 0 ≤ tailWeight A k x := by
  rw [tailWeight_apply]; exact Finset.sum_nonneg fun i _ => hx i

theorem tailWeight_anti (hx : ∀ i, 0 ≤ x i) {j k : ℕ} (hjk : j ≤ k) :
    tailWeight A k x ≤ tailWeight A j x := by
  simp only [tailWeight_apply]
  refine Finset.sum_le_sum_of_subset_of_nonneg (fun i => ?_) fun i _ _ => hx i
  simp only [Finset.mem_filter, Finset.mem_univ, true_and]
  exact fun h => ⟨h.1, hjk.trans h.2⟩

theorem tailWeight_zero_add (x : Fin n → ℝ) :
    tailWeight A 0 x + ∑ a ∈ A, x a = ∑ i, x i := by
  rw [tailWeight_apply, add_comm, ← Finset.sum_add_sum_compl A]
  refine congrArg _ (Finset.sum_congr ?_ fun _ _ => rfl)
  ext i
  simp

theorem sum_sub_succ (f : ℕ → ℝ) : ∑ i : Fin n, (f i - f (i + 1)) = f 0 - f n := by
  rw [Fin.sum_univ_eq_sum_range fun i => f i - f (i + 1), Finset.sum_range_sub']

section clamp

/-- The excess over `b` at the vertices of `A`. -/
def excess (A : Finset (Fin n)) (b : ℝ) (x : Fin n → ℝ) : ℝ := ∑ a ∈ A, max 0 (x a - b)

/-- The tail weights after clamping: they grow by the factor `s` until the excess is used up. -/
def clampTail (A : Finset (Fin n)) (b s : ℝ) (x : Fin n → ℝ) (k : ℕ) : ℝ :=
  min (s * tailWeight A k x) (tailWeight A k x + excess A b x)

/-- The clamp to level `b`. -/
def clamp (A : Finset (Fin n)) (b s : ℝ) (x : Fin n → ℝ) (i : Fin n) : ℝ :=
  clampTail A b s x i - clampTail A b s x (i + 1) + if i ∈ A then min (x i) b else 0

theorem continuous_clamp (s : ℝ) : Continuous (clamp A b s) := by
  refine continuous_pi fun i => ?_
  unfold clamp clampTail excess
  simp only [tailWeight_apply]
  by_cases h : i ∈ A <;> simp only [h, if_true, if_false] <;> fun_prop

theorem excess_cases (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) (hb : 0 < b)
    (hx : x ∈ K.stdRealization) :
    ((∀ a ∈ A, x a ≤ b) ∧ excess A b x = 0) ∨
      ∃ a ∈ A, b < x a ∧ (∀ a' ∈ A, a' ≠ a → x a' = 0) ∧ excess A b x = x a - b := by
  by_cases h : ∀ a ∈ A, x a ≤ b
  · exact Or.inl ⟨h, Finset.sum_eq_zero fun a ha => max_eq_left (by linarith [h a ha])⟩
  push Not at h
  obtain ⟨a, ha, hab⟩ := h
  have hz : ∀ a' ∈ A, a' ≠ a → x a' = 0 := fun a' ha' hne => by
    by_contra h'
    exact hne (eq_of_weight_ne_zero hA hx ha' ha h' (hb.trans hab).ne')
  refine Or.inr ⟨a, ha, hab, hz, ?_⟩
  rw [excess, Finset.sum_eq_single_of_mem a ha fun a' ha' hne => by
    rw [hz a' ha' hne]; exact max_eq_left (by linarith)]
  exact max_eq_right (by linarith)

/-- **The clamp.**  The truncation at `c` retracts to the truncation at `b` by a map with boundedly
many affine pieces which keeps every face and sends what lies above level `b` to level `b`, by a
scaling of the other weights at level `c`. -/
theorem exists_clamp (K : AbstractSimplicialComplex (Fin n)) (A : Finset (Fin n))
    (hA : ∀ s ∈ K.faces, (s ∩ A).card ≤ 1) {b c : ℝ} (hb : 0 < b) (hbc : b ≤ c) (hc : c < 1) :
    ∃ R : (Fin n → ℝ) → Fin n → ℝ,
      ContinuousOn R (truncation K A c) ∧ MapsTo R (truncation K A c) (truncation K A b) ∧
      EqOn R id (truncation K A b) ∧
      (∀ x ∈ truncation K A c, ∀ a ∈ A, b ≤ x a → R x a = b) ∧
      (∀ x ∈ truncation K A c, ∀ i, x i = 0 → R x i = 0) ∧
      (∀ x ∈ truncation K A c, ∀ a ∈ A, x a = c →
        R x = b • Pi.single a (1 : ℝ) + ((1 - b) / (1 - c)) • (x - c • Pi.single a 1)) ∧
      HasPiecesOn (100 * (n + 1) ^ 4) R (truncation K A c) := by
  set s := (1 - b) / (1 - c) with hs
  have hs1 : 1 ≤ s := by rw [hs, le_div_iff₀ (by linarith)]; linarith
  have hex : ∀ y, 0 ≤ excess A b y := fun y => Finset.sum_nonneg fun a _ => le_max_left _ _
  have hend : ∀ y, clampTail A b s y n = 0 := fun y => by
    simp [clampTail, tailWeight_of_le le_rfl, hex y]
  have hmem : ∀ i ∈ A, ∀ y, clamp A b s y i = min (y i) b := fun i hi y => by
    simp [clamp, clampTail, tailWeight_succ i y, hi]
  have hzero : ∀ y i, y i = 0 → clamp A b s y i = 0 := fun y i hi => by
    by_cases hiA : i ∈ A
    · rw [hmem i hiA, hi, min_eq_left hb.le]
    · simp [clamp, clampTail, tailWeight_succ i y, hiA, hi]
  refine ⟨clamp A b s, (continuous_clamp s).continuousOn, fun y hy => ?_, fun y hy => ?_,
    fun y _ a ha hya => by rw [hmem a ha, min_eq_right hya], fun y _ => hzero y,
    fun y hy a ha hya => ?_, ?_⟩
  · obtain ⟨F, hF, hnn, hsum, hz⟩ := mem_stdRealization_iff.1 hy.1
    refine ⟨mem_stdRealization_iff.2 ⟨F, hF, fun i => ?_, ?_, fun i hi => hzero y i (hz i hi)⟩,
      fun a ha => by rw [hmem a ha]; exact min_le_right _ _⟩
    · have h1 := tailWeight_anti (A := A) hnn (Nat.le_succ i.val)
      have h2 : clampTail A b s y (i + 1) ≤ clampTail A b s y i :=
        min_le_min (mul_le_mul_of_nonneg_left h1 (by linarith)) (by linarith)
      unfold clamp
      split_ifs with hi
      · linarith [le_min (hnn i) hb.le]
      · linarith
    · have h3 : ∀ a, min (y a) b + max 0 (y a - b) = y a := fun a => by
        rcases le_total (y a) b with h | h
        · rw [min_eq_left h, max_eq_left (by linarith), add_zero]
        · rw [min_eq_right h, max_eq_right (by linarith)]; ring
      have h4 : clampTail A b s y 0 = tailWeight A 0 y + excess A b y := by
        refine min_eq_right ?_
        have := tailWeight_nonneg (A := A) hnn 0
        rcases excess_cases hA hb hy.1 with ⟨-, e⟩ | ⟨a, ha, -, hz', e⟩
        · rw [e]; nlinarith
        · have hsumA : ∑ a' ∈ A, y a' = y a := Finset.sum_eq_single_of_mem a ha hz'
          have h5 := tailWeight_zero_add (A := A) y
          rw [hsumA, hsum] at h5
          rw [e, hs, div_mul_eq_mul_div, le_div_iff₀ (by linarith)]
          nlinarith [mul_le_mul_of_nonneg_left (hy.2 a ha) (by linarith : (0 : ℝ) ≤ 1 - b)]
      calc ∑ i, clamp A b s y i
          = clampTail A b s y 0 - clampTail A b s y n + ∑ a ∈ A, min (y a) b := by
            simp only [clamp]
            rw [Finset.sum_add_distrib, sum_sub_succ (clampTail A b s y), ← Finset.sum_filter,
              Finset.filter_univ_mem]
        _ = tailWeight A 0 y + ∑ a ∈ A, (min (y a) b + max 0 (y a - b)) := by
            rw [h4, hend, Finset.sum_add_distrib, excess]; ring
        _ = 1 := by simp_rw [h3]; rw [tailWeight_zero_add, hsum]
  · funext i
    have hex0 : excess A b y = 0 :=
      Finset.sum_eq_zero fun a ha => max_eq_left (by linarith [hy.2 a ha])
    obtain ⟨F, -, hnn, -, -⟩ := mem_stdRealization_iff.1 hy.1
    have h0 : ∀ k, clampTail A b s y k = tailWeight A k y := fun k => by
      rw [clampTail, hex0, add_zero, min_eq_right]
      nlinarith [tailWeight_nonneg (A := A) hnn k]
    rw [clamp, h0, h0, tailWeight_succ]
    split_ifs with hi
    · simp [min_eq_left (hy.2 i hi)]
    · simp
  · obtain ⟨F, -, hnn, hsum, -⟩ := mem_stdRealization_iff.1 hy.1
    have hz : ∀ a' ∈ A, a' ≠ a → y a' = 0 := fun a' ha' hne => by
      by_contra h'
      exact hne (eq_of_weight_ne_zero hA hy.1 ha' ha h' (by linarith))
    have he : excess A b y = c - b := by
      rw [excess, Finset.sum_eq_single_of_mem a ha fun a' ha' hne => by
        rw [hz a' ha' hne]; exact max_eq_left (by linarith), hya, max_eq_right (by linarith)]
    have h0 : tailWeight A 0 y = 1 - c := by
      have h5 := tailWeight_zero_add (A := A) y
      rw [Finset.sum_eq_single_of_mem a ha hz, hsum, hya] at h5
      linarith
    have hs' : (s - 1) * (1 - c) = c - b := by
      rw [sub_mul, hs, div_mul_cancel₀ _ (by linarith)]
      ring
    have ht : ∀ k, clampTail A b s y k = s * tailWeight A k y := fun k => by
      refine min_eq_left ?_
      rw [he]
      nlinarith [tailWeight_anti (A := A) hnn (Nat.zero_le k)]
    funext i
    rw [clamp, ht, ht, tailWeight_succ]
    rcases eq_or_ne i a with rfl | hia
    · simp [ha, hya, min_eq_right hbc]
    · by_cases hi : i ∈ A
      · simp [hi, hia, hz i hi hia, hb.le]
      · simp only [if_neg hi, Pi.add_apply, Pi.smul_apply, Pi.sub_apply, Pi.single_eq_of_ne hia,
          smul_eq_mul]
        ring
  · -- one affine map for each vertex over the level and each number of stretched tails
    let P := Fin (n + 1) × Option (Fin n)
    let tailMap : P → ℕ → (Fin n → ℝ) →ᵃ[ℝ] ℝ := fun p k =>
      if p.1.val ≤ k then (s • tailWeight A k).toAffineMap else
        (tailWeight A k).toAffineMap + p.2.elim 0 fun a =>
          (LinearMap.proj a).toAffineMap - AffineMap.const ℝ (Fin n → ℝ) b
    let pieces : P → (Fin n → ℝ) →ᵃ[ℝ] (Fin n → ℝ) := fun p => AffineMap.pi fun i =>
      tailMap p i - tailMap p (i + 1) + if i ∈ A then
        (if p.2 = some i then AffineMap.const ℝ (Fin n → ℝ) b else (LinearMap.proj i).toAffineMap)
        else 0
    have key : ∀ y ∈ truncation K A c, ∃ p, clamp A b s y = pieces p y := by
      intro y hy
      obtain ⟨F, -, hnn, -, -⟩ := mem_stdRealization_iff.1 hy.1
      have hex' : ∃ k, s * tailWeight A k y ≤ tailWeight A k y + excess A b y :=
        ⟨n, by simp [tailWeight_of_le le_rfl, hex y]⟩
      classical
      set k₀ := Nat.find hex'
      have hk₀ : k₀ < n + 1 := Nat.lt_succ_of_le
        (Nat.find_min' hex' (by simp [tailWeight_of_le le_rfl, hex y]))
      have htail : ∀ k, clampTail A b s y k = if k₀ ≤ k then s * tailWeight A k y
          else tailWeight A k y + excess A b y := fun k => by
        split_ifs with hk
        · refine min_eq_left ?_
          nlinarith [Nat.find_spec hex', tailWeight_anti (A := A) hnn hk]
        · exact min_eq_right (le_of_not_ge (Nat.find_min hex' (not_le.1 hk)))
      have hval : ∀ (a? : Option (Fin n)) (i : Fin n), pieces (⟨k₀, hk₀⟩, a?) y i =
          (if k₀ ≤ i.val then s * tailWeight A i y
            else tailWeight A i y + a?.elim 0 fun a => y a - b) -
          (if k₀ ≤ i.val + 1 then s * tailWeight A (i + 1) y
            else tailWeight A (i + 1) y + a?.elim 0 fun a => y a - b) +
          if i ∈ A then (if a? = some i then b else y i) else 0 := fun a? i => by
        cases a? <;> by_cases hi : i ∈ A <;> by_cases h1 : k₀ ≤ i.val <;>
          by_cases h2 : k₀ ≤ i.val + 1 <;>
          simp [pieces, tailMap, hi, h1, h2] <;> split_ifs <;> simp
      rcases excess_cases hA hb hy.1 with ⟨hle, e⟩ | ⟨a, ha, hab, hz, e⟩
      · refine ⟨(⟨k₀, hk₀⟩, none), funext fun i => ?_⟩
        rw [clamp, htail, htail, e, hval]
        by_cases hi : i ∈ A <;> simp [hi, hle]
      · refine ⟨(⟨k₀, hk₀⟩, some a), funext fun i => ?_⟩
        rw [clamp, htail, htail, e, hval]
        by_cases hi : i ∈ A
        · by_cases hia : a = i
          · subst hia
            simp [ha, min_eq_right hab.le]
          · simp [hi, hia, hz i hi (Ne.symm hia), hb.le]
        · simp [hi]
    let e : Fin ((n + 1) * (n + 1)) ≃ P := (Fintype.equivFinOfCardEq (by simp [P])).symm
    refine HasPiecesOn.mono (K := (n + 1) * (n + 1)) ⟨fun j => pieces (e j), fun y hy => ?_⟩ ?_
    · obtain ⟨p, hp⟩ := key y hy
      exact ⟨e.symm p, by simp only [Equiv.apply_symm_apply]; rw [hp]⟩
    · nlinarith [Nat.one_le_pow 4 (n + 1) (by omega),
        Nat.pow_le_pow_right (by omega : 0 < n + 1) (by omega : 2 ≤ 4)]

end clamp

end LowDimensionalTopology.Tower
