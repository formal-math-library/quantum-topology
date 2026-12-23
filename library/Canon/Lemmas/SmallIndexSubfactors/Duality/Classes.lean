import Canon.Lemmas.SmallIndexSubfactors.Duality.Rotation
import Canon.Lemmas.Subfactor.Gap.Branch
import Canon.Lemmas.Subfactor.Gap.DualGraph

/-!
# The rotation and the classes of minimal projections

The rotation of level `k` of a standard λ-lattice maps the minimal projections of `A 0 k` onto
those of `A 0 k` or, at odd `k`, of the level `k` of the dual lattice, preserves and reflects their
equivalence, and maps those outside the basic ideal onto those outside it.

## Main results

* `SmallIndexSubfactors.notMem_basicIdeal_iff`: a minimal projection lies outside the basic ideal
  exactly when `e (k - 1) * A 0 k` kills it.
* `SmallIndexSubfactors.isMinimalProjection_rotation_iff`, `projectionEquiv_rotation_iff`.
* `SmallIndexSubfactors.forall_e_mul_rotation_iff`: the rotation respects the basic ideals.
-/

namespace SmallIndexSubfactors

open LambdaLattice

variable {𝔄 : Type*} [Ring 𝔄] [StarRing 𝔄] [Algebra ℂ 𝔄] [StarModule ℂ 𝔄]
  {L : LambdaLattice 𝔄}

/-- If `e i * B` kills `p`, so does `e j * B` for an index `j` next to `i` with `e j` in `B`. -/
theorem forall_e_mul_mul_eq_zero_of_adjacent {B : StarSubalgebra ℂ 𝔄} {i j : ℕ} (hi : 1 ≤ i)
    (hj : 1 ≤ j) (h : i + 1 = j ∨ j + 1 = i) (hjB : L.e j ∈ B) {p : 𝔄}
    (hp : ∀ z ∈ B, L.e i * z * p = 0) : ∀ z ∈ B, L.e j * z * p = 0 := by
  intro z hz
  have hd : ((L.modulus : ℂ) ^ 2) • (L.e j * L.e i * L.e j) = L.e j := by
    have he : L.e j * L.e i * L.e j = ((L.modulus : ℂ)⁻¹ ^ 2) • L.e j := by
      rcases h with rfl | rfl
      · exact L.e_succ_mul_e_mul_e_succ i hi
      · exact L.e_mul_e_succ_mul_e j hj
    rw [he, smul_smul, inv_pow,
      mul_inv_cancel₀ (pow_ne_zero 2 (Complex.ofReal_ne_zero.2 L.modulus_pos.ne')), one_smul]
  have hcalc : L.e j * L.e i * L.e j * z * p = L.e j * (L.e i * (L.e j * z) * p) := by
    simp only [mul_assoc]
  rw [← hd, smul_mul_assoc, smul_mul_assoc, hcalc, hp _ (mul_mem hjB hz), mul_zero, smul_zero]

/-- In `A 0 k` all the Jones projections `e j`, `1 ≤ j < k`, kill the same elements. -/
theorem forall_e_mul_mul_eq_zero_iff {k j : ℕ} (hj : 1 ≤ j) (hjk : j + 1 ≤ k) {p : 𝔄} :
    (∀ z ∈ L.alg 0 k, L.e j * z * p = 0) ↔ ∀ z ∈ L.alg 0 k, L.e 1 * z * p = 0 := by
  induction j, hj using Nat.le_induction with
  | base => exact Iff.rfl
  | succ j hj ih =>
    have hm : ∀ l, 1 ≤ l → l + 1 ≤ k → L.e l ∈ L.alg 0 k := fun l hl hlk =>
      L.alg_mono _ _ _ _ (Nat.zero_le _) hlk (L.e_mem l hl)
    rw [← ih (by omega)]
    exact ⟨forall_e_mul_mul_eq_zero_of_adjacent (by omega) hj (Or.inr rfl) (hm j hj (by omega)),
      forall_e_mul_mul_eq_zero_of_adjacent hj (by omega) (Or.inl rfl) (hm _ (by omega) hjk)⟩

/-- A minimal projection of `A 0 k` lies outside the basic ideal exactly when `e (k - 1) * A 0 k`
kills it. -/
theorem notMem_basicIdeal_iff {k : ℕ} {p : 𝔄} (hp : IsMinimalProjection (L.alg 0 k) p) :
    p ∉ L.basicIdeal k ↔ ∀ z ∈ L.alg 0 k, L.e (k - 1) * z * p = 0 := by
  refine ⟨fun hpI z hz => L.mul_eq_zero_of_mem_basicIdeal (Submodule.subset_span
    ⟨1, one_mem _, z, hz, by rw [one_mul]⟩) hp hpI, fun h hpI => ?_⟩
  have key : ∀ a ∈ L.basicIdeal k, a * p = 0 := by
    intro a ha
    induction ha using Submodule.span_induction with
    | mem a ha =>
      obtain ⟨x, -, y, hy, rfl⟩ := ha
      rw [mul_assoc x, mul_assoc x, h y hy, mul_zero]
    | zero => rw [zero_mul]
    | add a b _ _ ha hb => rw [add_mul, ha, hb, add_zero]
    | smul c a _ ha => rw [smul_mul_assoc, ha, smul_zero]
  exact hp.2.2.1 (by rw [← hp.2.1.isIdempotentElem.eq, key p hpI])

/-- The rotation maps onto its level: every element there is the rotation of one of `A 0 k`. -/
theorem forall_mem_rotation_iff {k : ℕ} (P : 𝔄 → Prop) :
    (∀ w ∈ L.alg (k % 2) (k % 2 + k), P w) ↔ ∀ x ∈ L.alg 0 k, P (rotation L k x) := by
  refine ⟨fun h x _ => h _ (rotation_mem k x), fun h w hw => ?_⟩
  obtain ⟨x, hx, rfl⟩ := exists_rotation_eq hw
  exact h x hx

/-- An element of `A 0 k` is `0` exactly when its rotation is. -/
theorem rotation_eq_zero_iff {k : ℕ} {x : 𝔄} (hx : x ∈ L.alg 0 k) :
    rotation L k x = 0 ↔ x = 0 :=
  ⟨fun h => eq_of_rotation_eq hx (zero_mem _) (h.trans (rotation_zero k).symm),
    fun h => by rw [h, rotation_zero]⟩

/-- The rotation of a product of three elements. -/
theorem rotation_mul_mul (hst : L.IsStandard) {k : ℕ} {a b c : 𝔄} (ha : a ∈ L.alg 0 k)
    (hb : b ∈ L.alg 0 k) (hc : c ∈ L.alg 0 k) :
    rotation L k (a * b * c) = rotation L k c * rotation L k b * rotation L k a := by
  rw [rotation_mul hst (mul_mem ha hb) hc, rotation_mul hst ha hb, mul_assoc]

/-- A projection of `A 0 k` is minimal exactly when its rotation is. -/
theorem isMinimalProjection_rotation_iff (hst : L.IsStandard) {k : ℕ} {p : 𝔄}
    (hp : p ∈ L.alg 0 k) :
    IsMinimalProjection (L.alg (k % 2) (k % 2 + k)) (rotation L k p) ↔
      IsMinimalProjection (L.alg 0 k) p := by
  constructor
  · rintro ⟨-, hq, hne, hmin⟩
    refine ⟨hp, ⟨?_, ?_⟩, fun h => hne (by rw [h, rotation_zero]), fun x hx => ?_⟩
    · exact eq_of_rotation_eq (mul_mem hp hp) hp
        (by rw [rotation_mul hst hp hp, hq.isIdempotentElem.eq])
    · exact eq_of_rotation_eq (star_mem hp) hp
        (by rw [rotation_star hst hp, hq.isSelfAdjoint.star_eq])
    · obtain ⟨c, hc⟩ := hmin _ (rotation_mem k x)
      exact ⟨c, eq_of_rotation_eq (mul_mem (mul_mem hp hx) hp) ((L.alg 0 k).smul_mem hp c)
        (by rw [rotation_mul_mul hst hp hx hp, hc, rotation_smul])⟩
  · rintro ⟨-, hq, hne, hmin⟩
    refine ⟨rotation_mem k p, ⟨?_, ?_⟩, fun h => hne ((rotation_eq_zero_iff hp).1 h),
      (forall_mem_rotation_iff _).2 fun x hx => ?_⟩
    · change _ * _ = _
      rw [← rotation_mul hst hp hp, hq.isIdempotentElem.eq]
    · change star _ = _
      rw [← rotation_star hst hp, hq.isSelfAdjoint.star_eq]
    · obtain ⟨c, hc⟩ := hmin x hx
      exact ⟨c, by rw [← rotation_mul_mul hst hp hx hp, hc, rotation_smul]⟩

/-- Two projections of `A 0 k` are equivalent exactly when their rotations are. -/
theorem projectionEquiv_rotation_iff (hst : L.IsStandard) {k : ℕ} {p q : 𝔄}
    (hp : p ∈ L.alg 0 k) (hq : q ∈ L.alg 0 k) :
    ProjectionEquiv (L.alg (k % 2) (k % 2 + k)) (rotation L k p) (rotation L k q) ↔
      ProjectionEquiv (L.alg 0 k) p q := by
  constructor
  · rintro ⟨w, hw, h1, h2⟩
    obtain ⟨v, hv, rfl⟩ := exists_rotation_eq hw
    refine ⟨star v, star_mem hv, eq_of_rotation_eq ?_ hp ?_, eq_of_rotation_eq ?_ hq ?_⟩
    · exact mul_mem (star_mem (star_mem hv)) (star_mem hv)
    · rw [star_star, rotation_mul hst hv (star_mem hv), rotation_star hst hv, h1]
    · exact mul_mem (star_mem hv) (star_mem (star_mem hv))
    · rw [star_star, rotation_mul hst (star_mem hv) hv, rotation_star hst hv, h2]
  · rintro ⟨v, hv, rfl, rfl⟩
    refine ⟨rotation L k (star v), rotation_mem k _, ?_, ?_⟩
    · rw [rotation_mul hst (star_mem hv) hv, rotation_star hst hv, star_star]
    · rw [rotation_mul hst hv (star_mem hv), rotation_star hst hv, star_star]

/-- The rotation carries the kernel of `e (m + 1) * A 0 (m + 2)` to that of the lowest Jones
projection of the level it lands in. -/
theorem forall_e_mul_rotation_iff (hst : L.IsStandard) {m : ℕ} {p : 𝔄}
    (hp : p ∈ L.alg 0 (m + 2)) (hps : star p = p) :
    (∀ z ∈ L.alg ((m + 2) % 2) ((m + 2) % 2 + (m + 2)),
        L.e (m % 2 + 1) * z * rotation L (m + 2) p = 0) ↔
      ∀ z ∈ L.alg 0 (m + 2), L.e (m + 1) * z * p = 0 := by
  rw [forall_mem_rotation_iff]
  have he : L.e (m + 1) ∈ L.alg 0 (m + 2) :=
    L.alg_mono _ _ _ _ (Nat.zero_le _) le_rfl (L.e_mem (m + 1) (by omega))
  have hes : star (L.e (m + 1)) = L.e (m + 1) :=
    (L.e_isStarProjection (m + 1) (by omega)).isSelfAdjoint.star_eq
  have key : ∀ x ∈ L.alg 0 (m + 2),
      (L.e (m % 2 + 1) * rotation L (m + 2) x * rotation L (m + 2) p = 0 ↔
        L.e (m + 1) * star x * p = 0) := fun x hx => by
    rw [← rotation_e_pred, ← rotation_mul_mul hst hp hx he,
      rotation_eq_zero_iff (mul_mem (mul_mem hp hx) he), ← star_eq_zero]
    simp only [star_mul, hps, hes, mul_assoc]
  exact ⟨fun h z hz => by simpa using (key (star z) (star_mem hz)).1 (h _ (star_mem hz)),
    fun h x hx => (key x hx).2 (h _ (star_mem hx))⟩

/-- The rotation of a projection of `A 0 k` is a projection. -/
theorem isStarProjection_rotation (hst : L.IsStandard) {k : ℕ} {p : 𝔄} (hp : p ∈ L.alg 0 k)
    (hpp : IsStarProjection p) : IsStarProjection (rotation L k p) :=
  ⟨show _ * _ = _ by rw [← rotation_mul hst hp hp, hpp.isIdempotentElem.eq],
    show star _ = _ by rw [← rotation_star hst hp, hpp.isSelfAdjoint.star_eq]⟩

/-- A minimal projection of the level `k` of the dual lattice, read in `A 1 (k + 1)`. -/
theorem isMinimalProjection_coe_iff {k : ℕ} {P : L.dualCarrier} :
    IsMinimalProjection (L.alg 1 (k + 1)) (P : 𝔄) ↔ IsMinimalProjection (L.dual.alg 0 k) P := by
  constructor
  · rintro ⟨hm, hp, hne, hmin⟩
    refine ⟨hm, L.isStarProjection_coe_dualCarrier_iff.1 hp, fun h => hne (congrArg Subtype.val h),
      fun x hx => ?_⟩
    obtain ⟨c, hc⟩ := hmin (x : 𝔄) hx
    exact ⟨c, Subtype.ext hc⟩
  · rintro ⟨hm, hp, hne, hmin⟩
    refine ⟨hm, L.isStarProjection_coe_dualCarrier_iff.2 hp, fun h => hne (Subtype.ext h),
      fun x hx => ?_⟩
    obtain ⟨y, hy, rfl⟩ := L.exists_dualCarrier_eq (i := 0) (j := k) hx
    obtain ⟨c, hc⟩ := hmin y hy
    exact ⟨c, congrArg (fun z : L.dualCarrier => (z : 𝔄)) hc⟩

/-- Equivalence in the level `k` of the dual lattice, read in `A 1 (k + 1)`. -/
theorem projectionEquiv_coe_iff {k : ℕ} {P Q : L.dualCarrier} :
    ProjectionEquiv (L.alg 1 (k + 1)) (P : 𝔄) (Q : 𝔄) ↔
      ProjectionEquiv (L.dual.alg 0 k) P Q := by
  constructor
  · rintro ⟨v, hv, h1, h2⟩
    obtain ⟨w, hw, rfl⟩ := L.exists_dualCarrier_eq (i := 0) (j := k) hv
    exact ⟨w, hw, Subtype.ext h1, Subtype.ext h2⟩
  · rintro ⟨w, hw, h1, h2⟩
    exact ⟨(w : 𝔄), hw, congrArg (fun z : L.dualCarrier => (z : 𝔄)) h1,
      congrArg (fun z : L.dualCarrier => (z : 𝔄)) h2⟩

end SmallIndexSubfactors
