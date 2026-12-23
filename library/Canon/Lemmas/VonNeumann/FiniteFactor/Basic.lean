import Canon.Lemmas.VonNeumann.Comparison

/-!
# Equivalence of projections in a finite factor

Projections `p` and `q` of a star-algebra `B` of operators are equivalent when a partial isometry
of `B` has initial projection `p` and final projection `q`. In a finite factor, a factor in which
every isometry is unitary, equivalent projections have equivalent complements, so they are
conjugate by a unitary.

## Main results

* `VonNeumannAlgebra.IsFiniteFactor.projEquiv_one_sub`: complements of equivalent projections.
* `VonNeumannAlgebra.IsFiniteFactor.exists_unitary`: equivalent projections are conjugate.
* `VonNeumannAlgebra.IsUniformPartition.prod`: products of commuting uniform partitions.
* `VonNeumannAlgebra.IsUniformPartition.map`, `VonNeumannAlgebra.IsUniformPartition.mapRev`:
  their images under homomorphisms and antihomomorphisms.
-/

namespace VonNeumannAlgebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
  {B B₁ B₂ : StarSubalgebra ℂ (H →L[ℂ] H)} {M : VonNeumannAlgebra H} {p q r : H →L[ℂ] H}

/-- Projections equivalent inside a star-algebra of operators. -/
def ProjEquiv (B : StarSubalgebra ℂ (H →L[ℂ] H)) (p q : H →L[ℂ] H) : Prop :=
  ∃ v ∈ B, star v * v = p ∧ v * star v = q

/-- A projection equivalent inside a star-algebra of operators to a subprojection of another. -/
def ProjLE (B : StarSubalgebra ℂ (H →L[ℂ] H)) (p q : H →L[ℂ] H) : Prop :=
  ∃ v ∈ B, star v * v = p ∧ q * v = v

/-- An operator whose square from the left is a projection is a partial isometry. -/
theorem mul_star_mul_of_isStarProjection {v : H →L[ℂ] H} (h : IsStarProjection (star v * v)) :
    v * star v * v = v := by
  have h0 : star (v * star v * v - v) * (v * star v * v - v) = 0 := by
    calc star (v * star v * v - v) * (v * star v * v - v)
        = star v * v * (star v * v) * (star v * v) - star v * v * (star v * v)
            - (star v * v * (star v * v) - star v * v) := by
          simp only [star_sub, star_mul, star_star, sub_mul, mul_sub, mul_assoc]
      _ = 0 := by rw [h.isIdempotentElem.eq, h.isIdempotentElem.eq, sub_self]
  exact sub_eq_zero.1 ((CStarRing.star_mul_self_eq_zero_iff _).1 h0)

/-- An operator with initial projection `p` absorbs it. -/
theorem mul_eq_of_star_mul_self {v : H →L[ℂ] H} (hp : IsStarProjection p)
    (h : star v * v = p) : v * p = v := by
  rw [← h, ← mul_assoc]
  exact mul_star_mul_of_isStarProjection (h ▸ hp)

/-- The final projection of an operator with projection `p` as initial one. -/
theorem isStarProjection_mul_star {v : H →L[ℂ] H} (hp : IsStarProjection p)
    (h : star v * v = p) : IsStarProjection (v * star v) := by
  refine ⟨?_, IsSelfAdjoint.mul_star_self v⟩
  rw [IsIdempotentElem, ← mul_assoc, mul_star_mul_of_isStarProjection (h ▸ hp)]

namespace ProjEquiv

/-- A projection of the algebra is equivalent to itself. -/
theorem refl (hp : IsStarProjection p) (hpB : p ∈ B) : ProjEquiv B p p :=
  ⟨p, hpB, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq],
    by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq]⟩

/-- Equivalence is symmetric. -/
theorem symm (h : ProjEquiv B p q) : ProjEquiv B q p := by
  obtain ⟨v, hv, h1, h2⟩ := h
  exact ⟨star v, star_mem hv, by rw [star_star, h2], by rw [star_star, h1]⟩

/-- The second of two equivalent projections is a projection. -/
theorem isStarProjection (hp : IsStarProjection p) (h : ProjEquiv B p q) :
    IsStarProjection q := by
  obtain ⟨v, -, h1, rfl⟩ := h
  exact isStarProjection_mul_star hp h1

/-- Equivalent projections lie in the algebra. -/
theorem mem_left (h : ProjEquiv B p q) : p ∈ B := by
  obtain ⟨v, hv, rfl, -⟩ := h
  exact mul_mem (star_mem hv) hv

/-- Equivalent projections lie in the algebra. -/
theorem mem_right (h : ProjEquiv B p q) : q ∈ B := h.symm.mem_left

/-- Equivalence is transitive. -/
theorem trans (hp : IsStarProjection p) (h : ProjEquiv B p q) (h' : ProjEquiv B q r) :
    ProjEquiv B p r := by
  have hq := h.isStarProjection hp
  have hr := h'.isStarProjection hq
  obtain ⟨v, hv, h1, h2⟩ := h
  obtain ⟨w, hw, h3, h4⟩ := h'
  refine ⟨w * v, mul_mem hw hv, ?_, ?_⟩
  · calc star (w * v) * (w * v) = star v * (star w * w) * v := by
          simp only [star_mul, mul_assoc]
      _ = star v * v * (star v * v) := by rw [h3, ← h2]; simp only [mul_assoc]
      _ = p := by rw [h1, hp.isIdempotentElem.eq]
  · calc w * v * star (w * v) = w * (v * star v) * star w := by
          simp only [star_mul, mul_assoc]
      _ = w * star w * (w * star w) := by rw [h2, ← h3]; simp only [mul_assoc]
      _ = r := by rw [h4, hr.isIdempotentElem.eq]

/-- Equivalence gives subequivalence. -/
theorem projLE (hp : IsStarProjection p) (h : ProjEquiv B p q) : ProjLE B p q := by
  obtain ⟨v, hv, h1, rfl⟩ := h
  exact ⟨v, hv, h1, mul_star_mul_of_isStarProjection (h1 ▸ hp)⟩

/-- Equivalence in a subalgebra is equivalence in the algebra. -/
theorem mono (hle : B₁ ≤ B) (h : ProjEquiv B₁ p q) : ProjEquiv B p q :=
  let ⟨v, hv, h1, h2⟩ := h
  ⟨v, hle hv, h1, h2⟩

/-- Sums of orthogonal equivalent projections are equivalent. -/
theorem sum {κ : Type*} (s : Finset κ) {P Q : κ → H →L[ℂ] H}
    (hP : ∀ i ∈ s, IsStarProjection (P i)) (hPP : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → P i * P j = 0)
    (hQQ : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → Q i * Q j = 0)
    (h : ∀ i ∈ s, ProjEquiv B (P i) (Q i)) : ProjEquiv B (∑ i ∈ s, P i) (∑ i ∈ s, Q i) := by
  classical
  choose! v hv h1 h2 using h
  have hr : ∀ i ∈ s, v i * P i = v i := fun i hi => mul_eq_of_star_mul_self (hP i hi) (h1 i hi)
  have hl : ∀ i ∈ s, Q i * v i = v i := fun i hi => by
    rw [← h2 i hi]
    exact mul_star_mul_of_isStarProjection ((h1 i hi).symm ▸ hP i hi)
  refine ⟨∑ i ∈ s, v i, sum_mem hv, ?_, ?_⟩
  · rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_, h1 i hi]
    have hQs : star (Q i) = Q i :=
      ((h2 i hi).symm ▸ IsSelfAdjoint.mul_star_self (v i) : IsSelfAdjoint (Q i)).star_eq
    rw [← hl i hi, ← hl j hj, star_mul, hQs, mul_assoc, ← mul_assoc (Q i),
      hQQ i hi j hj hji.symm, zero_mul, mul_zero]
  · rw [star_sum, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun i hi => ?_
    rw [Finset.sum_eq_single_of_mem i hi fun j hj hji => ?_, h2 i hi]
    rw [← hr i hi, ← hr j hj, star_mul, (hP j hj).isSelfAdjoint.star_eq, mul_assoc,
      ← mul_assoc (P i), hPP i hi j hj hji.symm, zero_mul, mul_zero]

/-- Sums of two orthogonal equivalent projections are equivalent. -/
theorem add {p' q' : H →L[ℂ] H} (hp : IsStarProjection p) (hp' : IsStarProjection p')
    (hpp : p * p' = 0) (hqq : q * q' = 0) (h : ProjEquiv B p q) (h' : ProjEquiv B p' q') :
    ProjEquiv B (p + p') (q + q') := by
  have hq := h.isStarProjection hp
  have hq' := h'.isStarProjection hp'
  have e1 : p' * p = 0 := by
    simpa [hp.isSelfAdjoint.star_eq, hp'.isSelfAdjoint.star_eq] using congrArg star hpp
  have e2 : q' * q = 0 := by
    simpa [hq.isSelfAdjoint.star_eq, hq'.isSelfAdjoint.star_eq] using congrArg star hqq
  have := ProjEquiv.sum (B := B) (Finset.univ : Finset Bool)
    (P := fun b => if b then p else p') (Q := fun b => if b then q else q')
    (by simp [hp, hp']) (by simp [hpp, e1]) (by simp [hqq, e2]) (by simp [h, h'])
  simpa using this

end ProjEquiv

namespace ProjLE

/-- Subequivalence is transitive. -/
theorem trans (h : ProjLE B p q) (h' : ProjLE B q r) : ProjLE B p r := by
  obtain ⟨v, hv, h1, h2⟩ := h
  obtain ⟨w, hw, h3, h4⟩ := h'
  refine ⟨w * v, mul_mem hw hv, ?_, by rw [← mul_assoc, h4]⟩
  calc star (w * v) * (w * v) = star v * (star w * w * v) := by simp only [star_mul, mul_assoc]
    _ = p := by rw [h3, h2, h1]

/-- Subequivalence names an equivalent subprojection. -/
theorem exists_projEquiv (hp : IsStarProjection p) (h : ProjLE B p q) :
    ∃ r, IsStarProjection r ∧ ProjEquiv B p r ∧ q * r = r := by
  obtain ⟨v, hv, h1, h2⟩ := h
  exact ⟨v * star v, isStarProjection_mul_star hp h1, ⟨v, hv, h1, rfl⟩, by rw [← mul_assoc, h2]⟩

/-- A subprojection is subequivalent. -/
theorem of_mul_eq (hp : IsStarProjection p) (hpB : p ∈ B) (h : q * p = p) : ProjLE B p q :=
  ⟨p, hpB, by rw [hp.isSelfAdjoint.star_eq, hp.isIdempotentElem.eq], h⟩

/-- Only zero is subequivalent to zero. -/
theorem eq_zero (h : ProjLE B p 0) : p = 0 := by
  obtain ⟨v, -, rfl, h2⟩ := h
  rw [← h2, zero_mul, mul_zero]

end ProjLE

/-- A finite factor: trivial centre, and every isometry is unitary. -/
structure IsFiniteFactor (M : VonNeumannAlgebra H) : Prop where
  /-- The centre consists of scalars. -/
  centre : ∀ z ∈ M, z ∈ M.commutant → ∃ c : ℂ, z = c • (1 : H →L[ℂ] H)
  /-- Isometries are unitary. -/
  mul_star_eq_one : ∀ v ∈ M, star v * v = 1 → v * star v = 1

namespace IsFiniteFactor

/-- Any two projections are comparable. -/
theorem projLE_total (hM : M.IsFiniteFactor) (hpM : p ∈ M) (hqM : q ∈ M)
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    ProjLE M.toStarSubalgebra p q ∨ ProjLE M.toStarSubalgebra q p := by
  obtain ⟨v, hv, -, hvp, hqv, h⟩ :=
    exists_partialIsometry_comparison M hM.centre hpM hqM hp hq
  rcases h with h | h
  · exact Or.inl ⟨v, hv, h, hqv⟩
  · refine Or.inr ⟨star v, star_mem hv, by rw [star_star]; exact h, ?_⟩
    simpa [hp.isSelfAdjoint.star_eq] using congrArg star hvp

/-- Only the identity is as big as the identity. -/
theorem eq_one_of_projLE (hM : M.IsFiniteFactor) (h : ProjLE M.toStarSubalgebra 1 p) :
    p = 1 := by
  obtain ⟨v, hv, h1, h2⟩ := h
  have h3 := hM.mul_star_eq_one v hv h1
  calc p = p * (v * star v) := by rw [h3, mul_one]
    _ = 1 := by rw [← mul_assoc, h2, h3]

/-- A projection is not equivalent to a smaller one. -/
theorem eq_of_projEquiv (hM : M.IsFiniteFactor) (hq : IsStarProjection q)
    (hle : q * p = p) (h : ProjEquiv M.toStarSubalgebra q p) : p = q := by
  have hqM : q ∈ M := h.mem_left
  have hp := h.isStarProjection hq
  have hpM : p ∈ M := h.mem_right
  have h1 : ProjEquiv M.toStarSubalgebra (q + (1 - q)) (p + (1 - q)) := by
    refine h.add hq hq.one_sub (by rw [mul_sub, mul_one, hq.isIdempotentElem.eq, sub_self]) ?_
      (ProjEquiv.refl hq.one_sub (sub_mem (one_mem M) hqM))
    have := congrArg star hle
    rw [star_mul, hq.isSelfAdjoint.star_eq, hp.isSelfAdjoint.star_eq] at this
    rw [mul_sub, mul_one, this, sub_self]
  rw [add_sub_cancel] at h1
  have h2 := hM.eq_one_of_projLE (h1.projLE (.one _))
  calc p = p + (1 - q) - (1 - q) := (add_sub_cancel_right _ _).symm
    _ = q := by rw [h2, sub_sub_cancel]

/-- The complement of a projection is determined up to equivalence by the projection. -/
theorem projEquiv_one_sub (hM : M.IsFiniteFactor) (hp : IsStarProjection p)
    (h : ProjEquiv M.toStarSubalgebra p q) : ProjEquiv M.toStarSubalgebra (1 - p) (1 - q) := by
  have key : ∀ {a b}, IsStarProjection a → ProjEquiv M.toStarSubalgebra a b →
      ProjLE M.toStarSubalgebra (1 - a) (1 - b) →
      ProjEquiv M.toStarSubalgebra (1 - a) (1 - b) := by
    intro a b ha hab hle
    obtain ⟨r, hr, hr1, hr2⟩ := hle.exists_projEquiv ha.one_sub
    have hb := hab.isStarProjection ha
    have hbr : b * r = 0 := by
      rw [← hr2, ← mul_assoc, mul_sub, mul_one, hb.isIdempotentElem.eq, sub_self, zero_mul]
    have h1 := hab.add ha ha.one_sub
      (by rw [mul_sub, mul_one, ha.isIdempotentElem.eq, sub_self]) hbr hr1
    rw [add_sub_cancel] at h1
    have h2 := hM.eq_one_of_projLE (h1.projLE (.one _))
    rwa [← eq_sub_of_add_eq' h2]
  have hq := h.isStarProjection hp
  rcases hM.projLE_total (sub_mem (one_mem M) h.mem_left) (sub_mem (one_mem M) h.mem_right)
    hp.one_sub hq.one_sub with h1 | h1
  · exact key hp h h1
  · exact (key hq h.symm h1).symm

/-- Equivalent projections are conjugate by a unitary. -/
theorem exists_unitary (hM : M.IsFiniteFactor) (hp : IsStarProjection p)
    (h : ProjEquiv M.toStarSubalgebra p q) :
    ∃ u ∈ M, star u * u = 1 ∧ u * star u = 1 ∧ u * p * star u = q := by
  have hq := h.isStarProjection hp
  obtain ⟨v, hv, v1, v2⟩ := h
  obtain ⟨w, hw, w1, w2⟩ := hM.projEquiv_one_sub hp ⟨v, hv, v1, v2⟩
  have hvp := mul_eq_of_star_mul_self hp v1
  have hwp := mul_eq_of_star_mul_self hp.one_sub w1
  have hvq : q * v = v := by rw [← v2]; exact mul_star_mul_of_isStarProjection (v1.symm ▸ hp)
  have hwq : (1 - q) * w = w := by
    rw [← w2]; exact mul_star_mul_of_isStarProjection (w1.symm ▸ hp.one_sub)
  have c1 : star v * w = 0 := by
    rw [← hvq, ← hwq, star_mul, hq.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc q, mul_sub,
      mul_one, hq.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
  have c2 : v * star w = 0 := by
    rw [← hvp, ← hwp, star_mul, hp.one_sub.isSelfAdjoint.star_eq, mul_assoc, ← mul_assoc p,
      mul_sub, mul_one, hp.isIdempotentElem.eq, sub_self, zero_mul, mul_zero]
  have c1' : star w * v = 0 := by simpa using congrArg star c1
  have c2' : w * star v = 0 := by simpa using congrArg star c2
  refine ⟨v + w, add_mem hv hw, ?_, ?_, ?_⟩
  · rw [star_add, add_mul, mul_add, mul_add, v1, w1, c1, c1', add_zero, zero_add, add_sub_cancel]
  · rw [star_add, add_mul, mul_add, mul_add, v2, w2, c2, c2', add_zero, zero_add, add_sub_cancel]
  · have : (v + w) * p = v := by
      rw [add_mul, hvp, ← hwp, mul_assoc, sub_mul, one_mul, hp.isIdempotentElem.eq, sub_self,
        mul_zero, add_zero]
    rw [this, star_add, mul_add, v2, c2, add_zero]

end IsFiniteFactor

/-- A finite partition of the identity into equivalent projections of a star-algebra. -/
structure IsUniformPartition {ι : Type*} [Fintype ι] (B : StarSubalgebra ℂ (H →L[ℂ] H))
    (e : ι → H →L[ℂ] H) : Prop where
  /-- The members are projections. -/
  isStarProjection : ∀ a, IsStarProjection (e a)
  /-- They are orthogonal. -/
  mul_eq_zero : ∀ a b, a ≠ b → e a * e b = 0
  /-- They sum to one. -/
  sum_eq_one : ∑ a, e a = 1
  /-- They are equivalent. -/
  projEquiv : ∀ a b, ProjEquiv B (e a) (e b)

namespace IsUniformPartition

variable {ι κ : Type*} [Fintype ι] [Fintype κ] {e : ι → H →L[ℂ] H} {f : κ → H →L[ℂ] H}

/-- The members lie in the algebra. -/
theorem mem (h : IsUniformPartition B e) (a : ι) : e a ∈ B := (h.projEquiv a a).mem_left

/-- A partition of a subalgebra is one of the algebra. -/
theorem mono (hle : B₁ ≤ B) (h : IsUniformPartition B₁ e) : IsUniformPartition B e :=
  ⟨h.isStarProjection, h.mul_eq_zero, h.sum_eq_one, fun a b => (h.projEquiv a b).mono hle⟩

/-- The members are nonzero. -/
theorem ne_zero [Nontrivial H] (h : IsUniformPartition B e) (a : ι) : e a ≠ 0 := by
  intro ha
  have h0 : ∀ b, e b = 0 := fun b =>
    ((h.projEquiv b a).projLE (h.isStarProjection b) |> fun h' => (ha ▸ h').eq_zero)
  have h1 := h.sum_eq_one
  rw [Finset.sum_eq_zero fun b _ => h0 b] at h1
  exact zero_ne_one h1

/-- Sums of members are projections. -/
theorem isStarProjection_sum (h : IsUniformPartition B e) (s : Finset ι) :
    IsStarProjection (∑ a ∈ s, e a) := by
  classical
  refine ⟨?_, ?_⟩
  · rw [IsIdempotentElem, Finset.sum_mul_sum]
    refine Finset.sum_congr rfl fun a ha => ?_
    rw [Finset.sum_eq_single_of_mem a ha fun b _ hb => h.mul_eq_zero a b hb.symm,
      (h.isStarProjection a).isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff, star_sum]
    exact Finset.sum_congr rfl fun a _ => (h.isStarProjection a).isSelfAdjoint.star_eq

/-- A member outside a sum of members is orthogonal to it, one inside is fixed. -/
theorem sum_mul [DecidableEq ι] (h : IsUniformPartition B e) (s : Finset ι) (a : ι) :
    (∑ b ∈ s, e b) * e a = if a ∈ s then e a else 0 := by
  rw [Finset.sum_mul]
  split_ifs with ha
  · rw [Finset.sum_eq_single_of_mem a ha fun b _ hb => h.mul_eq_zero b a hb,
      (h.isStarProjection a).isIdempotentElem.eq]
  · exact Finset.sum_eq_zero fun b hb => h.mul_eq_zero b a fun hba => ha (hba ▸ hb)

/-- A sum of fewer members is subequivalent to a sum of more. -/
theorem projLE_of_card_le (h : IsUniformPartition B e) {s t : Finset ι}
    (hst : s.card ≤ t.card) : ProjLE B (∑ a ∈ s, e a) (∑ a ∈ t, e a) := by
  classical
  obtain ⟨σ, hσ⟩ : ∃ σ : s → t, Function.Injective σ := by
    obtain ⟨σ⟩ := Function.Embedding.nonempty_of_card_le (α := s) (β := t) (by simpa using hst)
    exact ⟨σ, σ.injective⟩
  have h1 := ProjEquiv.sum (B := B) (Finset.univ : Finset s)
    (P := fun a => e a) (Q := fun a => e (σ a)) (fun a _ => h.isStarProjection _)
    (fun a _ b _ hab => h.mul_eq_zero _ _ fun he => hab (Subtype.ext he))
    (fun a _ b _ hab => h.mul_eq_zero _ _ fun he => hab (hσ (Subtype.ext he)))
    (fun a _ => h.projEquiv _ _)
  rw [Finset.univ_eq_attach, Finset.sum_attach s (fun a => e a)] at h1
  refine (h1.projLE (h.isStarProjection_sum s)).trans (ProjLE.of_mul_eq ?_ h1.mem_right ?_)
  · exact h1.isStarProjection (h.isStarProjection_sum s)
  · rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun a _ => by rw [h.sum_mul, if_pos (σ a).2]

/-- Two commuting uniform partitions have a uniform partition as product. -/
theorem prod (he : IsUniformPartition B₁ e) (hf : IsUniformPartition B₂ f) (h₁ : B₁ ≤ B)
    (h₂ : B₂ ≤ B) (hc : ∀ x ∈ B₁, ∀ y ∈ B₂, x * y = y * x) :
    IsUniformPartition B fun c : ι × κ => e c.1 * f c.2 := by
  have hmul : ∀ a a' b b', e a * f b * (e a' * f b') = e a * e a' * (f b * f b') :=
    fun a a' b b' => by
    rw [mul_assoc, ← mul_assoc (f b), ← hc _ (he.mem a') _ (hf.mem b)]
    simp only [mul_assoc]
  refine ⟨fun c => ⟨?_, ?_⟩, fun c d hcd => ?_, ?_, fun c d => ?_⟩
  · rw [IsIdempotentElem, hmul, (he.isStarProjection _).isIdempotentElem.eq,
      (hf.isStarProjection _).isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff, star_mul, (he.isStarProjection _).isSelfAdjoint.star_eq,
      (hf.isStarProjection _).isSelfAdjoint.star_eq, hc _ (he.mem _) _ (hf.mem _)]
  · rw [hmul]
    rcases eq_or_ne c.1 d.1 with h | h
    · rw [hf.mul_eq_zero c.2 d.2 fun h' => hcd (Prod.ext h h'), mul_zero]
    · rw [he.mul_eq_zero _ _ h, zero_mul]
  · rw [Fintype.sum_prod_type, ← Finset.sum_mul_sum, he.sum_eq_one, hf.sum_eq_one, one_mul]
  · obtain ⟨v, hv, v1, v2⟩ := he.projEquiv c.1 d.1
    obtain ⟨w, hw, w1, w2⟩ := hf.projEquiv c.2 d.2
    refine ⟨v * w, mul_mem (h₁ hv) (h₂ hw), ?_, ?_⟩
    · rw [star_mul, mul_assoc, ← mul_assoc (star v), v1, ← mul_assoc,
        ← hc _ (he.mem _) _ (star_mem hw), mul_assoc, w1]
    · rw [star_mul, mul_assoc, ← mul_assoc w, w2, ← hc _ (star_mem hv) _ (hf.mem _),
        ← mul_assoc, v2]

/-- A partition conjugated by a unitary is a partition. -/
theorem conj (h : IsUniformPartition B e) {u : H →L[ℂ] H} (hu : u ∈ B) (h1 : star u * u = 1)
    (h2 : u * star u = 1) : IsUniformPartition B fun a => u * e a * star u := by
  have hmul : ∀ x y, u * x * star u * (u * y * star u) = u * (x * y) * star u := fun x y => by
    rw [show u * x * star u * (u * y * star u) = u * x * (star u * u) * y * star u by
      simp only [mul_assoc], h1, mul_one]
    simp only [mul_assoc]
  refine ⟨fun a => ⟨?_, ?_⟩, fun a b hab => ?_, ?_, fun a b => ?_⟩
  · rw [IsIdempotentElem, hmul, (h.isStarProjection a).isIdempotentElem.eq]
  · rw [isSelfAdjoint_iff, star_mul, star_mul, star_star,
      (h.isStarProjection a).isSelfAdjoint.star_eq, mul_assoc]
  · rw [hmul, h.mul_eq_zero a b hab, mul_zero, zero_mul]
  · rw [← Finset.sum_mul, ← Finset.mul_sum, h.sum_eq_one, mul_one, h2]
  · obtain ⟨v, hv, v1, v2⟩ := h.projEquiv a b
    refine ⟨u * v * star u, mul_mem (mul_mem hu hv) (star_mem hu), ?_, ?_⟩
    · rw [star_mul, star_mul, star_star, ← mul_assoc u (star v) (star u), hmul, v1]
    · rw [star_mul, star_mul, star_star, ← mul_assoc u (star v) (star u), hmul, v2]

/-- A reindexed partition is a partition. -/
theorem reindex (h : IsUniformPartition B e) (σ : κ ≃ ι) :
    IsUniformPartition B fun b => e (σ b) :=
  ⟨fun _ => h.isStarProjection _, fun _ _ hab => h.mul_eq_zero _ _ (σ.injective.ne hab),
    by rw [σ.sum_comp e, h.sum_eq_one], fun _ _ => h.projEquiv _ _⟩

end IsUniformPartition

/-- The image of a uniform partition under a homomorphism. -/
theorem IsUniformPartition.map {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H}
    (h : IsUniformPartition M.toStarSubalgebra e) {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K]
    (f : M.toStarSubalgebra →⋆ₐ[ℂ] (K →L[ℂ] K)) :
    IsUniformPartition f.range fun a => f ⟨e a, h.mem a⟩ := by
  refine ⟨fun a => ⟨?_, ?_⟩, fun a b hab => ?_, ?_, fun a b => ?_⟩
  · rw [IsIdempotentElem, ← map_mul]
    exact congrArg f (Subtype.ext (h.isStarProjection a).isIdempotentElem.eq)
  · rw [isSelfAdjoint_iff, ← map_star]
    exact congrArg f (Subtype.ext (h.isStarProjection a).isSelfAdjoint.star_eq)
  · rw [← map_mul, show (⟨e a, h.mem a⟩ * ⟨e b, h.mem b⟩ : M.toStarSubalgebra) = 0 from
      Subtype.ext (h.mul_eq_zero a b hab), map_zero]
  · rw [← map_sum, ← map_one f]
    exact congrArg f (Subtype.ext (by push_cast; exact h.sum_eq_one))
  · obtain ⟨v, hv, v1, v2⟩ := h.projEquiv a b
    refine ⟨f ⟨v, hv⟩, ⟨⟨v, hv⟩, rfl⟩, ?_, ?_⟩
    · rw [← map_star, ← map_mul]
      exact congrArg f (Subtype.ext v1)
    · rw [← map_star, ← map_mul]
      exact congrArg f (Subtype.ext v2)

/-- The image of a uniform partition under an antihomomorphism. -/
theorem IsUniformPartition.mapRev {ι : Type*} [Fintype ι] {e : ι → H →L[ℂ] H}
    (h : IsUniformPartition M.toStarSubalgebra e) {K : Type*} [NormedAddCommGroup K]
    [InnerProductSpace ℂ K] [CompleteSpace K] {B : StarSubalgebra ℂ (K →L[ℂ] K)}
    (f : M.toStarSubalgebra →ₗ[ℂ] (K →L[ℂ] K)) (hfB : ∀ x, f x ∈ B) (h1 : f 1 = 1)
    (hstar : ∀ x, f (star x) = star (f x)) (hmul : ∀ x y, f (x * y) = f y * f x) :
    IsUniformPartition B fun a => f ⟨e a, h.mem a⟩ := by
  refine ⟨fun a => ⟨?_, ?_⟩, fun a b hab => ?_, ?_, fun a b => ?_⟩
  · rw [IsIdempotentElem, ← hmul]
    exact congrArg f (Subtype.ext (h.isStarProjection a).isIdempotentElem.eq)
  · rw [isSelfAdjoint_iff, ← hstar]
    exact congrArg f (Subtype.ext (h.isStarProjection a).isSelfAdjoint.star_eq)
  · rw [← hmul, show (⟨e b, h.mem b⟩ * ⟨e a, h.mem a⟩ : M.toStarSubalgebra) = 0 from
      Subtype.ext (h.mul_eq_zero b a hab.symm), map_zero]
  · rw [← map_sum, ← h1]
    exact congrArg f (Subtype.ext (by push_cast; exact h.sum_eq_one))
  · obtain ⟨v, hv, v1, v2⟩ := h.projEquiv b a
    refine ⟨f ⟨v, hv⟩, hfB _, ?_, ?_⟩
    · rw [← hstar, ← hmul]
      exact congrArg f (Subtype.ext v2)
    · rw [← hstar, ← hmul]
      exact congrArg f (Subtype.ext v1)

/-- Star-closed generators that commute elementwise generate commuting algebras. -/
theorem commute_adjoin {s t : Set (H →L[ℂ] H)} (hs : ∀ x ∈ s, star x ∈ s)
    (hst : ∀ x ∈ s, ∀ y ∈ t, x * y = y * x) {x y : H →L[ℂ] H}
    (hx : x ∈ StarAlgebra.adjoin ℂ s) (hy : y ∈ StarAlgebra.adjoin ℂ t) : x * y = y * x := by
  have h1 : StarAlgebra.adjoin ℂ t ≤ StarSubalgebra.centralizer ℂ s :=
    StarAlgebra.adjoin_le fun b hb => (StarSubalgebra.mem_centralizer_iff _).2 fun g hg =>
      ⟨hst g hg b hb, hst _ (hs g hg) b hb⟩
  have h2 : StarAlgebra.adjoin ℂ s ≤
      StarSubalgebra.centralizer ℂ (StarAlgebra.adjoin ℂ t : Set (H →L[ℂ] H)) :=
    StarAlgebra.adjoin_le fun a ha => (StarSubalgebra.mem_centralizer_iff _).2 fun g hg =>
      ⟨(((StarSubalgebra.mem_centralizer_iff _).1 (h1 hg)) a ha).1.symm,
        (((StarSubalgebra.mem_centralizer_iff _).1 (h1 (star_mem hg))) a ha).1.symm⟩
  exact (((StarSubalgebra.mem_centralizer_iff _).1 (h2 hx)) y hy).1.symm

end VonNeumannAlgebra
