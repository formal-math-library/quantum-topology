import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowExclusion
import Canon.Other.Proofs.Lemmas.LinkHomology.KhovanovRozansky.RowOperations

/-!
# Splitting off a row with a power of a variable and zero

Let `π : R → R'` have a section `ρ` that is a map of algebras and let its kernel be the multiples
of a regular element `x`. If a row of a Koszul factorization over `R` has `c xⁿ`, `c` invertible,
in its first column and `0` in its second, and the other rows come from `R'` along `ρ`, then the
factorization is, up to homotopy, the sum of `n` odd copies of the one of the other rows: the
copy `l` is the coefficient of `xˡ` at the sets with that row.
-/

namespace Canon.LinkHomology.KhovanovRozansky

variable {A R R' : Type*} [CommRing A] [CommRing R] [CommRing R'] [Algebra A R] [Algebra A R']
  {π : R →ₐ[A] R'} {x : R} (s : RowSection π x) (ρ : R' →ₐ[A] R)

namespace RowSection

variable (hρ : ∀ v, s.lift v = ρ v)

include hρ

lemma quot_section (v : R') : s.quot (ρ v) = 0 :=
  hρ v ▸ quot_lift (b := fun _ : Fin 1 => x) (r := 0) s v

lemma quot_section_mul (v : R') (u : R) : s.quot (ρ v * u) = ρ v * s.quot u := by
  have h := congrArg s.quot (show x * (ρ v * s.quot u) = ρ v * u - ρ (v * π u) by
    rw [mul_left_comm, s.mul_quot, hρ, map_mul, mul_sub])
  rw [s.quot_mul, map_sub, s.quot_section ρ hρ, sub_zero] at h
  exact h.symm

lemma map_section (v : R') : π (ρ v) = v := hρ v ▸ s.map_lift v

lemma quot_pow_section_mul (l : ℕ) (v : R') (u : R) :
    (s.quot ^ l) (ρ v * u) = ρ v * (s.quot ^ l) u := by
  induction l generalizing u with
  | zero => rfl
  | succ l ih =>
    rw [pow_succ', Module.End.mul_apply, ih, s.quot_section_mul ρ hρ, Module.End.mul_apply]

omit hρ

lemma quot_pow_pow_mul (l : ℕ) (u : R) : (s.quot ^ l) (x ^ l * u) = u := by
  induction l generalizing u with
  | zero => simp
  | succ l ih => rw [pow_succ s.quot, Module.End.mul_apply, pow_succ', mul_assoc, s.quot_mul, ih]

lemma map_quot_pow_pow_mul {l m : ℕ} (h : l < m) (u : R) :
    π ((s.quot ^ l) (x ^ m * u)) = 0 := by
  obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
  rw [show x ^ (l + i + 1) * u = x ^ l * (x ^ (i + 1) * u) by ring, s.quot_pow_pow_mul,
    map_mul, map_pow, s.map_eq_zero, zero_pow (Nat.succ_ne_zero i), zero_mul]

include hρ

lemma map_quot_pow_pow_section (l m : ℕ) (v : R') :
    π ((s.quot ^ l) (x ^ m * ρ v)) = if l = m then v else 0 := by
  rcases lt_trichotomy l m with h | rfl | h
  · rw [if_neg h.ne, s.map_quot_pow_pow_mul h]
  · rw [if_pos rfl, s.quot_pow_pow_mul, s.map_section ρ hρ]
  · obtain ⟨i, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [if_neg h.ne', show m + i + 1 = i + 1 + m by ring, pow_add, Module.End.mul_apply,
      s.quot_pow_pow_mul, pow_succ, Module.End.mul_apply, s.quot_section ρ hρ, map_zero, map_zero]

/-- An element is its first `N` digits and a multiple of `x ^ N`. -/
lemma sum_pow_mul_section (N : ℕ) (u : R) :
    ∑ l ∈ Finset.range N, x ^ l * ρ (π ((s.quot ^ l) u)) + x ^ N * (s.quot ^ N) u = u := by
  induction N with
  | zero => simp
  | succ N ih =>
    conv_rhs => rw [← ih]
    rw [Finset.sum_range_succ, pow_succ' s.quot, Module.End.mul_apply, pow_succ, mul_assoc (x ^ N),
      s.mul_quot, hρ]
    ring

end RowSection

variable {m : ℕ} (r : Fin (m + 1))

/-- The digit `l` at the sets with the row `r`. -/
def monomialProjection (l : ℕ) : (Finset (Fin (m + 1)) → R) →ₗ[A] (Finset (Fin m) → R') :=
  LinearMap.pi fun T => (koszulSign (withRow r T) r : R') •
    (π.toLinearMap ∘ₗ (s.quot ^ l) ∘ₗ LinearMap.proj (insert r (withRow r T)))

/-- The copy `l`, as multiples of `xˡ` at the sets with the row `r`. -/
def monomialInclusion (x : R) (l : ℕ) :
    (Finset (Fin m) → R') →ₗ[A] (Finset (Fin (m + 1)) → R) :=
  LinearMap.pi fun S => if r ∈ S then (koszulSign S r : R) •
    (LinearMap.mulLeft A (x ^ l) ∘ₗ ρ.toLinearMap ∘ₗ LinearMap.proj (withoutRow r S)) else 0

/-- The homotopy: division by `c xⁿ` from the sets with `r` to those without, `d` being the
inverse of `c`. -/
def monomialHomotopy (n : ℕ) (d : A) :
    (Finset (Fin (m + 1)) → R) →ₗ[A] (Finset (Fin (m + 1)) → R) :=
  LinearMap.pi fun S => if r ∈ S then 0 else
    ((koszulSign S r : R) * algebraMap A R d) • ((s.quot ^ n) ∘ₗ LinearMap.proj (insert r S))

variable {r}

lemma exists_withRow (S : Finset (Fin (m + 1))) :
    ∃ T : Finset (Fin m), S = withRow r T ∨ S = insert r (withRow r T) := by
  refine ⟨withoutRow r S, ?_⟩
  by_cases h : r ∈ S
  · refine Or.inr (Finset.ext fun y => ?_)
    rcases Fin.eq_self_or_eq_succAbove r y with rfl | ⟨i, rfl⟩
    · simp [h]
    · simp [withoutRow, mem_withRow, Fin.succAbove_ne]
  · exact Or.inl (withRow_withoutRow h).symm

lemma withoutRow_insert (T : Finset (Fin m)) : withoutRow r (insert r (withRow r T)) = T := by
  ext i
  simp [withoutRow, mem_withRow, Fin.succAbove_ne]

lemma symmDiff_withRow_self (T : Finset (Fin m)) :
    symmDiff (withRow r T) {r} = insert r (withRow r T) := by
  ext y
  by_cases hy : y = r <;> simp [hy, Finset.mem_symmDiff, notMem_withRow]

lemma symmDiff_insert_self (T : Finset (Fin m)) :
    symmDiff (insert r (withRow r T)) {r} = withRow r T := by
  rw [← symmDiff_withRow_self, symmDiff_symmDiff_cancel_right]

lemma symmDiff_insert_succAbove (T : Finset (Fin m)) (i : Fin m) :
    symmDiff (insert r (withRow r T)) {r.succAbove i} = insert r (withRow r (symmDiff T {i})) := by
  rw [← symmDiff_withRow_self, symmDiff_right_comm, withRow_symmDiff, symmDiff_withRow_self]

lemma koszulSign_insert_self {S : Type*} [CommRing S] (T : Finset (Fin m)) :
    (koszulSign (insert r (withRow r T)) r : S) = koszulSign (withRow r T) r := by
  rw [← symmDiff_withRow_self, koszulSign_symmDiff, if_neg (lt_irrefl r), one_mul]

/-- Adding the row `r` and changing another row anticommute. -/
lemma koszulSign_mul_insert {S : Type*} [CommRing S] (T : Finset (Fin m)) (i : Fin m) :
    (koszulSign (withRow r T) r * koszulSign (insert r (withRow r T)) (r.succAbove i) : S) =
      -(koszulSign T i * koszulSign (withRow r (symmDiff T {i})) r) := by
  rw [← symmDiff_withRow_self, koszulSign_symmDiff, ← withRow_symmDiff, koszulSign_symmDiff,
    koszulSign_withRow]
  rcases lt_or_gt_of_ne (Fin.succAbove_ne r i) with h | h
  · rw [if_pos h, if_neg (asymm h)]; ring
  · rw [if_neg (asymm h), if_pos h]; ring

lemma koszulDifferential_apply_succAbove (a b : Fin (m + 1) → R) (v : Finset (Fin (m + 1)) → R)
    (S : Finset (Fin (m + 1))) : koszulDifferential a b v S =
      koszulTerm a b r v S + ∑ i, koszulTerm a b (r.succAbove i) v S := by
  rw [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply,
    Fin.sum_univ_succAbove _ r]

lemma monomialInclusion_apply_withRow (l : ℕ) (v : Finset (Fin m) → R') (T : Finset (Fin m)) :
    monomialInclusion ρ r x l v (withRow r T) = 0 := by
  simp [monomialInclusion, notMem_withRow]

lemma monomialInclusion_apply_insert (l : ℕ) (v : Finset (Fin m) → R') (T : Finset (Fin m)) :
    monomialInclusion ρ r x l v (insert r (withRow r T)) =
      koszulSign (withRow r T) r * (x ^ l * ρ (v T)) := by
  simp [monomialInclusion, withoutRow_insert, koszulSign_insert_self]

lemma monomialHomotopy_apply_insert (n : ℕ) (d : A) (v : Finset (Fin (m + 1)) → R)
    (T : Finset (Fin m)) : monomialHomotopy s r n d v (insert r (withRow r T)) = 0 := by
  simp [monomialHomotopy]

lemma monomialHomotopy_apply_withRow (n : ℕ) (d : A) (v : Finset (Fin (m + 1)) → R)
    (T : Finset (Fin m)) : monomialHomotopy s r n d v (withRow r T) =
      koszulSign (withRow r T) r * algebraMap A R d * (s.quot ^ n)
          (v (insert r (withRow r T))) := by
  simp [monomialHomotopy, notMem_withRow]

lemma monomialProjection_apply (l : ℕ) (v : Finset (Fin (m + 1)) → R) (T : Finset (Fin m)) :
    monomialProjection s r l v T =
      koszulSign (withRow r T) r * π ((s.quot ^ l) (v (insert r (withRow r T)))) := rfl

variable (hρ : ∀ v, s.lift v = ρ v) {a b : Fin (m + 1) → R} {a' b' : Fin m → R'}
  (ha : ∀ i, a (r.succAbove i) = ρ (a' i)) (hb : ∀ i, b (r.succAbove i) = ρ (b' i))
  {n : ℕ} {c d : A} (hcd : d * c = 1) (har : a r = algebraMap A R c * x ^ n) (hbr : b r = 0)

include ha hb in
lemma entry_succAbove (T : Finset (Fin m)) (i : Fin m) :
    (if r.succAbove i ∈ withRow r T then a (r.succAbove i) else b (r.succAbove i)) =
      ρ (if i ∈ T then a' i else b' i) := by
  simp only [mem_withRow, ha, hb, apply_ite ρ]

include hρ in
lemma monomialProjection_monomialInclusion (l l' : ℕ) (v : Finset (Fin m) → R') :
    monomialProjection s r l (monomialInclusion ρ r x l' v) = if l = l' then v else 0 := by
  funext T
  have hsg : (koszulSign (withRow r T) r : R) = ρ (koszulSign (withRow r T) r) :=
    (map_koszulSign ρ.toRingHom _ _).symm
  rw [monomialProjection_apply, monomialInclusion_apply_insert, hsg,
    s.quot_pow_section_mul ρ hρ, map_mul, s.map_section ρ hρ, ← mul_assoc, koszulSign_mul_self,
    one_mul, s.map_quot_pow_pow_section ρ hρ]
  split <;> rfl

include hρ ha hb har in
lemma monomialProjection_koszulDifferential {l : ℕ} (hl : l < n) (v : Finset (Fin (m + 1)) → R) :
    monomialProjection s r l (koszulDifferential a b v) =
      -koszulDifferential a' b' (monomialProjection s r l v) := by
  funext T
  simp only [Pi.neg_apply, monomialProjection_apply, koszulDifferential_apply_succAbove (r := r)]
  simp only [koszulDifferential_eq_sum, LinearMap.sum_apply, Finset.sum_apply, map_add, map_sum,
    mul_add, Finset.mul_sum, ← Finset.sum_neg_distrib]
  have h0 : π ((s.quot ^ l) (koszulTerm a b r v (insert r (withRow r T)))) = 0 := by
    simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert_self, if_true,
      symmDiff_insert_self, har]
    rw [← mul_assoc, mul_right_comm _ (x ^ n), mul_comm _ (x ^ n), ← mul_assoc,
      mul_right_comm, mul_comm, ← mul_assoc, mul_comm _ (x ^ n), mul_assoc,
      s.map_quot_pow_pow_mul hl]
  rw [h0, mul_zero, zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  have hsg : (koszulSign (insert r (withRow r T)) (r.succAbove i) : R) =
      ρ (koszulSign (insert r (withRow r T)) (r.succAbove i)) :=
    (map_koszulSign ρ.toRingHom _ _).symm
  simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert,
    Fin.succAbove_ne, false_or, entry_succAbove ρ ha hb, symmDiff_insert_succAbove, hsg,
    ← map_mul, s.quot_pow_section_mul ρ hρ, monomialProjection_apply]
  rw [map_mul, s.map_section ρ hρ, ← mul_assoc, ← mul_assoc, koszulSign_mul_insert]
  ring

include ha hb hbr in
lemma koszulDifferential_monomialInclusion (l : ℕ) (v : Finset (Fin m) → R') :
    koszulDifferential a b (monomialInclusion ρ r x l v) =
      -monomialInclusion ρ r x l (koszulDifferential a' b' v) := by
  funext S
  simp only [Pi.neg_apply, koszulDifferential_apply_succAbove (r := r)]
  obtain ⟨T, rfl | rfl⟩ := exists_withRow (r := r) S
  · rw [monomialInclusion_apply_withRow, neg_zero, Finset.sum_eq_zero fun i _ => ?_, add_zero]
    · simp [koszulTerm, notMem_withRow, hbr]
    · simp [koszulTerm, withRow_symmDiff, monomialInclusion_apply_withRow]
  · simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert,
      Fin.succAbove_ne, false_or, symmDiff_insert_self, monomialInclusion_apply_withRow, mul_zero,
      zero_add, entry_succAbove ρ ha hb, symmDiff_insert_succAbove, monomialInclusion_apply_insert,
      koszulDifferential_eq_sum, Finset.sum_apply, LinearMap.sum_apply, map_sum, Finset.mul_sum,
      ← Finset.sum_neg_distrib]
    refine Finset.sum_congr rfl fun i _ => ?_
    have hsg : ρ (koszulSign T i) = koszulSign T i := map_koszulSign ρ.toRingHom _ _
    have h : (koszulSign (insert r (withRow r T)) (r.succAbove i) *
        koszulSign (withRow r (symmDiff T {i})) r : R) =
          -(koszulSign (withRow r T) r * koszulSign T i) := by
      have h1 := koszulSign_mul_insert (S := R) (r := r) T i
      have h2 := koszulSign_mul_self (R := R) (withRow r T) r
      have h3 := koszulSign_mul_self (R := R) (withRow r (symmDiff T {i})) r
      linear_combination (koszulSign (withRow r T) r *
        koszulSign (withRow r (symmDiff T {i})) r) * h1 -
        koszulSign (insert r (withRow r T)) (r.succAbove i) *
          koszulSign (withRow r (symmDiff T {i})) r * h2 -
        koszulSign (withRow r T) r * koszulSign T i * h3
    rw [map_mul, map_mul, hsg]
    linear_combination ρ (if i ∈ T then a' i else b' i) * x ^ l * ρ (v (symmDiff T {i})) * h

include hρ ha hb hcd har hbr in
lemma sub_sum_monomialInclusion_monomialProjection (v : Finset (Fin (m + 1)) → R) :
    v - ∑ l ∈ Finset.range n, monomialInclusion ρ r x l (monomialProjection s r l v) =
      koszulDifferential a b (monomialHomotopy s r n d v) +
        monomialHomotopy s r n d (koszulDifferential a b v) := by
  have hd : algebraMap A R d * algebraMap A R c = 1 := by rw [← map_mul, hcd, map_one]
  funext S
  simp only [Pi.sub_apply, Pi.add_apply, Finset.sum_apply,
    koszulDifferential_apply_succAbove (r := r)]
  obtain ⟨T, rfl | rfl⟩ := exists_withRow (r := r) S
  · rw [Finset.sum_eq_zero fun l _ => monomialInclusion_apply_withRow ρ l _ T, sub_zero,
      monomialHomotopy_apply_withRow, koszulDifferential_apply_succAbove (r := r)]
    have hr0 : koszulTerm a b r (monomialHomotopy s r n d v) (withRow r T) = 0 := by
      simp [koszulTerm, notMem_withRow, hbr]
    have hr1 : (s.quot ^ n) (koszulTerm a b r v (insert r (withRow r T))) =
        koszulSign (withRow r T) r * algebraMap A R c * v (withRow r T) := by
      simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert_self, if_true,
        symmDiff_insert_self, har, koszulSign_insert_self]
      rw [show koszulSign (withRow r T) r * (algebraMap A R c * x ^ n) * v (withRow r T) =
        x ^ n * (koszulSign (withRow r T) r * algebraMap A R c * v (withRow r T)) by ring,
        s.quot_pow_pow_mul]
    simp only [map_add, map_sum, mul_add, Finset.mul_sum, hr0, hr1, zero_add]
    have hpair : ∀ i, koszulTerm a b (r.succAbove i) (monomialHomotopy s r n d v) (withRow r T) +
        koszulSign (withRow r T) r * algebraMap A R d *
          (s.quot ^ n) (koszulTerm a b (r.succAbove i) v (insert r (withRow r T))) =
              0 := fun i => by
      have hsg : (koszulSign (insert r (withRow r T)) (r.succAbove i) : R) =
          ρ (koszulSign (insert r (withRow r T)) (r.succAbove i)) :=
        (map_koszulSign ρ.toRingHom _ _).symm
      simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert,
        Fin.succAbove_ne, false_or, entry_succAbove ρ ha hb, withRow_symmDiff,
        monomialHomotopy_apply_withRow, symmDiff_insert_succAbove, koszulSign_withRow, hsg,
        ← map_mul, s.quot_pow_section_mul ρ hρ]
      rw [map_mul, ← hsg]
      linear_combination algebraMap A R d * ρ (if i ∈ T then a' i else b' i) *
        (s.quot ^ n) (v (insert r (withRow r (symmDiff T {i})))) *
          koszulSign_mul_insert (S := R) (r := r) T i
    have hsum := Finset.sum_eq_zero (s := Finset.univ) fun i _ => hpair i
    rw [Finset.sum_add_distrib] at hsum
    linear_combination -hsum - v (withRow r T) * hd -
      algebraMap A R d * algebraMap A R c * v (withRow r T) *
        koszulSign_mul_self (R := R) (withRow r T) r
  · have hlhs : ∑ l ∈ Finset.range n,
        monomialInclusion ρ r x l (monomialProjection s r l v) (insert r (withRow r T)) =
        ∑ l ∈ Finset.range n, x ^ l * ρ (π ((s.quot ^ l) (v (insert r (withRow r T))))) := by
      refine Finset.sum_congr rfl fun l _ => ?_
      rw [monomialInclusion_apply_insert, monomialProjection_apply, map_mul,
        show ρ (koszulSign (withRow r T) r) = koszulSign (withRow r T) r from
          map_koszulSign ρ.toRingHom _ _]
      linear_combination x ^ l * ρ (π ((s.quot ^ l) (v (insert r (withRow r T))))) *
        koszulSign_mul_self (R := R) (withRow r T) r
    rw [hlhs, monomialHomotopy_apply_insert, add_zero,
      Finset.sum_eq_zero (s := (Finset.univ : Finset (Fin m))) fun i _ => ?_, add_zero]
    · simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, Finset.mem_insert_self, if_true,
        symmDiff_insert_self, monomialHomotopy_apply_withRow, koszulSign_insert_self, har]
      linear_combination -s.sum_pow_mul_section ρ hρ n (v (insert r (withRow r T))) -
        x ^ n * (s.quot ^ n) (v (insert r (withRow r T))) * hd -
        algebraMap A R d * algebraMap A R c * x ^ n *
          (s.quot ^ n) (v (insert r (withRow r T))) *
            koszulSign_mul_self (R := R) (withRow r T) r
    · simp only [koszulTerm, LinearMap.coe_mk, AddHom.coe_mk, symmDiff_insert_succAbove,
        monomialHomotopy_apply_insert, mul_zero]

end Canon.LinkHomology.KhovanovRozansky
