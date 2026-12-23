import Canon.Lemmas.TensorTower.Basic
import Mathlib.Data.Matrix.Basis

/-!
# Matrix units at a site of the infinite tensor power

The matrix units `siteUnit a k l` of the tensor factor at the site `a`, their relations, and the
decomposition of a local operator along one of its sites.
-/

namespace TensorTower

variable {n : ℕ} {S T : Finset ℕ}

/-- A configuration on the single site `a` is a value in `Fin n`. -/
def cstEquiv (n : ℕ) (a : ℕ) : Fin n ≃ Config n {a} where
  toFun k := fun _ => k
  invFun p := p ⟨a, Finset.mem_singleton_self a⟩
  left_inv _ := rfl
  right_inv p := by
    funext m
    have hm : m = ⟨a, Finset.mem_singleton_self a⟩ := Subtype.ext (Finset.mem_singleton.1 m.2)
    rw [hm]

/-- The matrix unit `E_{kl}` of the tensor factor at the site `a`. -/
noncomputable def siteUnit (a : ℕ) (k l : Fin n) : TensorTower n :=
  of {a} (Matrix.single (cstEquiv n a k) (cstEquiv n a l) 1)

/-- A matrix unit at the site `a` lies in the local algebra of `{a}`. -/
theorem siteUnit_mem_loc (a : ℕ) (k l : Fin n) : siteUnit a k l ∈ loc n {a} :=
  of_mem_loc _

/-- The product of two matrix units at the same site. -/
theorem siteUnit_mul_siteUnit (a : ℕ) (k l k' l' : Fin n) :
    siteUnit a k l * siteUnit a k' l' = if l = k' then siteUnit a k l' else 0 := by
  unfold siteUnit
  rw [← map_mul]
  by_cases h : l = k'
  · subst h
    rw [if_pos rfl, Matrix.single_mul_single_same, mul_one]
  · rw [if_neg h, Matrix.single_mul_single_of_ne, map_zero]
    exact fun h' => h ((cstEquiv n a).injective h')

/-- `E_{kl} E_{lm} = E_{km}`. -/
theorem siteUnit_mul_siteUnit_same (a : ℕ) (k l m : Fin n) :
    siteUnit a k l * siteUnit a l m = siteUnit a k m := by
  rw [siteUnit_mul_siteUnit, if_pos rfl]

/-- `E_{kl} E_{k'm} = 0` for `l ≠ k'`. -/
theorem siteUnit_mul_siteUnit_of_ne (a : ℕ) {l k' : Fin n} (h : l ≠ k') (k m : Fin n) :
    siteUnit a k l * siteUnit a k' m = 0 := by
  rw [siteUnit_mul_siteUnit, if_neg h]

/-- The diagonal matrix units at a site sum to one. -/
theorem sum_siteUnit_diag (a : ℕ) : ∑ k : Fin n, siteUnit a k k = (1 : TensorTower n) := by
  unfold siteUnit
  rw [← map_sum, ← map_one (of (n := n) {a})]
  congr 1
  funext p q
  rw [Matrix.sum_apply, Matrix.one_apply]
  simp only [Matrix.single_apply]
  rw [Finset.sum_eq_single ((cstEquiv n a).symm p)]
  · rw [Equiv.apply_symm_apply]
    by_cases hpq : p = q
    · rw [if_pos ⟨rfl, hpq⟩, if_pos hpq]
    · rw [if_neg (fun h => hpq h.2), if_neg hpq]
  · intro k _ hk
    rw [if_neg]
    rintro ⟨h1, -⟩
    exact hk (by rw [← h1, Equiv.symm_apply_apply])
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- The adjoint of a matrix unit. -/
theorem star_siteUnit (a : ℕ) (k l : Fin n) : star (siteUnit a k l) = siteUnit a l k := by
  unfold siteUnit
  rw [← map_star, Matrix.star_eq_conjTranspose, Matrix.conjTranspose_single, star_one]

/-- A matrix unit at a site outside `T` commutes with the local algebra of `T`. -/
theorem siteUnit_commute {a : ℕ} (ha : a ∉ T) (k l : Fin n) {y : TensorTower n}
    (hy : y ∈ loc n T) : siteUnit a k l * y = y * siteUnit a k l :=
  commute_of_mem_loc (Finset.disjoint_singleton_left.2 ha) (siteUnit_mem_loc a k l) hy

/-- Matrix units at different sites commute. -/
theorem siteUnit_commute_siteUnit {a b : ℕ} (hab : a ≠ b) (k l k' l' : Fin n) :
    siteUnit (n := n) a k l * siteUnit b k' l' = siteUnit b k' l' * siteUnit a k l :=
  siteUnit_commute (T := {b}) (fun h => hab (Finset.mem_singleton.1 h)) k l
    (siteUnit_mem_loc b k' l')

/-- The trace of an off-diagonal matrix unit at a site outside `T` times an element of the
local algebra of `T` vanishes. -/
theorem tr_siteUnit_mul_of_ne [NeZero n] {a : ℕ} (ha : a ∉ T) {k l : Fin n} (hkl : k ≠ l)
    {y : TensorTower n} (hy : y ∈ loc n T) : tr (siteUnit a k l * y) = 0 := by
  have h1 : siteUnit a k l * y = siteUnit a k k * (siteUnit a k l * y) := by
    rw [← mul_assoc, siteUnit_mul_siteUnit_same]
  rw [h1, tr_mul_comm, mul_assoc, ← siteUnit_commute ha k k hy, ← mul_assoc,
    siteUnit_mul_siteUnit_of_ne a hkl.symm, zero_mul, map_zero]

/-- The trace of a diagonal matrix unit at a site outside `T` times an element of the local
algebra of `T` does not depend on the diagonal entry. -/
theorem tr_siteUnit_mul_diag [NeZero n] {a : ℕ} (ha : a ∉ T) (k m : Fin n)
    {y : TensorTower n} (hy : y ∈ loc n T) :
    tr (siteUnit a k k * y) = tr (siteUnit a m m * y) := by
  have h1 : siteUnit a k k * y = siteUnit a k m * (siteUnit a m k * y) := by
    rw [← mul_assoc, siteUnit_mul_siteUnit_same]
  rw [h1, tr_mul_comm, mul_assoc, ← siteUnit_commute ha k m hy, ← mul_assoc,
    siteUnit_mul_siteUnit_same]

/-- The trace factorises over a matrix unit at a site outside `T` and the local algebra of `T`:
the trace of `E_{kl} y` is `tr y / n` for `k = l` and zero otherwise. -/
theorem tr_siteUnit_mul [NeZero n] {a : ℕ} (ha : a ∉ T) (k l : Fin n) {y : TensorTower n}
    (hy : y ∈ loc n T) :
    tr (siteUnit a k l * y) = if k = l then (n : ℂ)⁻¹ * tr y else 0 := by
  by_cases hkl : k = l
  · subst hkl
    rw [if_pos rfl]
    have hsum : ∑ m : Fin n, tr (siteUnit a m m * y) = tr y := by
      rw [← map_sum, ← Finset.sum_mul, sum_siteUnit_diag, one_mul]
    have hconst : ∑ m : Fin n, tr (siteUnit a m m * y) = n * tr (siteUnit a k k * y) := by
      rw [Finset.sum_congr rfl (fun m _ => tr_siteUnit_mul_diag ha m k hy), Finset.sum_const,
        Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    have hn : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.2 (NeZero.ne n)
    rw [← hsum, hconst, inv_mul_cancel_left₀ hn]
  · rw [if_neg hkl, tr_siteUnit_mul_of_ne ha hkl hy]

/-- The configuration on `T` equal to `k` at the site `a` and to `s` elsewhere. -/
def extend (a : ℕ) (s : Config n (T.erase a)) (k : Fin n) : Config n T :=
  fun m => if hm : m.1 = a then k else s ⟨m.1, Finset.mem_erase.2 ⟨hm, m.2⟩⟩

/-- Extending the restriction of `p` by the value of `p` at `a` gives back `p`. -/
theorem extend_res {a : ℕ} (ha : a ∈ T) (p : Config n T) :
    extend a (res (Finset.erase_subset a T) p) (p ⟨a, ha⟩) = p := by
  funext m
  by_cases hm : m.1 = a
  · have : m = ⟨a, ha⟩ := Subtype.ext hm
    simp [extend, this]
  · simp [extend, hm, res]

/-- The block of a matrix on `T` at the values `k`, `l` of the site `a`, a matrix on the other
sites. -/
def block (a : ℕ) (x : Loc n T) (k l : Fin n) : Loc n (T.erase a) :=
  Matrix.of fun s t => x (extend a s k) (extend a t l)

/-- The entries of a block. -/
theorem block_apply (a : ℕ) (x : Loc n T) (k l : Fin n) (s t : Config n (T.erase a)) :
    block a x k l s t = x (extend a s k) (extend a t l) := rfl

/-- A constant configuration on `{a}` is the restriction of `r` exactly when its value is the
value of `r` at `a`. -/
theorem cstEquiv_eq_res_iff {a : ℕ} (ha : a ∈ T) (r : Config n T) (k : Fin n) :
    cstEquiv n a k = res (Finset.singleton_subset_iff.2 ha) r ↔ k = r ⟨a, ha⟩ := by
  constructor
  · intro h
    exact congrFun h ⟨a, Finset.mem_singleton_self a⟩
  · intro h
    funext m
    have hm : m = ⟨a, Finset.mem_singleton_self a⟩ :=
      Subtype.ext (Finset.mem_singleton.1 m.2)
    rw [hm, h]
    rfl

/-- A matrix on `T` is the sum of its blocks at a site `a` of `T`, each tensored with the
corresponding matrix unit at `a`. -/
theorem eq_sum_block_mul_single {a : ℕ} (ha : a ∈ T) (x : Loc n T) :
    x = ∑ k, ∑ l, inclFun (Finset.erase_subset a T) (block a x k l) *
      inclFun (Finset.singleton_subset_iff.2 ha)
        (Matrix.single (cstEquiv n a k) (cstEquiv n a l) 1) := by
  have hd : Disjoint (T.erase a) {a} :=
    Finset.disjoint_singleton_right.2 (Finset.notMem_erase a T)
  funext p q
  have e : ∀ M : Fin n → Fin n → Loc n T, (∑ k, ∑ l, M k l) p q = ∑ k, ∑ l, M k l p q := by
    intro M
    rw [Matrix.sum_apply]
    exact Finset.sum_congr rfl (fun k _ => Matrix.sum_apply _ _ _ _)
  rw [e]
  have hag : AgreeOff (T.erase a ∪ {a}) p q := by
    intro m hm
    exfalso
    apply hm
    by_cases hma : m.1 = a
    · exact Finset.mem_union_right _ (Finset.mem_singleton.2 hma)
    · exact Finset.mem_union_left _ (Finset.mem_erase.2 ⟨hma, m.2⟩)
  have hterm : ∀ k l, (inclFun (Finset.erase_subset a T) (block a x k l) *
      inclFun (Finset.singleton_subset_iff.2 ha)
        (Matrix.single (cstEquiv n a k) (cstEquiv n a l) 1)) p q =
      if k = p ⟨a, ha⟩ ∧ l = q ⟨a, ha⟩ then
        block a x k l (res (Finset.erase_subset a T) p) (res (Finset.erase_subset a T) q)
      else 0 := by
    intro k l
    rw [inclFun_mul_inclFun _ _ hd, if_pos hag, Matrix.single_apply]
    simp only [cstEquiv_eq_res_iff ha, mul_ite, mul_one, mul_zero]
  simp only [hterm]
  rw [Finset.sum_eq_single (p ⟨a, ha⟩), Finset.sum_eq_single (q ⟨a, ha⟩)]
  · rw [if_pos ⟨rfl, rfl⟩, block_apply, extend_res ha, extend_res ha]
  · intro l _ hl'
    rw [if_neg (fun h => hl' h.2)]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro k _ hk'
    exact Finset.sum_eq_zero (fun l _ => if_neg (fun h => hk' h.1))
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- A local operator on `T` decomposes along a site `a` of `T`: it is a sum of products of local
operators on the other sites with the matrix units at `a`. -/
theorem exists_eq_sum_mul_siteUnit {a : ℕ} (ha : a ∈ T) {x : TensorTower n}
    (hx : x ∈ loc n T) :
    ∃ y : Fin n → Fin n → TensorTower n, (∀ k l, y k l ∈ loc n (T.erase a)) ∧
      x = ∑ k, ∑ l, y k l * siteUnit a k l := by
  obtain ⟨x, rfl⟩ := mem_loc.1 hx
  refine ⟨fun k l => of (T.erase a) (block a x k l), fun k l => of_mem_loc _, ?_⟩
  conv_lhs => rw [eq_sum_block_mul_single ha x]
  rw [map_sum]
  refine Finset.sum_congr rfl fun k _ => ?_
  rw [map_sum]
  refine Finset.sum_congr rfl fun l _ => ?_
  rw [map_mul]
  congr 1
  · exact of_incl (Finset.erase_subset a T) (block a x k l)
  · exact of_incl (Finset.singleton_subset_iff.2 ha) _

end TensorTower
