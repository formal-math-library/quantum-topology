/-
The crossing of two blocks of strands and its partial trace.
-/
import Canon.Lemmas.QuantumInvariant.TorusKnot.TensorPowerRep
import Canon.Lemmas.QuantumInvariant.MarkovTrace
import Canon.Lemmas.Garside.ArtinDelta

/-!
# The crossing of two blocks of strands and its partial trace

Let `c` be a matrix on the tensor square that satisfies the Yang–Baxter equation and `G` a matrix
against which the partial trace of `c` over the second factor is the scalar `a`.  The operator
`carryOp c p j` on `p + 1 + j` factors moves the block of the first `p + 1` factors past the last
`j`, one factor at a time.  Its partial trace over the last `j` factors, each weighted by `G`, is
`a ^ j` times the `j`-th power of the ascending product of the operators of `c` on the first
`p + 1` factors (`blockTrace_carryOp`): each factor is removed by a Markov move.  For
`j = p + 1` this is the full twist.

If moving the block past one factor sends `z ⊗ e` to `Λ e ⊗ z`, then `carryOp` sends `z ⊗ y` to
`Λ^(⊗ j) y ⊗ z` (`carryOp_mulVec`), so that the partial trace multiplies `z` as
`Λ^(⊗ (p + 1)) G^(⊗ (p + 1))` does (`blockTrace_mulVec`).

## Main definitions

* `QuantumInvariant.siteNat`, `QuantumInvariant.carryOp`, `QuantumInvariant.blockTrace`.
-/

open scoped Kronecker

namespace QuantumInvariant

open IsLinkValue SiteMatrix

variable {K : Type*} [Field K] {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The operator of `c` on the slots `i` and `i + 1` of `n` slots, extended to all natural
numbers by the identity. -/
def siteNat (c : Matrix (ι × ι) (ι × ι) K) (n i : ℕ) :
    Matrix (Fin n → ι) (Fin n → ι) K :=
  if h : i + 1 < n then pair ⟨i, by omega⟩ ⟨i + 1, h⟩ c else 1

omit [Fintype ι] in
/-- A member of the extended family on two slots that exist is the operator on these slots. -/
theorem siteNat_of_lt (c : Matrix (ι × ι) (ι × ι) K) {n i : ℕ} (h : i + 1 < n) :
    siteNat c n i = pair ⟨i, by omega⟩ ⟨i + 1, h⟩ c :=
  dif_pos h

omit [Fintype ι] in
/-- The operator of a letter is a member of the extended family. -/
theorem siteNat_eq_siteOp (c : Matrix (ι × ι) (ι × ι) K) {n i : ℕ} (h : i < n - 1) :
    siteNat c n i = siteOp ⟨i, h⟩ c := by
  rw [siteNat_of_lt c (by omega), siteOp_eq_pair]
  rfl

/-- The operators of a Yang–Baxter matrix satisfy Artin's relations. -/
theorem artinFamily_siteNat {c : Matrix (ι × ι) (ι × ι) K}
    (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
      siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c) (n : ℕ) :
    Garside.ArtinFamily (siteNat c n) (n - 1) where
  comm i j hij hj := by
    rw [siteNat_eq_siteOp c (show i < n - 1 by omega), siteNat_eq_siteOp c hj]
    exact (siteOp_commute (i := ⟨i, by omega⟩) (j := ⟨j, hj⟩) hij c c).eq
  braid i hi := by
    rw [siteNat_eq_siteOp c (show i < n - 1 by omega), siteNat_eq_siteOp c hi]
    exact siteOp_braid hybe (i := ⟨i, by omega⟩) (j := ⟨i + 1, hi⟩) rfl

/-- A shifted Artin family is one. -/
theorem artinFamily_shiftBy {M : Type*} [Monoid M] {f : ℕ → M} {N : ℕ}
    (h : Garside.ArtinFamily f N) (j k : ℕ) (hk : j + k ≤ N) :
    Garside.ArtinFamily (fun i => f (j + i)) k where
  comm a b hab hb := h.comm (j + a) (j + b) (by omega) (by omega)
  braid a ha := h.braid (j + a) (by omega)

/-- Two families with the same first `k` members have the same ascending product of length
`k`. -/
theorem ascProd_congr {M : Type*} [Monoid M] {f g : ℕ → M} :
    ∀ {k : ℕ}, (∀ i, i < k → f i = g i) → Garside.ascProd f k = Garside.ascProd g k
  | 0, _ => rfl
  | k + 1, h => by
    rw [Garside.ascProd_succ, Garside.ascProd_succ, ascProd_congr fun i hi => h i (by omega),
      h k (Nat.lt_succ_self k)]

/-- The first factor of an ascending product split off. -/
theorem ascProd_succ_left {M : Type*} [Monoid M] (f : ℕ → M) (k : ℕ) :
    Garside.ascProd f (k + 1) = f 0 * Garside.ascProd (fun i => f (i + 1)) k := by
  induction k with
  | zero => rw [Garside.ascProd_succ, Garside.ascProd_zero, Garside.ascProd_zero, one_mul, mul_one]
  | succ k ih => rw [Garside.ascProd_succ, ih, Garside.ascProd_succ, mul_assoc]

/-- Homomorphisms of monoids commute with ascending products. -/
theorem map_ascProd {M N : Type*} [Monoid M] [Monoid N] (φ : M →* N) (f : ℕ → M) (k : ℕ) :
    φ (Garside.ascProd f k) = Garside.ascProd (fun i => φ (f i)) k := by
  induction k with
  | zero => exact map_one φ
  | succ k ih => rw [Garside.ascProd_succ, map_mul, ih, Garside.ascProd_succ]

/-- The operator that moves the block of the first `p + 1` factors past the last `j` factors,
one factor at a time. -/
def carryOp (c : Matrix (ι × ι) (ι × ι) K) (p : ℕ) :
    (j : ℕ) → Matrix (Fin (p + 1 + j) → ι) (Fin (p + 1 + j) → ι) K
  | 0 => 1
  | j + 1 => Garside.ascProd (fun i => siteNat c (p + 1 + j + 1) (j + i)) (p + 1) *
      extend (carryOp c p j)

/-- The partial trace over the last `k` factors, each weighted by `G`. -/
def blockTrace (G : Matrix ι ι K) {N : ℕ} :
    (k : ℕ) → Matrix (Fin (N + k) → ι) (Fin (N + k) → ι) K → Matrix (Fin N → ι) (Fin N → ι) K
  | 0, Z => Z
  | k + 1, Z => blockTrace G k (ptraceLast (single (Fin.last (N + k)) G * Z))

/-- The partial trace over a block is homogeneous. -/
theorem blockTrace_smul (G : Matrix ι ι K) {N : ℕ} (r : K) :
    ∀ (k : ℕ) (Z : Matrix (Fin (N + k) → ι) (Fin (N + k) → ι) K),
      blockTrace G k (r • Z) = r • blockTrace G k Z
  | 0, _ => rfl
  | k + 1, Z => by
    rw [blockTrace, blockTrace, Matrix.mul_smul, ← blockTrace_smul G r k]
    congr 1
    ext b a
    simp only [ptraceLast_apply, Matrix.smul_apply, Finset.smul_sum]

omit [Fintype ι] in
/-- The operators on slots that are not the last are extensions. -/
theorem extend_siteNat (c : Matrix (ι × ι) (ι × ι) K) {n i : ℕ} (h : i + 1 < n) :
    siteNat c (n + 1) i = extend (siteNat c n i) := by
  rw [siteNat_of_lt c h, extend_pair, siteNat_of_lt c (by omega)]
  rfl

/-- The partial trace over the last factor, weighted by `G`, of the operator of `c` on the last
two factors is the scalar `a`. -/
theorem ptraceLast_single_mul_pair {G : Matrix ι ι K} {c : Matrix (ι × ι) (ι × ι) K} {a : K}
    (hpt : ∀ x y, ∑ u, ∑ v, G v u * c (x, u) (y, v) = a * (1 : Matrix ι ι K) x y) {M : ℕ}
    (l : Fin M) :
    ptraceLast (single (Fin.last M) G * pair l.castSucc (Fin.last M) c) =
      a • (1 : Matrix (Fin M → ι) (Fin M → ι) K) := by
  have hne : l.castSucc ≠ Fin.last M := (Fin.castSucc_lt_last l).ne
  have hM : ∀ x y : ι, ∑ z, (((1 : Matrix ι ι K) ⊗ₖ G) * c) (x, z) (y, z) * (fun _ => (1 : K)) z =
      if x = y then a else 0 := by
    intro x y
    have e : ∀ z, (((1 : Matrix ι ι K) ⊗ₖ G) * c) (x, z) (y, z) =
        ∑ u, G z u * c (x, u) (y, z) := by
      intro z
      rw [Matrix.mul_apply, Fintype.sum_prod_type, Finset.sum_eq_single x]
      · refine Finset.sum_congr rfl fun u _ => ?_
        rw [Matrix.kronecker_apply, Matrix.one_apply_eq, one_mul]
      · intro x' _ hx'
        refine Finset.sum_eq_zero fun u _ => ?_
        rw [Matrix.kronecker_apply, Matrix.one_apply_ne hx'.symm, zero_mul, zero_mul]
      · intro h
        exact absurd (Finset.mem_univ _) h
    simp only [e, mul_one]
    rw [Finset.sum_comm, hpt, Matrix.one_apply]
    split_ifs <;> simp
  have hd : (Matrix.diagonal fun _ : Fin (M + 1) → ι => (1 : K) * 1) = 1 := by
    rw [mul_one, Matrix.diagonal_one]
  have hpt' := ptraceLast_pair_mul_diagonal l (((1 : Matrix ι ι K) ⊗ₖ G) * c) (fun _ => 1)
    (fun _ => 1) a hM
  rw [hd, Matrix.mul_one, Matrix.diagonal_one] at hpt'
  have hG : single (Fin.last M) G = pair l.castSucc (Fin.last M) ((1 : Matrix ι ι K) ⊗ₖ G) := by
    rw [← single_mul_single_eq_pair hne, single_one, one_mul]
  rw [hG, ← pair_mul hne]
  exact hpt'

section Trace

variable {G : Matrix ι ι K} {c : Matrix (ι × ι) (ι × ι) K} {a : K}
  (hybe : siteOp (n := 3) 0 c * siteOp (n := 3) 1 c * siteOp (n := 3) 0 c =
    siteOp (n := 3) 1 c * siteOp (n := 3) 0 c * siteOp (n := 3) 1 c)
  (hpt : ∀ x y, ∑ u, ∑ v, G v u * c (x, u) (y, v) = a * (1 : Matrix ι ι K) x y)

include hybe hpt in
/-- **The partial trace of a crossing of blocks.**  The partial trace of `carryOp c p j`,
preceded by the `k`-th power of the ascending product on the slots `j, …, j + p`, is `a ^ j`
times the `(j + k)`-th power of the ascending product on the first `p + 1` slots. -/
theorem blockTrace_carryOp (p : ℕ) : ∀ j k : ℕ,
    blockTrace G j
        (Garside.ascProd (fun i => siteNat c (p + 1 + j) (j + i)) p ^ k * carryOp c p j) =
      a ^ j • Garside.ascProd (siteNat c (p + 1)) p ^ (j + k)
  | 0, k => by
    simp only [blockTrace, carryOp, mul_one, pow_zero, one_smul, Nat.zero_add]
  | j + 1, k => by
    set M := p + 1 + j with hMdef
    set D := Garside.ascProd (fun i => siteNat c M (j + i)) p with hD
    have hArt := artinFamily_siteNat hybe (M + 1)
    have hh := artinFamily_shiftBy hArt j (p + 1) (by omega)
    -- the ascending product on the shifted slots moves down past the carry
    have hshift : SemiconjBy (Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) (p + 1))
        (Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) p)
        (Garside.ascProd (fun i => siteNat c (M + 1) (j + 1 + i)) p) := by
      have key : ∀ r, r ≤ p →
          SemiconjBy (Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) (p + 1))
            (Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) r)
            (Garside.ascProd (fun i => siteNat c (M + 1) (j + 1 + i)) r) := by
        intro r
        induction r with
        | zero => exact fun _ => SemiconjBy.one_right _
        | succ r ih =>
          intro hr
          rw [Garside.ascProd_succ, Garside.ascProd_succ]
          refine (ih (by omega)).mul_right ?_
          have h1 := hh.mul_ascProd (i := r) (k := p + 1) (by omega) le_rfl
          unfold SemiconjBy
          simp only [show j + 1 + r = j + (r + 1) by omega]
          exact h1.symm
      exact key p le_rfl
    have hpow : Garside.ascProd (fun i => siteNat c (M + 1) (j + 1 + i)) p ^ k *
          Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) (p + 1) =
        Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) (p + 1) *
          Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) p ^ k :=
      (hshift.pow_right k).eq.symm
    have hext : Garside.ascProd (fun i => siteNat c (M + 1) (j + i)) p = extend D := by
      rw [hD, ← show extendHom (Garside.ascProd (fun i => siteNat c M (j + i)) p) =
        extend (Garside.ascProd (fun i => siteNat c M (j + i)) p) from rfl, map_ascProd]
      exact ascProd_congr fun i hi => extend_siteNat c (by omega)
    have htop : siteNat c (M + 1) (j + p) =
        pair (⟨j + p, by omega⟩ : Fin M).castSucc (Fin.last M) c := by
      rw [siteNat_of_lt c (by omega)]
      congr 1
      exact Fin.ext (show j + p + 1 = M by omega)
    have hZ : Garside.ascProd (fun i => siteNat c (M + 1) (j + 1 + i)) p ^ k *
          carryOp c p (j + 1) =
        extend D * siteNat c (M + 1) (j + p) * extend (D ^ k * carryOp c p j) := by
      rw [carryOp, ← mul_assoc, hpow, Garside.ascProd_succ, hext, extend_mul,
        ← show extendHom (D ^ k) = extend (D ^ k) from rfl, map_pow]
      simp only [← mul_assoc]
      rfl
    change blockTrace G j (ptraceLast (single (Fin.last M) G *
      (Garside.ascProd (fun i => siteNat c (M + 1) (j + 1 + i)) p ^ k *
        carryOp c p (j + 1)))) = _
    rw [hZ, htop, ← mul_assoc, ← mul_assoc, ← (commute_extend_single_last _ _).eq,
      mul_assoc (extend D), ptraceLast_mul_extend, ptraceLast_extend_mul,
      ptraceLast_single_mul_pair hpt, Matrix.mul_smul, Matrix.mul_one, Matrix.smul_mul,
      ← mul_assoc, ← pow_succ', blockTrace_smul, blockTrace_carryOp p j (k + 1), smul_smul,
      ← pow_succ', show j + (k + 1) = j + 1 + k by omega]

end Trace

/-! ### The action on products of vectors -/

/-- The tensor product of a vector of the module and a vector of the `m`-th tensor power. -/
def consVec (m : ℕ) (e : ι → K) (z : (Fin m → ι) → K) : (Fin (m + 1) → ι) → K :=
  fun f => e (f 0) * z (Fin.tail f)

omit [DecidableEq ι] in
/-- A sum over labellings with the first label split off. -/
theorem sum_cons {M : Type*} [AddCommMonoid M] {m : ℕ} (g : (Fin (m + 1) → ι) → M) :
    ∑ c : Fin (m + 1) → ι, g c = ∑ x : ι, ∑ c' : Fin m → ι, g (Fin.cons x c') := by
  rw [← (Fin.consEquiv fun _ : Fin (m + 1) => ι).sum_comp, Fintype.sum_prod_type]
  rfl

/-- The value of an operator on some of the sites: a sum over the labellings of these sites. -/
theorem embedOp_mulVec_apply {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ']
    [DecidableEq κ'] {φ : κ → κ'} (hφ : Function.Injective φ) (A : Matrix (κ → ι) (κ → ι) K)
    (w : (κ' → ι) → K) (f : κ' → ι) :
    (embedOp φ A).mulVec w f = ∑ t : κ → ι, A (f ∘ φ) t * w (Function.extend φ t f) := by
  simp only [Matrix.mulVec, dotProduct]
  symm
  refine Fintype.sum_of_injective (fun t : κ → ι => Function.extend φ t f) ?_ _ _ ?_ ?_
  · intro t t' h
    funext a
    have h1 := congrFun h (φ a)
    simpa only [hφ.extend_apply] using h1
  · intro h hh
    rw [embedOp_apply, if_neg, zero_mul]
    intro h1
    apply hh
    refine ⟨h ∘ φ, funext fun j => ?_⟩
    change Function.extend φ (h ∘ φ) f j = h j
    by_cases hj : ∃ a, φ a = j
    · obtain ⟨a, rfl⟩ := hj
      rw [hφ.extend_apply]
      rfl
    · rw [Function.extend_apply' _ _ _ hj]
      exact h1 j fun a ha => hj ⟨a, ha⟩
  · intro t
    have e : Function.extend φ t f ∘ φ = t := Function.extend_comp hφ t f
    rw [embedOp_apply, if_pos, e]
    intro j hj
    rw [Function.extend_apply' _ _ _ fun ⟨a, ha⟩ => hj a ha]

omit [Fintype ι] in
/-- An operator on some of the sites that is the identity there is the identity. -/
theorem embedOp_one {κ κ' : Type*} [Fintype κ] [DecidableEq κ] [Fintype κ'] [DecidableEq κ']
    (φ : κ → κ') : embedOp φ (1 : Matrix (κ → ι) (κ → ι) K) = 1 := by
  ext f g
  rw [embedOp_apply]
  by_cases h : f = g
  · subst h
    simp
  · rw [Matrix.one_apply_ne h]
    split_ifs with h1
    · rw [Matrix.one_apply_ne]
      intro h2
      refine h (funext fun j => ?_)
      by_cases hj : ∃ a, φ a = j
      · obtain ⟨a, rfl⟩ := hj
        exact congrFun h2 a
      · exact h1 j fun a ha => hj ⟨a, ha⟩
    · rfl

/-- An ascending product on shifted slots is the ascending product embedded along the shift. -/
theorem embedOp_ascProd (c : Matrix (ι × ι) (ι × ι) K) {n N j : ℕ} (φ : Fin n → Fin N)
    (hφ : ∀ i, (φ i).val = j + i.val) :
    ∀ k, k < n → embedOp φ (Garside.ascProd (siteNat c n) k) =
      Garside.ascProd (fun i => siteNat c N (j + i)) k
  | 0, _ => embedOp_one φ
  | k + 1, hk => by
    have hinj : Function.Injective φ := fun a b h => Fin.ext (by
      have h1 := congrArg Fin.val h
      rw [hφ, hφ] at h1
      omega)
    rw [Garside.ascProd_succ, Garside.ascProd_succ, embedOp_mul hinj,
      embedOp_ascProd c φ hφ k (by omega), siteNat_of_lt c hk, embedOp_pair hinj,
      siteNat_of_lt c (by have h1 := (φ ⟨k + 1, hk⟩).isLt; rw [hφ] at h1; simp only at h1; omega)]
    congr 2 <;> ext <;> simp [hφ, add_assoc]

/-- **The action of a crossing of blocks.**  If moving the block past one factor sends `z ⊗ e`
to `Λ e ⊗ z`, then moving it past `j` factors sends `z ⊗ y` to `Λ^(⊗ j) y ⊗ z`. -/
theorem carryOp_mulVec {c : Matrix (ι × ι) (ι × ι) K} {p : ℕ} {z : (Fin (p + 1) → ι) → K}
    {Λ : Matrix ι ι K}
    (hT : ∀ e, (Garside.ascProd (siteNat c (p + 1 + 1)) (p + 1)).mulVec (snocVec (p + 1) z e) =
      consVec (p + 1) (Λ.mulVec e) z) :
    ∀ (j : ℕ) (y : (Fin j → ι) → K) (f : Fin (p + 1 + j) → ι),
      (carryOp c p j).mulVec (fun g => z (fun i => g ⟨i, by omega⟩) *
          y (fun i => g ⟨p + 1 + i, by omega⟩)) f =
        (powOp Λ).mulVec y (fun i => f ⟨i, by omega⟩) * z (fun i => f ⟨j + i, by omega⟩)
  | 0, y, f => by
    rw [carryOp, Matrix.one_mulVec, powOp_fin_zero, Matrix.one_mulVec, mul_comm]
    congr 1
    · exact congrArg y (funext fun i => i.elim0)
    · exact congrArg z (funext fun i => by congr 1; exact Fin.ext (Nat.zero_add _).symm)
  | j + 1, y, f => by
    set φ : Fin (p + 1 + 1) → Fin (p + 1 + j + 1) := fun i => ⟨j + i, by omega⟩ with hφdef
    have hinj : Function.Injective φ := fun a b h => Fin.ext (by
      have h1 := congrArg Fin.val h
      simp only [hφdef] at h1
      omega)
    rw [carryOp, ← embedOp_ascProd c φ (fun i => rfl) (p + 1) (by omega),
      ← Matrix.mulVec_mulVec]
    -- the block has moved past the first `j` factors
    set w : (Fin (p + 1 + j + 1) → ι) → K := fun g =>
      (powOp Λ).mulVec (fun q => y (Fin.snoc q (g (Fin.last (p + 1 + j)))))
          (fun i : Fin j => g ⟨i, by omega⟩) *
        z (fun i => g ⟨j + i, by omega⟩) with hw
    have hIH : (extend (carryOp c p j)).mulVec (fun g => z (fun i => g ⟨i, by omega⟩) *
        y (fun i => g ⟨p + 1 + i, by omega⟩)) = w := by
      funext g
      have h1 := carryOp_mulVec hT j (fun q => y (Fin.snoc q (g (Fin.last (p + 1 + j)))))
        (Fin.init g)
      simp only [hw]
      refine Eq.trans ?_ (h1.trans ?_)
      · simp only [Matrix.mulVec, dotProduct]
        rw [sum_snoc]
        refine Finset.sum_congr rfl fun q _ => ?_
        rw [Finset.sum_eq_single (g (Fin.last (p + 1 + j)))]
        · rw [extend_apply, Fin.snoc_last, if_pos rfl, Fin.init_snoc]
          congr 1
          congr 1
          · exact congrArg z (funext fun i => Fin.snoc_castSucc (α := fun _ => ι) _ _
              (⟨i, by omega⟩ : Fin (p + 1 + j)))
          · refine congrArg y (funext fun i => ?_)
            induction i using Fin.lastCases with
            | last => simp only [Fin.snoc_last]; exact Fin.snoc_last (α := fun _ => ι) _ _
            | cast i =>
              rw [Fin.snoc_castSucc]
              exact Fin.snoc_castSucc (α := fun _ => ι) _ _
                (⟨p + 1 + i, by omega⟩ : Fin (p + 1 + j))
        · intro x _ hx
          rw [extend_apply, Fin.snoc_last, if_neg (Ne.symm hx), zero_mul]
        · intro hx
          exact absurd (Finset.mem_univ _) hx
      · rfl
    refine Eq.trans (congrArg (fun u => (embedOp φ _).mulVec u f) hIH) ?_
    rw [embedOp_mulVec_apply hinj]
    -- the values of the labelling after the replacement
    have hin : ∀ (t : Fin (p + 1 + 1) → ι) (i : Fin (p + 1 + 1)),
        Function.extend φ t f ⟨j + i, by omega⟩ = t i := fun t i => hinj.extend_apply t f i
    have hout : ∀ (t : Fin (p + 1 + 1) → ι) (i : Fin j),
        Function.extend φ t f ⟨i, by omega⟩ = f ⟨i, by omega⟩ := fun t i =>
      Function.extend_apply' _ _ _ fun ⟨b, hb⟩ => by
        have h1 := congrArg Fin.val hb
        simp only [hφdef] at h1
        omega
    set q₀ : Fin j → ι := fun i => f ⟨i, by omega⟩ with hq₀
    set z₀ : Fin (p + 1) → ι := fun i => f ⟨j + 1 + i, by omega⟩ with hz₀
    have hstep : ∀ t : Fin (p + 1 + 1) → ι, w (Function.extend φ t f) =
        ∑ e : ι, (powOp Λ).mulVec (fun q => y (Fin.snoc q e)) q₀ *
          snocVec (p + 1) z (Pi.single e 1) t := by
      intro t
      have hl : Function.extend φ t f (Fin.last (p + 1 + j)) = t (Fin.last (p + 1)) := by
        rw [← hin t (Fin.last (p + 1))]
        congr 1
        exact Fin.ext (show p + 1 + j = j + (p + 1) by omega)
      rw [Finset.sum_eq_single (t (Fin.last (p + 1)))]
      · simp only [hw, snocVec, Pi.single_eq_same, mul_one]
        rw [hl]
        congr 1
        · exact congrArg _ (funext fun i => hout t i)
        · exact congrArg z (funext fun i => hin t i.castSucc)
      · intro e _ he
        simp [snocVec, he.symm]
      · intro h
        exact absurd (Finset.mem_univ _) h
    have hval : ∀ e : ι, ∑ t, Garside.ascProd (siteNat c (p + 1 + 1)) (p + 1) (f ∘ φ) t *
        snocVec (p + 1) z (Pi.single e 1) t = Λ (f ⟨j, by omega⟩) e * z z₀ := by
      intro e
      have h1 := congrFun (hT (Pi.single e 1)) (f ∘ φ)
      simp only [Matrix.mulVec, dotProduct] at h1
      rw [h1, consVec, Matrix.mulVec_single_one]
      exact congrArg₂ (· * ·) (congrArg (fun i => Λ i e) (congrArg f (Fin.ext (Nat.add_zero j))))
        (congrArg z (funext fun i => congrArg f (Fin.ext (show j + (i.val + 1) = j + 1 + i.val by omega))))
    have hpow : (powOp Λ).mulVec y (fun i : Fin (j + 1) => f ⟨i, by omega⟩) =
        ∑ e : ι, Λ (f ⟨j, by omega⟩) e * (powOp Λ).mulVec (fun q => y (Fin.snoc q e)) q₀ := by
      simp only [Matrix.mulVec, dotProduct, powOp, Matrix.of_apply, Finset.mul_sum]
      rw [sum_snoc, Finset.sum_comm]
      refine Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun q _ => ?_
      rw [Fin.prod_univ_castSucc]
      simp only [Fin.snoc_castSucc, Fin.snoc_last, Fin.val_castSucc, Fin.val_last, hq₀]
      ring
    calc ∑ t, Garside.ascProd (siteNat c (p + 1 + 1)) (p + 1) (f ∘ φ) t *
          w (Function.extend φ t f)
        = ∑ e : ι, (powOp Λ).mulVec (fun q => y (Fin.snoc q e)) q₀ *
            ∑ t, Garside.ascProd (siteNat c (p + 1 + 1)) (p + 1) (f ∘ φ) t *
              snocVec (p + 1) z (Pi.single e 1) t := by
          simp only [hstep, Finset.mul_sum]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun e _ => Finset.sum_congr rfl fun t _ => by ring
      _ = (powOp Λ).mulVec y (fun i : Fin (j + 1) => f ⟨i, by omega⟩) * z z₀ := by
          rw [hpow, Finset.sum_mul]
          exact Finset.sum_congr rfl fun e _ => by rw [hval e]; ring

/-- One step of the entries of the partial trace over a block. -/
theorem sum_ptraceLast_single (G : Matrix ι ι K) {N k : ℕ}
    (Z : Matrix (Fin (N + (k + 1)) → ι) (Fin (N + (k + 1)) → ι) K) (b a : Fin N → ι)
    (x : Fin k → ι) :
    ∑ y : Fin k → ι, powOp G y x *
        ptraceLast (single (Fin.last (N + k)) G * Z) (Fin.append b x) (Fin.append a y) =
      ∑ u : ι, ∑ y : Fin (k + 1) → ι, powOp G y (Fin.snoc x u) *
        Z (Fin.append b (Fin.snoc x u)) (Fin.append a y) := by
  simp only [ptraceLast_apply, single_last_mul_apply, Fin.snoc_last, Fin.init_snoc,
    Finset.mul_sum]
  calc ∑ y : Fin k → ι, ∑ v : ι, ∑ u : ι, powOp G y x *
        (G v u * Z (Fin.snoc (Fin.append b x) u) (Fin.snoc (Fin.append a y) v))
      = ∑ u : ι, ∑ y : Fin k → ι, ∑ v : ι, powOp G (Fin.snoc y v) (Fin.snoc x u) *
          Z (Fin.append b (Fin.snoc x u)) (Fin.append a (Fin.snoc y v)) := by
        rw [Finset.sum_comm (s := (Finset.univ : Finset ι))
          (t := (Finset.univ : Finset (Fin k → ι)))]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun u _ => Finset.sum_congr rfl fun v _ => ?_
        rw [Fin.append_snoc, Fin.append_snoc]
        simp only [powOp, Matrix.of_apply, Fin.prod_univ_castSucc, Fin.snoc_castSucc,
          Fin.snoc_last]
        ring
    _ = _ := Finset.sum_congr rfl fun u _ => (sum_snoc fun y : Fin (k + 1) → ι =>
        powOp G y (Fin.snoc x u) * Z (Fin.append b (Fin.snoc x u)) (Fin.append a y)).symm

/-- The entries of the partial trace over a block. -/
theorem blockTrace_apply (G : Matrix ι ι K) {N : ℕ} (k : ℕ)
    (Z : Matrix (Fin (N + k) → ι) (Fin (N + k) → ι) K) (b a : Fin N → ι) :
    blockTrace G k Z b a = ∑ x : Fin k → ι, ∑ y : Fin k → ι,
      powOp G y x * Z (Fin.append b x) (Fin.append a y) := by
  induction k with
  | zero =>
    have e : ∀ (u : Fin N → ι) (v : Fin 0 → ι), Fin.append u v = u := fun u v =>
      funext fun i => Fin.append_left u v i
    rw [Fintype.sum_unique, Fintype.sum_unique, e, e, powOp_fin_zero, Matrix.one_apply_eq,
      one_mul]
    rfl
  | succ k ih =>
    rw [blockTrace, ih]
    refine Eq.trans ?_ (sum_snoc _).symm
    exact Finset.sum_congr rfl fun x _ => sum_ptraceLast_single G Z b a x

/-- **The partial trace of the crossing of two equal blocks on a vector.**  If moving the block
past one factor sends `z ⊗ e` to `Λ e ⊗ z`, the partial trace of the crossing of the two blocks
maps `z` to `Λ^(⊗) (G^(⊗) z)`. -/
theorem blockTrace_mulVec {c : Matrix (ι × ι) (ι × ι) K} {p : ℕ} {z : (Fin (p + 1) → ι) → K}
    {G Λ : Matrix ι ι K}
    (hT : ∀ e, (Garside.ascProd (siteNat c (p + 1 + 1)) (p + 1)).mulVec (snocVec (p + 1) z e) =
      consVec (p + 1) (Λ.mulVec e) z) :
    (blockTrace G (p + 1) (carryOp c p (p + 1))).mulVec z =
      (powOp Λ).mulVec ((powOp G).mulVec z) := by
  funext b
  have hcol : ∀ x y : Fin (p + 1) → ι,
      ∑ a : Fin (p + 1) → ι, carryOp c p (p + 1) (Fin.append b x) (Fin.append a y) * z a =
        powOp Λ b y * z x := by
    intro x y
    have h1 := carryOp_mulVec hT (p + 1) (Pi.single y 1) (Fin.append b x)
    have hb : (fun i : Fin (p + 1) =>
        Fin.append b x (⟨i, by omega⟩ : Fin (p + 1 + (p + 1)))) = b :=
      funext fun i => Fin.append_left b x i
    have hx : (fun i : Fin (p + 1) =>
        Fin.append b x (⟨p + 1 + i, by omega⟩ : Fin (p + 1 + (p + 1)))) = x :=
      funext fun i => Fin.append_right b x i
    rw [hb, hx, Matrix.mulVec_single_one] at h1
    refine Eq.trans ?_ (h1.trans rfl)
    simp only [Matrix.mulVec, dotProduct]
    rw [← (Fin.appendEquiv (p + 1) (p + 1)).sum_comp, Fintype.sum_prod_type]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [Finset.sum_eq_single y]
    · have e1 : (fun i : Fin (p + 1) =>
          Fin.append a y (⟨i, by omega⟩ : Fin (p + 1 + (p + 1)))) = a :=
        funext fun i => Fin.append_left a y i
      have e2 : (fun i : Fin (p + 1) =>
          Fin.append a y (⟨p + 1 + i, by omega⟩ : Fin (p + 1 + (p + 1)))) = y :=
        funext fun i => Fin.append_right a y i
      change _ = _ * (z (fun i => Fin.append a y _) * (Pi.single y 1 : (Fin (p + 1) → ι) → K)
        (fun i => Fin.append a y _))
      rw [e1, e2, Pi.single_eq_same, mul_one]
      rfl
    · intro y' _ hy'
      have e2 : (fun i : Fin (p + 1) =>
          Fin.append a y' (⟨p + 1 + i, by omega⟩ : Fin (p + 1 + (p + 1)))) = y' :=
        funext fun i => Fin.append_right a y' i
      change _ * (z (fun i => Fin.append a y' _) * (Pi.single y 1 : (Fin (p + 1) → ι) → K)
        (fun i => Fin.append a y' _)) = 0
      rw [e2, Pi.single_eq_of_ne hy', mul_zero, mul_zero]
    · intro h
      exact absurd (Finset.mem_univ _) h
  simp only [Matrix.mulVec, dotProduct, blockTrace_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  calc ∑ x : Fin (p + 1) → ι, ∑ a : Fin (p + 1) → ι, ∑ y : Fin (p + 1) → ι,
        powOp G y x * carryOp c p (p + 1) (Fin.append b x) (Fin.append a y) * z a
      = ∑ x : Fin (p + 1) → ι, ∑ y : Fin (p + 1) → ι,
          powOp G y x * (powOp Λ b y * z x) := by
        refine Finset.sum_congr rfl fun x _ => ?_
        rw [Finset.sum_comm]
        refine Finset.sum_congr rfl fun y _ => ?_
        rw [← hcol x y, Finset.mul_sum]
        exact Finset.sum_congr rfl fun a _ => by ring
    _ = _ := by
        rw [Finset.sum_comm]
        exact Finset.sum_congr rfl fun y _ => Finset.sum_congr rfl fun x _ => by ring

end QuantumInvariant
