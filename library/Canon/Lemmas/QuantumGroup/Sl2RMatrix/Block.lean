import Canon.Lemmas.Garside.ArtinDelta
import Canon.Lemmas.QuantumGroup.Sl2RMatrix.TensorPower

/-!
# The universal `R`-matrix of a block of sites

On the `(p + 1)`-st tensor power of a Weyl module of quantum `sl₂`, the `R`-matrices that join
the first `p` sites to the last one multiply to the `R`-matrix of the block of the first `p`
sites and the last site: the quasi-`R`-matrix built from the action of `E` (or `F`) on the
block through the iterated coproduct, times the Cartan twist between the block and the last
site.  Carrying the last strand around the first `p` strands and back is the product of the two
`R`-matrices of the block, and the `R`-matrix of the block intertwines the coproduct of `E`
with the opposite coproduct.

## Main definitions

* `QuantumGroup.Sl2RMatrix.cartanLast`, `QuantumGroup.Sl2RMatrix.thetaLast`,
  `QuantumGroup.Sl2RMatrix.thetaLastOp`: the Cartan twist and the two quasi-`R`-matrices
  between the block of the first `p` sites and the last site.
* `QuantumGroup.Sl2RMatrix.braidingNat`: the braiding on two neighbouring sites, indexed by a
  natural number.

## Main results

* `QuantumGroup.Sl2RMatrix.descProd_braidingNat_mul_ascProd`: the last strand carried around the
  first `p` strands is `R₂₁ R₁₂` for the block and the last site.
* `QuantumGroup.Sl2RMatrix.thetaLast_mul_cartanLast_mul_eAll`: the `R`-matrix of the block
  intertwines the coproduct of `E` with the opposite coproduct.
-/

open SiteMatrix

noncomputable section

namespace QuantumGroup.Sl2RMatrix

section Step

variable {k : Type*} [CommRing k] {A : Type*} [Ring A] [Algebra k A] {v : kˣ}

/-- One step of the coproduct of the quasi-`R`-matrix: if a twist `D` commutes with `y` and
turns `z` into `z κ`, and `y κ` and `x` commute up to `v²`, then the product of the truncated
quasi-`R`-matrices of `x` and of `y`, with the twist in between, is the one of `x + y κ`. -/
private theorem sum_mul_sum_step {x y z κ D D' : A}
    (hq : y * κ * x = ((v : k) ^ 2) • (x * (y * κ))) (c : ℕ → k)
    (hadd : ∀ a b, c a * c b = c (a + b) * ((v : k) ^ (a * b) * qBinomial v (a + b) a))
    (n : ℕ) (hz : z ^ (n + 1) = 0) (hDy : Commute D y) (hDz : D * z = z * κ * D)
    (hzκ : Commute z κ) (hzy : Commute z y) (hyκ : Commute y κ) :
    (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) * D *
        ((∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b)) * D') =
      (∑ m ∈ Finset.range (n + 1), c m • ((x + y * κ) ^ m * z ^ m)) * (D * D') := by
  have hmove : D * ∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b) =
      (∑ b ∈ Finset.range (n + 1), c b • (y ^ b * (z ^ b * κ ^ b))) * D := by
    rw [Finset.mul_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun b _ => ?_
    have s1 : Commute D (y ^ b) := hDy.pow_right b
    have s2 : SemiconjBy D (z ^ b) ((z * κ) ^ b) := SemiconjBy.pow_right hDz b
    have s3 : (z * κ) ^ b = z ^ b * κ ^ b := hzκ.mul_pow b
    rw [mul_smul_comm, smul_mul_assoc]
    congr 1
    calc D * (y ^ b * z ^ b) = (D * y ^ b) * z ^ b := by rw [mul_assoc]
      _ = y ^ b * (D * z ^ b) := by rw [s1.eq, mul_assoc]
      _ = y ^ b * (z ^ b * κ ^ b) * D := by rw [s2.eq, s3, ← mul_assoc]
  have hterm : ∀ a b : ℕ, x ^ a * z ^ a * (y ^ b * (z ^ b * κ ^ b)) =
      x ^ a * (y * κ) ^ b * z ^ (a + b) := by
    intro a b
    have c1 : z ^ a * y ^ b = y ^ b * z ^ a := (hzy.pow_pow a b).eq
    have c2 : z ^ (a + b) * κ ^ b = κ ^ b * z ^ (a + b) := (hzκ.pow_pow (a + b) b).eq
    calc x ^ a * z ^ a * (y ^ b * (z ^ b * κ ^ b))
        = x ^ a * (z ^ a * y ^ b) * (z ^ b * κ ^ b) := by simp only [mul_assoc]
      _ = x ^ a * y ^ b * (z ^ (a + b) * κ ^ b) := by
          rw [c1, pow_add]
          simp only [mul_assoc]
      _ = x ^ a * (y ^ b * κ ^ b) * z ^ (a + b) := by
          rw [c2]
          simp only [mul_assoc]
      _ = x ^ a * (y * κ) ^ b * z ^ (a + b) := by rw [hyκ.mul_pow]
  rw [sum_add_pow_mul_pow (v := v) hq c hadd n hz]
  calc (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) * D *
        ((∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b)) * D')
      = (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) *
          (D * ∑ b ∈ Finset.range (n + 1), c b • (y ^ b * z ^ b)) * D' := by
        simp only [mul_assoc]
    _ = (∑ a ∈ Finset.range (n + 1), c a • (x ^ a * z ^ a)) *
          (∑ b ∈ Finset.range (n + 1), c b • (y ^ b * (z ^ b * κ ^ b))) * (D * D') := by
        rw [hmove]
        simp only [mul_assoc]
    _ = _ := by
        congr 1
        rw [Finset.sum_mul_sum]
        refine Finset.sum_congr rfl fun a _ => Finset.sum_congr rfl fun b _ => ?_
        rw [smul_mul_smul_comm, hterm]

end Step

section Sites

variable {K : Type*} [Field K] (v : Kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- `K` on a set of sites and `E` at one of these sites commute up to `v²`. -/
private theorem kSet_mul_single_E {S : Finset ι} {i : ι} (hi : i ∈ S) :
    kSet v n S * single i (Sl2Weyl.E v n) =
      ((v : K) ^ 2) • (single i (Sl2Weyl.E v n) * kSet v n S) := by
  have hi' : i ∉ S.erase i := Finset.notMem_erase i S
  rw [← Finset.insert_erase hi, kSet_insert v n hi', mul_assoc,
    (kSet_commute_single v n hi' _).eq, ← mul_assoc, ← single_mul, Sl2Weyl.K_mul_E,
    single_smul, single_mul, zpow_ofNat, Units.val_pow_eq_pow_val, smul_mul_assoc, mul_assoc]

/-- A non-zero entry of the `R`-matrix on the sites `i`, `j` sits at two labellings that agree
away from `i` and `j` and have the same sum of labels at `i` and `j`. -/
private theorem rSite_ne_zero {i j : ι} (hij : i ≠ j) {b a : ι → Fin (n + 1)}
    (h : rSite v n i j b a ≠ 0) :
    (∀ l, l ≠ i → l ≠ j → b l = a l) ∧
      ((b i : Fin (n + 1)) : ℕ) + ((b j : Fin (n + 1)) : ℕ) =
        ((a i : Fin (n + 1)) : ℕ) + ((a j : Fin (n + 1)) : ℕ) := by
  have hb : rSite v n i j b a = braiding v n i j (b ∘ Equiv.swap i j) a := by
    unfold braiding
    rw [permRows_apply]
    congr 1
    funext l
    simp
  rw [hb] at h
  obtain ⟨h1, h2⟩ := braiding_ne_zero v n hij h
  refine ⟨fun l hli hlj => ?_, ?_⟩
  · have := h1 l hli hlj
    rwa [Function.comp_apply, Equiv.swap_apply_of_ne_of_ne hli hlj] at this
  · rw [Function.comp_apply, Function.comp_apply, Equiv.swap_apply_left,
      Equiv.swap_apply_right] at h2
    omega

/-- The `R`-matrix on the sites `i`, `j` commutes with the operator `K` on every set of sites
that contains both or none of `i` and `j`. -/
private theorem rSite_commute_kSet (w : Kˣ) {i j : ι} (hij : i ≠ j) {S : Finset ι}
    (hS : i ∈ S ↔ j ∈ S) : Commute (rSite v n i j) (kSet w n S) := by
  refine (diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_).symm
  obtain ⟨h1, h2⟩ := rSite_ne_zero v n hij hba
  congr 2
  have h3 : (((b i : Fin (n + 1)) : ℕ) : ℤ) + (((b j : Fin (n + 1)) : ℕ) : ℤ) =
      (((a i : Fin (n + 1)) : ℕ) : ℤ) + (((a j : Fin (n + 1)) : ℕ) : ℤ) := by
    exact_mod_cast h2
  by_cases hi : i ∈ S
  · have hj : j ∈ Finset.erase S i := Finset.mem_erase.mpr ⟨hij.symm, hS.mp hi⟩
    rw [← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase _ _ hj,
      ← Finset.add_sum_erase S _ hi, ← Finset.add_sum_erase _ _ hj]
    have h4 : ∑ l ∈ (S.erase i).erase j, ((n : ℤ) - 2 * (((b l : Fin (n + 1)) : ℕ) : ℤ)) =
        ∑ l ∈ (S.erase i).erase j, ((n : ℤ) - 2 * (((a l : Fin (n + 1)) : ℕ) : ℤ)) :=
      Finset.sum_congr rfl fun l hl => by
        rw [h1 l (Finset.ne_of_mem_erase (Finset.mem_of_mem_erase hl))
          (Finset.ne_of_mem_erase hl)]
    rw [h4]
    linarith
  · have hj : j ∉ S := fun hj => hi (hS.mpr hj)
    exact Finset.sum_congr rfl fun l hl => by
      rw [h1 l (fun hli => hi (hli ▸ hl)) fun hlj => hj (hlj ▸ hl)]

/-- The `R`-matrix intertwines the coproduct `E ⊗ 1 + K ⊗ E` on two sites with the opposite
coproduct. -/
private theorem rSite_mul_coprodE (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) {i j : ι} (hij : i ≠ j) :
    rSite v n i j *
        (single i (Sl2Weyl.E v n) + single i (Sl2Weyl.K v n) * single j (Sl2Weyl.E v n)) =
      (single j (Sl2Weyl.E v n) + single j (Sl2Weyl.K v n) * single i (Sl2Weyl.E v n)) *
        rSite v n i j := by
  rw [rSite_eq_rmat v n hfac]
  exact rmat_mul_coprod (rel_weyl v n (inv_mul_cancel₀ hd))
    (fun i j hij x y => single_commute hij x y) (cartanRel_weyl v n) (coeff_succ v hfac hd)
    (Sl2Weyl.E_pow_succ v n) hij

end Sites

section Block

variable {K : Type*} [Field K] (v : Kˣ) (n : ℕ) {ι : Type*} [Fintype ι] [DecidableEq ι]
  (s : ℕ → ι) (l : ι)

/-- The action of `E` on the block of the sites `s 0, …, s (k - 1)` through the iterated
coproduct: the sum over `i < k` of `K` at the sites `s 0, …, s (i - 1)` times `E` at `s i`. -/
private def eBlk (k : ℕ) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) K :=
  ∑ i ∈ Finset.range k, kSet v n ((Finset.range i).image s) * single (s i) (Sl2Weyl.E v n)

/-- The action of `F` on the block of the sites `s 0, …, s (k - 1)` through the iterated
coproduct: the sum over `i < k` of `F` at `s i` times `K⁻¹` at the sites
`s (i + 1), …, s (k - 1)`. -/
private def fBlk (k : ℕ) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) K :=
  ∑ i ∈ Finset.range k,
    single (s i) (Sl2Weyl.F v n) * kSet v⁻¹ n ((Finset.Ico (i + 1) k).image s)

/-- The Cartan twist between the block of the sites `s 0, …, s (k - 1)` and the site `l`. -/
private def dBlk (k : ℕ) : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) K :=
  Matrix.diagonal fun a => ∏ i ∈ Finset.range k, cartanFun v n (a (s i)) (a l)

omit [Fintype ι] in
/-- A site of a sequence of different sites is not among the earlier ones. -/
private theorem notMem_image_range {s : ℕ → ι} {k : ℕ} (hs : ∀ i j, i < j → j < k → s i ≠ s j)
    {i j : ℕ} (hij : i ≤ j) (hj : j < k) : s j ∉ (Finset.range i).image s := by
  intro h
  obtain ⟨m, hm, hmj⟩ := Finset.mem_image.1 h
  exact hs m j (lt_of_lt_of_le (Finset.mem_range.1 hm) hij) hj hmj

/-- The action of `E` on a block with one more site. -/
private theorem eBlk_succ (k : ℕ) :
    eBlk v n s (k + 1) =
      eBlk v n s k + kSet v n ((Finset.range k).image s) * single (s k) (Sl2Weyl.E v n) :=
  Finset.sum_range_succ _ k

/-- The action of `F` on a block with one more site. -/
private theorem fBlk_succ (k : ℕ) (hs : ∀ i j, i < j → j < k + 1 → s i ≠ s j) :
    fBlk v n s (k + 1) =
      fBlk v n s k * single (s k) (Sl2Weyl.Kinv v n) + single (s k) (Sl2Weyl.F v n) := by
  unfold fBlk
  rw [Finset.sum_range_succ, Finset.Ico_self, Finset.image_empty, kSet_empty, mul_one,
    Finset.sum_mul]
  congr 1
  refine Finset.sum_congr rfl fun i hi => ?_
  have hk : s k ∉ (Finset.Ico (i + 1) k).image s := by
    intro h
    obtain ⟨m, hm, hmk⟩ := Finset.mem_image.1 h
    exact hs m k (Finset.mem_Ico.1 hm).2 (Nat.lt_succ_self k) hmk
  rw [Nat.Ico_succ_right_eq_insert_Ico (Nat.succ_le_of_lt (Finset.mem_range.1 hi)),
    Finset.image_insert, kSet_insert v⁻¹ n hk, K_inv, ← mul_assoc, mul_assoc,
    ← (kSet_commute_single v⁻¹ n hk _).eq, ← mul_assoc]

omit [DecidableEq ι] in
/-- The Cartan twist of the empty block is `1`. -/
private theorem dBlk_zero : dBlk v n s l 0 = 1 := by
  unfold dBlk
  simp

/-- The Cartan twist of a block with one more site. -/
private theorem dBlk_succ (k : ℕ) :
    dBlk v n s l (k + 1) = dBlk v n s l k * cartan v n (s k) l := by
  unfold dBlk cartan
  rw [Matrix.diagonal_mul_diagonal]
  congr 1
  funext a
  exact Finset.prod_range_succ _ k

/-- `K` on a block with one more site. -/
private theorem kSet_image_range_succ (w : Kˣ) {k : ℕ} (hk : s k ∉ (Finset.range k).image s) :
    kSet w n ((Finset.range (k + 1)).image s) =
      kSet w n ((Finset.range k).image s) * single (s k) (Sl2Weyl.K w n) := by
  rw [Finset.range_add_one, Finset.image_insert, kSet_insert w n hk,
    (kSet_commute_single w n hk _).eq]

/-- An operator at a site outside the block commutes with the action of `E` on the block. -/
private theorem single_commute_eBlk {k : ℕ} {j : ι} (hj : ∀ i, i < k → s i ≠ j)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Commute (single j G) (eBlk v n s k) := by
  unfold eBlk
  refine Commute.sum_right _ _ _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine (kSet_commute_single v n ?_ G).symm.mul_right (single_commute (hj i hi').symm G _)
  intro h
  obtain ⟨m, hm, hmj⟩ := Finset.mem_image.1 h
  exact hj m ((Finset.mem_range.1 hm).trans hi') hmj

/-- An operator at a site outside the block commutes with the action of `F` on the block. -/
private theorem single_commute_fBlk {k : ℕ} {j : ι} (hj : ∀ i, i < k → s i ≠ j)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Commute (single j G) (fBlk v n s k) := by
  unfold fBlk
  refine Commute.sum_right _ _ _ fun i hi => ?_
  have hi' := Finset.mem_range.1 hi
  refine (single_commute (hj i hi').symm G _).mul_right (kSet_commute_single v⁻¹ n ?_ G).symm
  intro h
  obtain ⟨m, hm, hmj⟩ := Finset.mem_image.1 h
  exact hj m (Finset.mem_Ico.1 hm).2 hmj

/-- The Cartan twist between the block and the site `l` commutes with every operator at a site
outside the block and different from `l`. -/
private theorem dBlk_commute_single {k : ℕ} {j : ι} (hj : ∀ i, i < k → s i ≠ j) (hjl : j ≠ l)
    (G : Matrix (Fin (n + 1)) (Fin (n + 1)) K) : Commute (dBlk v n s l k) (single j G) := by
  refine diagonal_mul_eq_mul_diagonal _ _ _ fun b a hba => ?_
  obtain ⟨h1, -⟩ := single_ne_zero hba
  rw [h1 l hjl.symm]
  exact Finset.prod_congr rfl fun i hi => by rw [h1 (s i) (hj i (Finset.mem_range.1 hi))]

/-- Moving the Cartan twist between the block and the site `l` past `F` at `l` produces `K` on
the block. -/
private theorem dBlk_mul_single_F (k : ℕ) (hs : ∀ i j, i < j → j < k → s i ≠ s j)
    (hl : ∀ i, i < k → s i ≠ l) :
    dBlk v n s l k * single l (Sl2Weyl.F v n) =
      single l (Sl2Weyl.F v n) * kSet v n ((Finset.range k).image s) * dBlk v n s l k := by
  induction k with
  | zero => rw [dBlk_zero, Finset.range_zero, Finset.image_empty, kSet_empty, one_mul, mul_one,
      mul_one]
  | succ k ih =>
    have hs' : ∀ i j, i < j → j < k → s i ≠ s j := fun i j hij hj =>
      hs i j hij (Nat.lt_succ_of_lt hj)
    have hk : s k ∉ (Finset.range k).image s := notMem_image_range hs le_rfl (Nat.lt_succ_self k)
    have hkl : s k ≠ l := hl k (Nat.lt_succ_self k)
    have hconj : cartan v n (s k) l * single l (Sl2Weyl.F v n) =
        single l (Sl2Weyl.F v n) * single (s k) (Sl2Weyl.K v n) * cartan v n (s k) l := by
      have h := (cartanRel_weyl (ι := ι) v n).conj_F l (s k) hkl.symm
      rw [(cartanRel_weyl (ι := ι) v n).symm l (s k)] at h
      exact h
    have hcomm : Commute (dBlk v n s l k) (single (s k) (Sl2Weyl.K v n)) :=
      dBlk_commute_single v n s l (fun i hi => hs i k hi (Nat.lt_succ_self k)) hkl _
    rw [dBlk_succ, mul_assoc, hconj, kSet_image_range_succ n s v hk]
    calc dBlk v n s l k * (single l (Sl2Weyl.F v n) * single (s k) (Sl2Weyl.K v n) *
          cartan v n (s k) l)
        = dBlk v n s l k * single l (Sl2Weyl.F v n) * single (s k) (Sl2Weyl.K v n) *
            cartan v n (s k) l := by simp only [mul_assoc]
      _ = single l (Sl2Weyl.F v n) * kSet v n ((Finset.range k).image s) *
            (dBlk v n s l k * single (s k) (Sl2Weyl.K v n)) * cartan v n (s k) l := by
          rw [ih hs' fun i hi => hl i (Nat.lt_succ_of_lt hi)]
          simp only [mul_assoc]
      _ = single l (Sl2Weyl.F v n) *
            (kSet v n ((Finset.range k).image s) * single (s k) (Sl2Weyl.K v n)) *
            (dBlk v n s l k * cartan v n (s k) l) := by
          rw [hcomm.eq]
          simp only [mul_assoc]

/-- **The `R`-matrix of a block, with `E` on the block.** The product of the `R`-matrices that
join the different sites `s 0, …, s (k - 1)` to another site `l` is the quasi-`R`-matrix of the
action of `E` on the block and of `F` at `l`, times the Cartan twist between the block
and `l`. -/
private theorem ascProd_rSite (hfac : ∀ r, qFactorial v r ≠ 0) (k : ℕ)
    (hs : ∀ i j, i < j → j < k → s i ≠ s j) (hl : ∀ i, i < k → s i ≠ l) :
    Garside.ascProd (fun i => rSite v n (s i) l) k =
      (∑ m ∈ Finset.range (n + 1),
        coeff v m • (eBlk v n s k ^ m * single l (Sl2Weyl.F v n) ^ m)) * dBlk v n s l k := by
  induction k with
  | zero =>
    have h0 : eBlk v n s 0 = 0 := Finset.sum_range_zero _
    rw [Garside.ascProd_zero, dBlk_zero, mul_one, Finset.sum_eq_single 0, coeff_zero, pow_zero,
      pow_zero, one_mul, one_smul]
    · intro m _ hm
      rw [h0, zero_pow hm, zero_mul, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
  | succ k ih =>
    have hs' : ∀ i j, i < j → j < k → s i ≠ s j := fun i j hij hj =>
      hs i j hij (Nat.lt_succ_of_lt hj)
    have hl' : ∀ i, i < k → s i ≠ l := fun i hi => hl i (Nat.lt_succ_of_lt hi)
    have hk : s k ∉ (Finset.range k).image s := notMem_image_range hs le_rfl (Nat.lt_succ_self k)
    have hkl : s k ≠ l := hl k (Nat.lt_succ_self k)
    have hlk : l ∉ (Finset.range k).image s := by
      intro h
      obtain ⟨m, hm, hml⟩ := Finset.mem_image.1 h
      exact hl' m (Finset.mem_range.1 hm) hml
    have hsk : ∀ i, i < k → s i ≠ s k := fun i hi => hs i k hi (Nat.lt_succ_self k)
    have hq : single (s k) (Sl2Weyl.E v n) * kSet v n ((Finset.range k).image s) *
        eBlk v n s k = ((v : K) ^ 2) • (eBlk v n s k *
          (single (s k) (Sl2Weyl.E v n) * kSet v n ((Finset.range k).image s))) := by
      have q1 : kSet v n ((Finset.range k).image s) * eBlk v n s k =
          ((v : K) ^ 2) • (eBlk v n s k * kSet v n ((Finset.range k).image s)) := by
        unfold eBlk
        rw [Finset.mul_sum, Finset.sum_mul, Finset.smul_sum]
        refine Finset.sum_congr rfl fun i hi => ?_
        rw [← mul_assoc, (kSet_commute_kSet v n v _ _).eq, mul_assoc,
          kSet_mul_single_E v n (Finset.mem_image_of_mem s hi), mul_smul_comm, ← mul_assoc]
      have q2 := (single_commute_eBlk v n s hsk (Sl2Weyl.E v n)).eq
      rw [mul_assoc, q1, mul_smul_comm, ← mul_assoc, q2, mul_assoc]
    have hz : single l (Sl2Weyl.F v n) ^ (n + 1) = 0 := by
      rw [← singleHom_apply, ← map_pow, Sl2Weyl.F_pow_succ, map_zero]
    have hstep := sum_mul_sum_step (v := v) (D' := cartan v n (s k) l) hq (coeff v)
      (coeff_mul_coeff v hfac) n hz (dBlk_commute_single v n s l hsk hkl _)
      (dBlk_mul_single_F v n s l k hs' hl') (kSet_commute_single v n hlk _).symm
      (single_commute hkl.symm _ _) (kSet_commute_single v n hk _).symm
    rw [Garside.ascProd_succ, ih hs' hl', eBlk_succ, dBlk_succ,
      (kSet_commute_single v n hk _).eq, ← hstep]
    congr 1
    rw [rSite, thetaSite_eq_theta v n hfac]
    rfl

/-- **The `R`-matrix of a block, with `F` on the block.** The product of the `R`-matrices that
join a site `l` to the different sites `s (k - 1), …, s 0` is the quasi-`R`-matrix of `E` at
`l` and of the action of `F` on the block, times the Cartan twist between the block and `l`. -/
private theorem descProd_rSite (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (k : ℕ)
    (hs : ∀ i j, i < j → j < k → s i ≠ s j) (hl : ∀ i, i < k → s i ≠ l) :
    Garside.descProd (fun i => rSite v n l (s i)) k =
      (∑ m ∈ Finset.range (n + 1),
        coeff v m • (single l (Sl2Weyl.E v n) ^ m * fBlk v n s k ^ m)) * dBlk v n s l k := by
  induction k with
  | zero =>
    have h0 : fBlk v n s 0 = 0 := Finset.sum_range_zero _
    rw [Garside.descProd_zero, dBlk_zero, mul_one, Finset.sum_eq_single 0, coeff_zero, pow_zero,
      pow_zero, one_mul, one_smul]
    · intro m _ hm
      rw [h0, zero_pow hm, mul_zero, smul_zero]
    · intro h
      exact absurd (Finset.mem_range.2 (Nat.succ_pos n)) h
  | succ k ih =>
    have hs' : ∀ i j, i < j → j < k → s i ≠ s j := fun i j hij hj =>
      hs i j hij (Nat.lt_succ_of_lt hj)
    have hl' : ∀ i, i < k → s i ≠ l := fun i hi => hl i (Nat.lt_succ_of_lt hi)
    have hkl : s k ≠ l := hl k (Nat.lt_succ_self k)
    have hsk : ∀ i, i < k → s i ≠ s k := fun i hi => hs i k hi (Nat.lt_succ_self k)
    have hrel := rel_weyl v n (inv_mul_cancel₀ hd)
    have hD := cartanRel_weyl (ι := ι) v n
    have hEF : Commute (single l (Sl2Weyl.E v n)) (single (s k) (Sl2Weyl.F v n)) :=
      single_commute hkl.symm _ _
    have hEf : Commute (single l (Sl2Weyl.E v n)) (fBlk v n s k) :=
      single_commute_fBlk v n s hl' _
    have hq : fBlk v n s k * single (s k) (Sl2Weyl.Kinv v n) * single (s k) (Sl2Weyl.F v n) =
        ((v : K) ^ 2) • (single (s k) (Sl2Weyl.F v n) *
          (fBlk v n s k * single (s k) (Sl2Weyl.Kinv v n))) := by
      have q1 : single (s k) (Sl2Weyl.Kinv v n) * single (s k) (Sl2Weyl.F v n) =
          ((v : K) ^ 2) • (single (s k) (Sl2Weyl.F v n) * single (s k) (Sl2Weyl.Kinv v n)) :=
        (hrel.map (singleHom (s k))).Kinv_mul_F
      have q2 := (single_commute_fBlk v n s hsk (Sl2Weyl.F v n)).eq
      rw [mul_assoc, q1, mul_smul_comm, ← mul_assoc, ← q2, mul_assoc]
    have hz : single l (Sl2Weyl.E v n) ^ (n + 1) = 0 := by
      rw [← singleHom_apply, ← map_pow, Sl2Weyl.E_pow_succ, map_zero]
    have hDy : Commute (cartan v n l (s k)) (fBlk v n s k) := by
      unfold fBlk
      refine Commute.sum_right _ _ _ fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      exact (hD.comm_far l (s k) (s i) (hl' i hi') (hsk i hi') _).mul_right
        (Matrix.commute_diagonal _ _)
    have hstep := sum_mul_sum_step (v := v) (D' := dBlk v n s l k) hq (coeff v)
      (coeff_mul_coeff v hfac) n hz hDy (hD.conj_E l (s k) hkl.symm)
      (single_commute hkl.symm _ _) hEf
      (single_commute_fBlk v n s hsk (Sl2Weyl.Kinv v n)).symm
    have hA : rSite v n l (s k) = (∑ a ∈ Finset.range (n + 1), coeff v a •
        (single (s k) (Sl2Weyl.F v n) ^ a * single l (Sl2Weyl.E v n) ^ a)) *
          cartan v n l (s k) := by
      rw [rSite, thetaSite_eq_theta v n hfac]
      congr 1
      exact Finset.sum_congr rfl fun a _ => by
        rw [← (hEF.pow_pow a a).eq]
        rfl
    have hB : (∑ m ∈ Finset.range (n + 1),
        coeff v m • (single l (Sl2Weyl.E v n) ^ m * fBlk v n s k ^ m)) =
        ∑ b ∈ Finset.range (n + 1),
          coeff v b • (fBlk v n s k ^ b * single l (Sl2Weyl.E v n) ^ b) :=
      Finset.sum_congr rfl fun b _ => by rw [(hEf.pow_pow b b).eq]
    have hEf' : Commute (single l (Sl2Weyl.E v n)) (fBlk v n s (k + 1)) :=
      single_commute_fBlk v n s hl _
    have hC : (∑ m ∈ Finset.range (n + 1),
        coeff v m • (single l (Sl2Weyl.E v n) ^ m * fBlk v n s (k + 1) ^ m)) =
        ∑ m ∈ Finset.range (n + 1), coeff v m • ((single (s k) (Sl2Weyl.F v n) +
          fBlk v n s k * single (s k) (Sl2Weyl.Kinv v n)) ^ m *
            single l (Sl2Weyl.E v n) ^ m) :=
      Finset.sum_congr rfl fun m _ => by
        rw [(hEf'.pow_pow m m).eq, fBlk_succ v n s k hs,
          add_comm (fBlk v n s k * single (s k) (Sl2Weyl.Kinv v n))]
    have hDD : dBlk v n s l (k + 1) = cartan v n l (s k) * dBlk v n s l k := by
      rw [dBlk_succ, hD.symm l (s k)]
      exact Matrix.commute_diagonal _ _
    rw [Garside.descProd_succ, ih hs' hl', hA, hB, hC, hDD, hstep]

/-- An ascending product commutes with what its factors commute with. -/
private theorem commute_ascProd {M : Type*} [Monoid M] {f : ℕ → M} {x : M} (k : ℕ)
    (h : ∀ i, i < k → Commute (f i) x) : Commute (Garside.ascProd f k) x := by
  induction k with
  | zero => exact Commute.one_left x
  | succ k ih =>
    rw [Garside.ascProd_succ]
    exact (ih fun i hi => h i (Nat.lt_succ_of_lt hi)).mul_left (h k (Nat.lt_succ_self k))

/-- The algebra of one step of the intertwining relation for a block. -/
private theorem coprod_step {A : Type*} [Ring A] {U R x κ e ek Kk Kl : A}
    (IH : U * (x + κ * e) = (e + Kl * x) * U) (hRx : R * x = x * R) (hRκ : R * κ = κ * R)
    (hR : R * (ek + Kk * e) = (e + Kl * ek) * R) (hUek : U * ek = ek * U)
    (hUK : U * (Kl * κ) = Kl * κ * U) (hκKl : κ * Kl = Kl * κ) :
    U * R * (x + κ * ek + κ * Kk * e) = (e + Kl * (x + κ * ek)) * (U * R) := by
  calc U * R * (x + κ * ek + κ * Kk * e)
      = U * (R * x) + U * (R * κ) * (ek + Kk * e) := by noncomm_ring
    _ = U * x * R + U * κ * (R * (ek + Kk * e)) := by
        rw [hRx, hRκ]
        noncomm_ring
    _ = U * (x + κ * e) * R + U * (κ * Kl) * ek * R := by
        rw [hR]
        noncomm_ring
    _ = (e + Kl * x) * U * R + Kl * κ * (U * ek) * R := by
        rw [IH, hκKl, hUK]
        noncomm_ring
    _ = (e + Kl * (x + κ * ek)) * (U * R) := by
        rw [hUek]
        noncomm_ring

/-- The product of the `R`-matrices that join the sites of a block to the site `l` intertwines
the coproduct of `E` on the block and `l` with the opposite coproduct. -/
private theorem ascProd_rSite_mul_coprod (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : K) - ((v⁻¹ : Kˣ) : K) ≠ 0) (k : ℕ)
    (hs : ∀ i j, i < j → j < k → s i ≠ s j) (hl : ∀ i, i < k → s i ≠ l) :
    Garside.ascProd (fun i => rSite v n (s i) l) k *
        (eBlk v n s k + kSet v n ((Finset.range k).image s) * single l (Sl2Weyl.E v n)) =
      (single l (Sl2Weyl.E v n) + single l (Sl2Weyl.K v n) * eBlk v n s k) *
        Garside.ascProd (fun i => rSite v n (s i) l) k := by
  induction k with
  | zero =>
    have h0 : eBlk v n s 0 = 0 := Finset.sum_range_zero _
    rw [Garside.ascProd_zero, h0, Finset.range_zero, Finset.image_empty, kSet_empty, zero_add,
      one_mul, one_mul, mul_zero, add_zero, mul_one]
  | succ k ih =>
    have hs' : ∀ i j, i < j → j < k → s i ≠ s j := fun i j hij hj =>
      hs i j hij (Nat.lt_succ_of_lt hj)
    have hl' : ∀ i, i < k → s i ≠ l := fun i hi => hl i (Nat.lt_succ_of_lt hi)
    have hk : s k ∉ (Finset.range k).image s := notMem_image_range hs le_rfl (Nat.lt_succ_self k)
    have hkl : s k ≠ l := hl k (Nat.lt_succ_self k)
    have hlk : l ∉ (Finset.range k).image s := by
      intro h
      obtain ⟨m, hm, hml⟩ := Finset.mem_image.1 h
      exact hl' m (Finset.mem_range.1 hm) hml
    have hsk : ∀ i, i < k → s i ≠ s k := fun i hi => hs i k hi (Nat.lt_succ_self k)
    have hRx : Commute (rSite v n (s k) l) (eBlk v n s k) := by
      unfold eBlk
      refine Commute.sum_right _ _ _ fun i hi => ?_
      have hi' := Finset.mem_range.1 hi
      refine (rSite_commute_kSet v n v hkl ⟨fun h => absurd h ?_, fun h => absurd h ?_⟩).mul_right
        (rSite_commute_single v n (hsk i hi') (hl' i hi') _)
      · exact notMem_image_range hs hi'.le (Nat.lt_succ_self k)
      · intro h
        obtain ⟨m, hm, hml⟩ := Finset.mem_image.1 h
        exact hl' m ((Finset.mem_range.1 hm).trans hi') hml
    have hRκ : Commute (rSite v n (s k) l) (kSet v n ((Finset.range k).image s)) :=
      rSite_commute_kSet v n v hkl ⟨fun h => absurd h hk, fun h => absurd h hlk⟩
    have hUek : Commute (Garside.ascProd (fun i => rSite v n (s i) l) k)
        (single (s k) (Sl2Weyl.E v n)) :=
      commute_ascProd k fun i hi => rSite_commute_single v n (hsk i hi).symm hkl _
    have hUK : Commute (Garside.ascProd (fun i => rSite v n (s i) l) k)
        (single l (Sl2Weyl.K v n) * kSet v n ((Finset.range k).image s)) := by
      rw [← kSet_insert v n hlk]
      exact commute_ascProd k fun i hi => rSite_commute_kSet v n v (hl' i hi)
        ⟨fun _ => Finset.mem_insert_self _ _, fun _ => Finset.mem_insert_of_mem
          (Finset.mem_image_of_mem s (Finset.mem_range.2 hi))⟩
    rw [Garside.ascProd_succ, eBlk_succ, kSet_image_range_succ n s v hk]
    exact coprod_step (ih hs' hl') hRx.eq hRκ.eq (rSite_mul_coprodE v n hfac hd hkl) hUek.eq
      hUK.eq (kSet_commute_single v n hlk _).eq

/-- Ascending products of sequences that agree on the factors are equal. -/
private theorem ascProd_congr {M : Type*} [Monoid M] {f g : ℕ → M} (k : ℕ)
    (h : ∀ i, i < k → f i = g i) : Garside.ascProd f k = Garside.ascProd g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Garside.ascProd_succ, Garside.ascProd_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

/-- Descending products of sequences that agree on the factors are equal. -/
private theorem descProd_congr {M : Type*} [Monoid M] {f g : ℕ → M} (k : ℕ)
    (h : ∀ i, i < k → f i = g i) : Garside.descProd f k = Garside.descProd g k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [Garside.descProd_succ, Garside.descProd_succ, ih fun i hi => h i (Nat.lt_succ_of_lt hi),
      h k (Nat.lt_succ_self k)]

/-- Conjugation by a permutation of the sites that fixes the sites of a block moves the product
of the `R`-matrices that join the block to a site `y` to the one for the image of `y`. -/
private theorem permConj_ascProd_rSite (σ : Equiv.Perm ι) (y : ι) (k : ℕ)
    (hσ : ∀ i, i < k → σ.symm (s i) = s i) (hy : ∀ i, i < k → s i ≠ y) :
    permConj σ (Garside.ascProd (fun i => rSite v n (s i) y) k) =
      Garside.ascProd (fun i => rSite v n (s i) (σ.symm y)) k := by
  induction k with
  | zero => exact Matrix.submatrix_one_equiv _
  | succ k ih =>
    rw [Garside.ascProd_succ, Garside.ascProd_succ, permConj_mul,
      ih (fun i hi => hσ i (Nat.lt_succ_of_lt hi)) fun i hi => hy i (Nat.lt_succ_of_lt hi),
      permConj_rSite v n σ (hy k (Nat.lt_succ_self k)), hσ k (Nat.lt_succ_self k)]

/-- Conjugation by a permutation of the sites that fixes the sites of a block moves the product
of the `R`-matrices that join a site `y` to the block to the one for the image of `y`. -/
private theorem permConj_descProd_rSite (σ : Equiv.Perm ι) (y : ι) (k : ℕ)
    (hσ : ∀ i, i < k → σ.symm (s i) = s i) (hy : ∀ i, i < k → s i ≠ y) :
    permConj σ (Garside.descProd (fun i => rSite v n y (s i)) k) =
      Garside.descProd (fun i => rSite v n (σ.symm y) (s i)) k := by
  induction k with
  | zero => exact Matrix.submatrix_one_equiv _
  | succ k ih =>
    rw [Garside.descProd_succ, Garside.descProd_succ, permConj_mul,
      ih (fun i hi => hσ i (Nat.lt_succ_of_lt hi)) fun i hi => hy i (Nat.lt_succ_of_lt hi),
      permConj_rSite v n σ (hy k (Nat.lt_succ_self k)).symm, hσ k (Nat.lt_succ_self k)]

/-- **The last strand around a block.** For different sites `s 0, …, s k`, the product of the
braidings that carry the strand at `s k` around the strands at `s 0, …, s (k - 1)` and back
is the product of the `R`-matrices that join `s k` to the block, in both orders. -/
private theorem descProd_braiding_mul_ascProd (k : ℕ)
    (hs : ∀ i j, i < j → j < k + 1 → s i ≠ s j) :
    Garside.descProd (fun i => braiding v n (s i) (s (i + 1))) k *
        Garside.ascProd (fun i => braiding v n (s i) (s (i + 1))) k =
      Garside.descProd (fun i => rSite v n (s k) (s i)) k *
        Garside.ascProd (fun i => rSite v n (s i) (s k)) k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have hne : s k ≠ s (k + 1) := hs k (k + 1) (Nat.lt_succ_self k) (Nat.lt_succ_self _)
    have hfix : ∀ i, i < k → (Equiv.swap (s k) (s (k + 1))).symm (s i) = s i := fun i hi => by
      rw [Equiv.symm_swap, Equiv.swap_apply_of_ne_of_ne
        (hs i k hi (Nat.lt_succ_of_lt (Nat.lt_succ_self k)))
        (hs i (k + 1) (Nat.lt_succ_of_lt hi) (Nat.lt_succ_self _))]
    have hy : ∀ i, i < k → s i ≠ s k := fun i hi =>
      hs i k hi (Nat.lt_succ_of_lt (Nat.lt_succ_self k))
    have e1 : (Equiv.swap (s k) (s (k + 1))).symm (s k) = s (k + 1) := by
      rw [Equiv.symm_swap, Equiv.swap_apply_left]
    have e2 : (Equiv.swap (s k) (s (k + 1))).symm (s (k + 1)) = s k := by
      rw [Equiv.symm_swap, Equiv.swap_apply_right]
    have hone : ∀ M : Matrix (ι → Fin (n + 1)) (ι → Fin (n + 1)) K,
        permRows (1 : Equiv.Perm ι) M = M := fun M => rfl
    rw [Garside.descProd_succ, Garside.ascProd_succ]
    calc braiding v n (s k) (s (k + 1)) *
          Garside.descProd (fun i => braiding v n (s i) (s (i + 1))) k *
          (Garside.ascProd (fun i => braiding v n (s i) (s (i + 1))) k *
            braiding v n (s k) (s (k + 1)))
        = braiding v n (s k) (s (k + 1)) *
            (Garside.descProd (fun i => braiding v n (s i) (s (i + 1))) k *
              Garside.ascProd (fun i => braiding v n (s i) (s (i + 1))) k) *
            braiding v n (s k) (s (k + 1)) := by simp only [mul_assoc]
      _ = rSite v n (s (k + 1)) (s k) *
            (Garside.descProd (fun i => rSite v n (s (k + 1)) (s i)) k *
              Garside.ascProd (fun i => rSite v n (s i) (s (k + 1))) k) *
            rSite v n (s k) (s (k + 1)) := by
          rw [ih fun i j hij hj => hs i j hij (Nat.lt_succ_of_lt hj)]
          unfold braiding
          rw [permRows_mul, permRows_mul, mul_permRows, permRows_permRows, Equiv.swap_mul_self,
            hone, permConj_mul, permConj_mul, permConj_rSite v n _ hne, e1, e2,
            permConj_descProd_rSite v n s _ (s k) k hfix hy,
            permConj_ascProd_rSite v n s _ (s k) k hfix hy, e1]
      _ = _ := by
          rw [Garside.descProd_succ, Garside.ascProd_succ]
          simp only [mul_assoc]

end Block

section Extend

open Fin.NatCast

variable {𝕜 : Type*} [Field 𝕜] {n p : ℕ}

/-- The sites `0, …, p` of `p + 1` sites are different. -/
private theorem natCast_ne_natCast {i j : ℕ} (hij : i < j) (hj : j < p + 1) :
    ((i : ℕ) : Fin (p + 1)) ≠ ((j : ℕ) : Fin (p + 1)) := by
  intro h
  have h' := congrArg Fin.val h
  rw [Fin.val_cast_of_lt (hij.trans hj), Fin.val_cast_of_lt hj] at h'
  omega

/-- The sites `0, …, p - 1` of `p + 1` sites are different from the last one. -/
private theorem natCast_ne_last {i : ℕ} (hi : i < p) : ((i : ℕ) : Fin (p + 1)) ≠ Fin.last p := by
  rw [← Fin.natCast_eq_last]
  exact natCast_ne_natCast hi (Nat.lt_succ_self p)

end Extend

section Last

open Fin.NatCast

variable {𝕜 : Type*} [Field 𝕜] (v : 𝕜ˣ) (n : ℕ)

/-- The Cartan twist between the first `p` sites and the last site: the diagonal matrix with
the entry `v ^ ∑ i < p, (n (a i + a p) - 2 a i a p)`. -/
def cartanLast (p : ℕ) : Matrix (Fin (p + 1) → Fin (n + 1)) (Fin (p + 1) → Fin (n + 1)) 𝕜 :=
  Matrix.diagonal fun a => ∏ i : Fin p, cartanFun v n (a (Fin.castSucc i)) (a (Fin.last p))

/-- The quasi-`R`-matrix with `E` on the block of the first `p` sites and `F` at the last
site. -/
def thetaLast (p : ℕ) : Matrix (Fin (p + 1) → Fin (n + 1)) (Fin (p + 1) → Fin (n + 1)) 𝕜 :=
  ∑ r ∈ Finset.range (n + 1),
    coeff v r • (extend (eAll v n p) ^ r * single (Fin.last p) (Sl2Weyl.F v n) ^ r)

/-- The quasi-`R`-matrix with `E` at the last site and `F` on the block of the first `p`
sites. -/
def thetaLastOp (p : ℕ) : Matrix (Fin (p + 1) → Fin (n + 1)) (Fin (p + 1) → Fin (n + 1)) 𝕜 :=
  ∑ r ∈ Finset.range (n + 1),
    coeff v r • (single (Fin.last p) (Sl2Weyl.E v n) ^ r * extend (fAll v n p) ^ r)

/-- The braiding on the sites `i`, `i + 1` of `m` sites, for a natural number `i`; the identity
when `i + 1` is not a site. -/
def braidingNat (m i : ℕ) : Matrix (Fin m → Fin (n + 1)) (Fin m → Fin (n + 1)) 𝕜 :=
  if h : i + 1 < m then braiding v n (⟨i, by omega⟩ : Fin m) ⟨i + 1, h⟩ else 1

/-- The action of `E` on the first `p` of `p + 1` sites is the action on the block of the sites
`0, …, p - 1`. -/
private theorem extend_eAll (p : ℕ) :
    extend (eAll v n p) = eBlk v n (Nat.cast : ℕ → Fin (p + 1)) p := by
  unfold eAll eBlk
  rw [extend_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
    kSet v n ((Finset.range i).image (Nat.cast : ℕ → Fin (p + 1))) *
      single ((i : ℕ) : Fin (p + 1)) (Sl2Weyl.E v n)) p]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extend_mul, extend_kSet, extend_single, Fin.coe_eq_castSucc]
  congr 2
  ext x
  simp only [Finset.mem_map, Finset.mem_Iio, Finset.mem_image, Finset.mem_range]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ha, Fin.coe_eq_castSucc⟩
  · rintro ⟨m, hm, rfl⟩
    exact ⟨⟨m, hm.trans j.isLt⟩, hm, (Fin.coe_eq_castSucc (a := ⟨m, hm.trans j.isLt⟩)).symm⟩

/-- The action of `F` on the first `p` of `p + 1` sites is the action on the block of the sites
`0, …, p - 1`. -/
private theorem extend_fAll (p : ℕ) :
    extend (fAll v n p) = fBlk v n (Nat.cast : ℕ → Fin (p + 1)) p := by
  unfold fAll fBlk
  rw [extend_sum, ← Fin.sum_univ_eq_sum_range (fun i =>
    single ((i : ℕ) : Fin (p + 1)) (Sl2Weyl.F v n) *
      kSet v⁻¹ n ((Finset.Ico (i + 1) p).image (Nat.cast : ℕ → Fin (p + 1)))) p]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [extend_mul, extend_kSet, extend_single, Fin.coe_eq_castSucc]
  congr 2
  ext x
  simp only [Finset.mem_map, Finset.mem_Ioi, Finset.mem_image, Finset.mem_Ico]
  constructor
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, ⟨Nat.succ_le_of_lt ha, a.isLt⟩, Fin.coe_eq_castSucc⟩
  · rintro ⟨m, ⟨h1, h2⟩, rfl⟩
    exact ⟨⟨m, h2⟩, Nat.lt_of_succ_le h1, (Fin.coe_eq_castSucc (a := ⟨m, h2⟩)).symm⟩

/-- The action of `E` on `p + 1` sites is the action on the block of the first `p` sites plus
`K` on the block times `E` at the last site. -/
private theorem eAll_succ_eq (p : ℕ) :
    eAll v n (p + 1) = eBlk v n (Nat.cast : ℕ → Fin (p + 1)) p +
      kSet v n ((Finset.range p).image (Nat.cast : ℕ → Fin (p + 1))) *
        single (Fin.last p) (Sl2Weyl.E v n) := by
  have h : eAll v n (p + 1) = eBlk v n (Nat.cast : ℕ → Fin (p + 1)) (p + 1) := by
    unfold eAll eBlk
    rw [← Fin.sum_univ_eq_sum_range (fun i =>
      kSet v n ((Finset.range i).image (Nat.cast : ℕ → Fin (p + 1))) *
        single ((i : ℕ) : Fin (p + 1)) (Sl2Weyl.E v n)) (p + 1)]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [Fin.cast_val_eq_self]
    congr 2
    ext x
    simp only [Finset.mem_Iio, Finset.mem_image, Finset.mem_range]
    constructor
    · intro hx
      exact ⟨x.val, hx, Fin.cast_val_eq_self x⟩
    · rintro ⟨m, hm, rfl⟩
      rw [Fin.lt_def, Fin.val_cast_of_lt (hm.trans j.isLt)]
      exact hm
  rw [h, eBlk_succ, Fin.natCast_eq_last]

/-- The Cartan twist between the first `p` sites and the last one is the Cartan twist of the
block of the sites `0, …, p - 1`. -/
private theorem cartanLast_eq (p : ℕ) :
    cartanLast v n p = dBlk v n (Nat.cast : ℕ → Fin (p + 1)) (Fin.last p) p := by
  unfold cartanLast dBlk
  congr 1
  funext a
  rw [← Fin.prod_univ_eq_prod_range (fun i =>
    cartanFun v n (a ((i : ℕ) : Fin (p + 1))) (a (Fin.last p))) p]
  exact Finset.prod_congr rfl fun i _ => by rw [Fin.coe_eq_castSucc]

/-- The braiding indexed by a natural number, on the sites `i`, `i + 1` of `p + 1` sites. -/
private theorem braidingNat_eq {p i : ℕ} (hi : i < p) :
    braidingNat v n (p + 1) i =
      braiding v n ((i : ℕ) : Fin (p + 1)) (((i + 1 : ℕ) : ℕ) : Fin (p + 1)) := by
  unfold braidingNat
  rw [dif_pos (Nat.succ_lt_succ hi)]
  congr 1
  · exact Fin.ext (Fin.val_cast_of_lt (Nat.lt_succ_of_lt hi)).symm
  · exact Fin.ext (Fin.val_cast_of_lt (Nat.succ_lt_succ hi)).symm

/-- The last strand carried around the first `p` strands: the product of the braidings
`σ_{p-1} ⋯ σ_0 σ_0 ⋯ σ_{p-1}` is the product `R₂₁ R₁₂` of the universal `R`-matrices of the
block of the first `p` sites and the last site. -/
theorem descProd_braidingNat_mul_ascProd (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0) (p : ℕ) :
    Garside.descProd (braidingNat v n (p + 1)) p * Garside.ascProd (braidingNat v n (p + 1)) p =
      thetaLastOp v n p * cartanLast v n p * (thetaLast v n p * cartanLast v n p) := by
  have hs : ∀ i j, i < j → j < p → ((i : ℕ) : Fin (p + 1)) ≠ ((j : ℕ) : Fin (p + 1)) :=
    fun i j hij hj => natCast_ne_natCast hij (Nat.lt_succ_of_lt hj)
  have hl : ∀ i, i < p → ((i : ℕ) : Fin (p + 1)) ≠ Fin.last p := fun i hi => natCast_ne_last hi
  rw [descProd_congr p fun i hi => braidingNat_eq v n hi,
    ascProd_congr p fun i hi => braidingNat_eq v n hi,
    descProd_braiding_mul_ascProd v n (Nat.cast : ℕ → Fin (p + 1)) p
      fun i j hij hj => natCast_ne_natCast hij hj,
    Fin.natCast_eq_last, descProd_rSite v n _ _ hfac hd p hs hl,
    ascProd_rSite v n _ _ hfac p hs hl, thetaLastOp, thetaLast, extend_eAll, extend_fAll,
    cartanLast_eq]

/-- The universal `R`-matrix of the block of the first `p` sites and the last site intertwines
the coproduct of `E` with the opposite coproduct. -/
theorem thetaLast_mul_cartanLast_mul_eAll (hfac : ∀ r, qFactorial v r ≠ 0)
    (hd : (v : 𝕜) - ((v⁻¹ : 𝕜ˣ) : 𝕜) ≠ 0) (p : ℕ) :
    thetaLast v n p * cartanLast v n p * eAll v n (p + 1) =
      (single (Fin.last p) (Sl2Weyl.E v n) +
          single (Fin.last p) (Sl2Weyl.K v n) * extend (eAll v n p)) *
        (thetaLast v n p * cartanLast v n p) := by
  have hs : ∀ i j, i < j → j < p → ((i : ℕ) : Fin (p + 1)) ≠ ((j : ℕ) : Fin (p + 1)) :=
    fun i j hij hj => natCast_ne_natCast hij (Nat.lt_succ_of_lt hj)
  have hl : ∀ i, i < p → ((i : ℕ) : Fin (p + 1)) ≠ Fin.last p := fun i hi => natCast_ne_last hi
  have h1 : thetaLast v n p * cartanLast v n p =
      Garside.ascProd (fun i => rSite v n ((i : ℕ) : Fin (p + 1)) (Fin.last p)) p := by
    rw [ascProd_rSite v n _ _ hfac p hs hl, thetaLast, extend_eAll, cartanLast_eq]
  rw [h1, eAll_succ_eq, extend_eAll]
  exact ascProd_rSite_mul_coprod v n _ _ hfac hd p hs hl

end Last

end QuantumGroup.Sl2RMatrix
