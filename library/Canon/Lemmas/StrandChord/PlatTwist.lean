/-
The braid group representation of an associator under caps and cups does not depend on the
associator.
-/
import Canon.Lemmas.StrandChord.BraidRepTwist
import Canon.Lemmas.StrandChord.GlueBead
import Canon.Lemmas.StrandChord.TwistInduction

/-!
# Closing a braid by caps and cups: independence of the associator

Let `K` be a linear map on the formal sums of chord diagrams on `2 n` strands that has a cap
on every pair of strands `2 k + 1`, `2 k` (`CompletedChordAlgebra.HasCap`), and let `β` be a
braid on `2 n` strands whose permutation keeps the parity of the strands, such that `K` has a
cup on the images of every such pair under the permutation of `β`
(`CompletedChordAlgebra.HasCup`).  This is the situation of a plat: the strands `2 k` go up and
are turned upside down, the strands `2 k + 1` go down, they are joined by caps at the top and,
after the braid, by cups at the bottom.  Then the value of `K` at the image of `β` under the
braid group representation of an associator does not depend on the associator
(`StrandChord.map_left_braidRep_eq_of_hasCap_of_hasCup`).

Two associators differ by a twist by a symmetric element `F` with trivial deletions
(`StrandChord.exists_symmetric_twist`), and the two images of `β` differ by the product
`P = F_{2n-1} * ⋯ * F_0` of cabled copies of `F`: `left' β = P⁻¹ * left β * (β · P)`
(`StrandChord.left_braidRep_twist`).  The factors of `P` commute with each other.  Under `K`
the factor `F_{2k}⁻¹` on top is cabled along the caps below the strand `2 k` and disappears; the
factor `F_{2k+1}⁻¹` loses its strands below `2 k` in the same way and is then placed on the cap
of the strands `2 k + 1`, `2 k`, where it becomes a bead on the strand `2 k + 1`
(`StrandChord.BraidRep.map_inv_nestProd_mul`).  At the bottom the factors of `β · P` become
beads in the same way (`StrandChord.BraidRep.map_mul_permAut_nestProd`).  Beads are central, the
beads of `F⁻¹` and of `F` are inverse to each other, and every strand `2 k + 1` carries one of
each.
-/

namespace StrandChord

open CompletedChordAlgebra SemidirectProduct Braid BraidGroup

namespace BraidRep

/-- The map of strands `nest N m` with the strands below `2 * i` removed. -/
def nestFrom (N i m : ℕ) : Fin N → Option (Fin 2) := fun c =>
  if c.val < 2 * i then none else nest N m c

/-- Removing no strands from `nest N m` does not change it. -/
theorem nestFrom_zero (N m : ℕ) : nestFrom N 0 m = nest N m := by
  funext c
  simp [nestFrom]

/-- The strands `2 i` and `2 i + 1` lie over the same strand of `nestFrom N i m` when
`2 i + 1 < m`. -/
theorem nestFrom_eq {N i m : ℕ} (hi : 2 * i + 1 < m) {u y : Fin N} (hu : u.val = 2 * i)
    (hy : y.val = u.val + 1) : nestFrom N i m u = nestFrom N i m y := by
  unfold nestFrom nest
  split_ifs <;> first | omega | rfl

/-- Removing the strands `2 i` and `2 i + 1` from `nestFrom N i m` gives
`nestFrom N (i + 1) m`. -/
theorem nestFrom_succ (N i m : ℕ) {u y : Fin N} (hu : u.val = 2 * i) (hy : y.val = u.val + 1)
    (c : Fin N) :
    (if c = y ∨ c = u then none else nestFrom N i m c) = nestFrom N (i + 1) m c := by
  unfold nestFrom
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | rfl

/-- For `m = 2 i` the map `nestFrom N i m` only places the second strand on the strand `m`. -/
theorem nestFrom_even (N i : ℕ) (c : Fin N) :
    nestFrom N i (2 * i) c =
      (if c.val = 2 * i then some (0 : Fin 1) else none).bind fun b =>
        some ((0 : Fin 2).succAbove b) := by
  unfold nestFrom nest
  split_ifs <;> first | omega | rfl

/-- For `m = 2 i + 1` the map `nestFrom N i m` places the two strands on the strands `2 i` and
`2 i + 1`: the two strands, exchanged, on the strands `2 i + 1` and `2 i`. -/
theorem nestFrom_odd (N i : ℕ) {u y : Fin N} (hu : u.val = 2 * i) (hy : y.val = u.val + 1)
    (c : Fin N) :
    nestFrom N i (2 * i + 1) c =
      (pairOn y u c).bind fun a => some ((Equiv.swap (0 : Fin 2) 1).symm a) := by
  unfold nestFrom nest pairOn
  simp only [Fin.ext_iff]
  split_ifs <;> first | omega | rfl

section Reduce

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {N : ℕ}
  {K : CompletedChordAlgebra R (Fin N) →ₗ[R] V} {τ : Equiv.Perm (Fin N)}

/-- Under a linear map with caps on the images under `τ` of the pairs of strands `2 k + 1`,
`2 k`, an upper factor cabled along `nest N m` moved by `τ` loses the strands below `2 i`,
for `2 i ≤ m`. -/
theorem map_pull_nest_mul
    (hcap : ∀ u y : Fin N, u.val % 2 = 0 → y.val = u.val + 1 → HasCap R K (τ y) (τ u))
    {m : ℕ} (hm : m < N) (i : ℕ) (hi : 2 * i ≤ m) (C : CompletedChordAlgebra R (Fin 2))
    (Z : CompletedChordAlgebra R (Fin N)) :
    K (pull R (fun a => nest N m (τ.symm a)) C * Z) =
      K (pull R (fun a => nestFrom N i m (τ.symm a)) C * Z) := by
  induction i with
  | zero => rw [nestFrom_zero]
  | succ i ih =>
    have hu : (⟨2 * i, by omega⟩ : Fin N).val = 2 * i := rfl
    have hy : (⟨2 * i + 1, by omega⟩ : Fin N).val = (⟨2 * i, by omega⟩ : Fin N).val + 1 := rfl
    rw [ih (by omega), (hcap _ _ (by rw [hu]; omega) hy).pull_mul
      (fun a => nestFrom N i m (τ.symm a))
      (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (nestFrom_eq (by omega) hu hy).symm) C Z]
    refine congrArg (fun f => K (pull R f C * Z)) (funext fun a => ?_)
    rw [← nestFrom_succ N i m hu hy (τ.symm a)]
    simp only [Equiv.symm_apply_eq]

/-- Under a linear map with cups on the images under `τ` of the pairs of strands `2 k + 1`,
`2 k`, a lower factor cabled along `nest N m` moved by `τ` loses the strands below `2 i`,
for `2 i ≤ m`. -/
theorem map_mul_pull_nest
    (hcup : ∀ u y : Fin N, u.val % 2 = 0 → y.val = u.val + 1 → HasCup R K (τ y) (τ u))
    {m : ℕ} (hm : m < N) (i : ℕ) (hi : 2 * i ≤ m) (Z : CompletedChordAlgebra R (Fin N))
    (C : CompletedChordAlgebra R (Fin 2)) :
    K (Z * pull R (fun a => nest N m (τ.symm a)) C) =
      K (Z * pull R (fun a => nestFrom N i m (τ.symm a)) C) := by
  induction i with
  | zero => rw [nestFrom_zero]
  | succ i ih =>
    have hu : (⟨2 * i, by omega⟩ : Fin N).val = 2 * i := rfl
    have hy : (⟨2 * i + 1, by omega⟩ : Fin N).val = (⟨2 * i, by omega⟩ : Fin N).val + 1 := rfl
    rw [ih (by omega), (hcup _ _ (by rw [hu]; omega) hy).mul_pull
      (fun a => nestFrom N i m (τ.symm a))
      (by rw [Equiv.symm_apply_apply, Equiv.symm_apply_apply]
          exact (nestFrom_eq (by omega) hu hy).symm) Z C]
    refine congrArg (fun f => K (Z * pull R f C)) (funext fun a => ?_)
    rw [← nestFrom_succ N i m hu hy (τ.symm a)]
    simp only [Equiv.symm_apply_eq]

/-- An element whose first strand may be deleted, cabled along `nest N (2 i)` moved by a
permutation and with the strands below `2 i` removed, is `1`. -/
theorem pull_nestFrom_even (τ : Equiv.Perm (Fin N)) (i : ℕ)
    {C : CompletedChordAlgebra R (Fin 2)} (h0 : delete R 0 C = 1) :
    pull R (fun a => nestFrom N i (2 * i) (τ.symm a)) C = 1 := by
  have h := pull_eq_algebraMap_of_delete R (0 : Fin 2) (x := C) (c := 1)
    (by rw [h0, map_one])
    (fun a : Fin N => if (τ.symm a).val = 2 * i then some (0 : Fin 1) else none)
  rw [map_one] at h
  rw [← h]
  exact congrArg (fun f => pull R f C) (funext fun a => nestFrom_even N i (τ.symm a))

/-- Cabling along `nest N (2 i + 1)` moved by a permutation `τ`, with the strands below `2 i`
removed, places a symmetric element on the images of the strands `2 i + 1` and `2 i`. -/
theorem pull_nestFrom_odd (τ : Equiv.Perm (Fin N)) (i : ℕ) {u y : Fin N} (hu : u.val = 2 * i)
    (hy : y.val = u.val + 1) {C : CompletedChordAlgebra R (Fin 2)}
    (hC : permute R (Equiv.swap 0 1) C = C) :
    pull R (fun a => nestFrom N i (2 * i + 1) (τ.symm a)) C = pull R (pairOn (τ y) (τ u)) C := by
  conv_rhs => rw [← hC]
  unfold permute
  rw [pull_pull]
  refine congrArg (fun f => pull R f C) (funext fun a => ?_)
  rw [nestFrom_odd N i hu hy]
  unfold pairOn
  simp only [Equiv.symm_apply_eq]

end Reduce

section Beads

variable {R : Type*} [CommRing R] {N : ℕ}

/-- An element on one strand placed on the strand `u`, as an element of the centre of the
completed algebra of chord diagrams on `N` strands. -/
noncomputable def beadZ (u : Fin N) (b : CompletedChordAlgebra R (Fin 1)) :
    Subalgebra.center R (CompletedChordAlgebra R (Fin N)) :=
  ⟨pull R (beadOn u) b, Subalgebra.mem_center_iff.mpr fun X => (commute_pull_beadOn u b X).eq⟩

/-- The underlying element of a bead. -/
@[simp]
theorem val_beadZ (u : Fin N) (b : CompletedChordAlgebra R (Fin 1)) :
    (beadZ u b).val = pull R (beadOn u) b := rfl

/-- The bead of a product is the product of the beads. -/
theorem beadZ_mul (u : Fin N) (a b : CompletedChordAlgebra R (Fin 1)) :
    beadZ u (a * b) = beadZ u a * beadZ u b :=
  Subtype.ext (map_mul _ a b)

/-- The bead of `1` is `1`. -/
theorem beadZ_one (u : Fin N) : beadZ u (1 : CompletedChordAlgebra R (Fin 1)) = 1 :=
  Subtype.ext (map_one _)

/-- The strands `2 k + 1` below `m`: the second strands of the pairs below `m`. -/
def capSet (N m : ℕ) : Finset (Fin N) :=
  Finset.univ.filter fun u => u.val % 2 = 1 ∧ u.val < m

/-- A strand lies in `capSet N m` when it is odd and lies below `m`. -/
theorem mem_capSet {m : ℕ} {u : Fin N} : u ∈ capSet N m ↔ u.val % 2 = 1 ∧ u.val < m := by
  simp [capSet]

/-- There is no strand below `0`. -/
theorem capSet_zero : capSet N 0 = ∅ := by
  ext u
  simp [mem_capSet]

/-- An even strand `m` is not the second strand of a pair below `m + 1`. -/
theorem capSet_succ_of_even {m : ℕ} (hm : m % 2 = 0) : capSet N (m + 1) = capSet N m := by
  ext u
  rw [mem_capSet, mem_capSet]
  omega

/-- An odd strand `m` is the second strand of one more pair below `m + 1`. -/
theorem capSet_succ_of_odd {m : ℕ} (hm : m % 2 = 1) {u : Fin N} (hu : u.val = m) :
    capSet N (m + 1) = insert u (capSet N m) := by
  ext v
  rw [Finset.mem_insert, mem_capSet, mem_capSet, Fin.ext_iff]
  omega

/-- The strand `m` does not lie below `m`. -/
theorem notMem_capSet {m : ℕ} {u : Fin N} (hu : u.val = m) : u ∉ capSet N m := by
  rw [mem_capSet]
  omega

/-- A permutation of `2 n` strands that keeps the parity of the strands permutes the second
strands of the pairs. -/
theorem capSet_map {n : ℕ} {τ : Equiv.Perm (Fin (2 * n))}
    (hτ : ∀ u : Fin (2 * n), (τ u).val % 2 = u.val % 2) :
    (capSet (2 * n) (2 * n)).map τ.toEmbedding = capSet (2 * n) (2 * n) := by
  refine Finset.eq_of_subset_of_card_le (fun v hv => ?_) (by rw [Finset.card_map])
  obtain ⟨u, hu, rfl⟩ := Finset.mem_map.mp hv
  rw [mem_capSet] at hu ⊢
  have h1 := hτ u
  have h2 := (τ u).isLt
  exact ⟨by rw [Equiv.coe_toEmbedding, h1]; exact hu.1, by
    rw [Equiv.coe_toEmbedding]; omega⟩

end Beads

section Plat

variable {R : Type*} [CommRing R] {V : Type*} [AddCommGroup V] [Module R V] {N : ℕ}
  {K : CompletedChordAlgebra R (Fin N) →ₗ[R] V}

/-- **The top of a plat.**  Under a linear map with caps on the pairs of strands `2 k + 1`,
`2 k`, the inverse of the product `F_{m-1} * ⋯ * F_0` for a symmetric `F`, as an upper factor,
may be replaced by the beads of `F⁻¹` on the strands `2 k + 1` below `m`. -/
theorem map_inv_nestProd_mul
    (hcap : ∀ u y : Fin N, u.val % 2 = 0 → y.val = u.val + 1 → HasCap R K y u)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F⁻¹.val = F⁻¹.val) (h0 : delete R 0 F⁻¹.val = 1) {m : ℕ}
    (hm : m ≤ N) (Y : CompletedChordAlgebra R (Fin N)) :
    K ((nestProd R F N m)⁻¹.val * Y) =
      K ((∏ u ∈ capSet N m, beadZ u (capGlue R F⁻¹.val)).val * Y) := by
  induction m generalizing Y with
  | zero => rw [nestProd_zero, capSet_zero, Finset.prod_empty]; rfl
  | succ m ih =>
    have hcap' : ∀ u y : Fin N, u.val % 2 = 0 → y.val = u.val + 1 →
        HasCap R K ((1 : Equiv.Perm (Fin N)) y) ((1 : Equiv.Perm (Fin N)) u) := hcap
    have hE : (nestProd R F N (m + 1))⁻¹.val =
        (nestProd R F N m)⁻¹.val * pull R (fun a => nest N m
          ((1 : Equiv.Perm (Fin N)).symm a)) F⁻¹.val := by
      rw [nestProd_succ, mul_inv_rev, Units.val_mul, ← map_inv]
      rfl
    rw [hE, mul_assoc, ih (by omega)]
    have hB := fun (B : Subalgebra.center R (CompletedChordAlgebra R (Fin N)))
        (E Z : CompletedChordAlgebra R (Fin N)) =>
      show B.val * (E * Z) = E * (B.val * Z) by
        rw [← mul_assoc, ← mul_assoc, (Subalgebra.mem_center_iff.mp B.2 E)]
    rw [hB]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      rw [map_pull_nest_mul hcap' (by omega) i le_rfl, pull_nestFrom_even _ i h0, one_mul,
        capSet_succ_of_even hpar]
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
      have hu : (⟨2 * i, by omega⟩ : Fin N).val = 2 * i := rfl
      have hy : (⟨2 * i + 1, by omega⟩ : Fin N).val = (⟨2 * i, by omega⟩ : Fin N).val + 1 :=
        rfl
      rw [map_pull_nest_mul hcap' (by omega) i (by omega), pull_nestFrom_odd _ i hu hy hsym,
        (hcap' _ _ (by rw [hu]; omega) hy).pairOn_mul,
        capSet_succ_of_odd hpar (u := ⟨2 * i + 1, by omega⟩) rfl,
        Finset.prod_insert (notMem_capSet rfl), ← mul_assoc]
      rfl

/-- **The bottom of a plat.**  Under a linear map with cups on the images under `τ` of the
pairs of strands `2 k + 1`, `2 k`, the product `F_{m-1} * ⋯ * F_0` for a symmetric `F`, with
its strands moved by `τ`, as a lower factor, may be replaced by the beads of `F` on the images
of the strands `2 k + 1` below `m`. -/
theorem map_mul_permAut_nestProd {τ : Equiv.Perm (Fin N)}
    (hcup : ∀ u y : Fin N, u.val % 2 = 0 → y.val = u.val + 1 → HasCup R K (τ y) (τ u))
    (F : (CompletedChordAlgebra R (Fin 2))ˣ)
    (hsym : permute R (Equiv.swap 0 1) F.val = F.val) (h0 : delete R 0 F.val = 1) {m : ℕ}
    (hm : m ≤ N) (Y : CompletedChordAlgebra R (Fin N)) :
    K (Y * (permAut R (Fin N) τ (nestProd R F N m)).val) =
      K (Y * (∏ u ∈ capSet N m, beadZ (τ u) (capGlue R F.val)).val) := by
  induction m generalizing Y with
  | zero => rw [nestProd_zero, capSet_zero, Finset.prod_empty, map_one]; rfl
  | succ m ih =>
    have hE : (permAut R (Fin N) τ (nestProd R F N (m + 1))).val =
        pull R (fun a => nest N m (τ.symm a)) F.val *
          (permAut R (Fin N) τ (nestProd R F N m)).val := by
      rw [nestProd_succ, map_mul, Units.val_mul, permAut_pullU]
      rfl
    rw [hE, ← mul_assoc, ih (by omega)]
    have hB := fun (B : Subalgebra.center R (CompletedChordAlgebra R (Fin N)))
        (E Z : CompletedChordAlgebra R (Fin N)) =>
      show Z * E * B.val = Z * B.val * E by
        rw [mul_assoc, mul_assoc, (Subalgebra.mem_center_iff.mp B.2 E)]
    rw [hB]
    rcases Nat.mod_two_eq_zero_or_one m with hpar | hpar
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i := ⟨m / 2, by omega⟩
      rw [map_mul_pull_nest hcup (by omega) i le_rfl, pull_nestFrom_even _ i h0, mul_one,
        capSet_succ_of_even hpar]
    · obtain ⟨i, rfl⟩ : ∃ i, m = 2 * i + 1 := ⟨m / 2, by omega⟩
      have hu : (⟨2 * i, by omega⟩ : Fin N).val = 2 * i := rfl
      have hy : (⟨2 * i + 1, by omega⟩ : Fin N).val = (⟨2 * i, by omega⟩ : Fin N).val + 1 :=
        rfl
      rw [map_mul_pull_nest hcup (by omega) i (by omega), pull_nestFrom_odd _ i hu hy hsym,
        (hcup _ _ (by rw [hu]; omega) hy).mul_pairOn,
        capSet_succ_of_odd hpar (u := ⟨2 * i + 1, by omega⟩) rfl,
        Finset.prod_insert (notMem_capSet rfl),
        mul_comm (beadZ (τ ⟨2 * i + 1, by omega⟩) (capGlue R F.val)), mul_assoc]
      rfl

end Plat

end BraidRep

section Main

open BraidRep

variable {R : Type*} [CommRing R] [Algebra ℚ R] {V : Type*} [AddCommGroup V] [Module R V]
  {n : ℕ} {Φ Φ' : CompletedChordAlgebra R (Fin 3)}

/-- **A plat closure does not see a twist.**  Let `K` be a linear map on the formal sums of
chord diagrams on `2 n` strands with a cap on every pair of strands `2 k + 1`, `2 k`, and `β` a
braid whose permutation keeps the parity of the strands, such that `K` has a cup on the images
of these pairs under the permutation of `β`.  If the twist of an associator `Φ` by a symmetric
element `F` whose first strand may be deleted is an associator, then `K` takes the same value
at the images of `β` under the braid group representations of `Φ` and of its twist. -/
theorem map_left_braidRep_twist_of_hasCap_of_hasCup
    (K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V) (hΦ : IsAssociator R Φ)
    (F : (CompletedChordAlgebra R (Fin 2))ˣ) (hsym : permute R (Equiv.swap 0 1) F.val = F.val)
    (h0 : delete R 0 F.val = 1) (hΦ' : IsAssociator R (twist R F Φ)) (β : BraidGroup (2 * n))
    (hcap : ∀ u y : Fin (2 * n), u.val % 2 = 0 → y.val = u.val + 1 → HasCap R K y u)
    (hcup : ∀ u y : Fin (2 * n), u.val % 2 = 0 → y.val = u.val + 1 →
      HasCup R K (toPerm (2 * n) β y) (toPerm (2 * n) β u))
    (hpar : ∀ u : Fin (2 * n), (toPerm (2 * n) β u).val % 2 = u.val % 2) :
    K (braidRep hΦ' (2 * n) β).left.val = K (braidRep hΦ (2 * n) β).left.val := by
  have h0' : delete R 0 F⁻¹.val = 1 := by
    have h := map_mul (delete R (0 : Fin 2)) F⁻¹.val F.val
    rw [Units.inv_mul, map_one, h0, mul_one] at h
    exact h.symm
  have hsym' : permute R (Equiv.swap 0 1) F⁻¹.val = F⁻¹.val := by
    have h := map_mul (permute R (Equiv.swap (0 : Fin 2) 1)) F⁻¹.val F.val
    rw [Units.inv_mul, map_one, hsym] at h
    exact Units.eq_inv_of_mul_eq_one_right h.symm
  have e1 : ∏ u ∈ capSet (2 * n) (2 * n), beadZ (toPerm (2 * n) β u) (capGlue R F.val) =
      ∏ u ∈ capSet (2 * n) (2 * n), beadZ u (capGlue R F.val) := by
    conv_rhs => rw [← capSet_map hpar]
    rw [Finset.prod_map]
    rfl
  have e2 : (∏ u ∈ capSet (2 * n) (2 * n), beadZ u (capGlue R F⁻¹.val)) *
      ∏ u ∈ capSet (2 * n) (2 * n), beadZ u (capGlue R F.val) = 1 := by
    rw [← Finset.prod_mul_distrib]
    refine Finset.prod_eq_one fun u _ => ?_
    rw [← beadZ_mul, capGlue_inv_mul_capGlue, beadZ_one]
  rw [left_braidRep_twist hΦ F hsym hΦ' (2 * n) β, Units.val_mul, Units.val_mul, mul_assoc,
    map_inv_nestProd_mul hcap F hsym' h0' le_rfl, ← mul_assoc,
    map_mul_permAut_nestProd hcup F hsym h0 le_rfl, e1,
    ← Subalgebra.mem_center_iff.mp (Subtype.prop _) (braidRep hΦ (2 * n) β).left.val, mul_assoc,
    ← Subalgebra.coe_mul, e2, Subalgebra.coe_one, mul_one]

/-- **A plat closure does not depend on the associator.**  Let `K` be a linear map on the formal
sums of chord diagrams on `2 n` strands with a cap on every pair of strands `2 k + 1`, `2 k`,
and `β` a braid whose permutation keeps the parity of the strands, such that `K` has a cup on
the images of these pairs under the permutation of `β`.  Then `K` takes the same value at the
images of `β` under the braid group representations of any two associators. -/
theorem map_left_braidRep_eq_of_hasCap_of_hasCup
    (K : CompletedChordAlgebra R (Fin (2 * n)) →ₗ[R] V) (hΦ : IsAssociator R Φ)
    (hΦ' : IsAssociator R Φ') (β : BraidGroup (2 * n))
    (hcap : ∀ u y : Fin (2 * n), u.val % 2 = 0 → y.val = u.val + 1 → HasCap R K y u)
    (hcup : ∀ u y : Fin (2 * n), u.val % 2 = 0 → y.val = u.val + 1 →
      HasCup R K (toPerm (2 * n) β y) (toPerm (2 * n) β u))
    (hpar : ∀ u : Fin (2 * n), (toPerm (2 * n) β u).val % 2 = u.val % 2) :
    K (braidRep hΦ' (2 * n) β).left.val = K (braidRep hΦ (2 * n) β).left.val := by
  obtain ⟨F, hsym, h0, -, rfl⟩ := exists_symmetric_twist R hΦ hΦ'
  exact map_left_braidRep_twist_of_hasCap_of_hasCup K hΦ F hsym h0 hΦ' β hcap hcup hpar

end Main

end StrandChord
