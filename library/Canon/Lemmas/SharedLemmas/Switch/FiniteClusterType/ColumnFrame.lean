import Canon.Lemmas.SharedLemmas.Switch.FiniteClusterType.RootOrder
import Canon.Lemmas.Cluster.ExchangeType

/-!
# Frames of roots and their mutation

The columns of the C-matrices of a cluster pattern of finite type, read in the root lattice with
the Euler form of an acyclic orientation, form a *frame*: they are roots, two of them of the same
sign pair non-positively both ways, a positive one pairs to zero with a negative one on the right,
and their skew products give the exchange matrix. Mutation of the columns keeps these properties.

## Main declarations

* `SharedLemmas.ClusterType.columnMutation`: the mutation of the columns.
* `SharedLemmas.ClusterType.Frame`: frames.
* `SharedLemmas.ClusterType.Frame.mutation`: the mutation of a frame is a frame.
* `SharedLemmas.ClusterType.frame_single`: the initial frame.
-/

open Cluster Finset QuantumGroup

namespace SharedLemmas.ClusterType

variable {ι : Type*} [DecidableEq ι]

open Classical in
/-- The mutation of a family of columns at `k`: the column `k` changes its sign and a column `j`
gets added the multiple `[ε B k j]₊` of it, `ε` being the sign of the column `k`. -/
noncomputable def columnMutation (B : Matrix ι ι ℤ) (k : ι) (c : ι → ι → ℤ) : ι → ι → ℤ := fun j =>
  if j = k then -c k else c j + max (if 0 ≤ c k then B k j else -B k j) 0 • c k

/-- The mutated column is the opposite one. -/
theorem columnMutation_self (B : Matrix ι ι ℤ) (k : ι) (c : ι → ι → ℤ) :
    columnMutation B k c k = -c k :=
  if_pos rfl

/-- The other columns after a mutation at a positive column. -/
theorem columnMutation_of_nonneg (B : Matrix ι ι ℤ) {k j : ι} (c : ι → ι → ℤ) (hk : 0 ≤ c k)
    (h : j ≠ k) : columnMutation B k c j = c j + max (B k j) 0 • c k := by
  simp [columnMutation, h, hk]

/-- The other columns after a mutation at a negative column. -/
theorem columnMutation_of_not_nonneg (B : Matrix ι ι ℤ) {k j : ι} (c : ι → ι → ℤ) (hk : ¬ 0 ≤ c k)
    (h : j ≠ k) : columnMutation B k c j = c j + max (-B k j) 0 • c k := by
  simp [columnMutation, h, hk]

/-- The mutation of the opposite matrix is the opposite of the mutated matrix. -/
theorem matrixMutation_neg (B : Matrix ι ι ℤ) (k : ι) :
    matrixMutation id (-B) k = -matrixMutation id B k := by
  ext i j
  by_cases h : i = k ∨ j = k
  · rw [matrixMutation_of_eq id _ k i j h, Matrix.neg_apply, Matrix.neg_apply,
      matrixMutation_of_eq id B k i j h]
  · rw [not_or] at h
    rw [matrixMutation_of_ne id _ k i j h.1 h.2]
    change _ = -(matrixMutation id B k i j)
    rw [matrixMutation_of_ne id B k i j h.1 h.2]
    simp only [id, Matrix.neg_apply, neg_neg]
    have h1 := max_zero_sub_max_neg_zero (B i k)
    have h2 := max_zero_sub_max_neg_zero (B k j)
    linear_combination B k j * h1 - B i k * h2

variable [Fintype ι]

/-- A family of columns with an exchange matrix is a frame for the ordering `r` when the columns
are linearly independent roots, two of the same sign pair non-positively, a positive one pairs to
zero with a negative one on the right, and the skew products give the exchange matrix. -/
structure Frame (r : ι → ℕ) (C : CartanDatum ι) (B : Matrix ι ι ℤ) (c : ι → ι → ℤ) : Prop where
  /-- The columns are roots. -/
  root : ∀ j, c j ∈ C.roots
  /-- The skew products give the exchange matrix. -/
  exchange : ∀ i j, (rootForm C).form (c i) (c i) * B i j =
    2 * (euler C r (c i) (c j) - euler C r (c j) (c i))
  /-- Two columns of the same sign pair non-positively. -/
  same : ∀ i j, i ≠ j → (0 ≤ c i ↔ 0 ≤ c j) → euler C r (c i) (c j) ≤ 0
  /-- A positive column pairs to zero with a negative one on the right. -/
  opposite : ∀ i j, 0 ≤ c i → ¬ 0 ≤ c j → euler C r (c i) (c j) = 0
  /-- The columns are linearly independent. -/
  indep : LinearIndependent ℤ c

variable {r : ι → ℕ} {C : CartanDatum ι}

omit [DecidableEq ι] in
/-- The square of a root is positive. -/
theorem form_self_pos {β : ι → ℤ} (hβ : β ∈ C.roots) [DecidableEq ι] :
    0 < (rootForm C).form β β := by
  rw [form_self]
  exact_mod_cast C.rootNorm_pos_of_mem_roots hβ

omit [DecidableEq ι] in
/-- A root of a datum of finite type is positive or negative. -/
theorem nonneg_neg_iff (hC : C.IsFiniteType) {β : ι → ℤ} (hβ : β ∈ C.roots) :
    0 ≤ -β ↔ ¬ 0 ≤ β := by
  refine ⟨fun h h' => C.ne_zero_of_mem_roots hβ (le_antisymm (neg_nonneg.1 h) h'), fun h => ?_⟩
  exact neg_nonneg.2 ((hC.nonneg_or_nonpos_of_mem_roots hβ).resolve_left h)

section Key

variable {key : (ι → ℤ) → ℕ} (hkey : IsRootKey r C key) {a b : ι → ℤ} (ha : a ∈ C.positiveRoots)
  (hb : b ∈ C.positiveRoots)
include hkey ha hb

/-- A negative value of the Euler form goes backwards along a key. -/
theorem IsRootKey.lt_of_neg (hr : r.Injective) (h : euler C r a b < 0) : key b < key a := by
  rcases lt_trichotomy (key a) (key b) with h' | h' | h'
  · exact absurd ((hkey a ha b hb).2 h').1 h.not_ge
  · obtain rfl := (hkey a ha b hb).1 h'
    linarith [two_mul_euler_self C hr a, form_self_pos ha.1]
  · exact h'

/-- A positive value of the Euler form at two roots goes forwards along a key. -/
theorem IsRootKey.lt_of_pos (h : 0 < euler C r a b) (hne : a ≠ b) : key a < key b := by
  rcases lt_trichotomy (key a) (key b) with h' | h' | h'
  · exact h'
  · exact absurd ((hkey a ha b hb).1 h') hne
  · exact absurd ((hkey b hb a ha).2 h').2 h.not_ge

end Key

variable {B : Matrix ι ι ℤ} {c : ι → ι → ℤ}

namespace Frame

section Basic

/-- Two columns are neither equal nor opposite. -/
theorem ne_and_ne_neg (h : Frame r C B c) {i j : ι} (hij : i ≠ j) (t : ℤ) :
    c i + t • c j ≠ c j ∧ c i + t • c j ≠ -c j := by
  have key : ∀ t : ℤ, c i + t • c j ≠ 0 := fun t e => by
    have h0 := Fintype.linearIndependent_iff.1 h.indep (Pi.single i 1 + Pi.single j t) (by
      simpa [add_smul, sum_add_distrib, Pi.single_apply, ite_smul] using e) i
    simp [hij] at h0
  refine ⟨fun e => key (t - 1) ?_, fun e => key (t + 1) ?_⟩
  · rw [sub_smul, one_smul, ← add_sub_assoc, e, sub_self]
  · rw [add_smul, one_smul, ← add_assoc, e, neg_add_cancel]

/-- The exchange matrix of a frame is determined by its columns. -/
theorem matrix_unique {B' : Matrix ι ι ℤ} (h : Frame r C B c) (h' : Frame r C B' c) : B = B' := by
  ext i j
  exact_mod_cast mul_left_cancel₀ (form_self_pos (h.root i)).ne'
    ((h.exchange i j).trans (h'.exchange i j).symm)

/-- The exchange matrix of a frame is skew-symmetrized by the squares of the columns. -/
theorem exchange_skew (h : Frame r C B c) (i j : ι) :
    (rootForm C).form (c i) (c i) * B i j = -((rootForm C).form (c j) (c j) * B j i) := by
  rw [h.exchange, h.exchange]; ring

/-- The diagonal of the exchange matrix of a frame is zero. -/
theorem diag (h : Frame r C B c) (i : ι) : B i i = 0 := by
  have := h.exchange i i
  rw [sub_self, mul_zero, mul_eq_zero] at this
  exact_mod_cast this.resolve_left (form_self_pos (h.root i)).ne'

/-- Two entries at transposed places have opposite signs. -/
theorem pos_iff (h : Frame r C B c) (i j : ι) : 0 < B i j ↔ B j i < 0 := by
  have h1 := h.exchange_skew i j
  have hi := form_self_pos (h.root i)
  have hj := form_self_pos (h.root j)
  rw [← Int.cast_pos (R := ℚ), ← Int.cast_lt_zero (R := ℚ)]
  constructor <;> intro h0 <;> nlinarith

/-- A frame may be relabelled. -/
theorem perm (h : Frame r C B c) (σ : Equiv.Perm ι) :
    Frame r C (B.submatrix σ σ) (c ∘ σ) where
  root j := h.root (σ j)
  exchange i j := h.exchange (σ i) (σ j)
  same i j hij hs := h.same (σ i) (σ j) (σ.injective.ne hij) hs
  opposite i j := h.opposite (σ i) (σ j)
  indep := h.indep.comp σ σ.injective

end Basic

section Mutation

variable {key : (ι → ℤ) → ℕ} {k : ι}

/-- How a positive column `k` moves another column `j`: either not at all, and then the Euler
form at `(j, k)` vanishes for a positive `j` and is non-negative for a negative one, or by the
positive multiple that the Euler form at `(j, k)` gives, and then it vanishes at `(k, j)`. -/
theorem move_cases (h : Frame r C B c) (hr : r.Injective) (hkey : IsRootKey r C key)
    (hk : 0 ≤ c k) {j : ι} (hj : j ≠ k) :
    (max (B k j) 0 = 0 ∧ 0 ≤ euler C r (c j) (c k) ∧ (0 ≤ c j → euler C r (c j) (c k) = 0)) ∨
      (0 < max (B k j) 0 ∧ euler C r (c k) (c j) = 0 ∧ 2 * euler C r (c j) (c k) =
        -((max (B k j) 0 : ℤ) * (rootForm C).form (c k) (c k))) := by
  have hex := h.exchange k j
  have hF := form_self_pos (h.root k)
  by_cases hpj : 0 ≤ c j
  · have h1 := h.same k j hj.symm (iff_of_true hk hpj)
    have h2 := h.same j k hj (iff_of_true hpj hk)
    have h3 : euler C r (c k) (c j) = 0 ∨ euler C r (c j) (c k) = 0 := by
      by_contra hc
      push Not at hc
      have h4 := hkey.lt_of_neg ⟨h.root k, hk⟩ ⟨h.root j, hpj⟩ hr (h1.lt_of_ne hc.1)
      have h5 := hkey.lt_of_neg ⟨h.root j, hpj⟩ ⟨h.root k, hk⟩ hr (h2.lt_of_ne hc.2)
      omega
    rcases h3 with h3 | h3
    · rcases h2.lt_or_eq with h4 | h4
      · right
        have h5 : 0 < B k j := by
          have : (0 : ℚ) < B k j := by nlinarith
          exact_mod_cast this
        rw [max_eq_left h5.le]
        exact ⟨h5, h3, by linarith⟩
      · left
        have h5 : B k j = 0 := by
          rw [h3, h4, sub_self, mul_zero, mul_eq_zero] at hex
          exact_mod_cast hex.resolve_left hF.ne'
        exact ⟨by simp [h5], h4.ge, fun _ => h4⟩
    · left
      have h5 : B k j ≤ 0 := by
        have : (B k j : ℚ) ≤ 0 := by nlinarith
        exact_mod_cast this
      exact ⟨max_eq_right h5, h3.ge, fun _ => h3⟩
  · have h1 := h.opposite k j hk hpj
    rcases lt_or_ge (euler C r (c j) (c k)) 0 with h4 | h4
    · right
      have h5 : 0 < B k j := by
        have : (0 : ℚ) < B k j := by nlinarith
        exact_mod_cast this
      rw [max_eq_left h5.le]
      exact ⟨h5, h1, by linarith⟩
    · left
      have h5 : B k j ≤ 0 := by
        have : (B k j : ℚ) ≤ 0 := by nlinarith
        exact_mod_cast this
      exact ⟨max_eq_right h5, h4, fun hp => absurd hp hpj⟩

/-- The moved column is a root with the same square, obtained by a reflection. -/
theorem root_moved (h : Frame r C B c) (hr : r.Injective) (hkey : IsRootKey r C key)
    (hk : 0 ≤ c k) {j : ι} (hj : j ≠ k) :
    c j + max (B k j) 0 • c k ∈ C.roots ∧
      (rootForm C).form (c j + max (B k j) 0 • c k) (c j + max (B k j) 0 • c k) =
        (rootForm C).form (c j) (c j) := by
  rcases h.move_cases hr hkey hk hj with ⟨hw, -, -⟩ | ⟨-, h1, h2⟩
  · simp [hw, h.root j]
  · have hp : C.corootPairing (c k) (C.toWeight (c j)) = -max (B k j) 0 := by
      have h3 := euler_add_euler C hr (c k) (c j)
      rw [h1, zero_add] at h3
      have h4 : (C.corootPairing (c k) (C.toWeight (c j)) : ℚ) * (rootForm C).form (c k) (c k) =
          2 * (rootForm C).form (c k) (c j) := by
        rw [form_self, form_apply]
        exact_mod_cast C.corootPairing_mul_rootNorm (h.root k) (C.toWeight (c j))
      rw [← h3, h2, ← neg_mul] at h4
      exact_mod_cast mul_right_cancel₀ (form_self_pos (h.root k)).ne' h4
    have he : c j + max (B k j) 0 • c k =
        c j - C.corootPairing (c k) (C.toWeight (c j)) • c k := by
      rw [hp, neg_smul, sub_neg_eq_add]
    rw [he, form_self, form_self, C.rootNorm_sub_corootPairing_smul (h.root k)]
    exact ⟨C.sub_corootPairing_smul_mem_roots (h.root k) (h.root j), rfl⟩

/-- The Euler form at two moved columns. -/
theorem _root_.SharedLemmas.ClusterType.euler_moved (x y z : ι → ℤ) (w v : ℤ) :
    euler C r (x + w • z) (y + v • z) =
      euler C r x y + v * euler C r x z + w * (euler C r z y + v * euler C r z z) := by
  rw [add_smul_euler, euler_add_smul, euler_add_smul]

variable (hC : C.IsFiniteType) (h : Frame r C B c) (hr : r.Injective) (hkey : IsRootKey r C key)
  (hk : 0 ≤ c k)
include hC h hr hkey hk

/-- The key facts about a moved negative column `-m`: `m` comes before the moving column, its
image stays before it while negative and is after it once positive. -/
theorem key_moved {j : ι} (hj : j ≠ k) (hw : 0 < max (B k j) 0) (hn : ¬ 0 ≤ c j) :
    key (-c j) < key (c k) ∧
      (¬ 0 ≤ c j + max (B k j) 0 • c k → key (-(c j + max (B k j) 0 • c k)) < key (c k)) ∧
      (0 ≤ c j + max (B k j) 0 • c k → key (c k) < key (c j + max (B k j) 0 • c k)) := by
  rcases h.move_cases hr hkey hk hj with ⟨e, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  obtain ⟨hroot, -⟩ := h.root_moved hr hkey hk hj
  have hF := form_self_pos (h.root k)
  have hq := two_mul_euler_self C hr (c k)
  have hneg : ∀ {β : ι → ℤ}, β ∈ C.roots → ¬ 0 ≤ β → -β ∈ C.positiveRoots := fun hβ hβ' =>
    ⟨C.neg_mem_roots hβ, (nonneg_neg_iff hC hβ).2 hβ'⟩
  set w := max (B k j) 0
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  have hwF := mul_pos hw' hF
  have hne := h.ne_and_ne_neg hj (0 : ℤ)
  refine ⟨?_, fun hn' => ?_, fun hp' => ?_⟩
  · refine hkey.lt_of_pos (hneg (h.root j) hn) ⟨h.root k, hk⟩ ?_ fun e => hne.2 ?_
    · rw [neg_euler]; linarith
    · simp [← e]
  · refine hkey.lt_of_neg ⟨h.root k, hk⟩ (hneg hroot hn') hr ?_
    rw [map_neg, euler_add_smul, h1]
    nlinarith
  · refine hkey.lt_of_pos ⟨h.root k, hk⟩ ⟨hroot, hp'⟩ ?_ (h.ne_and_ne_neg hj w).1.symm
    rw [euler_add_smul, h1]
    nlinarith

/-- A moved and an unmoved column of the same new sign pair non-positively in both orders. -/
theorem same_moved_fixed {i j : ι} (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
    (hw : 0 < max (B k i) 0) (hv : max (B k j) 0 = 0)
    (hs : 0 ≤ c i + max (B k i) 0 • c k ↔ 0 ≤ c j) :
    euler C r (c i + max (B k i) 0 • c k) (c j) ≤ 0 ∧
      euler C r (c j) (c i + max (B k i) 0 • c k) ≤ 0 := by
  obtain ⟨hroot, -⟩ := h.root_moved hr hkey hk hi
  rcases h.move_cases hr hkey hk hi with ⟨e, -, -⟩ | ⟨-, h1, h2⟩
  · omega
  rcases h.move_cases hr hkey hk hj with ⟨-, h3, h4⟩ | ⟨e, -, -⟩
  swap
  · omega
  have hneg : ∀ {β : ι → ℤ}, β ∈ C.roots → ¬ 0 ≤ β → -β ∈ C.positiveRoots := fun hβ hβ' =>
    ⟨C.neg_mem_roots hβ, (nonneg_neg_iff hC hβ).2 hβ'⟩
  have hq := two_mul_euler_self C hr (c j)
  have hFj := form_self_pos (h.root j)
  have hmoved := h.key_moved hC hr hkey hk hi hw
  set w := max (B k i) 0
  have hw' : (0 : ℚ) < w := by exact_mod_cast hw
  by_cases hpj : 0 ≤ c j
  · have hp' := hs.2 hpj
    have hkj := h.same k j hj.symm (iff_of_true hk hpj)
    have hwk := mul_nonpos_of_nonneg_of_nonpos hw'.le hkj
    rw [add_smul_euler, euler_add_smul, h4 hpj, mul_zero, add_zero]
    by_cases hpi : 0 ≤ c i
    · exact ⟨by linarith [h.same i j hij (iff_of_true hpi hpj)],
        h.same j i hij.symm (iff_of_true hpj hpi)⟩
    · refine ⟨?_, (h.opposite j i hpj hpi).le⟩
      by_contra hc
      obtain ⟨k1, -, k3⟩ := hmoved hpi
      have hne : c i + w • c k ≠ c j := fun e => by
        have hh : euler C r (c j) (c i + w • c k) = 0 := by
          rw [euler_add_smul, h4 hpj, h.opposite j i hpj hpi]; ring
        rw [e] at hh
        linarith
      have k4 := hkey.lt_of_pos ⟨hroot, hp'⟩ ⟨h.root j, hpj⟩
        (by rw [add_smul_euler]; exact not_le.1 hc) hne
      have k5 := hkey.lt_of_neg (hneg (h.root i) hpi) ⟨h.root j, hpj⟩ hr
        (by rw [neg_euler]; linarith)
      have k6 := k3 hp'
      omega
  · have hn' : ¬ 0 ≤ c i + w • c k := fun hp => hpj (hs.1 hp)
    have hpi : ¬ 0 ≤ c i := fun hp => hn' (add_nonneg hp (smul_nonneg hw.le hk))
    have hold := h.same i j hij (iff_of_false hpi hpj)
    have hkj := h.opposite k j hk hpj
    refine ⟨by rw [add_smul_euler, hkj]; linarith, ?_⟩
    by_contra hc
    rw [not_le] at hc
    obtain ⟨-, k2, -⟩ := hmoved hpi
    have hne : -c j ≠ -(c i + w • c k) := fun e => by
      have hh : euler C r (c i + w • c k) (c j) = euler C r (c j) (c j) := by rw [← neg_inj.1 e]
      rw [add_smul_euler, hkj] at hh
      linarith
    have k3 := hkey.lt_of_pos (hneg (h.root j) hpj) (hneg hroot hn')
      (by rwa [neg_euler, map_neg, neg_neg]) hne
    have h6 : euler C r (-c j) (c k) < 0 := by
      rw [neg_euler]
      rcases eq_or_lt_of_le h3 with e | e
      · rw [euler_add_smul, ← e, mul_zero, add_zero] at hc
        exact absurd (h.same j i hij.symm (iff_of_false hpj hpi)) hc.not_ge
      · linarith
    have k4 := hkey.lt_of_neg (hneg (h.root j) hpj) ⟨h.root k, hk⟩ hr h6
    have k5 := k2 hn'
    omega

/-- Two moved columns pair non-positively before the move. -/
theorem same_moved_moved {i j : ι} (hi : i ≠ k) (hj : j ≠ k) (hij : i ≠ j)
    (hw : 0 < max (B k i) 0) (hv : 0 < max (B k j) 0) : euler C r (c i) (c j) ≤ 0 := by
  rcases h.move_cases hr hkey hk hj with ⟨e, -, -⟩ | ⟨-, h3, h4⟩
  · omega
  by_cases hpi : 0 ≤ c i <;> by_cases hpj : 0 ≤ c j
  · exact h.same i j hij (iff_of_true hpi hpj)
  · exact (h.opposite i j hpi hpj).le
  · by_contra hc
    rw [not_le] at hc
    have hv' : (0 : ℚ) < (max (B k j) 0 : ℤ) := by exact_mod_cast hv
    obtain ⟨k1, -, -⟩ := h.key_moved hC hr hkey hk hi hw hpi
    have k2 := hkey.lt_of_neg ⟨C.neg_mem_roots (h.root i), (nonneg_neg_iff hC (h.root i)).2 hpi⟩
      ⟨h.root j, hpj⟩ hr (by rw [neg_euler]; linarith)
    have k3 := hkey.lt_of_neg ⟨h.root j, hpj⟩ ⟨h.root k, hk⟩ hr
      (by nlinarith [form_self_pos (h.root k)])
    omega
  · exact h.same i j hij (iff_of_false hpi hpj)

/-- A column that becomes or stays positive pairs to zero on the left with one that stays
negative. -/
theorem opposite_moved {i j : ι} (hi : i ≠ k) (hj : j ≠ k)
    (hp : 0 ≤ c i + max (B k i) 0 • c k) (hn : ¬ 0 ≤ c j + max (B k j) 0 • c k) :
    euler C r (c i + max (B k i) 0 • c k) (c j + max (B k j) 0 • c k) = 0 := by
  obtain ⟨hri, -⟩ := h.root_moved hr hkey hk hi
  obtain ⟨hrj, -⟩ := h.root_moved hr hkey hk hj
  have hq := two_mul_euler_self C hr (c k)
  have hneg : ∀ {β : ι → ℤ}, β ∈ C.roots → ¬ 0 ≤ β → -β ∈ C.positiveRoots := fun hβ hβ' =>
    ⟨C.neg_mem_roots hβ, (nonneg_neg_iff hC hβ).2 hβ'⟩
  have hnj : ¬ 0 ≤ c j := fun hpj => hn (add_nonneg hpj (smul_nonneg (le_max_right _ _) hk))
  have hkj := h.opposite k j hk hnj
  have hmi := h.key_moved hC hr hkey hk hi
  have hmj := h.key_moved hC hr hkey hk hj
  have hcj := h.move_cases hr hkey hk hj
  have hci := h.move_cases hr hkey hk hi
  set w := max (B k i) 0
  set v := max (B k j) 0
  rw [euler_moved, hkj]
  rcases hci with ⟨hw, h1, h1'⟩ | ⟨hw, h1, h2⟩
  · rw [hw, zero_smul, add_zero] at hp
    rw [hw, h.opposite i j hp hnj, h1' hp]
    simp
  · have hzero : v * euler C r (c i) (c k) + w * (0 + v * euler C r (c k) (c k)) = 0 := by
      refine mul_left_cancel₀ (two_ne_zero (α := ℚ)) ?_
      linear_combination v * h2 + (w * v) * hq
    rw [add_assoc, hzero, add_zero]
    by_cases hpi : 0 ≤ c i
    · exact h.opposite i j hpi hnj
    have hij : i ≠ j := fun e => by
      subst e
      exact hn hp
    refine le_antisymm (h.same i j hij (iff_of_false hpi hnj)) (le_of_not_gt fun hlt => ?_)
    obtain ⟨k1, -, k3'⟩ := hmi hw hpi
    have k3 := k3' hp
    have k6 : key (-(c j + v • c k)) < key (c k) := by
      rcases hcj with ⟨hv, -, -⟩ | ⟨hv, -, -⟩
      · rw [hv, zero_smul, add_zero]
        exact (hkey.lt_of_neg (hneg (h.root i) hpi) (hneg (h.root j) hnj) hr
          (by rwa [neg_euler, map_neg, neg_neg])).trans k1
      · exact (hmj hv hnj).2.1 hn
    have k4 : key (c i + w • c k) < key (-(c j + v • c k)) := by
      refine hkey.lt_of_pos ⟨hri, hp⟩ (hneg hrj hn) ?_ fun e => ?_
      · rw [map_neg, euler_moved, hkj, add_assoc, hzero]; linarith
      · rw [e] at k3
        omega
    omega

/-- The mutation of a frame at a positive column is a frame. -/
theorem mutation_of_nonneg : Frame r C (matrixMutation id B k) (columnMutation B k c) := by
  have hself := columnMutation_self B k c
  have hne : ∀ j, j ≠ k → columnMutation B k c j = c j + max (B k j) 0 • c k := fun j hj =>
    columnMutation_of_nonneg B c hk hj
  have hnegk : ¬ 0 ≤ -c k := fun h' => (nonneg_neg_iff hC (h.root k)).1 h' hk
  have hF := form_self_pos (h.root k)
  have hq := two_mul_euler_self C hr (c k)
  constructor
  case root =>
    intro j
    rcases eq_or_ne j k with rfl | hj
    · rw [hself]; exact C.neg_mem_roots (h.root j)
    · rw [hne j hj]; exact (h.root_moved hr hkey hk hj).1
  case exchange =>
    intro i j
    by_cases hc : i = k ∨ j = k
    · rw [matrixMutation_of_eq id B k i j hc, Int.cast_neg]
      rcases eq_or_ne i k with rfl | hi
      · rw [hself]
        rcases eq_or_ne j i with rfl | hj
        · rw [hself, h.diag]; simp
        · rw [hne j hj]
          simp only [map_neg, LinearMap.neg_apply, neg_neg, euler_add_smul, add_smul_euler]
          linear_combination -(h.exchange i j)
      · obtain rfl : j = k := hc.resolve_left hi
        rw [hne i hi, hself, (h.root_moved hr hkey hk hi).2]
        simp only [map_neg, LinearMap.neg_apply, euler_add_smul, add_smul_euler]
        linear_combination -(h.exchange i j)
    · rw [not_or] at hc
      rw [matrixMutation_of_ne id B k i j hc.1 hc.2, hne i hc.1, hne j hc.2,
        (h.root_moved hr hkey hk hc.1).2, euler_moved, euler_moved]
      have hmax : (rootForm C).form (c i) (c i) * (max (-B i k) 0 : ℤ) =
          (rootForm C).form (c k) (c k) * (max (B k i) 0 : ℤ) := by
        have := h.exchange_skew i k
        push_cast
        rw [mul_max_of_nonneg _ _ (form_self_pos (h.root i)).le, mul_max_of_nonneg _ _ hF.le,
          mul_zero, mul_zero, mul_neg, this, neg_neg]
      have e1 : ((max (B i k) 0 : ℤ) : ℚ) - (max (-B i k) 0 : ℤ) = B i k := by
        exact_mod_cast max_zero_sub_max_neg_zero (B i k)
      have e2 : ((max (B k j) 0 : ℤ) : ℚ) - (max (-B k j) 0 : ℤ) = B k j := by
        exact_mod_cast max_zero_sub_max_neg_zero (B k j)
      simp only [id, Int.cast_add, Int.cast_mul]
      linear_combination h.exchange i j + (max (B k j) 0 : ℤ) * h.exchange i k +
        (max (B k i) 0 : ℤ) * h.exchange k j + B k j * hmax +
        (rootForm C).form (c i) (c i) * B k j * e1 - (rootForm C).form (c i) (c i) * B i k * e2
  case same =>
    intro i j hij hs
    rcases eq_or_ne i k with rfl | hi
    · rw [hself, hne j hij.symm] at hs ⊢
      have hnj : ¬ 0 ≤ c j := fun hp =>
        hnegk (hs.2 (add_nonneg hp (smul_nonneg (le_max_right _ _) hk)))
      have hw : (0 : ℚ) ≤ (max (B i j) 0 : ℤ) := by exact_mod_cast le_max_right _ _
      rw [neg_euler, euler_add_smul, h.opposite i j hk hnj]
      nlinarith
    · rcases eq_or_ne j k with rfl | hj
      · rw [hself, hne i hi, map_neg, add_smul_euler]
        rcases h.move_cases hr hkey hk hi with ⟨hw, h1, -⟩ | ⟨-, -, h2⟩
        · rw [hw]; simpa using h1
        · exact (mul_left_cancel₀ (two_ne_zero (α := ℚ))
            (by linear_combination -h2 - (max (B j i) 0 : ℤ) * hq) : _ = (0 : ℚ)).le
      rw [hne i hi, hne j hj] at hs ⊢
      rcases h.move_cases hr hkey hk hi with ⟨hw, h1, -⟩ | ⟨hw, h1, h2⟩ <;>
        rcases h.move_cases hr hkey hk hj with ⟨hv, h3, -⟩ | ⟨hv, h3, h4⟩
      · rw [hw, hv, zero_smul, add_zero, add_zero] at hs ⊢
        exact h.same i j hij hs
      · rw [hw, zero_smul, add_zero] at hs ⊢
        exact (h.same_moved_fixed hC hr hkey hk hj hi hij.symm hv hw hs.symm).2
      · rw [hv, zero_smul, add_zero] at hs ⊢
        exact (h.same_moved_fixed hC hr hkey hk hi hj hij hw hv hs).1
      · have := h.same_moved_moved hC hr hkey hk hi hj hij hw hv
        have h0 : (max (B k j) 0 : ℤ) * euler C r (c i) (c k) + (max (B k i) 0 : ℤ) *
            (0 + (max (B k j) 0 : ℤ) * euler C r (c k) (c k)) = 0 :=
          mul_left_cancel₀ (two_ne_zero (α := ℚ)) (by
            linear_combination (max (B k j) 0 : ℤ) * h2 +
              (max (B k i) 0 : ℤ) * (max (B k j) 0 : ℤ) * hq)
        rw [euler_moved, h3]
        linarith
  case opposite =>
    intro i j hp hn
    rcases eq_or_ne i k with rfl | hi
    · rw [hself] at hp
      exact absurd hp hnegk
    · rcases eq_or_ne j k with rfl | hj
      · rw [hne i hi] at hp
        rw [hself, hne i hi, map_neg, add_smul_euler]
        rcases h.move_cases hr hkey hk hi with ⟨hw, -, h1⟩ | ⟨-, -, h2⟩
        · rw [hw, zero_smul, add_zero] at hp
          rw [hw, h1 hp]
          simp
        · exact mul_left_cancel₀ (two_ne_zero (α := ℚ))
            (by linear_combination -h2 - (max (B j i) 0 : ℤ) * hq)
      · rw [hne i hi] at hp ⊢
        rw [hne j hj] at hn ⊢
        exact h.opposite_moved hC hr hkey hk hi hj hp hn
  case indep =>
    refine Fintype.linearIndependent_iff.2 fun z hz => ?_
    have key : ∑ j, z j • columnMutation B k c j =
        ∑ j, (if j = k then -z k + ∑ p ∈ univ.erase k, z p * max (B k p) 0 else z j) • c j := by
      rw [← add_sum_erase _ _ (mem_univ k), ← add_sum_erase _ _ (mem_univ k), if_pos rfl, hself,
        add_smul, sum_smul, neg_smul, smul_neg, add_assoc, ← sum_add_distrib]
      congr 1
      refine sum_congr rfl fun j hj => ?_
      rw [if_neg (ne_of_mem_erase hj), hne j (ne_of_mem_erase hj), smul_add, smul_smul]
      abel
    have h0 := Fintype.linearIndependent_iff.1 h.indep _ (key.symm.trans hz)
    have hoff : ∀ j, j ≠ k → z j = 0 := fun j hj => by simpa [hj] using h0 j
    intro j
    rcases eq_or_ne j k with rfl | hj
    · have h1 := h0 j
      rw [if_pos rfl, sum_eq_zero fun p hp => by rw [hoff p (ne_of_mem_erase hp), zero_mul]] at h1
      omega
    · exact hoff j hj

end Mutation

variable (hC : C.IsFiniteType)
include hC

/-- The opposite columns form a frame of the opposite matrix for the reversed ordering. -/
theorem reverse (h : Frame r C B c) {r' : ι → ℕ} (hr' : ∀ i j, r' i < r' j ↔ r j < r i) :
    Frame r' C (-B) (fun j => -c j) := by
  have hsign : ∀ j, 0 ≤ -c j ↔ ¬ 0 ≤ c j := fun j => nonneg_neg_iff hC (h.root j)
  refine ⟨fun j => C.neg_mem_roots (h.root j), fun i j => ?_, fun i j hij hs => ?_,
    fun i j hp hn => ?_, ?_⟩
  · simp only [euler_reverse C hr', map_neg, LinearMap.neg_apply, neg_neg, Matrix.neg_apply,
      Int.cast_neg]
    linear_combination -(h.exchange i j)
  · rw [hsign, hsign, not_iff_not] at hs
    rw [euler_reverse C hr', map_neg, neg_euler, neg_neg]
    exact h.same j i hij.symm hs.symm
  · rw [hsign] at hp hn
    rw [euler_reverse C hr', map_neg, neg_euler, neg_neg]
    exact h.opposite j i (not_not.1 hn) hp
  · exact h.indep.neg

/-- The mutation of a frame at any column is a frame. -/
theorem mutation (h : Frame r C B c) (hr : r.Injective) (k : ι) :
    Frame r C (matrixMutation id B k) (columnMutation B k c) := by
  by_cases hk : 0 ≤ c k
  · obtain ⟨key, hkey⟩ := exists_isRootKey hr hC
    exact h.mutation_of_nonneg hC hr hkey hk
  have hle : ∀ i, r i ≤ univ.sup r := fun i => le_sup (mem_univ i)
  have hrev : ∀ i j, univ.sup r - r i < univ.sup r - r j ↔ r j < r i := fun i j => by
    have := hle i; have := hle j; omega
  have hr' : Function.Injective fun i => univ.sup r - r i := fun i j e => hr (by
    have := hle i; have := hle j; simp only at e; omega)
  obtain ⟨key, hkey⟩ := exists_isRootKey hr' hC
  have hk' : 0 ≤ -c k := (nonneg_neg_iff hC (h.root k)).2 hk
  have h2 := ((h.reverse hC hrev).mutation_of_nonneg hC hr' hkey hk').reverse hC
    (r' := r) fun i j => (hrev j i).symm
  have hc : (fun j => -columnMutation (-B) k (fun p => -c p) j) = columnMutation B k c := by
    funext j
    rcases eq_or_ne j k with rfl | hj
    · rw [columnMutation_self, columnMutation_self, neg_neg]
    · rw [columnMutation_of_nonneg (-B) (fun p => -c p) hk' hj,
        columnMutation_of_not_nonneg B c hk hj]
      simp [add_comm]
  rwa [matrixMutation_neg, neg_neg, hc] at h2

end Frame

/-- The simple roots form a frame of a matrix whose negative entries go down in the ordering. -/
theorem frame_single (hr : r.Injective)
    (hskew : ∀ i j, C.d i * B i j = -(C.d j * B j i))
    (hA : ∀ i j, i ≠ j → C.cartan i j = -|B i j|) (horder : ∀ i j, B i j < 0 → r j < r i) :
    Frame r C B fun i => Pi.single i 1 := by
  refine ⟨fun i => C.single_mem_roots i, fun i j => ?_, fun i j hij _ => ?_,
    fun i j _ hn => absurd (Pi.single_nonneg.2 zero_le_one) hn, ?_⟩
  · have hdi : (0 : ℤ) < C.d i := by exact_mod_cast C.d_pos i
    have hdj : (0 : ℤ) < C.d j := by exact_mod_cast C.d_pos j
    have hsk := hskew i j
    have hs := C.symm i j
    rw [form_self, C.rootNorm_single, euler_single_single, euler_single_single]
    rcases eq_or_ne i j with rfl | hij
    · have : B i i = 0 := by nlinarith
      simp [this]
    · rw [if_neg hij, if_neg hij.symm]
      rcases (hr.ne hij).lt_or_gt with hlt | hlt
      · have h1 : 0 ≤ B i j := not_lt.1 fun h => (horder i j h).not_gt hlt
        rw [if_neg hlt.not_gt, if_pos hlt]
        rw [hA i j hij, abs_of_nonneg h1] at hs
        have : (C.d i * B i j : ℚ) = -(C.d j * C.cartan j i) := by exact_mod_cast (by linarith)
        push_cast
        linear_combination 2 * this
      · have h1 : B i j ≤ 0 := by
          by_contra hc
          have : B j i < 0 := by nlinarith
          exact (horder j i this).not_gt hlt
        rw [if_pos hlt, if_neg hlt.not_gt, hA i j hij, abs_of_nonpos h1]
        push_cast
        ring
  · rw [euler_single_single, if_neg hij]
    split_ifs
    · exact mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _)
        (by exact_mod_cast C.cartan_nonpos i j hij)
    · exact le_rfl
  · exact Pi.linearIndependent_single_one ι ℤ

end SharedLemmas.ClusterType
