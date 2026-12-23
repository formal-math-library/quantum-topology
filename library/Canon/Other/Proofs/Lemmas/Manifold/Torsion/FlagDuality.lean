import Canon.Other.Proofs.Lemmas.Manifold.Torsion.BlockTransfer
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualBlockSigns
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.DualComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FaceComplex
import Canon.Other.Proofs.Lemmas.Manifold.Torsion.FlagBlocks
import Mathlib.Algebra.CharZero.Defs

/-!
# Duality of torsions through the flags of the faces

Let `C` be the complex of a finite set of faces with the incidence numbers `d`, twisted by units,
and let `D` be a complex on flags of these faces, in which the face losing the first one carries
the moved unit. If the flags starting at a face have the integral homology of its dual block, then
`D` is the block transfer of the transposed complex of `C`, the dual blocks being the transfer
map. So
in every extension of scalars to a field with a compatible `σ` the torsion of `D` is the moved
torsion of `C`, up to one sign.

## Main definitions

* `Canon.BasedChainComplex.IsFlagDual`: the hypotheses on the flags and the weights.

## Main results

* `Canon.BasedChainComplex.IsFlagDual.isBlockTransfer`: the transfer from the transposed complex.
* `Canon.BasedChainComplex.IsFlagDual.exists_sign_torsion_eq`: the duality of the torsions.
* `Canon.BasedChainComplex.IsFlagDual.of_isExactAbove`: the hypotheses from the exactness of the
  incidences above each face.
-/

noncomputable section

open Matrix Finset Finsupp

namespace Canon

namespace BasedChainComplex

universe w

variable {A : Type*} [CommRing A] {ι : Type*} [Fintype ι] {deg : ι → ℕ} {d : ι → ι → ℤ}
  {o : ι → ℤ} {u : ι → ι → Aˣ} {D : BasedChainComplex A} {τ : A →+* A} {m : ℕ}
  {flag : ∀ k, Fin (D.rank k) → Fin (k + 1) → ι}
  {p : ι → Prop} [Fintype (Subtype p)]
  {hd : IsSquareZero (fun s : Subtype p => deg s) fun r s => (twist d u r s : A)}

/-- The differential of the flags that keeps the first face. -/
def localBoundary (flag : ∀ k, Fin (D.rank k) → Fin (k + 1) → ι) (k : ℕ) :
    Matrix (Fin (D.rank k)) (Fin (D.rank (k + 1))) ℤ :=
  Matrix.of fun l x =>
    flagBoundary (fun _ _ => (0 : ℤ)) k (Finsupp.single (flag (k + 1) x) 1) (flag k l)

/-- The face dual to a basis vector of the transposed complex. -/
def dualFace {κ : Type*} [Fintype κ] {deg : κ → ℕ} {a : κ → κ → A} (ha : IsSquareZero deg a)
    (τ : A →+* A) {m : ℕ} (i : ℕ) (x : Fin (((ofFaces deg a ha).dual τ m).rank i)) : κ :=
  if h : i ≤ m then
    (faceEquiv deg (m - i) ((ofFaces deg a ha).dualIndexEquiv τ (m - i) i (by omega) x)).1
  else (Fin.cast (((ofFaces deg a ha).dual τ m).rank_eq_zero i (not_le.1 h)) x).elim0

/-- The dual blocks as a map from the transposed complex to the flags. -/
def dualBlockMatrix {a : Subtype p → Subtype p → A}
    (ha : IsSquareZero (fun s : Subtype p => deg s) a) (τ : A →+* A) (m : ℕ)
    (flag : ∀ k, Fin (D.rank k) → Fin (k + 1) → ι) (d : ι → ι → ℤ) (o : ι → ℤ) (i : ℕ) :
    Matrix (Fin (D.rank i)) (Fin (((ofFaces (fun s : Subtype p => deg s) a ha).dual τ m).rank i))
      ℤ :=
  Matrix.of fun l x => dualBlock d o i (dualFace ha τ i x).1 (flag i l)

/-- `D` is a complex on the flags of the faces starting in `p`, the face of a flag that loses the
first one having the unit `u` moved by `τ`, and the flags starting at each face in `p` have the
integral homology of its dual block. -/
structure IsFlagDual (deg : ι → ℕ) (p : ι → Prop) (m : ℕ) (τ : A →+* A)
    (flag : ∀ k, Fin (D.rank k) → Fin (k + 1) → ι) (d : ι → ι → ℤ) (o : ι → ℤ)
    (u : ι → ι → Aˣ) : Prop where
  /-- The degrees of the faces are at most `m`. -/
  deg_le : ∀ s, deg s ≤ m
  /-- The differential of `D` is the boundary of the flags. -/
  differential_flag : ∀ k l x, D.differential k l x =
    flagBoundary (fun r s => τ (u r s)) k (Finsupp.single (flag (k + 1) x) 1) (flag k l)
  /-- Different basis vectors are different flags. -/
  injective : ∀ k, Function.Injective (flag k)
  /-- The degrees of the faces of a flag increase. -/
  deg_lt : ∀ k l (j : Fin k), deg (flag k l j.castSucc) < deg (flag k l j.succ)
  /-- The flags start in `p`. -/
  first_mem : ∀ k l, p (flag k l 0)
  /-- Every path of incidences starting in `p` is a flag. -/
  mem_range : ∀ k (f : Fin (k + 1) → ι), p (f 0) →
    (∀ j : Fin k, d (f j.castSucc) (f j.succ) ≠ 0) → f ∈ Set.range (flag k)
  /-- Incidence numbers join faces of consecutive degrees only. -/
  incidence_eq_zero : ∀ r s, deg s ≠ deg r + 1 → d r s = 0
  /-- The incidence numbers square to zero. -/
  incidence_mul : ∀ r s, ∑ t, d r t * d t s = 0
  /-- The coefficients `o` form a top cycle. -/
  incidence_cycle : ∀ r, ∑ t, d r t * o t = 0
  /-- No dual block is zero. -/
  exists_ne_zero : ∀ k s, p s → deg s + k = m → ∃ l, dualBlock d o k s (flag k l) ≠ 0
  /-- In degree zero a face is spanned by its dual block and boundaries. -/
  span_zero : ∀ s, p s → ∀ (y : Fin (D.rank 0) → ℤ),
    InBlock (fun k l => flag k l 0) s y → ∃ (c : ℤ) (w : Fin (D.rank 1) → ℤ),
      (c ≠ 0 → deg s = m) ∧ InBlock (fun k l => flag k l 0) s w ∧
        ∀ l, y l = c * dualBlock d o 0 s (flag 0 l) + (localBoundary flag 0 *ᵥ w) l
  /-- The cycles of the flags at a face are spanned by its dual block and boundaries. -/
  span_succ : ∀ k s, p s → ∀ (y : Fin (D.rank (k + 1)) → ℤ),
    InBlock (fun k l => flag k l 0) s y → localBoundary flag k *ᵥ y = 0 →
      ∃ (c : ℤ) (w : Fin (D.rank (k + 2)) → ℤ),
        (c ≠ 0 → deg s + (k + 1) = m) ∧ InBlock (fun k l => flag k l 0) s w ∧
          ∀ l, y l = c * dualBlock d o (k + 1) s (flag (k + 1) l) +
            (localBoundary flag (k + 1) *ᵥ w) l

omit [Fintype ι] in
theorem dualFace_apply {i j : ℕ} (h : j + i = m)
    (x : Fin (((ofFaces _ _ hd).dual τ m).rank i)) :
    dualFace hd τ i x = (faceEquiv (fun s : Subtype p => deg s.1) j
      ((ofFaces _ _ hd).dualIndexEquiv τ j i h x)).1 := by
  obtain rfl : j = m - i := by omega
  exact dif_pos (by omega)

omit [Fintype ι] in
theorem le_of_rank_dual {i : ℕ} (x : Fin (((ofFaces _ _ hd).dual τ m).rank i)) : i ≤ m := by
  by_contra h
  exact (Fin.cast (((ofFaces _ _ hd).dual τ m).rank_eq_zero i (not_le.1 h)) x).elim0

omit [Fintype ι] in
theorem deg_dualFace {i : ℕ} (x : Fin (((ofFaces _ _ hd).dual τ m).rank i)) :
    deg (dualFace hd τ i x).1 + i = m := by
  have h := le_of_rank_dual x
  rw [dualFace_apply (Nat.sub_add_cancel h)]
  exact (congrArg (· + i) (faceEquiv (fun s : Subtype p => deg s.1) (m - i) _).2).trans
    (Nat.sub_add_cancel h)

omit [Fintype ι] in
theorem dualFace_injective (i : ℕ) :
    Function.Injective (dualFace hd τ (m := m) i) := fun a b h => by
  rw [dualFace_apply (Nat.sub_add_cancel (le_of_rank_dual a)),
    dualFace_apply (Nat.sub_add_cancel (le_of_rank_dual a))] at h
  exact ((ofFaces _ _ hd).dualIndexEquiv τ (m - i) i _).injective
    ((faceEquiv (fun s : Subtype p => deg s.1) _).injective (Subtype.ext h))

omit [Fintype ι] in
theorem exists_dualFace_eq {i : ℕ} {s : Subtype p} (h : deg s.1 + i = m) :
    ∃ x, dualFace hd τ (m := m) i x = s := by
  refine ⟨((ofFaces _ _ hd).dualIndexEquiv τ (deg s.1) i h).symm
    ((faceEquiv (fun s : Subtype p => deg s.1) (deg s.1)).symm ⟨s, rfl⟩), ?_⟩
  rw [dualFace_apply h]
  exact congrArg Subtype.val ((congrArg (faceEquiv (fun s : Subtype p => deg s.1) (deg s.1))
    (Equiv.apply_symm_apply _ _)).trans (Equiv.apply_symm_apply _ _))

/-- Extension of the coefficients of a dual block. -/
theorem dualBlock_intCast (k : ℕ) (s : ι) (f : Fin (k + 1) → ι) :
    dualBlock (fun x y => (d x y : A)) (fun x => (o x : A)) k s f =
      (dualBlock d o k s f : A) := by
  classical
  simp only [dualBlock_apply]
  split_ifs <;> simp

omit [Fintype ι] in
/-- The boundary of a flag is the face without its first face and the local boundary. -/
theorem flagBoundary_single_apply (v : ι → ι → A) {k : ℕ}
    (f : Fin (k + 2) → ι) (g : Fin (k + 1) → ι) [Decidable (Fin.tail f = g)] :
    flagBoundary v k (Finsupp.single f 1) g = (if Fin.tail f = g then v (f 0) (f 1) else 0) +
      (flagBoundary (fun _ _ => (0 : ℤ)) k (Finsupp.single f 1) g : A) := by
  simp only [flagBoundary_single, one_mul, Finsupp.add_apply, Finsupp.single_zero,
    zero_add, Finsupp.finsetSum_apply, Int.cast_sum]
  congr 1
  · simp [Finsupp.single_apply]
  · refine Finset.sum_congr rfl fun j _ => ?_
    classical
    simp only [Finsupp.single_apply]
    split_ifs <;> simp

omit [Fintype ι] in
/-- A chain of flags is the combination of its flags. -/
theorem flagBoundary_apply_of_range (hinj : ∀ k, Function.Injective (flag k)) {R : Type*}
    [CommRing R] (u : ι → ι → R) {k : ℕ} {y : (Fin (k + 2) → ι) →₀ R}
    (hy : ∀ f, y f ≠ 0 → f ∈ Set.range (flag (k + 1))) (g : Fin (k + 1) → ι) :
    flagBoundary u k y g =
      ∑ x, y (flag (k + 1) x) * flagBoundary u k (Finsupp.single (flag (k + 1) x) 1) g := by
  classical
  have hy' : y = ∑ x, y (flag (k + 1) x) • Finsupp.single (flag (k + 1) x) 1 := by
    refine Finsupp.ext fun f => ?_
    rw [Finsupp.finsetSum_apply]
    simp only [Finsupp.smul_apply, Finsupp.single_apply, smul_eq_mul, mul_ite, mul_one, mul_zero]
    by_cases hf : f ∈ Set.range (flag (k + 1))
    · obtain ⟨x, rfl⟩ := hf
      simp [(hinj (k + 1)).eq_iff]
    · rw [Finset.sum_eq_zero fun x _ => if_neg fun e => hf ⟨x, e⟩]
      exact not_not.1 fun h => hf (hy f h)
  conv_lhs => rw [hy', map_sum, Finsupp.finsetSum_apply]
  simp only [map_smul, Finsupp.smul_apply, smul_eq_mul]

namespace IsFlagDual

variable (hF : IsFlagDual deg p m τ flag d o u)
include hF

omit [Fintype (Subtype p)] in
theorem deg_add_le {k : ℕ} (l : Fin (D.rank k)) (j : Fin (k + 1)) :
    deg (flag k l 0) + j ≤ deg (flag k l j) := by
  induction j using Fin.induction with
  | zero => simp
  | succ j ih =>
    have := hF.deg_lt k l j
    simp only [Fin.val_castSucc, Fin.val_succ] at ih ⊢
    omega

omit [Fintype (Subtype p)] in
/-- A flag with `k + 1` faces starts at most in degree `m - k`. -/
theorem deg_first_add_le {k : ℕ} (l : Fin (D.rank k)) : deg (flag k l 0) + k ≤ m := by
  have h := hF.deg_add_le l (Fin.last k)
  have := hF.deg_le (flag k l (Fin.last k))
  simp only [Fin.val_last] at h
  omega

omit hF [Fintype ι] in
theorem eq_of_localBoundary_ne_zero {k : ℕ} {l : Fin (D.rank k)} {x : Fin (D.rank (k + 1))}
    (h : localBoundary flag k l x ≠ 0) : flag k l 0 = flag (k + 1) x 0 := by
  classical
  simp only [localBoundary, Matrix.of_apply, flagBoundary_single, one_mul,
    Finsupp.single_zero, zero_add, Finsupp.finsetSum_apply] at h
  obtain ⟨j, -, hj⟩ := Finset.exists_ne_zero_of_sum_ne_zero h
  rw [Finsupp.single_apply, ite_ne_right_iff] at hj
  rw [← hj.1, Function.comp_apply, Fin.succ_succAbove_zero]

omit [Fintype (Subtype p)] in
theorem differential_eq_localBoundary {k : ℕ} {l : Fin (D.rank k)} {x : Fin (D.rank (k + 1))}
    (h : deg (flag k l 0) ≤ deg (flag (k + 1) x 0)) :
    D.differential k l x = (localBoundary flag k l x : A) := by
  classical
  rw [hF.differential_flag, flagBoundary_single_apply, if_neg, zero_add]
  · rfl
  · intro e
    have := hF.deg_lt (k + 1) x 0
    rw [Fin.castSucc_zero, Fin.succ_zero_eq_one] at this
    rw [← e, Fin.tail, Fin.succ_zero_eq_one] at h
    omega

omit [Fintype (Subtype p)] in
theorem mem_range_of_dualBlock {R : Type*} [CommRing R] {k : ℕ} {s : ι} (hs : p s)
    {f : Fin (k + 1) → ι}
    (h : dualBlock (fun x y => (d x y : R)) (fun x => (o x : R)) k s f ≠ 0) :
    f ∈ Set.range (flag k) := by
  classical
  rw [dualBlock_apply] at h
  have h0 : f 0 = s := of_not_not fun e => h (if_neg e)
  refine hF.mem_range k f (h0 ▸ hs) fun j hj => h ?_
  rw [if_pos h0]
  rw [Finset.prod_eq_zero (Finset.mem_univ j) (by simp [hj]), zero_mul]

/-- The dual blocks are cycles of the local boundary. -/
theorem localBoundary_mul_dualBlockMatrix (i : ℕ) :
    localBoundary flag i * dualBlockMatrix hd τ m flag d o (i + 1) = 0 := by
  classical
  ext l a
  have h := flagBoundary_apply_of_range hF.injective (fun _ _ => (0 : ℤ))
    (y := dualBlock d o (i + 1) (dualFace hd τ (i + 1) a).1)
    (fun f hf => hF.mem_range_of_dualBlock (R := ℤ) (dualFace hd τ (i + 1) a).2
      (by simpa using hf)) (flag i l)
  rw [flagBoundary_dualBlock d o hF.incidence_mul hF.incidence_cycle] at h
  simp only [mul_zero, zero_smul, Finset.sum_const_zero, Finsupp.coe_zero, Pi.zero_apply] at h
  rw [Matrix.mul_apply, Matrix.zero_apply, h]
  exact Finset.sum_congr rfl fun x _ => mul_comm _ _

/-- The dual blocks commute with the differentials. -/
theorem differential_mul_dualBlockMatrix (i : ℕ) :
    D.differential i * (dualBlockMatrix hd τ m flag d o (i + 1)).map (Int.cast : ℤ → A) =
      (dualBlockMatrix hd τ m flag d o i).map Int.cast *
        ((ofFaces _ _ hd).dual τ m).differential i := by
  classical
  ext l a
  have hi : i + 1 ≤ m := le_of_rank_dual a
  set s := (dualFace hd τ (i + 1) a).1 with hs
  have h := flagBoundary_apply_of_range hF.injective (fun r s => τ (u r s))
    (y := dualBlock (fun x y => (d x y : A)) (fun x => (o x : A)) (i + 1) s)
    (fun f hf => hF.mem_range_of_dualBlock (dualFace hd τ (i + 1) a).2 hf) (flag i l)
  have hdA : ∀ x y, ∑ u, (d x u : A) * (d u y : A) = 0 := fun x y => by
    exact_mod_cast congrArg ((↑) : ℤ → A) (hF.incidence_mul x y)
  have hoA : ∀ x, ∑ u, (d x u : A) * (o u : A) = 0 := fun x => by
    exact_mod_cast congrArg ((↑) : ℤ → A) (hF.incidence_cycle x)
  rw [flagBoundary_dualBlock _ _ hdA hoA (fun r s => τ (u r s)) i s] at h
  simp only [Finsupp.finsetSum_apply, Finsupp.smul_apply, smul_eq_mul, dualBlock_intCast,
    ← hF.differential_flag] at h
  rw [Matrix.mul_apply, Matrix.mul_apply]
  simp only [Matrix.map_apply, dualBlockMatrix, Matrix.of_apply, ← hs]
  rw [Finset.sum_congr rfl fun x _ => mul_comm _ _, ← h,
    ← Finset.sum_subset (Finset.subset_univ
      (Finset.univ.map ⟨_, Subtype.val_injective.comp
        (dualFace_injective (hd := hd) (τ := τ) (m := m) i)⟩)),
    Finset.sum_map]
  · refine Finset.sum_congr rfl fun b _ => ?_
    rw [mul_comm _ (((ofFaces _ _ hd).dual τ m).differential i b a)]
    refine congrArg (· * _) ?_
    rw [(ofFaces _ _ hd).dual_differential τ (m - (i + 1)) i (by omega)]
    simp only [submatrix_apply, transpose_apply, map_apply, Function.Embedding.coeFn_mk,
      Function.comp_apply,
      ofFaces_differential, hs,
      dualFace_apply (Nat.sub_add_cancel hi),
      dualFace_apply (show m - (i + 1) + 1 + i = m by omega)]
    simp only [twist, map_mul, map_intCast]
  · intro t _ hu
    by_cases hpt : p t
    · have hd0 : d s t = 0 := by
        refine hF.incidence_eq_zero s t fun e => hu ?_
        obtain ⟨b, hb⟩ := exists_dualFace_eq (hd := hd) (τ := τ) (m := m) (i := i) (s := ⟨t, hpt⟩)
          (by
            have h2 := deg_dualFace a
            rw [← hs] at h2
            dsimp only
            omega)
        exact Finset.mem_map.2 ⟨b, Finset.mem_univ _, congrArg Subtype.val hb⟩
      simp [hd0]
    · have h0 : dualBlock d o i t (flag i l) = 0 := by
        rw [dualBlock_apply, if_neg]
        exact fun e : flag i l 0 = t => hpt (e ▸ hF.first_mem i l)
      simp [h0]

omit [Fintype (Subtype p)] in
/-- The local boundary squares to zero. -/
theorem localBoundary_mul [CharZero A] (k : ℕ) :
    localBoundary flag k * localBoundary flag (k + 1) = 0 := by
  ext l n
  rw [Matrix.zero_apply]
  by_cases h : flag k l 0 = flag (k + 2) n 0
  · refine Int.cast_injective (α := A) ?_
    rw [Int.cast_zero, Matrix.mul_apply, Int.cast_sum]
    refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (congr_fun₂ (D.differential_mul k) l n)
    dsimp only
    by_cases hx : flag (k + 1) x 0 = flag (k + 2) n 0
    · rw [hF.differential_eq_localBoundary (le_of_eq (by rw [h, hx])),
        hF.differential_eq_localBoundary (le_of_eq (by rw [hx])), Int.cast_mul]
    · have h2 : localBoundary flag (k + 1) x n = 0 :=
        not_not.1 fun e => hx (eq_of_localBoundary_ne_zero e)
      have h1 : localBoundary flag k l x = 0 :=
        not_not.1 fun e => hx ((eq_of_localBoundary_ne_zero e).symm.trans h)
      rw [h1, h2, mul_zero, Int.cast_zero]
      rcases le_total (deg (flag k l 0)) (deg (flag (k + 1) x 0)) with h' | h'
      · rw [hF.differential_eq_localBoundary h', h1, Int.cast_zero, zero_mul]
      · rw [hF.differential_eq_localBoundary (k := k + 1) (h ▸ h'), h2, Int.cast_zero, mul_zero]
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun x _ => not_not.1 fun hne => h ?_
    exact (eq_of_localBoundary_ne_zero (left_ne_zero_of_mul hne)).trans
      (eq_of_localBoundary_ne_zero (right_ne_zero_of_mul hne))

/-- The dual blocks transfer the transposed complex to the complex of flags. -/
theorem isBlockTransfer [CharZero A] :
    IsBlockTransfer (C := (ofFaces _ _ hd).dual τ m) (D := D) (localBoundary flag)
      (dualBlockMatrix hd τ m flag d o)
      (fun k l => flag k l 0) (fun i a => (dualFace hd τ i a).1) (fun s => m - deg s) := by
  classical
  have hown : ∀ k (s : ι) (c : Fin (((ofFaces _ _ hd).dual τ m).rank k) → ℤ),
      (∀ a, c a ≠ 0 → (dualFace hd τ k a).1 = s) → ∀ a, (dualFace hd τ k a).1 = s → ∀ l,
        (dualBlockMatrix hd τ m flag d o k *ᵥ c) l = c a * dualBlock d o k s (flag k l) := by
    intro k s c hc a ha l
    rw [mulVec, dotProduct, Finset.sum_eq_single a _ (fun h => absurd (Finset.mem_univ a) h)]
    · rw [dualBlockMatrix, Matrix.of_apply, ha, mul_comm]
    · intro b _ hb
      rw [not_not.1 fun e =>
        hb (dualFace_injective (hd := hd) (τ := τ) (m := m) k
          (Subtype.ext ((hc b e).trans ha.symm))),
        mul_zero]
  have hspan : ∀ k (s : ι) (y : Fin (D.rank k) → ℤ) (c : ℤ) (w : Fin (D.rank (k + 1)) → ℤ),
      (c ≠ 0 → p s ∧ deg s + k = m) → InBlock (fun k l => flag k l 0) s w →
      (∀ l, y l = c * dualBlock d o k s (flag k l) + (localBoundary flag k *ᵥ w) l) →
      ∃ (c' : Fin (((ofFaces _ _ hd).dual τ m).rank k) → ℤ) (w' : Fin (D.rank (k + 1)) → ℤ),
        (∀ a, c' a ≠ 0 → (dualFace hd τ k a).1 = s) ∧ InBlock (fun k l => flag k l 0) s w' ∧
          y = dualBlockMatrix hd τ m flag d o k *ᵥ c' + localBoundary flag k *ᵥ w' := by
    intro k s y c w hc hw hy
    by_cases hc0 : c = 0
    · refine ⟨0, w, fun a ha => absurd rfl ha, hw, funext fun l => ?_⟩
      simp [hy l, hc0]
    · obtain ⟨a, ha'⟩ := exists_dualFace_eq (hd := hd) (τ := τ) (m := m)
        (s := ⟨s, (hc hc0).1⟩) (hc hc0).2
      have ha := congrArg Subtype.val ha'
      refine ⟨Pi.single a c, w, fun b hb => ?_, hw, funext fun l => ?_⟩
      · rw [not_not.1 fun e => hb (Pi.single_eq_of_ne e _), ha]
      · rw [Pi.add_apply, hy l, hown k s _ (fun b hb => by
          rw [not_not.1 fun e => hb (Pi.single_eq_of_ne e _), ha]) a ha l, Pi.single_eq_same]
  have hempty : ∀ k (s : ι) (y : Fin (D.rank k) → ℤ), ¬p s →
      InBlock (fun k l => flag k l 0) s y →
      ∃ (c' : Fin (((ofFaces _ _ hd).dual τ m).rank k) → ℤ)
        (w' : Fin (D.rank (k + 1)) → ℤ),
        (∀ a, c' a ≠ 0 → (dualFace hd τ k a).1 = s) ∧ InBlock (fun k l => flag k l 0) s w' ∧
          y = dualBlockMatrix hd τ m flag d o k *ᵥ c' + localBoundary flag k *ᵥ w' := by
    intro k s y hs hy
    refine ⟨0, 0, fun a ha => absurd rfl ha, fun l hl => absurd rfl hl, funext fun l => ?_⟩
    rw [of_not_not fun h => hs (hy l h ▸ hF.first_mem k l)]
    simp
  refine
    { differential_eq := fun k l x h => hF.differential_eq_localBoundary ?_
      eq_of_local := fun k l x h => eq_of_localBoundary_ne_zero h
      local_mul := hF.localBoundary_mul
      inBlock_col := fun i a l hl => ?_
      local_col := fun i a => funext fun l =>
        congr_fun₂ (hF.localBoundary_mul_dualBlockMatrix i) l a
      comm := hF.differential_mul_dualBlockMatrix
      independent := fun k s c w hc hw e => ?_
      span_zero := fun s y hy => ?_
      span_succ := fun k s y hy hy0 => ?_ }
  · have := hF.deg_le (flag (k + 1) x 0)
    have := hF.deg_le (flag k l 0)
    omega
  · simp only [Matrix.col_apply, dualBlockMatrix, Matrix.of_apply, dualBlock_apply] at hl
    exact of_not_not fun e => hl (if_neg e)
  · refine funext fun a => of_not_not fun ha => ?_
    have has := hc a ha
    have hw0 : w = 0 := funext fun x => of_not_not fun hx => by
      have h1 := deg_dualFace a
      have h2 := hF.deg_first_add_le x
      rw [has, ← hw x hx] at h1
      dsimp only at h1
      omega
    rw [hw0, mulVec_zero] at e
    obtain ⟨l, hl⟩ := hF.exists_ne_zero k s (has ▸ (dualFace hd τ k a).2) (by
      have h1 := deg_dualFace a
      rw [has] at h1
      exact h1)
    exact mul_ne_zero ha hl (((hown k s c hc a has l).symm).trans (congrFun e l))
  · by_cases hs : p s
    · obtain ⟨c, w, hc, hw, hy'⟩ := hF.span_zero s hs y hy
      exact hspan 0 s y c w (fun h => ⟨hs, hc h⟩) hw hy'
    · exact hempty 0 s y hs hy
  · by_cases hs : p s
    · obtain ⟨c, w, hc, hw, hy'⟩ := hF.span_succ k s hs y hy hy0
      exact hspan (k + 1) s y c w (fun h => ⟨hs, hc h⟩) hw hy'
    · exact hempty (k + 1) s y hs hy

/-- **Duality through flags.** In every extension of scalars to a field with a compatible `σ` the
flags are acyclic when `C` is, and then their torsion is the moved torsion of `C`, up to one
sign. -/
theorem exists_sign_torsion_eq [CharZero A]
    (hd : IsSquareZero (fun s : Subtype p => deg s) fun r s => (twist d u r s : A))
    (hodd : Odd m) :
    ∃ ε : ℤˣ, ∀ (F : Type w) [Field F] (ψ : A →+* F) (σ : F →+* F), σ.comp ψ = ψ.comp τ →
      (((ofFaces _ _ hd).baseChange ψ).IsAcyclic → (D.baseChange ψ).IsAcyclic) ∧
      (σ.comp σ = RingHom.id F → (D.baseChange ψ).IsAcyclic →
        ((ofFaces _ _ hd).baseChange ψ).IsAcyclic) ∧
      ∀ (hC : ((ofFaces _ _ hd).baseChange ψ).IsAcyclic) (hD : (D.baseChange ψ).IsAcyclic),
        hD.torsion = ((ε : ℤ) : F) * σ hC.torsion := by
  have hm : (ofFaces _ _ hd).length ≤ m := Finset.sup_le fun s _ => hF.deg_le s.1
  obtain ⟨ε, hε⟩ := (hF.isBlockTransfer (hd := hd)).exists_sign_torsion_eq
  refine ⟨ε * dualitySign (ofFaces _ _ hd).rank
    (fun i j (h : i + j = m) => (ofFaces _ _ hd).dualIndexEquiv τ i j h), fun F _ ψ σ hσ => ?_⟩
  obtain ⟨hiff, htor⟩ := hε F ψ
  refine ⟨fun hC => hiff.2 (isAcyclic_baseChange_dual hσ hm hC),
    fun hσσ hD => isAcyclic_of_baseChange_dual hσ hσσ hm (hiff.1 hD), fun hC hD => ?_⟩
  rw [htor hD (isAcyclic_baseChange_dual hσ hm hC),
    torsion_baseChange_dual hσ hm hodd hC (isAcyclic_baseChange_dual hσ hm hC), Units.val_mul,
    Int.cast_mul, mul_assoc]

omit hF [Fintype (Subtype p)] in
/-- A complex on all the flags starting in `p` is a flag dual when the incidences are exact above
each face. -/
theorem of_isExactAbove {lt : ι → ι → Prop} (hE : IsExactAbove lt deg m d o)
    (hdiff : ∀ k l x, D.differential k l x =
      flagBoundary (fun r s => τ (u r s)) k (Finsupp.single (flag (k + 1) x) 1) (flag k l))
    (hinj : ∀ k, Function.Injective (flag k)) (hfirst : ∀ k l, p (flag k l 0))
    (hflag : ∀ k l, IsFlagFor lt (flag k l))
    (hmem : ∀ k (f : Fin (k + 1) → ι), p (f 0) → IsFlagFor lt f → f ∈ Set.range (flag k)) :
    IsFlagDual deg p m τ flag d o u := by
  classical
  let Y : ∀ k, (Fin (D.rank k) → ℤ) → (Fin (k + 1) → ι) →₀ ℤ := fun k y =>
    ∑ l, Finsupp.single (flag k l) (y l)
  have hY : ∀ k y l, Y k y (flag k l) = y l := fun k y l => by
    simp [Y, Finsupp.finsetSum_apply, Finsupp.single_apply, (hinj k).eq_iff]
  have hYsupp : ∀ k y f, Y k y f ≠ 0 → ∃ l, flag k l = f ∧ y l ≠ 0 := fun k y f hf => by
    rw [Finsupp.finsetSum_apply] at hf
    obtain ⟨l, -, hl⟩ := Finset.exists_ne_zero_of_sum_ne_zero hf
    rw [Finsupp.single_apply, ite_ne_right_iff] at hl
    exact ⟨l, hl⟩
  have hblock : ∀ k s y, InBlock (fun k l => flag k l 0) s y →
      ∀ f, Y k y f ≠ 0 → f 0 = s ∧ IsFlagFor lt f := fun k s y hy f hf => by
    obtain ⟨l, rfl, hl⟩ := hYsupp k y f hf
    exact ⟨hy l hl, hflag k l⟩
  -- a solution among the chains of flags gives one in the coordinates of `D`
  have back : ∀ k s (y : Fin (D.rank k) → ℤ), p s → InBlock (fun k l => flag k l 0) s y →
      ∀ a (W : (Fin (k + 2) → ι) →₀ ℤ), (∀ f, W f ≠ 0 → f 0 = s ∧ IsFlagFor lt f) →
      Y k y = a • dualBlock d o k s + flagBoundary (fun _ _ => (0 : ℤ)) k W →
      InBlock (fun k l => flag k l 0) s (fun x => W (flag (k + 1) x)) ∧
      ∀ l, y l = a * dualBlock d o k s (flag k l) +
        (localBoundary flag k *ᵥ fun x => W (flag (k + 1) x)) l := by
    intro k s y hs _ a W hW e
    refine ⟨fun x hx => (hW _ hx).1, fun l => ?_⟩
    rw [← hY k y l, e, Finsupp.add_apply, Finsupp.smul_apply, smul_eq_mul,
      flagBoundary_apply_of_range hinj _ (fun f hf => hmem _ f ((hW f hf).1 ▸ hs) (hW f hf).2)]
    exact congrArg _ (Finset.sum_congr rfl fun x _ => mul_comm _ _)
  refine
    { deg_le := hE.deg_le
      differential_flag := hdiff
      injective := hinj
      deg_lt := fun k l j => hE.deg_lt (hflag k l j)
      first_mem := hfirst
      mem_range := fun k f hp hf => hmem k f hp fun j => hE.lt_of_incidence (hf j)
      incidence_eq_zero := fun r s h => of_not_not fun e => h (hE.deg_of_incidence e)
      incidence_mul := hE.incidence_mul
      incidence_cycle := hE.incidence_cycle
      exists_ne_zero := fun k s hs h => ?_
      span_zero := fun s hs y hy => ?_
      span_succ := fun k s hs y hy hy0 => ?_ }
  · obtain ⟨f, hf⟩ := hE.exists_dualBlock_ne_zero h
    have hf' := hE.isFlagFor_of_dualBlock hf
    obtain ⟨l, rfl⟩ := hmem k f (hf'.1 ▸ hs) hf'.2.1
    exact ⟨l, hf⟩
  · obtain ⟨a, W, ha, hW, e⟩ :=
      hE.eq_smul_dualBlock_add 0 s (Y 0 y) (hblock 0 s y hy) fun n h => by omega
    exact ⟨a, _, fun h => (ha h : _), back 0 s y hs hy a W hW e⟩
  · have hcyc : flagBoundary (fun _ _ => (0 : ℤ)) k (Y (k + 1) y) = 0 := by
      refine Finsupp.ext fun g => ?_
      by_cases hg : g ∈ Set.range (flag k)
      · obtain ⟨l, rfl⟩ := hg
        rw [flagBoundary_apply_of_range hinj _
          (fun f hf => (hYsupp _ y f hf).imp fun _ h => h.1)]
        refine Eq.trans (Finset.sum_congr rfl fun x _ => ?_) (congrFun hy0 l)
        rw [hY, mul_comm]
        rfl
      · refine of_not_not fun e => hg ?_
        obtain ⟨f, hf, j, rfl⟩ := exists_of_flagBoundary_zero_ne_zero e
        have h := hblock _ s y hy f hf
        exact hmem k _ (by simpa [Fin.succ_succAbove_zero, h.1] using hs)
          (hE.isFlagFor_comp_succAbove h.2 _)
    obtain ⟨a, W, ha, hW, e⟩ := hE.eq_smul_dualBlock_add (k + 1) s (Y (k + 1) y)
      (hblock _ s y hy) fun n h => by
        obtain rfl : n = k := by omega
        exact (congrArg _ mapDomain_id).trans hcyc
    exact ⟨a, _, ha, back (k + 1) s y hs hy a W hW e⟩

end IsFlagDual

end BasedChainComplex

end Canon
