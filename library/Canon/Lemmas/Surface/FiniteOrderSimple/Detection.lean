/-
Copyright 2026 Anthropic PBC
SPDX-License-Identifier: Apache-2.0
-/
import Canon.Lemmas.Surface.FiniteOrderSimple.Forms
import Canon.Lemmas.Surface.FiniteOrderSimple.Separating
import Mathlib.Algebra.CharP.Basic
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.CharP
import Mathlib.LinearAlgebra.Matrix.GeneralLinearGroup.Defs

/-!
# A finite linear group in which simple curves fix only zero

For a closed surface of genus `g ≥ 2` there is a complex representation of the surface group
with finite image in which every element that is nonzero in homology modulo every prime, and
every conjugate of the image under an automorphism of a standard separating curve, fixes only
zero. The group is the product of the separating detector and of a group of unipotent matrices
modulo a large prime `p`, in which the `p`-th power of an element is central, its corner entry a
product of linear forms of its class; a combination of these products is a form without zeros.

## Main results

* `Surface.FiniteOrderSimple.exists_fixedPointFree_rep`: the representation.
-/

noncomputable section

namespace Surface.FiniteOrderSimple

open Matrix

/-! ### Twisted functions on a finite group -/

variable {G : Type*} [Group G]

/-- The functions on `G` that transform by the character `χ` under the subgroup `Z`. -/
def twisted (Z : Subgroup G) (χ : Z →* ℂˣ) : Submodule ℂ (G → ℂ) where
  carrier := {f | ∀ (z : Z) (h : G), f ((z : G) * h) = (χ z : ℂ) * f h}
  add_mem' {f f'} hf hf' z h := by simp [hf z h, hf' z h, mul_add]
  zero_mem' z h := by simp
  smul_mem' r f hf z h := by simp [hf z h, mul_left_comm]

/-- Right translation of twisted functions. -/
def translate (Z : Subgroup G) (χ : Z →* ℂˣ) : G →* (twisted Z χ ≃ₗ[ℂ] twisted Z χ) where
  toFun g :=
    { toFun := fun f => ⟨fun h => f.1 (h * g), fun z h => by
        show f.1 (z * h * g) = _
        rw [mul_assoc]; exact f.2 z _⟩
      map_add' := fun f f' => rfl
      map_smul' := fun r f => rfl
      invFun := fun f => ⟨fun h => f.1 (h * g⁻¹), fun z h => by
        show f.1 (z * h * g⁻¹) = _
        rw [mul_assoc]; exact f.2 z _⟩
      left_inv := fun f => by ext h; simp [mul_assoc]
      right_inv := fun f => by ext h; simp [mul_assoc] }
  map_one' := by ext f h; simp
  map_mul' g g' := by ext f h; simp [mul_assoc]

/-- Right translation evaluates the function at the translated argument. -/
@[simp]
theorem translate_apply (Z : Subgroup G) (χ : Z →* ℂˣ) (g : G) (f : twisted Z χ) (h : G) :
    (translate Z χ g f).1 h = f.1 (h * g) :=
  rfl

/-- There is a nonzero twisted function. -/
theorem exists_twisted_ne_zero (Z : Subgroup G) (χ : Z →* ℂˣ) : ∃ f : twisted Z χ, f ≠ 0 := by
  classical
  let f : twisted Z χ := ⟨fun h => if hh : h ∈ Z then (χ ⟨h, hh⟩ : ℂ) else 0, fun z h => by
    by_cases hh : h ∈ Z
    · simp only [dif_pos hh, dif_pos (Z.mul_mem z.2 hh)]
      rw [← Units.val_mul, ← map_mul]
      rfl
    · have : (z : G) * h ∉ Z := fun hc => hh (by
        simpa using Z.mul_mem (Z.inv_mem z.2) hc)
      simp [dif_neg hh, dif_neg this]⟩
  refine ⟨f, fun hf => ?_⟩
  have h1 := congrArg (fun f : twisted Z χ => f.1 1) hf
  simp [f, Z.one_mem] at h1

/-- An element with a central power that the character does not kill fixes only zero. -/
theorem eq_zero_of_translate_eq {Z : Subgroup G} (hZ : Z ≤ Subgroup.center G) {χ : Z →* ℂˣ}
    {g : G} {m : ℕ} (hm : g ^ m ∈ Z) (hχ : χ ⟨g ^ m, hm⟩ ≠ 1) {f : twisted Z χ}
    (hf : translate Z χ g f = f) : f = 0 := by
  have key : ∀ n : ℕ, ∀ h : G, f.1 (h * g ^ n) = f.1 h := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      intro h
      rw [pow_succ, ← mul_assoc]
      have := congrArg (fun f : twisted Z χ => f.1 (h * g ^ n)) hf
      simp only [translate_apply] at this
      rw [this, ih]
  ext h
  have h1 := key m h
  rw [Subgroup.mem_center_iff.1 (hZ hm) h, f.2 ⟨_, hm⟩ h] at h1
  have h2 : ((χ ⟨g ^ m, hm⟩ : ℂ) - 1) * f.1 h = 0 := by rw [sub_mul, h1, one_mul, sub_self]
  rcases mul_eq_zero.1 h2 with h3 | h3
  · exact absurd (Units.val_eq_one.1 (sub_eq_zero.1 h3)) hχ
  · simpa using h3

/-! ### Unipotent matrices modulo a prime -/

variable {g p : ℕ}

/-- Square matrices of size `p + 1` modulo `p`. -/
abbrev Mat (p : ℕ) : Type := Matrix (Fin (p + 1)) (Fin (p + 1)) (ZMod p)

/-- The entries next to the diagonal. -/
def supDiag (M : Mat p) (r : Fin p) : ZMod p := M r.castSucc r.succ

/-- Upper triangular matrices with ones on the diagonal. -/
def IsUni (M : Mat p) : Prop := (∀ i j, j < i → M i j = 0) ∧ ∀ i, M i i = 1

/-- The product of unitriangular matrices is unitriangular. -/
theorem IsUni.mul {M N : Mat p} (hM : IsUni M) (hN : IsUni N) : IsUni (M * N) := by
  refine ⟨fun i j h => ?_, fun i => ?_⟩
  · rw [Matrix.mul_apply]
    refine Finset.sum_eq_zero fun l _ => ?_
    rcases lt_or_ge l i with hl | hl
    · rw [hM.1 i l hl, zero_mul]
    · rw [hN.1 l j (lt_of_lt_of_le h hl), mul_zero]
  · rw [Matrix.mul_apply, Finset.sum_eq_single i]
    · rw [hM.2, hN.2, one_mul]
    · intro l _ hl
      rcases lt_or_gt_of_ne hl with hl | hl
      · rw [hM.1 i l hl, zero_mul]
      · rw [hN.1 l i hl, mul_zero]
    · simp

/-- The entries next to the diagonal add in products. -/
theorem IsUni.supDiag_mul {M N : Mat p} (hM : IsUni M) (hN : IsUni N) (r : Fin p) :
    supDiag (M * N) r = supDiag M r + supDiag N r := by
  rw [supDiag, Matrix.mul_apply, ← Finset.sum_subset (Finset.subset_univ {r.castSucc, r.succ})]
  · rw [Finset.sum_pair (Fin.castSucc_lt_succ (i := r)).ne, hM.2, hN.2, one_mul, mul_one, add_comm]
    rfl
  · intro l _ hl
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
    rcases lt_or_gt_of_ne hl.1 with h | h
    · rw [hM.1 _ l h, zero_mul]
    · rw [hN.1 l r.succ (lt_of_le_of_ne (Fin.castSucc_lt_iff_succ_le.1 h) (Ne.symm hl.2)),
        mul_zero]

/-- The matrix of the corner. -/
def corner (p : ℕ) : Mat p := Matrix.single 0 (Fin.last p) 1

/-- The corner commutes with unitriangular matrices. -/
theorem IsUni.commute_corner {M : Mat p} (hM : IsUni M) : Commute M (corner p) := by
  ext i j
  simp only [corner, Matrix.mul_apply, Matrix.single_apply]
  by_cases hi : i = 0
  · subst hi
    by_cases hj : j = Fin.last p
    · subst hj; simp [hM.2]
    · simp [Ne.symm hj]
      rw [hM.1 (Fin.last p) j (lt_of_le_of_ne (Fin.le_last j) hj)]
  · have h0 : M i 0 = 0 := hM.1 i 0 (Fin.pos_iff_ne_zero.2 hi)
    by_cases hj : j = Fin.last p
    · subst hj; simp [Ne.symm hi, h0]
    · simp [Ne.symm hi, Ne.symm hj]

/-- A power of a strictly triangular matrix: zero below the shifted diagonal, products on it. -/
theorem pow_strict {N : Mat p} (hN : ∀ i j, j ≤ i → N i j = 0) (k : ℕ) :
    ∀ i j : Fin (p + 1), ((j : ℕ) < i + k → (N ^ k) i j = 0) ∧
      ((j : ℕ) = i + k → (N ^ k) i j =
        ∏ m : Fin k, if h : (i : ℕ) + m < p then supDiag N ⟨i + m, h⟩ else 0) := by
  induction k with
  | zero =>
    intro i j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [pow_zero, Matrix.one_apply_ne]; exact fun e => by subst e; omega
    · obtain rfl : j = i := Fin.ext (by omega)
      simp
  | succ k ih =>
    intro i j
    refine ⟨fun h => ?_, fun h => ?_⟩
    · rw [pow_succ, Matrix.mul_apply]
      refine Finset.sum_eq_zero fun l _ => ?_
      by_cases hl : (l : ℕ) < i + k
      · rw [(ih i l).1 hl, zero_mul]
      · rw [hN l j (Fin.le_def.2 (by omega)), mul_zero]
    · have hik : (i : ℕ) + k < p := by have := j.2; omega
      rw [pow_succ, Matrix.mul_apply, Finset.sum_eq_single (⟨i + k, by omega⟩ : Fin (p + 1))]
      · rw [(ih i _).2 rfl, Fin.prod_univ_castSucc]
        simp only [Fin.val_castSucc, Fin.val_last, dif_pos hik, supDiag]
        congr 2
        exact Fin.ext (by simp; omega)
      · intro l _ hl
        rcases lt_or_gt_of_ne (fun e => hl (Fin.ext e) : (l : ℕ) ≠ i + k) with h' | h'
        · rw [(ih i l).1 h', zero_mul]
        · rw [hN l j (Fin.le_def.2 (by omega)), mul_zero]
      · simp

variable [Fact p.Prime]

/-- The `p`-th power of a unitriangular matrix is the corner times a product of the entries next
to the diagonal. -/
theorem IsUni.pow_prime {M : Mat p} (hM : IsUni M) :
    M ^ p = 1 + (∏ r, supDiag M r) • corner p := by
  set N := M - 1 with hNdef
  have hN : ∀ i j, j ≤ i → N i j = 0 := fun i j h => by
    rcases h.lt_or_eq with h | h
    · simp [N, hM.1 i j h, Matrix.one_apply_ne h.ne']
    · subst h; simp [N, hM.2]
  have hsup : ∀ r, supDiag N r = supDiag M r := fun r => by
    simp [N, supDiag, Matrix.one_apply_ne (Fin.castSucc_lt_succ (i := r)).ne]
  have hpow : M ^ p = 1 + N ^ p := by
    conv_lhs => rw [show M = 1 + N by simp [N]]
    rw [add_pow_char_of_commute p (Commute.one_left N), one_pow]
  rw [hpow]
  congr 1
  ext i j
  by_cases hij : (j : ℕ) < i + p
  · rw [(pow_strict hN p i j).1 hij]
    have : ¬ (0 = i ∧ Fin.last p = j) := by
      rintro ⟨rfl, rfl⟩
      simp at hij
    simp [corner, this]
  · obtain rfl : i = 0 := Fin.ext (by have := i.2; have := j.2; rw [Fin.val_zero]; omega)
    obtain rfl : j = Fin.last p := Fin.ext (by have := j.2; simp at hij ⊢; omega)
    rw [(pow_strict hN p _ _).2 (by simp)]
    simp [corner, hsup]

/-- The group of unitriangular matrices. -/
def uniGroup (p : ℕ) [Fact p.Prime] : Subgroup (GL (Fin (p + 1)) (ZMod p)) where
  carrier := {u | IsUni (u : Mat p)}
  mul_mem' {u v} hu hv := by
    show IsUni ((u * v : GL (Fin (p + 1)) (ZMod p)) : Mat p)
    rw [Units.val_mul]; exact hu.mul hv
  one_mem' := ⟨fun i j h => by simp [Matrix.one_apply_ne h.ne'], fun i => by simp⟩
  inv_mem' {u} hu := by
    have hn : 0 < orderOf u := (isOfFinOrder_of_finite u).orderOf_pos
    have : u⁻¹ = u ^ (orderOf u - 1) := inv_eq_of_mul_eq_one_right (by
      rw [← pow_succ', Nat.sub_add_cancel hn, pow_orderOf_eq_one])
    rw [this]
    generalize orderOf u - 1 = n
    induction n with
    | zero => exact ⟨fun i j h => by simp [Matrix.one_apply_ne h.ne'], fun i => by simp⟩
    | succ n ih =>
      show IsUni ((u ^ (n + 1) : GL (Fin (p + 1)) (ZMod p)) : Mat p)
      rw [pow_succ, Units.val_mul]; exact ih.mul hu

/-- The matrix of an element of the unitriangular group. -/
def toMat (u : uniGroup p) : Mat p := ((u : GL (Fin (p + 1)) (ZMod p)) : Mat p)

/-- The matrix of a product. -/
theorem toMat_mul (u v : uniGroup p) : toMat (u * v) = toMat u * toMat v := rfl

/-- The matrix of a power. -/
theorem toMat_pow (u : uniGroup p) (n : ℕ) : toMat (u ^ n) = toMat u ^ n := by
  simp [toMat]

/-- The entries next to the diagonal as a homomorphism. -/
def supHom (r : Fin p) : uniGroup p →* Multiplicative (ZMod p) :=
  MonoidHom.mk' (fun u => Multiplicative.ofAdd (supDiag (toMat u) r)) fun u v => by
    rw [toMat_mul, IsUni.supDiag_mul (M := toMat u) (N := toMat v) u.2 v.2, ofAdd_add]

/-- The unitriangular matrix with a prescribed line next to the diagonal. -/
def bidiag (v : Fin p → ZMod p) : Mat p :=
  Matrix.of fun i j =>
    if i = j then 1 else if h : (j : ℕ) = i + 1 then v ⟨i, by have := j.2; omega⟩ else 0

/-- The matrix with a prescribed line next to the diagonal is unitriangular. -/
theorem isUni_bidiag (v : Fin p → ZMod p) : IsUni (bidiag v) := by
  refine ⟨fun i j h => ?_, fun i => by simp [bidiag]⟩
  have h' : (j : ℕ) < i := h
  simp [bidiag, h.ne', show ¬ (j : ℕ) = i + 1 by omega]

/-- The element of the unitriangular group with a prescribed line next to the diagonal. -/
def bidiagElt (v : Fin p → ZMod p) : uniGroup p :=
  ⟨Matrix.GeneralLinearGroup.mkOfDetNeZero (bidiag v) (by
    rw [Matrix.det_of_isUpperTriangular (fun i j h => (isUni_bidiag v).1 i j h)]
    simp [(isUni_bidiag v).2]), isUni_bidiag v⟩

/-- The line next to the diagonal is the prescribed one. -/
@[simp]
theorem supHom_bidiagElt (v : Fin p → ZMod p) (r : Fin p) :
    supHom r (bidiagElt v) = Multiplicative.ofAdd (v r) := by
  show Multiplicative.ofAdd (bidiag v r.castSucc r.succ) = _
  simp [bidiag, (Fin.castSucc_lt_succ (i := r)).ne]

/-! ### The two families of homomorphisms -/

/-- A homomorphism of the surface group from values whose commutators have trivial product. -/
def ofValues {G : Type*} [Group G] (f : Fin g ⊕ Fin g → G)
    (h : (List.ofFn fun i : Fin g =>
      f (Sum.inl i) * f (Sum.inr i) * (f (Sum.inl i))⁻¹ * (f (Sum.inr i))⁻¹).prod = 1) :
    SurfaceGroup g →* G :=
  PresentedGroup.toGroup (f := f) fun r hr => by
    rw [Set.mem_singleton_iff.1 hr, surfaceRelator, map_list_prod, List.map_ofFn]
    refine Eq.trans (congrArg List.prod (congrArg List.ofFn (funext fun i => ?_))) h
    simp

/-- Two mutually inverse factors among trivial ones have trivial product. -/
theorem prod_two_inverse {G : Type*} [Group G] (f : Fin g → G) {i j : Fin g} (hij : i ≠ j)
    (hf : ∀ l, l ≠ i → l ≠ j → f l = 1) (h : f i * f j = 1) : (List.ofFn f).prod = 1 := by
  classical
  let e : Fin g → ℤ := fun l => if l = i then 1 else if l = j then -1 else 0
  have he : f = fun l => zpowersHom G (f i) (Multiplicative.ofAdd (e l)) := funext fun l => by
    by_cases hi : l = i
    · simp [e, hi]
    · by_cases hj : l = j
      · subst hj
        simp [e, hi, eq_inv_of_mul_eq_one_right h]
      · simp [e, hi, hj, hf l hi hj]
  have hprod := (map_list_prod (zpowersHom G (f i))
    (List.ofFn fun l => Multiplicative.ofAdd (e l))).symm
  rw [List.map_ofFn, Function.comp_def, ← he, List.prod_ofFn, ← ofAdd_sum] at hprod
  rw [hprod]
  have : ∑ l, e l = 0 := by
    have he' : e = Pi.single i 1 + Pi.single j (-1) := funext fun l => by
      by_cases hi : l = i
      · subst hi; simp [e, hij]
      · by_cases hj : l = j
        · subst hj; simp [e, hi]
        · simp [e, hi, hj]
    simp [he', Finset.sum_add_distrib]
  simp [this]

/-- The entries next to the diagonal of an image are linear forms of the class. -/
theorem supHom_map (ρ : SurfaceGroup g →* uniGroup p) (r : Fin p) (x : SurfaceGroup g) :
    Multiplicative.toAdd (supHom r (ρ x)) =
      ∑ e, classVec p x e * Multiplicative.toAdd (supHom r (ρ (PresentedGroup.of e))) := by
  classical
  let lin : (Fin g ⊕ Fin g → ZMod p) →+ ZMod p :=
    { toFun := fun v => ∑ e, v e * Multiplicative.toAdd (supHom r (ρ (PresentedGroup.of e)))
      map_zero' := by simp
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib] }
  have h : (supHom r).comp ρ = (AddMonoidHom.toMultiplicative lin).comp (homologyClass g p) :=
    PresentedGroup.ext fun e => by
      apply Multiplicative.toAdd.injective
      simp [lin, Pi.single_apply, -Fintype.sum_sum_type]
  exact congrArg Multiplicative.toAdd (DFunLike.congr_fun h x)

/-- A product of `p` forms of the two families is the corner entry of the `p`-th powers of the
images of a homomorphism. -/
theorem exists_hom_form (F : Coord g p → ZMod p)
    (hF : (∃ s w, diagForm s w = F) ∨ ∃ i j k w, i ≠ j ∧ pairForm i j k w = F) :
    ∃ ρ : SurfaceGroup g →* uniGroup p, ∀ x,
      toMat (ρ x) ^ p = 1 + F (classVec p x) • corner p := by
  classical
  suffices h : ∃ ρ : SurfaceGroup g →* uniGroup p, ∀ x,
      ∏ r, Multiplicative.toAdd (supHom r (ρ x)) = F (classVec p x) by
    obtain ⟨ρ, hρ⟩ := h
    exact ⟨ρ, fun x => by rw [← hρ x]; exact IsUni.pow_prime (ρ x).2⟩
  rcases hF with ⟨s, w, rfl⟩ | ⟨i, j, k, w, hij, rfl⟩
  · let T : Fin g → uniGroup p := fun i => bidiagElt fun r => if w r = i then 1 else 0
    let f : Fin g ⊕ Fin g → uniGroup p := Sum.elim T fun i => T i ^ (s i).val
    refine ⟨ofValues f (List.prod_eq_one fun y hy => ?_), fun x => Finset.prod_congr rfl fun r _ => ?_⟩
    · obtain ⟨i, rfl⟩ := List.mem_ofFn.1 hy
      simp only [f, Sum.elim_inl, Sum.elim_inr]
      rw [(Commute.self_pow (T i) (s i).val).eq, mul_inv_cancel_right, mul_inv_cancel]
    · rw [supHom_map]
      simp [ofValues, PresentedGroup.toGroup.of, f, T, Fintype.sum_sum_type,
        mul_comm]
  · let P : uniGroup p := bidiagElt fun r => bif w r then 1 else 0
    let Q : uniGroup p := bidiagElt fun r => bif w r then 0 else 1
    let f : Fin g ⊕ Fin g → uniGroup p :=
      Sum.elim (fun l => if l = i then P else if l = j then Q else 1)
        (fun l => if l = i then Q else if l = j then P * Q ^ k.val else 1)
    refine ⟨ofValues f (prod_two_inverse _ hij ?_ ?_), fun x => Finset.prod_congr rfl fun r _ => ?_⟩
    · intro l hi hj
      simp [f, hi, hj]
    · simp [f, hij.symm]
      group
    · rw [supHom_map]
      have hsum : ∀ (v : Fin g → ZMod p) (a b : ZMod p),
          ∑ l, v l * (if l = i then a else if l = j then b else 0) = v i * a + v j * b := by
        intro v a b
        rw [← Finset.sum_subset (Finset.subset_univ ({i, j} : Finset (Fin g)))
          (fun l _ hl => by simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hl
                            simp [hl.1, hl.2]), Finset.sum_pair hij]
        simp [hij.symm]
      simp only [ofValues, PresentedGroup.toGroup.of, f, Fintype.sum_sum_type, Sum.elim_inl,
        Sum.elim_inr, apply_ite (supHom r), map_one, map_mul, map_pow,
        apply_ite Multiplicative.toAdd, toAdd_one, toAdd_mul, toAdd_pow, supHom_bidiagElt,
        toAdd_ofAdd, P, Q, hsum]
      cases w r <;> simp [mul_comm, add_assoc, add_left_comm]

/-! ### The detector -/

/-- Central unitriangular elements: multiples of the corner added to one. -/
def cornerGroup (p : ℕ) [Fact p.Prime] : Subgroup (uniGroup p) where
  carrier := {u | ∃ c : ZMod p, toMat u = 1 + c • corner p}
  mul_mem' := by
    rintro u v ⟨a, ha⟩ ⟨b, hb⟩
    refine ⟨a + b, ?_⟩
    have h0 : corner p * corner p = 0 := by
      simp [corner, Matrix.single_mul_single_of_ne, (Fin.last_pos' (n := p)).ne']
    rw [toMat_mul, ha, hb, add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, h0, smul_zero,
      add_zero, add_smul]
    abel
  one_mem' := ⟨0, by simp [toMat]⟩
  inv_mem' := by
    rintro u ⟨a, ha⟩
    refine ⟨-a, ?_⟩
    have h0 : corner p * corner p = 0 := by
      simp [corner, Matrix.single_mul_single_of_ne, (Fin.last_pos' (n := p)).ne']
    have h1 : toMat u * (1 + (-a) • corner p) = 1 := by
      rw [ha, add_mul, one_mul, mul_add, mul_one, smul_mul_smul_comm, h0, smul_zero,
        add_zero, neg_smul]
      abel
    have h2 : toMat u⁻¹ * toMat u = 1 := by rw [← toMat_mul, inv_mul_cancel]; rfl
    exact left_inv_eq_right_inv h2 h1

/-- **The form detector.** A finite group with a character of a central subgroup that detects
the elements with nonzero class modulo a prime `p ≥ 2 g`. -/
theorem exists_form_detector (hg : 2 ≤ g) (hgp : 2 * g ≤ p) :
    ∃ (G : Type) (_ : Group G) (_ : Finite G) (φ : SurfaceGroup g →* G) (Z : Subgroup G)
      (χ : Z →* ℂˣ), Z ≤ Subgroup.center G ∧ (∀ y : G, y ^ (p * p) = 1) ∧
      ∀ x, classVec p x ≠ 0 → ∃ hm : φ x ^ p ∈ Z, ∀ N : ℕ, N.Coprime p →
        χ ⟨φ x ^ p, hm⟩ ^ N ≠ 1 := by
  classical
  have : NeZero p := ⟨by omega⟩
  obtain ⟨F, hF, hne⟩ := exists_form_ne_zero (g := g) (p := p) hg hgp
  let gens : Set (Coord g p → ZMod p) :=
    {F | ∃ s w, diagForm s w = F} ∪ {F | ∃ i j k w, i ≠ j ∧ pairForm i j k w = F}
  have hfin : gens.Finite := Set.toFinite _
  have : Fintype gens := hfin.fintype
  obtain ⟨c, hc⟩ : ∃ c : gens → ZMod p, ∑ t, c t • (t : Coord g p → ZMod p) = F := by
    rw [formSpan, show ({F | ∃ s w, diagForm s w = F} ∪
      {F | ∃ i j k w, i ≠ j ∧ pairForm i j k w = F} : Set (Coord g p → ZMod p)) =
        Set.range (Subtype.val : gens → _) from Subtype.range_coe.symm] at hF
    exact Submodule.mem_span_range_iff_exists_fun (ZMod p) |>.1 hF
  have hhom : ∀ t : gens, ∃ ρ : SurfaceGroup g →* uniGroup p, ∀ x,
      toMat (ρ x) ^ p = 1 + (t : Coord g p → ZMod p) (classVec p x) • corner p :=
    fun t => exists_hom_form _ t.2
  choose ρ hρ using hhom
  let Z : Subgroup (gens → uniGroup p) := Subgroup.pi Set.univ fun _ => cornerGroup p
  have hZ : Z ≤ Subgroup.center (gens → uniGroup p) := fun z hz => Subgroup.mem_center_iff.2
    fun y => funext fun t => by
      obtain ⟨a, ha⟩ := hz t (Set.mem_univ _)
      refine Subtype.ext (Units.ext ?_)
      show toMat (y t) * toMat (z t) = toMat (z t) * toMat (y t)
      rw [ha]
      exact ((Commute.one_right _).add_right ((IsUni.commute_corner (y t).2).smul_right a)).eq
  have hcoord : ∀ (u : uniGroup p) (a : ZMod p), toMat u = 1 + a • corner p →
      toMat u 0 (Fin.last p) = a := fun u a h => by
    simp [h, corner, Matrix.one_apply_ne (Fin.last_pos' (n := p)).ne]
  have h0 : corner p * corner p = 0 := by
    simp [corner, Matrix.single_mul_single_of_ne, (Fin.last_pos' (n := p)).ne']
  let val : Z → ZMod p := fun z => ∑ t, c t * toMat ((z : gens → uniGroup p) t) 0 (Fin.last p)
  have hval : ∀ z z', val (z * z') = val z + val z' := fun z z' => by
    simp only [val, ← Finset.sum_add_distrib, ← mul_add]
    refine Finset.sum_congr rfl fun t _ => ?_
    obtain ⟨a, ha⟩ := z.2 t (Set.mem_univ _)
    obtain ⟨b, hb⟩ := z'.2 t (Set.mem_univ _)
    rw [hcoord _ a ha, hcoord _ b hb]
    congr 1
    refine hcoord _ _ ?_
    rw [Subgroup.coe_mul, Pi.mul_apply, toMat_mul, ha, hb, add_mul, one_mul, mul_add, mul_one,
      smul_mul_smul_comm, h0, smul_zero, add_zero, add_smul]
    abel
  let χ₀ : Z →* ℂ :=
    { toFun := fun z => ZMod.stdAddChar (val z)
      map_one' := by
        have : val 1 = 0 := by simpa using hval 1 1
        rw [this]
        exact AddChar.map_zero_eq_one _
      map_mul' := fun z z' => by rw [hval]; exact AddChar.map_add_eq_mul _ _ _ }
  let φ : SurfaceGroup g →* (gens → uniGroup p) := MonoidHom.mk' (fun x t => ρ t x)
    fun x y => funext fun t => map_mul (ρ t) x y
  refine ⟨gens → uniGroup p, inferInstance, inferInstance, φ, Z, χ₀.toHomUnits, hZ, fun y => ?_,
    fun x hx => ?_⟩
  · funext t
    refine Subtype.ext (Units.ext ?_)
    show toMat ((y t) ^ (p * p)) = 1
    rw [toMat_pow, pow_mul, IsUni.pow_prime (M := toMat (y t)) (y t).2,
      add_pow_char_of_commute p (Commute.one_left _), one_pow, smul_pow]
    obtain ⟨m, hm⟩ : ∃ m, p = m + 2 := ⟨p - 2, by omega⟩
    rw [show corner p ^ p = 0 by
      calc corner p ^ p = corner p ^ (m + 2) := congrArg _ hm
        _ = corner p ^ m * (corner p * corner p) := by rw [pow_add, sq]
        _ = 0 := by rw [h0, mul_zero], smul_zero, add_zero]
  have hm : φ x ^ p ∈ Z := fun t _ => ⟨_, (toMat_pow (ρ t x) p).trans (hρ t x)⟩
  refine ⟨hm, fun N hN hχ => ?_⟩
  have hv : val ⟨φ x ^ p, hm⟩ = F (classVec p x) := by
    rw [← hc, Finset.sum_apply]
    refine Finset.sum_congr rfl fun t _ => ?_
    rw [Pi.smul_apply, smul_eq_mul]
    congr 1
    exact hcoord _ _ ((toMat_pow (ρ t x) p).trans (hρ t x))
  have h1 : ((ZMod.stdAddChar (F (classVec p x)) : ℂ)) ^ N = 1 := by
    have := congrArg Units.val hχ
    rw [Units.val_pow_eq_pow_val, Units.val_one] at this
    rw [← hv]
    exact this
  rw [← AddChar.map_nsmul_eq_pow, ← AddChar.map_zero_eq_one (ψ := ZMod.stdAddChar (N := p))] at h1
  have h2 := ZMod.injective_stdAddChar h1
  rw [nsmul_eq_mul, mul_eq_zero, ZMod.natCast_eq_zero_iff] at h2
  rcases h2 with h2 | h2
  · exact (Fact.out : p.Prime).not_dvd_one (Nat.dvd_one.2 (Nat.eq_one_of_dvd_coprimes hN h2 dvd_rfl))
  · exact hne _ hx h2

/-- An element that some homomorphism to `ℤ/p` detects has nonzero class modulo `p`. -/
theorem classVec_ne_zero {q : ℕ} (f : SurfaceGroup g →* Multiplicative (ZMod q)) {x : SurfaceGroup g}
    (hx : f x ≠ 1) : classVec q x ≠ 0 := by
  classical
  let lin : (Fin g ⊕ Fin g → ZMod q) →+ ZMod q :=
    { toFun := fun v => ∑ e, v e * Multiplicative.toAdd (f (PresentedGroup.of e))
      map_zero' := by simp
      map_add' := fun v w => by simp [add_mul, Finset.sum_add_distrib] }
  have h : f = (AddMonoidHom.toMultiplicative lin).comp (homologyClass g q) :=
    PresentedGroup.ext fun e => by
      apply Multiplicative.toAdd.injective
      simp [lin, Pi.single_apply, -Fintype.sum_sum_type]
  intro h0
  refine hx ?_
  rw [h]
  show Multiplicative.ofAdd (lin (classVec q x)) = 1
  rw [h0, map_zero, ofAdd_zero]

/-- An element of the surface group is detected: some homomorphism to `ℤ/q` is nontrivial on it
for every prime `q`, or it or its inverse is conjugate to the image under an automorphism of the
standard separating curve of a genus `0 < h < g`. -/
def IsDetectable (x : SurfaceGroup g) : Prop :=
  (∀ q : ℕ, q.Prime → ∃ f : SurfaceGroup g →* Multiplicative (ZMod q), f x ≠ 1) ∨
    ∃ (α : SurfaceGroup g ≃* SurfaceGroup g) (w : SurfaceGroup g) (h : ℕ) (hh : h ≤ g),
      0 < h ∧ h < g ∧ (x = w * α (sepWord hh) * w⁻¹ ∨ x = (w * α (sepWord hh) * w⁻¹)⁻¹)

/-- The generators are detected. -/
theorem isDetectable_of (e : Fin g ⊕ Fin g) : IsDetectable (PresentedGroup.of e) := by
  classical
  refine Or.inl fun q hq => ?_
  have : Fact q.Prime := ⟨hq⟩
  refine ⟨(AddMonoidHom.toMultiplicative (Pi.evalAddMonoidHom (fun _ => ZMod q) e)).comp
    (homologyClass g q), fun h => ?_⟩
  simpa using congrArg Multiplicative.toAdd h

/-- **Simple curves fix only zero.** For `g ≥ 2` the surface group has a complex representation
with finite image on a nonzero space in which every detected element fixes only zero. -/
theorem exists_fixedPointFree_rep (hg : 2 ≤ g) :
    ∃ (d : ℕ) (T : SurfaceGroup g →* ((Fin d → ℂ) ≃ₗ[ℂ] (Fin d → ℂ))),
      0 < d ∧ (Set.range T).Finite ∧
        ∀ x, IsDetectable x → ∀ v, T x v = v → v = 0 := by
  classical
  obtain ⟨A, _, _, φA, ZA, χA, hZA, hA⟩ := exists_separating_detector (g := g) (by omega)
  let _ := Fintype.ofFinite A
  obtain ⟨p, hp, hprime⟩ := Nat.exists_infinite_primes (2 * g + Fintype.card A + 1)
  have : Fact p.Prime := ⟨hprime⟩
  obtain ⟨B, _, _, φB, ZB, χB, hZB, hexp, hB⟩ := exists_form_detector (g := g) (p := p) hg (by omega)
  let φ := φA.prod φB
  let Z := ZA.prod ZB
  let χ : Z →* ℂˣ :=
    { toFun := fun z => χA ⟨(z : A × B).1, z.2.1⟩ * χB ⟨(z : A × B).2, z.2.2⟩
      map_one' := by
        rw [show (⟨((1 : Z) : A × B).1, (1 : Z).2.1⟩ : ZA) = 1 from rfl,
          show (⟨((1 : Z) : A × B).2, (1 : Z).2.2⟩ : ZB) = 1 from rfl, map_one, map_one, one_mul]
      map_mul' := fun z z' => by
        rw [show (⟨((z * z' : Z) : A × B).1, (z * z').2.1⟩ : ZA) = ⟨_, z.2.1⟩ * ⟨_, z'.2.1⟩ from rfl,
          show (⟨((z * z' : Z) : A × B).2, (z * z').2.2⟩ : ZB) = ⟨_, z.2.2⟩ * ⟨_, z'.2.2⟩ from rfl,
          map_mul, map_mul]
        exact mul_mul_mul_comm _ _ _ _ }
  have hZ : Z ≤ Subgroup.center (A × B) := fun z hz => Subgroup.mem_center_iff.2 fun y =>
    Prod.ext (Subgroup.mem_center_iff.1 (hZA hz.1) _) (Subgroup.mem_center_iff.1 (hZB hz.2) _)
  have hdet : ∀ x, IsDetectable x →
      ∃ (m : ℕ) (hm : φ x ^ m ∈ Z), χ ⟨φ x ^ m, hm⟩ ≠ 1 := by
    intro x hx
    rcases hx with hx | ⟨α, w, h, hh, h0, hlt, hx⟩
    · obtain ⟨f, hf⟩ := hx p hprime
      obtain ⟨hm, hB'⟩ := hB x (classVec_ne_zero f hf)
      have e1 : φA x ^ (p * Fintype.card A) = 1 := by
        rw [mul_comm, pow_mul, pow_card_eq_one, one_pow]
      have h1 : φA x ^ (p * Fintype.card A) ∈ ZA := e1 ▸ ZA.one_mem
      have h2 : φB x ^ (p * Fintype.card A) ∈ ZB := by
        rw [pow_mul]
        exact ZB.pow_mem hm _
      refine ⟨p * Fintype.card A, ⟨h1, h2⟩, fun hc => ?_⟩
      have hA1 : χA ⟨φA x ^ (p * Fintype.card A), h1⟩ = 1 := by
        rw [show (⟨_, h1⟩ : ZA) = 1 from Subtype.ext e1, map_one]
      have hB1 : χB ⟨φB x ^ (p * Fintype.card A), h2⟩ = χB ⟨φB x ^ p, hm⟩ ^ Fintype.card A := by
        rw [← map_pow χB]
        exact congrArg χB (Subtype.ext (pow_mul _ _ _))
      have hc' : χA ⟨φA x ^ (p * Fintype.card A), h1⟩ * χB ⟨φB x ^ (p * Fintype.card A), h2⟩ = 1 :=
        hc
      rw [hA1, one_mul, hB1] at hc'
      exact hB' _ ((hprime.coprime_iff_not_dvd.2 fun hd =>
        absurd (Nat.le_of_dvd Fintype.card_pos hd) (by omega)).symm) hc'
    · obtain ⟨hm, hA'⟩ := hA α w h hh h0 hlt x hx
      have h1 : φA x ^ (p * p) ∈ ZA := ZA.pow_mem hm _
      have h2 : φB x ^ (p * p) ∈ ZB := by rw [hexp]; exact ZB.one_mem
      refine ⟨p * p, ⟨h1, h2⟩, fun hc => ?_⟩
      have hB1 : χB ⟨φB x ^ (p * p), h2⟩ = 1 := by
        rw [show (⟨_, h2⟩ : ZB) = 1 from Subtype.ext (hexp _), map_one]
      have hA1 : χA ⟨φA x ^ (p * p), h1⟩ = χA ⟨φA x, hm⟩ ^ (p * p) := by
        rw [← map_pow χA]
        exact congrArg χA (Subtype.ext rfl)
      have hc' : χA ⟨φA x ^ (p * p), h1⟩ * χB ⟨φB x ^ (p * p), h2⟩ = 1 := hc
      rw [hA1, hB1, mul_one] at hc'
      have hpg : p.Coprime g := hprime.coprime_iff_not_dvd.2 fun hd =>
        absurd (Nat.le_of_dvd (by omega) hd) (by omega)
      exact hA' _ (hpg.mul_left hpg) hc'
  let bas := Module.finBasis ℂ (twisted Z χ)
  let e := bas.equivFun
  let T₀ := (translate Z χ).comp φ
  let conj : (twisted Z χ ≃ₗ[ℂ] twisted Z χ) →*
      ((Fin (Module.finrank ℂ (twisted Z χ)) → ℂ) ≃ₗ[ℂ]
        (Fin (Module.finrank ℂ (twisted Z χ)) → ℂ)) :=
    MonoidHom.mk' (fun L => (e.symm.trans L).trans e) fun L L' => by
      refine LinearEquiv.ext fun v => ?_
      simp
  refine ⟨_, conj.comp T₀, ?_, ?_, fun x hx v hv => ?_⟩
  · have : Nontrivial (twisted Z χ) := by
      obtain ⟨f, hf⟩ := exists_twisted_ne_zero Z χ
      exact ⟨⟨f, 0, hf⟩⟩
    exact Module.finrank_pos
  · refine (Set.finite_range (fun y : A × B => conj (translate Z χ y))).subset ?_
    rintro _ ⟨x, rfl⟩
    exact ⟨φ x, rfl⟩
  · obtain ⟨m, hm, hχ⟩ := hdet x hx
    have h := eq_zero_of_translate_eq hZ hm hχ (f := e.symm v)
      (e.injective (hv.trans (e.apply_symm_apply v).symm))
    simpa using congrArg e h

end Surface.FiniteOrderSimple
