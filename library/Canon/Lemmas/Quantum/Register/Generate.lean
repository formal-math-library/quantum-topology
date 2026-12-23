import Canon.Lemmas.Quantum.Register.Place
import Canon.Lemmas.JonesRep.SuGenerate

/-!
# Generating the traceless skew-Hermitian matrices on a register of qubits

Let `L` be a real subspace of matrices on `n + 1` qubits that is closed under commutators. If
`L` contains the traceless skew-Hermitian matrices placed on the first `n` qubits and on the last
`n` qubits, and the two diagonal matrices of signs `i Z ⊗ Z` on the first two and on the last two
qubits, then `L` contains all traceless skew-Hermitian matrices (`mem_of_place_mem`).

The proof links pairs of bit strings in the sense of `JonesRep.Linked`. A placed matrix unit, cut
down by a diagonal projection to the bit strings with given values outside the window, is a
matrix unit (`place_single_mul_diagonal`); the matrices `Y` with `place Y * diagonal d` in `L`
form an ideal of the simple Lie algebra `su(2^k)` (`place_mul_diagonal_mem`), so one of them
gives all of them, and two bit strings that agree outside the window are linked
(`linked_of_place`). Two bit strings that differ in the first and in the last qubit are linked
through a third one.
-/

namespace Quantum.Register

open Matrix JonesRep

variable {k n p : ℕ}

/-- The indicator of the bit strings that agree with `j` outside the qubits `p, …, p + k - 1`. -/
def classInd (_h : p + k ≤ n) (j x : Fin n → Bool) : ℂ :=
  if ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = j i then 1 else 0

theorem classInd_congr (h : p + k ≤ n) (j : Fin n → Bool) {x y : Fin n → Bool}
    (hxy : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i) :
    classInd h j x = classInd h j y := by
  unfold classInd
  have : (∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = j i) ↔
      ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → y i = j i :=
    ⟨fun H i hi => (hxy i hi).symm.trans (H i hi), fun H i hi => (hxy i hi).trans (H i hi)⟩
  simp only [this]

/-- A placed matrix unit, cut down to the bit strings that agree with `j` outside the qubits
`p, …, p + k - 1`, is a matrix unit. -/
theorem place_single_mul_diagonal (h : p + k ≤ n) (a b : Fin k → Bool) (c : ℂ)
    (j : Fin n → Bool) :
    place (Matrix.single a b c) n p h * diagonal (classInd h j) =
      Matrix.single (splice p j a) (splice p j b) c := by
  ext x y
  rw [mul_diagonal, place_apply, single_apply, single_apply]
  simp only [splice_eq_iff h, classInd]
  by_cases hy : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → y i = j i
  · by_cases hx : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = j i
    · have hxy : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i :=
        fun i hi => (hx i hi).trans (hy i hi).symm
      rw [if_pos hxy, if_pos hy, mul_one]
      by_cases hab : a = window h x ∧ b = window h y
      · rw [if_pos hab, if_pos ⟨⟨hx, hab.1.symm⟩, hy, hab.2.symm⟩]
      · rw [if_neg hab, if_neg (fun H => hab ⟨H.1.2.symm, H.2.2.symm⟩)]
    · have hxy : ¬ ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i :=
        fun H => hx fun i hi => (H i hi).trans (hy i hi)
      rw [if_neg hxy, zero_mul, if_neg (fun H => hx H.1.1)]
  · rw [if_neg hy, mul_zero, if_neg (fun H => hy H.2.1)]

variable {L : Submodule ℝ (Matrix (Fin n → Bool) (Fin n → Bool) ℂ)}

/-- Let `L` be closed under commutators and contain the placed traceless skew-Hermitian
matrices, and let `d` depend only on the qubits outside `p, …, p + k - 1`. If `L` contains
`place Y₁ * diagonal d` for one nonzero traceless skew-Hermitian `Y₁`, it contains
`place Y * diagonal d` for all of them: these `Y` form an ideal. -/
theorem place_mul_diagonal_mem (hL : LieClosed L) (h : p + k ≤ n)
    (hplace : ∀ Y : Matrix (Fin k → Bool) (Fin k → Bool) ℂ, Yᴴ = -Y → Y.trace = 0 →
      place Y n p h ∈ L)
    (d : (Fin n → Bool) → ℂ)
    (hd : ∀ x y : Fin n → Bool,
      (∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → x i = y i) → d x = d y)
    {Y₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (h1 : Y₁ᴴ = -Y₁) (h2 : Y₁.trace = 0)
    (h3 : Y₁ ≠ 0) (h4 : place Y₁ n p h * diagonal d ∈ L)
    {Y : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (hY : Yᴴ = -Y) (hY0 : Y.trace = 0) :
    place Y n p h * diagonal d ∈ L := by
  let J : Submodule ℝ (Matrix (Fin k → Bool) (Fin k → Bool) ℂ) :=
    { carrier := {Y | place Y n p h * diagonal d ∈ L}
      zero_mem' := by
        show place 0 n p h * diagonal d ∈ L
        rw [place_zero, zero_mul]
        exact L.zero_mem
      add_mem' := by
        intro a b ha hb
        show place (a + b) n p h * diagonal d ∈ L
        rw [place_add, add_mul]
        exact L.add_mem ha hb
      smul_mem' := by
        intro c a ha
        show place (c • a) n p h * diagonal d ∈ L
        rw [← Complex.coe_smul, place_smul, smul_mul_assoc, Complex.coe_smul]
        exact L.smul_mem c ha }
  refine mem_of_ideal (J := J) ?_ h4 h1 h2 h3 hY hY0
  intro Z hZ hZ0 W hW
  show place (Z * W - W * Z) n p h * diagonal d ∈ L
  have e : place (Z * W - W * Z) n p h * diagonal d =
      place Z n p h * (place W n p h * diagonal d) -
        (place W n p h * diagonal d) * place Z n p h := by
    rw [place_sub, place_mul, place_mul, sub_mul, mul_assoc (place W n p h) (diagonal d),
      diagonal_mul_place h d hd Z]
    simp only [mul_assoc]
  rw [e]
  exact hL _ (hplace Z hZ hZ0) _ hW

/-- Let `L` be closed under commutators and contain the traceless skew-Hermitian matrices placed
on the qubits `p, …, p + k - 1`, and one nonzero such matrix cut down to the bit strings that
agree with `j` outside these qubits. Then `j` is linked in `L` to every other bit string that
agrees with it outside these qubits. -/
theorem linked_of_place (hL : LieClosed L) (h : p + k ≤ n)
    (hplace : ∀ Y : Matrix (Fin k → Bool) (Fin k → Bool) ℂ, Yᴴ = -Y → Y.trace = 0 →
      place Y n p h ∈ L)
    (j : Fin n → Bool) {Y₁ : Matrix (Fin k → Bool) (Fin k → Bool) ℂ} (h1 : Y₁ᴴ = -Y₁)
    (h2 : Y₁.trace = 0) (h3 : Y₁ ≠ 0) (h4 : place Y₁ n p h * diagonal (classInd h j) ∈ L)
    {l : Fin n → Bool} (hjl : j ≠ l)
    (hl : ∀ i : Fin n, (i : ℕ) < p ∨ p + k ≤ (i : ℕ) → l i = j i) : Linked L j l := by
  have hw : window h j ≠ window h l := fun e =>
    hjl (eq_of_agree_of_window h (fun i hi => (hl i hi).symm) e)
  have key := fun (Y : Matrix (Fin k → Bool) (Fin k → Bool) ℂ) (hY : Yᴴ = -Y)
      (hY0 : Y.trace = 0) =>
    place_mul_diagonal_mem hL h hplace (classInd h j) (fun x y => classInd_congr h j) h1 h2 h3
      h4 hY hY0
  have ej : splice p j (window h j) = j := splice_window h j j (fun _ _ => rfl)
  have el : splice p j (window h l) = l := splice_window h j l (fun i hi => (hl i hi).symm)
  constructor
  · have := key (suA (window h j) (window h l)) (suA_conjTranspose _ _) (suA_trace hw)
    rw [suA, place_sub, sub_mul, place_single_mul_diagonal, place_single_mul_diagonal, ej,
      el] at this
    exact this
  · have := key (suS (window h j) (window h l)) (suS_conjTranspose _ _) (suS_trace hw)
    rw [suS, place_smul, place_add, smul_mul_assoc, add_mul, place_single_mul_diagonal,
      place_single_mul_diagonal, ej, el] at this
    exact this

/-! ### Diagonal matrices of signs -/

/-- The sign `(-1)^b` of a bit `b`. -/
def sgn (b : Bool) : ℂ :=
  if b then -1 else 1

theorem star_sgn (b : Bool) : star (sgn b) = sgn b := by
  cases b <;> simp [sgn]

/-- A diagonal matrix with real entries, times `i`, is skew-Hermitian. -/
theorem conjTranspose_I_smul_diagonal {m : Type*} [DecidableEq m] (f : m → ℂ)
    (hf : ∀ x, star (f x) = f x) :
    (Complex.I • diagonal f)ᴴ = -(Complex.I • diagonal f) := by
  rw [conjTranspose_smul, diagonal_conjTranspose, Complex.star_def, Complex.conj_I, neg_smul]
  congr 3
  funext x
  exact hf x

/-- A sum over all bit strings of a term that changes its sign when the bit `i` is flipped is
zero. -/
theorem sum_sgn_mul_eq_zero (i : Fin n) (g : (Fin n → Bool) → ℂ)
    (hg : ∀ x, g (Function.update x i (!x i)) = g x) :
    ∑ x : Fin n → Bool, sgn (x i) * g x = 0 := by
  refine Finset.sum_involution (fun x _ => Function.update x i (!x i)) ?_ ?_
    (fun _ _ => Finset.mem_univ _) ?_
  · intro x _
    rw [hg, Function.update_self]
    cases x i <;> simp [sgn]
  · intro x _ _ hx
    have := congrFun hx i
    rw [Function.update_self] at this
    cases h : x i <;> simp [h] at this
  · intro x _
    simp

/-- The matrix `i diag(sgn (x i) g(x))` is traceless when `g` does not depend on the bit `i`. -/
theorem trace_I_smul_diagonal_sgn (i : Fin n) (g : (Fin n → Bool) → ℂ)
    (hg : ∀ x, g (Function.update x i (!x i)) = g x) :
    (Complex.I • diagonal fun x : Fin n → Bool => sgn (x i) * g x).trace = 0 := by
  rw [trace_smul, trace_diagonal, sum_sgn_mul_eq_zero i g hg, smul_zero]

theorem forall_outside_zero_iff (x y : Fin (n + 1) → Bool) :
    (∀ i : Fin (n + 1), (i : ℕ) < 0 ∨ 0 + n ≤ (i : ℕ) → x i = y i) ↔
      x (Fin.last n) = y (Fin.last n) := by
  constructor
  · intro H
    exact H (Fin.last n) (Or.inr (by simp))
  · intro H i hi
    have : i = Fin.last n := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_last]
      omega
    rw [this]
    exact H

theorem forall_outside_one_iff (x y : Fin (n + 1) → Bool) :
    (∀ i : Fin (n + 1), (i : ℕ) < 1 ∨ 1 + n ≤ (i : ℕ) → x i = y i) ↔ x 0 = y 0 := by
  constructor
  · intro H
    exact H 0 (Or.inl (by simp))
  · intro H i hi
    have : i = 0 := by
      apply Fin.ext
      have := i.isLt
      simp only [Fin.val_zero]
      omega
    rw [this]
    exact H

/-- **Adding a qubit.** Let `n ≥ 1` and let `L` be a real subspace of matrices on `n + 1` qubits
that is closed under commutators. If `L` contains the traceless skew-Hermitian matrices on the
first `n` qubits and on the last `n` qubits, and the two diagonal matrices
`i Z ⊗ Z ⊗ Id` and `i Id ⊗ Z ⊗ Z` of signs on the first two and on the last two qubits, then `L`
contains all traceless skew-Hermitian matrices on the `n + 1` qubits. -/
theorem mem_of_place_mem (hn : 1 ≤ n)
    {L : Submodule ℝ (Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ)} (hL : LieClosed L)
    (h0 : ∀ Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, Yᴴ = -Y → Y.trace = 0 →
      place Y (n + 1) 0 (by omega) ∈ L)
    (h1 : ∀ Y : Matrix (Fin n → Bool) (Fin n → Bool) ℂ, Yᴴ = -Y → Y.trace = 0 →
      place Y (n + 1) 1 (by omega) ∈ L)
    (hE0 : Complex.I • diagonal (fun x : Fin (n + 1) → Bool =>
      sgn (x 0) * sgn (x ⟨1, by omega⟩)) ∈ L)
    (hEn : Complex.I • diagonal (fun x : Fin (n + 1) → Bool =>
      sgn (x ⟨n - 1, by omega⟩) * sgn (x (Fin.last n))) ∈ L)
    {X : Matrix (Fin (n + 1) → Bool) (Fin (n + 1) → Bool) ℂ} (hX : Xᴴ = -X)
    (hX0 : X.trace = 0) : X ∈ L := by
  -- bit strings with the same last bit are linked
  have hlast : ∀ j l : Fin (n + 1) → Bool, j ≠ l → j (Fin.last n) = l (Fin.last n) →
      Linked L j l := by
    intro j l hjl hl
    set Y₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Complex.I • diagonal fun x : Fin n → Bool => sgn (x ⟨n - 1, by omega⟩) * 1 with hY₁
    have hs : Y₁ᴴ = -Y₁ := conjTranspose_I_smul_diagonal _ fun x => by
      rw [mul_one, star_sgn]
    have ht : Y₁.trace = 0 := trace_I_smul_diagonal_sgn _ _ fun _ => rfl
    have hne : Y₁ ≠ 0 := by
      intro h
      have := congrFun (congrFun h fun _ => false) fun _ => false
      simp [Y₁, sgn] at this
    refine linked_of_place hL (by omega : 0 + n ≤ n + 1) h0 j hs ht hne ?_ hjl
      ((forall_outside_zero_iff l j).2 hl.symm)
    have e : place Y₁ (n + 1) 0 (by omega) * diagonal (classInd (by omega : 0 + n ≤ n + 1) j) =
        (1 / 2 : ℝ) • (place Y₁ (n + 1) 0 (by omega) +
          (if j (Fin.last n) then (-1 : ℝ) else 1) •
            (Complex.I • diagonal (fun x : Fin (n + 1) → Bool =>
              sgn (x ⟨n - 1, by omega⟩) * sgn (x (Fin.last n))))) := by
      rw [hY₁, place_smul, place_diagonal]
      ext x y
      simp only [mul_diagonal, Matrix.smul_apply, Matrix.add_apply, diagonal_apply, classInd,
        forall_outside_zero_iff, window, smul_eq_mul, Complex.real_smul, mul_one]
      by_cases hxy : x = y
      · subst hxy
        have e1 : (⟨0 + (n - 1), by omega⟩ : Fin (n + 1)) = ⟨n - 1, by omega⟩ :=
          Fin.ext (by simp)
        simp only [if_true, e1]
        generalize x (Fin.last n) = a
        generalize j (Fin.last n) = b
        generalize x ⟨n - 1, by omega⟩ = c
        cases a <;> cases b <;> cases c <;> simp [sgn] <;> ring
      · simp [hxy]
    rw [e]
    exact L.smul_mem _ (L.add_mem (h0 Y₁ hs ht) (L.smul_mem _ hEn))
  -- bit strings with the same first bit are linked
  have hfirst : ∀ j l : Fin (n + 1) → Bool, j ≠ l → j 0 = l 0 → Linked L j l := by
    intro j l hjl hl
    set Y₁ : Matrix (Fin n → Bool) (Fin n → Bool) ℂ :=
      Complex.I • diagonal fun x : Fin n → Bool => sgn (x ⟨0, by omega⟩) * 1 with hY₁
    have hs : Y₁ᴴ = -Y₁ := conjTranspose_I_smul_diagonal _ fun x => by
      rw [mul_one, star_sgn]
    have ht : Y₁.trace = 0 := trace_I_smul_diagonal_sgn _ _ fun _ => rfl
    have hne : Y₁ ≠ 0 := by
      intro h
      have := congrFun (congrFun h fun _ => false) fun _ => false
      simp [Y₁, sgn] at this
    refine linked_of_place hL (by omega : 1 + n ≤ n + 1) h1 j hs ht hne ?_ hjl
      ((forall_outside_one_iff l j).2 hl.symm)
    have e : place Y₁ (n + 1) 1 (by omega) * diagonal (classInd (by omega : 1 + n ≤ n + 1) j) =
        (1 / 2 : ℝ) • (place Y₁ (n + 1) 1 (by omega) +
          (if j 0 then (-1 : ℝ) else 1) •
            (Complex.I • diagonal (fun x : Fin (n + 1) → Bool =>
              sgn (x 0) * sgn (x ⟨1, by omega⟩)))) := by
      rw [hY₁, place_smul, place_diagonal]
      ext x y
      simp only [mul_diagonal, Matrix.smul_apply, Matrix.add_apply, diagonal_apply, classInd,
        forall_outside_one_iff, window, smul_eq_mul, Complex.real_smul, mul_one]
      by_cases hxy : x = y
      · subst hxy
        have e1 : (⟨1 + 0, by omega⟩ : Fin (n + 1)) = ⟨1, by omega⟩ := Fin.ext (by simp)
        simp only [if_true, e1]
        generalize x 0 = a
        generalize j 0 = b
        generalize x ⟨1, by omega⟩ = c
        cases a <;> cases b <;> cases c <;> simp [sgn] <;> ring
      · simp [hxy]
    rw [e]
    exact L.smul_mem _ (L.add_mem (h1 Y₁ hs ht) (L.smul_mem _ hE0))
  -- all pairs of bit strings are linked
  have hall : ∀ j l : Fin (n + 1) → Bool, j ≠ l → Linked L j l := by
    intro j l hjl
    by_cases hl : j (Fin.last n) = l (Fin.last n)
    · exact hlast j l hjl hl
    by_cases hf : j 0 = l 0
    · exact hfirst j l hjl hf
    set m : Fin (n + 1) → Bool := Function.update j (Fin.last n) (l (Fin.last n)) with hm
    have h0l : (0 : Fin (n + 1)) ≠ Fin.last n := by
      intro h
      have := congrArg Fin.val h
      simp only [Fin.val_zero, Fin.val_last] at this
      omega
    have hm0 : m 0 = j 0 := by rw [hm, Function.update_of_ne h0l]
    have hml : m (Fin.last n) = l (Fin.last n) := by rw [hm, Function.update_self]
    have hjm : j ≠ m := fun h => hl (by rw [← hml, ← h])
    have hmlne : m ≠ l := fun h => hf (by rw [← hm0, h])
    exact (hfirst j m hjm hm0.symm).trans hL hjm hmlne hjl (hlast m l hmlne hml)
  exact mem_of_linked hL (T := Finset.univ) (fun j _ l _ hjl => hall j l hjl) hX hX0
    (fun a b _ => ⟨Finset.mem_univ _, Finset.mem_univ _⟩)

end Quantum.Register
