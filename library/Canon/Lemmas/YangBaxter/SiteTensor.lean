import Canon.Lemmas.YangBaxter.OneTangle
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.LinearAlgebra.Matrix.Kronecker

/-!
# Change of basis, factor by factor, for the operator of a braid word

Let `V₀, …, V_{m-1}` be matrices on a space with basis `e₀, …, e_{N-1}` and let `𝔸` be their
tensor product, an operator on the `m`-th tensor power.  If an operator `R` on the tensor square
satisfies `R (V_p ⊗ V_{p+1}) = (V_p ⊗ V_{p+1}) S` for every `p`, then the operator of every
braid word built from `R` is carried by `𝔸` to the operator of the same word built from `S`.
When the `V_p` are invertible and carry a closing operator `μ` to an operator `D`, the operator
on one strand left after closing the other strands is carried by `V₀` to the corresponding
operator for `S` and `D`.  This is the mechanism by which two enhanced Yang–Baxter operators that
differ by such a change of basis give the same link invariant.

## Main results

* `YangBaxter.siteTensor V`: the tensor product of the matrices `V j`.
* `YangBaxter.wordMatrix_mul_siteTensor`: the operators of a word are intertwined.
* `YangBaxter.wordMatrix_units_smul`, `YangBaxter.oneTangle_units_smul`: a scalar factor of `R`
  and its inverse on `R'` come out as a power with the exponent sum of the word.
* `YangBaxter.trace_oneTangle_mul`: the open closure paired with a matrix is a full trace.
* `YangBaxter.oneTangle_mul_gauge`: the open closures are intertwined.
-/

namespace YangBaxter

open Kronecker

variable {k : Type*} [CommRing k] {N m : ℕ}

/-- The tensor product of the matrices `V j`, one for each of `m` tensor factors, in the basis
of labellings: the entry in row `b` and column `a` is the product of the entries
`V j (b j) (a j)`. -/
def siteTensor (V : Fin m → Matrix (Fin N) (Fin N) k) :
    Matrix (Fin m → Fin N) (Fin m → Fin N) k :=
  fun b a => ∏ j, V j (b j) (a j)

/-- The tensor product of identity matrices is the identity. -/
theorem siteTensor_one :
    siteTensor (fun _ : Fin m => (1 : Matrix (Fin N) (Fin N) k)) = 1 := by
  ext b a
  unfold siteTensor
  by_cases h : b = a
  · subst h
    rw [Matrix.one_apply_eq]
    exact Finset.prod_eq_one fun j _ => Matrix.one_apply_eq _
  · rw [Matrix.one_apply_ne h]
    obtain ⟨j, hj⟩ := Function.ne_iff.mp h
    exact Finset.prod_eq_zero (Finset.mem_univ j) (Matrix.one_apply_ne hj)

/-- The tensor product of matrices is multiplicative. -/
theorem siteTensor_mul (V W : Fin m → Matrix (Fin N) (Fin N) k) :
    siteTensor V * siteTensor W = siteTensor fun j => V j * W j := by
  ext b a
  rw [Matrix.mul_apply]
  unfold siteTensor
  simp only [Matrix.mul_apply, ← Finset.prod_mul_distrib]
  exact (Fintype.prod_sum fun (j : Fin m) (x : Fin N) => V j (b j) x * W j x (a j)).symm

/-- A sum over the labellings that agree with `b` away from two different tensor factors is a
sum over the two labels at these factors. -/
theorem sum_agree_pair {M : Type*} [AddCommMonoid M] {p p' : Fin m} (hpp : p ≠ p')
    (b : Fin m → Fin N) (h : (Fin m → Fin N) → M) :
    ∑ c : Fin m → Fin N,
        (if ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p'.val → b j = c j then h c else 0) =
      ∑ x : Fin N, ∑ y : Fin N, h (Function.update (Function.update b p x) p' y) := by
  rw [← Finset.sum_filter, ← Finset.sum_product']
  symm
  refine Finset.sum_bij (fun xy _ => Function.update (Function.update b p xy.1) p' xy.2)
    ?_ ?_ ?_ ?_
  · intro xy _
    rw [Finset.mem_filter]
    refine ⟨Finset.mem_univ _, fun j hj hj' => ?_⟩
    rw [Function.update_of_ne (fun e => hj' (congrArg Fin.val e)),
      Function.update_of_ne (fun e => hj (congrArg Fin.val e))]
  · intro xy _ xy' _ hxy
    have h1 := congrFun hxy p'
    rw [Function.update_self, Function.update_self] at h1
    have h2 := congrFun hxy p
    rw [Function.update_of_ne hpp, Function.update_of_ne hpp, Function.update_self,
      Function.update_self] at h2
    exact Prod.ext h2 h1
  · intro c hc
    rw [Finset.mem_filter] at hc
    refine ⟨(c p, c p'), Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, ?_⟩
    funext j
    by_cases hj' : j = p'
    · subst hj'
      rw [Function.update_self]
    · rw [Function.update_of_ne hj']
      by_cases hj : j = p
      · subst hj
        rw [Function.update_self]
      · rw [Function.update_of_ne hj]
        exact hc.2 j (fun e => hj (Fin.ext e)) fun e => hj' (Fin.ext e)
  · intro xy _
    rfl

/-- A product over all tensor factors, with two different factors split off. -/
theorem prod_eq_mul_mul_prod_erase {p p' : Fin m} (hpp : p ≠ p') (f : Fin m → k) :
    ∏ j, f j = f p * f p' * ∏ j ∈ (Finset.univ.erase p).erase p', f j := by
  rw [← Finset.mul_prod_erase Finset.univ f (Finset.mem_univ p),
    ← Finset.mul_prod_erase (Finset.univ.erase p) f
      (Finset.mem_erase.mpr ⟨fun e => hpp e.symm, Finset.mem_univ p'⟩), mul_assoc]

/-- If the matrix of a letter on the two tensor factors it acts on is carried by `V_p ⊗ V_{p+1}`
to another matrix, then the operator of the letter is carried by the tensor product of all the
`V_j` to the operator of the letter for the other matrices. -/
theorem letterMatrix_mul_siteTensor (R R' S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (V : Fin m → Matrix (Fin N) (Fin N) k) (x : Fin (m - 1) × Bool)
    (h : (bif x.2 then R else R') *
        (V ⟨x.1.val, by omega⟩ ⊗ₖ V ⟨x.1.val + 1, by omega⟩) =
      (V ⟨x.1.val, by omega⟩ ⊗ₖ V ⟨x.1.val + 1, by omega⟩) * (bif x.2 then S else S')) :
    letterMatrix R R' m x * siteTensor V = siteTensor V * letterMatrix S S' m x := by
  set p : Fin m := ⟨x.1.val, by omega⟩ with hp
  set p' : Fin m := ⟨x.1.val + 1, by omega⟩ with hp'
  have hpp : p ≠ p' := fun e => by
    have := congrArg Fin.val e
    simp [hp, hp'] at this
  ext b a
  set rest : k := ∏ j ∈ (Finset.univ.erase p).erase p', V j (b j) (a j) with hrest
  have hmem : ∀ j ∈ (Finset.univ.erase p).erase p', j ≠ p' ∧ j ≠ p := fun j hj =>
    ⟨(Finset.mem_erase.mp hj).1, (Finset.mem_erase.mp (Finset.mem_erase.mp hj).2).1⟩
  -- the left-hand side
  have hL : (letterMatrix R R' m x * siteTensor V) b a =
      rest * ((bif x.2 then R else R') * (V p ⊗ₖ V p')) (b p, b p') (a p, a p') := by
    rw [Matrix.mul_apply]
    have h1 : ∀ c : Fin m → Fin N, letterMatrix R R' m x b c * siteTensor V c a =
        if ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p'.val → b j = c j then
          (bif x.2 then R else R') (b p, b p') (c p, c p') * siteTensor V c a
        else 0 := by
      intro c
      unfold letterMatrix
      split_ifs with hc
      · rfl
      · rw [zero_mul]
    rw [Finset.sum_congr rfl fun c _ => h1 c, sum_agree_pair hpp, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold siteTensor
    rw [prod_eq_mul_mul_prod_erase hpp, Function.update_self, Function.update_of_ne hpp,
      Function.update_self, Matrix.kroneckerMap_apply,
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (hmem j hj).1, Function.update_of_ne (hmem j hj).2]]
    ring
  -- the right-hand side
  have hR : (siteTensor V * letterMatrix S S' m x) b a =
      rest * ((V p ⊗ₖ V p') * (bif x.2 then S else S')) (b p, b p') (a p, a p') := by
    rw [Matrix.mul_apply]
    have h1 : ∀ c : Fin m → Fin N, siteTensor V b c * letterMatrix S S' m x c a =
        if ∀ j : Fin m, j.val ≠ p.val → j.val ≠ p'.val → a j = c j then
          siteTensor V b c * (bif x.2 then S else S') (c p, c p') (a p, a p')
        else 0 := by
      intro c
      unfold letterMatrix
      by_cases hc : ∀ j : Fin m, j.val ≠ x.1.val → j.val ≠ x.1.val + 1 → c j = a j
      · rw [if_pos hc, if_pos fun j h1 h2 => (hc j h1 h2).symm]
      · rw [if_neg hc, if_neg fun h' => hc fun j h1 h2 => (h' j h1 h2).symm, mul_zero]
    rw [Finset.sum_congr rfl fun c _ => h1 c, sum_agree_pair hpp, Matrix.mul_apply,
      Fintype.sum_prod_type, Finset.mul_sum]
    refine Finset.sum_congr rfl fun u _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun v _ => ?_
    unfold siteTensor
    rw [prod_eq_mul_mul_prod_erase hpp, Function.update_self, Function.update_of_ne hpp,
      Function.update_self, Matrix.kroneckerMap_apply,
      Finset.prod_congr rfl fun j hj => by
        rw [Function.update_of_ne (hmem j hj).1, Function.update_of_ne (hmem j hj).2]]
    ring
  rw [hL, hR, h]

/-- **The operators of a braid word for two R-matrices that differ by a change of basis, factor
by factor, are intertwined by the tensor product of the changes of basis** (compare
Murakami–Murakami, Lemma 4.8). -/
theorem wordMatrix_mul_siteTensor (R R' S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (V : Fin m → Matrix (Fin N) (Fin N) k)
    (hR : ∀ (p : ℕ) (hp : p + 1 < m),
      R * (V ⟨p, by omega⟩ ⊗ₖ V ⟨p + 1, hp⟩) = (V ⟨p, by omega⟩ ⊗ₖ V ⟨p + 1, hp⟩) * S)
    (hR' : ∀ (p : ℕ) (hp : p + 1 < m),
      R' * (V ⟨p, by omega⟩ ⊗ₖ V ⟨p + 1, hp⟩) = (V ⟨p, by omega⟩ ⊗ₖ V ⟨p + 1, hp⟩) * S')
    (w : List (Fin (m - 1) × Bool)) :
    wordMatrix R R' m w * siteTensor V = siteTensor V * wordMatrix S S' m w := by
  induction w with
  | nil => rw [wordMatrix_nil, wordMatrix_nil, one_mul, mul_one]
  | cons x w ih =>
    have hx : letterMatrix R R' m x * siteTensor V = siteTensor V * letterMatrix S S' m x := by
      refine letterMatrix_mul_siteTensor R R' S S' V x ?_
      obtain ⟨i, ε⟩ := x
      cases ε
      · exact hR' i.val (by omega)
      · exact hR i.val (by omega)
    rw [wordMatrix_cons, wordMatrix_cons, mul_assoc, ih, ← mul_assoc, hx, mul_assoc]

/-- A unit factor on the matrix of the generators and its inverse on the matrix of their
inverses come out of the operator of a letter. -/
theorem letterMatrix_units_smul (u : kˣ) (S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (x : Fin (m - 1) × Bool) :
    letterMatrix ((u : k) • S) (((u⁻¹ : kˣ) : k) • S') m x =
      ((u ^ (bif x.2 then (1 : ℤ) else -1) : kˣ) : k) • letterMatrix S S' m x := by
  ext b a
  obtain ⟨i, ε⟩ := x
  rw [Matrix.smul_apply]
  unfold letterMatrix
  split_ifs with hc
  · cases ε <;> simp
  · rw [smul_zero]

/-- A unit factor on the matrix of the generators and its inverse on the matrix of their
inverses come out of the operator of a word as the power with the exponent sum of the word. -/
theorem wordMatrix_units_smul (u : kˣ) (S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (w : List (Fin (m - 1) × Bool)) :
    wordMatrix ((u : k) • S) (((u⁻¹ : kˣ) : k) • S') m w =
      ((u ^ wordExponent w : kˣ) : k) • wordMatrix S S' m w := by
  induction w with
  | nil => rw [wordMatrix_nil, wordMatrix_nil, wordExponent_nil, zpow_zero, Units.val_one, one_smul]
  | cons x w ih =>
    rw [wordMatrix_cons, wordMatrix_cons, ih, letterMatrix_units_smul, smul_mul_smul_comm,
      wordExponent_cons, zpow_add, Units.val_mul]

/-- The same for the operator on one strand left after closing the other strands. -/
theorem oneTangle_units_smul (u : kˣ) (S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ : Matrix (Fin N) (Fin N) k) (w : List (Fin (m - 1) × Bool)) :
    oneTangle ((u : k) • S) (((u⁻¹ : kˣ) : k) • S') μ m w =
      ((u ^ wordExponent w : kˣ) : k) • oneTangle S S' μ m w := by
  ext i l
  rw [Matrix.smul_apply, smul_eq_mul]
  unfold oneTangle
  rw [wordMatrix_units_smul, Finset.mul_sum]
  refine Finset.sum_congr rfl fun b _ => ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun a _ => ?_
  split_ifs
  · rw [Matrix.smul_apply, smul_eq_mul, mul_assoc]
  · rw [mul_zero]

/-- **The open closure of a braid word, paired with a matrix `G`, is a full trace**: the trace
of `oneTangle R R' μ m w * G` is the trace of the operator of the word composed with
`G ⊗ μ ⊗ ⋯ ⊗ μ`. -/
theorem trace_oneTangle_mul (hm : 0 < m) (R R' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ G : Matrix (Fin N) (Fin N) k) (w : List (Fin (m - 1) × Bool)) :
    (oneTangle R R' μ m w * G).trace =
      (wordMatrix R R' m w * siteTensor fun j : Fin m => if j.val = 0 then G else μ).trace := by
  set o : Fin m := ⟨0, hm⟩ with ho
  set W := wordMatrix R R' m w with hW
  set P : (Fin m → Fin N) → (Fin m → Fin N) → k := fun a b =>
    ∏ j : Fin m, if j.val = 0 then 1 else μ (a j) (b j) with hP
  have hcond : ∀ (b a : Fin m → Fin N) (i l : Fin N),
      (∀ j : Fin m, j.val = 0 → b j = i ∧ a j = l) ↔ b o = i ∧ a o = l := by
    intro b a i l
    constructor
    · intro h
      exact h o rfl
    · intro h j hj
      have : j = o := Fin.ext hj
      rw [this]
      exact h
  have hsite : ∀ a b : Fin m → Fin N,
      siteTensor (fun j : Fin m => if j.val = 0 then G else μ) a b = G (a o) (b o) * P a b := by
    intro a b
    unfold siteTensor
    have h1 : ∀ j : Fin m, (if j.val = 0 then G else μ) (a j) (b j) =
        (if j = o then G (a j) (b j) else 1) * (if j.val = 0 then 1 else μ (a j) (b j)) := by
      intro j
      by_cases hj : j.val = 0
      · rw [if_pos hj, if_pos hj, if_pos (Fin.ext hj), mul_one]
      · rw [if_neg hj, if_neg hj, if_neg fun e => hj (by rw [e]), one_mul]
    rw [Finset.prod_congr rfl fun j _ => h1 j, Finset.prod_mul_distrib,
      Finset.prod_ite_eq' Finset.univ o, if_pos (Finset.mem_univ o)]
  have hR : (W * siteTensor fun j : Fin m => if j.val = 0 then G else μ).trace =
      ∑ b : Fin m → Fin N, ∑ a : Fin m → Fin N, W b a * (G (a o) (b o) * P a b) := by
    unfold Matrix.trace
    refine Finset.sum_congr rfl fun b _ => ?_
    rw [Matrix.diag_apply, Matrix.mul_apply]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hsite]
  have hL : (oneTangle R R' μ m w * G).trace =
      ∑ b : Fin m → Fin N, ∑ a : Fin m → Fin N, ∑ i : Fin N, ∑ l : Fin N,
        (if b o = i ∧ a o = l then W b a * P a b else 0) * G l i := by
    unfold Matrix.trace
    have h1 : ∀ i : Fin N, (oneTangle R R' μ m w * G).diag i =
        ∑ b : Fin m → Fin N, ∑ a : Fin m → Fin N, ∑ l : Fin N,
          (if b o = i ∧ a o = l then W b a * P a b else 0) * G l i := by
      intro i
      rw [Matrix.diag_apply, Matrix.mul_apply]
      have h2 : ∀ l : Fin N, oneTangle R R' μ m w i l * G l i =
          ∑ b : Fin m → Fin N, ∑ a : Fin m → Fin N,
            (if b o = i ∧ a o = l then W b a * P a b else 0) * G l i := by
        intro l
        unfold oneTangle
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun b _ => ?_
        rw [Finset.sum_mul]
        refine Finset.sum_congr rfl fun a _ => ?_
        rw [if_congr (hcond b a i l) rfl rfl]
      rw [Finset.sum_congr rfl fun l _ => h2 l, Finset.sum_comm]
      exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
    rw [Finset.sum_congr rfl fun i _ => h1 i, Finset.sum_comm]
    exact Finset.sum_congr rfl fun b _ => Finset.sum_comm
  rw [hL, hR]
  refine Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => ?_
  rw [Finset.sum_eq_single (b o), Finset.sum_eq_single (a o)]
  · rw [if_pos ⟨rfl, rfl⟩]
    ring
  · intro l _ hl
    rw [if_neg fun h => hl h.2.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h
  · intro i _ hi
    refine Finset.sum_eq_zero fun l _ => ?_
    rw [if_neg fun h => hi h.1.symm, zero_mul]
  · intro h
    exact absurd (Finset.mem_univ _) h

/-- **The open closures of a braid word for two enhanced R-matrices that differ by an invertible
change of basis, factor by factor, are intertwined by the change of basis at the open strand.**
Here `V j` has the inverse `V' j` and carries the closing operator `μ` to `D`, and the tensor
product of the `V j` intertwines the operators of the word. -/
theorem oneTangle_mul_gauge (hm : 0 < m) (R R' S S' : Matrix (Fin N × Fin N) (Fin N × Fin N) k)
    (μ D : Matrix (Fin N) (Fin N) k) (V V' : Fin m → Matrix (Fin N) (Fin N) k)
    (hV : ∀ j, V j * V' j = 1) (hμ : ∀ j, μ * V j = V j * D)
    (w : List (Fin (m - 1) × Bool))
    (hW : wordMatrix R R' m w * siteTensor V = siteTensor V * wordMatrix S S' m w) :
    oneTangle R R' μ m w * V ⟨0, hm⟩ = V ⟨0, hm⟩ * oneTangle S S' D m w := by
  have hV' : ∀ j, V' j * V j = 1 := fun j => mul_eq_one_comm.mp (hV j)
  have hAA : siteTensor V * siteTensor V' = 1 := by
    rw [siteTensor_mul, funext hV, siteTensor_one]
  have hWK : wordMatrix R R' m w = siteTensor V * wordMatrix S S' m w * siteTensor V' := by
    rw [← hW, mul_assoc, hAA, mul_one]
  refine Matrix.ext_iff_trace_mul_right.mpr fun G => ?_
  have hsite : siteTensor V' *
      (siteTensor fun j : Fin m => if j.val = 0 then V ⟨0, hm⟩ * G else μ) * siteTensor V =
      siteTensor fun j : Fin m => if j.val = 0 then G * V ⟨0, hm⟩ else D := by
    rw [siteTensor_mul, siteTensor_mul]
    congr 1
    funext j
    by_cases hj : j.val = 0
    · have hj0 : j = ⟨0, hm⟩ := Fin.ext hj
      rw [if_pos hj, if_pos hj, hj0, ← mul_assoc, hV', one_mul]
    · rw [if_neg hj, if_neg hj, mul_assoc, hμ, ← mul_assoc, hV', one_mul]
  calc (oneTangle R R' μ m w * V ⟨0, hm⟩ * G).trace
      = (oneTangle R R' μ m w * (V ⟨0, hm⟩ * G)).trace := by rw [mul_assoc]
    _ = (wordMatrix R R' m w *
          siteTensor fun j : Fin m => if j.val = 0 then V ⟨0, hm⟩ * G else μ).trace :=
        trace_oneTangle_mul hm R R' μ _ w
    _ = (wordMatrix S S' m w * (siteTensor V' *
          (siteTensor fun j : Fin m => if j.val = 0 then V ⟨0, hm⟩ * G else μ) *
          siteTensor V)).trace := by
        rw [hWK, mul_assoc (siteTensor V), mul_assoc (siteTensor V), Matrix.trace_mul_comm]
        simp only [mul_assoc]
    _ = (wordMatrix S S' m w *
          siteTensor fun j : Fin m => if j.val = 0 then G * V ⟨0, hm⟩ else D).trace := by
        rw [hsite]
    _ = (oneTangle S S' D m w * (G * V ⟨0, hm⟩)).trace :=
        (trace_oneTangle_mul hm S S' D _ w).symm
    _ = (V ⟨0, hm⟩ * oneTangle S S' D m w * G).trace := by
        rw [← mul_assoc, Matrix.trace_mul_comm, ← mul_assoc]

end YangBaxter
